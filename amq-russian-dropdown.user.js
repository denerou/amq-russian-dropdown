// ==UserScript==
// @name         AMQ Russian Dropdown
// @version      4.2
// @description
// @author       denero
// @match        https://animemusicquiz.com/*
// @match        https://www.animemusicquiz.com/*
// @updateURL    https://raw.githubusercontent.com/denerou/amq-russian-dropdown/main/amq-russian-dropdown.user.js
// @downloadURL  https://raw.githubusercontent.com/denerou/amq-russian-dropdown/main/amq-russian-dropdown.user.js
// @grant        GM_xmlhttpRequest
// @grant        unsafeWindow
// @connect      amq.mistnotalone.com
// @run-at       document-idle
// ==/UserScript==

(() => {
  "use strict";

  const API_BASE = "https://amq.mistnotalone.com";

  const SEARCH_DEBOUNCE_MS = 50;
  const AMQ_TITLES_CACHE_TTL_MS = 60 * 1000;
  const MAX_LISTENER_ATTEMPTS = 240;

  const SEARCH_CACHE_TTL_MS = 5 * 60 * 1000;
  const SEARCH_CACHE_MAX_ENTRIES = 300;
  const MAX_PATTERN_CACHE = 50;

  const MAX_PATTERN_TRANSLITERATION_LENGTH = 40;

  // === Persistence & prefetch =====================================
  const DB_STORAGE_KEY = "amq-russian-dropdown-db-v2";
  const DB_STORAGE_VERSION = 2;
  const DB_STORAGE_MAX_BYTES = 4 * 1024 * 1024;
  const SAVE_DEBOUNCE_MS = 3000;
  const PREFETCH_DELAY_MS = 400;
  const PREFETCH_START_DELAY_MS = 3000;
  const PREFETCH_SKIP_THRESHOLD = 1000;
  const PREFETCH_PREFIXES = [
    "на", "не", "ка", "то", "ма", "ро", "ко", "мо", "со", "та",
    "си", "ха", "ми", "ку", "ме", "но", "ру", "са", "те", "ал",
    "ан", "ар", "бе", "бо", "ва", "ве", "га", "го", "де", "ди",
    "до", "ев", "ес", "жи", "за", "зи", "иг", "из", "ил", "ин"
  ];

  const TITLE_TRANSLITERATION_GROUPS = [
    ["си", "ши"], ["ти", "чи"], ["цу", "тсу"], ["дзи", "джи"], ["фу", "ху"],
    ["ся", "ша"], ["сю", "шу"], ["сё", "шо"], ["тя", "ча"], ["тю", "чу"],
    ["тё", "чо"], ["дзя", "джа"], ["дзю", "джу"], ["дзё", "джё"],
    ["мба", "нба"], ["мпа", "нпа"], ["мма", "нма"],
    ["нъа", "н-а"], ["нъи", "н-и"], ["нъя", "нья"], ["тти", "ччи"],
    ["й", "и"], ["йо", "ио", "ё"], ["дз", "з"], ["ё", "е"], ["cё", "шо"]
  ].sort((left, right) => right[0].length - left[0].length);

  const multipleChoiceTitleCache = new Map();
  const nameItemRussianTitleCache = new Map();
  const searchResultCache = new Map();
  const compiledPatternCache = new Map();

  const annIdToMalIdMap = new Map();

  // === Local persistent DB ========================================
  const animeDatabase = new Map();     // animeKey -> anime
  const animeBigrams = new Map();      // animeKey -> Set<bigram>
  const bigramIndex = new Map();       // bigram -> Set<animeKey>
  let saveTimer = null;
  let dbDirty = false;

  let amqTitlesCache = null;
  let amqTitlesCacheTimestamp = 0;
  let amqTitleIndexCache = null;
  let exactAmqTitleIndexCache = null;
  let amqExactStringIndexCache = null;

  const LETTER_RE = /\p{L}/u;

  function normalize(value, strict = false) {
    const raw = String(value || "").toLowerCase();
    if (strict) {
      return raw
        .replace(/\b(\d+)(?:st|nd|rd|th)\s+season\b/g, "season $1")
        .normalize("NFKC")
        .replace(/[\uFE00-\uFE0F\u{E0100}-\u{E01EF}]/gu, "")
        .normalize("NFKD")
        .replace(/\p{S}/gu, character =>
          ` unicode${character.codePointAt(0).toString(16)} `
        )
        .replace(/[^\p{L}\p{N}!*]+/gu, " ")
        .trim()
        .replace(/\s+/g, " ");
    }
    return raw
      .normalize("NFKD")
      .replace(/[^\p{L}\p{N}]+/gu, " ")
      .trim()
      .replace(/\b(\d+)(?:st|nd|rd|th)\s+season\b/g, "season $1")
      .replace(/\s+/g, " ");
  }

  function normalizeAmqTitle(value) {
    return normalize(value, true);
  }

  function buildFlexibleTitlePattern(query) {
    const raw = String(query || "").toLowerCase();
    if (!raw.trim()) return "";

    if (raw.length > MAX_PATTERN_TRANSLITERATION_LENGTH) {
      return escapeRegExp(raw);
    }

    const characters = Array.from(raw);
    let pattern = "";

    for (let index = 0; index < characters.length; index++) {
      const character = characters[index];
      const transliteration = getTitleTransliterationMatch(characters, index);
      if (transliteration) {
        pattern += `(?:${transliteration.alternatives.map(escapeRegExp).join("|")})`;
        index += transliteration.length - 1;
        continue;
      }

      if (/\s/u.test(character)) {
        let sepCount = 1;
        while (index + 1 < characters.length && /\s/u.test(characters[index + 1])) {
          sepCount++;
          index++;
        }
        if (sepCount === 1) {
          pattern += "[\\s\\p{P}\\p{S}]+";
        } else {
          pattern += `[\\s\\p{P}\\p{S}]{${sepCount}}`;
        }
      } else if (/[\p{P}\p{S}]/u.test(character)) {
        pattern += escapeRegExp(character);
      } else {
        pattern += escapeRegExp(character);
      }
    }

    return pattern;
  }

  function escapeRegExp(value) {
    return value.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  }

  function getTitleTransliterationMatch(characters, index) {
    const character = characters[index];
    if (character === "е" || character === "э" || character === "ё") {
      return {
        length: 1,
        alternatives: [...new Set([character, "е", "э", "ё"])]
      };
    }

    for (const group of TITLE_TRANSLITERATION_GROUPS) {
      const matched = group.find(value =>
        characters.slice(index, index + value.length).join("") === value
      );
      if (matched) return { length: matched.length, alternatives: group };
    }
    return null;
  }

  function getTitleTransliterationVariants(value, limit = 8) {
    const initial = String(value || "").trim().toLowerCase();
    const variants = new Set([initial]);
    const queue = [initial];

    while (queue.length && variants.size < limit) {
      const current = queue.shift();
      const characters = Array.from(current);

      for (let index = 0; index < characters.length; index++) {
        const match = getTitleTransliterationMatch(characters, index);
        if (!match) continue;

        const changedLength = match.length;
        for (const alternative of match.alternatives) {
          if (characters.slice(index, index + changedLength).join("") === alternative) {
            continue;
          }
          const candidate = [
            ...characters.slice(0, index),
            ...Array.from(alternative),
            ...characters.slice(index + changedLength)
          ].join("");
          if (!variants.has(candidate) && variants.size < limit) {
            variants.add(candidate);
            queue.push(candidate);
          }
        }
      }
    }

    return [...variants];
  }

  function getCompiledPattern(query) {
    const key = String(query || "").toLowerCase();
    if (!key) return null;
    const cached = compiledPatternCache.get(key);
    if (cached) return cached;
    const re = new RegExp(buildFlexibleTitlePattern(key), "iu");
    if (compiledPatternCache.size >= MAX_PATTERN_CACHE) {
      compiledPatternCache.delete(compiledPatternCache.keys().next().value);
    }
    compiledPatternCache.set(key, re);
    return re;
  }

  function findTitleMatches(title, query) {
    const re = getCompiledPattern(query);
    if (!re) return false;
    return re.test(title);
  }

  // === Bigram index ===============================================
  function canonicalizeForIndex(value) {
    const chars = Array.from(String(value || "").toLowerCase());
    let result = "";
    let i = 0;
    while (i < chars.length) {
      const character = chars[i];
      if (character === "е" || character === "э" || character === "ё") {
        result += "е";
        i += 1;
        continue;
      }
      let matched = false;
      for (const group of TITLE_TRANSLITERATION_GROUPS) {
        for (const alternative of group) {
          if (!alternative) continue;
          const slice = chars.slice(i, i + alternative.length).join("");
          if (slice === alternative) {
            result += group[0];
            i += alternative.length;
            matched = true;
            break;
          }
        }
        if (matched) break;
      }
      if (!matched) {
        result += character;
        i += 1;
      }
    }
    return result;
  }

  function extractBigrams(name) {
    const canonical = canonicalizeForIndex(name);
    const bigrams = new Set();
    for (let i = 0; i < canonical.length - 1; i++) {
      const a = canonical[i];
      const b = canonical[i + 1];
      if (LETTER_RE.test(a) && LETTER_RE.test(b)) {
        bigrams.add(a + b);
      }
    }
    return bigrams;
  }

  function getQueryBigram(query) {
    const canonical = canonicalizeForIndex(query);
    for (let i = 0; i < canonical.length - 1; i++) {
      const a = canonical[i];
      const b = canonical[i + 1];
      if (LETTER_RE.test(a) && LETTER_RE.test(b)) {
        return a + b;
      }
    }
    return "";
  }

  function getAnimeDatabaseKey(anime) {
    if (anime.malId) return `mal:${anime.malId}`;
    return `${normalizeAmqTitle(anime.russian)}\u0000${normalizeAmqTitle(anime.name)}`;
  }

  function getAnimeNamesForIndex(anime) {
    return [
      anime.russian,
      ...(Array.isArray(anime.russianAliases) ? anime.russianAliases : []),
      ...(Array.isArray(anime.synonyms) ? anime.synonyms : [])
    ].filter(n => typeof n === "string" && n.length > 0);
  }

  function buildBigramIndexFor(key, anime) {
    const names = getAnimeNamesForIndex(anime);
    const allBigrams = new Set();
    for (const name of names) {
      for (const bigram of extractBigrams(name)) {
        allBigrams.add(bigram);
      }
    }
    animeBigrams.set(key, allBigrams);
    for (const bigram of allBigrams) {
      let bucket = bigramIndex.get(bigram);
      if (!bucket) {
        bucket = new Set();
        bigramIndex.set(bigram, bucket);
      }
      bucket.add(key);
    }
  }

  function removeFromBigramIndex(key) {
    const bigrams = animeBigrams.get(key);
    if (!bigrams) return;
    for (const bigram of bigrams) {
      const bucket = bigramIndex.get(bigram);
      if (!bucket) continue;
      bucket.delete(key);
      if (bucket.size === 0) bigramIndex.delete(bigram);
    }
    animeBigrams.delete(key);
  }

  function addToAnimeDatabase(animes) {
    if (!Array.isArray(animes) || !animes.length) return;
    let changed = false;
    for (const anime of animes) {
      if (!anime?.russian || !anime?.name) continue;
      const key = getAnimeDatabaseKey(anime);
      const existing = animeDatabase.get(key);
      if (existing) {
        const merged = {
          ...existing,
          ...anime,
          titlePriority: Math.max(
            Number(existing.titlePriority) || 0,
            Number(anime.titlePriority) || 0
          )
        };
        animeDatabase.set(key, merged);
        removeFromBigramIndex(key);
        buildBigramIndexFor(key, merged);
      } else {
        animeDatabase.set(key, anime);
        buildBigramIndexFor(key, anime);
      }
      changed = true;
    }
    if (changed) {
      dbDirty = true;
      scheduleSaveToStorage();
    }
  }

  function searchLocalDatabase(query) {
    if (!query || query.length < 2) return [];
    const bigram = getQueryBigram(query);
    if (!bigram) return [];
    const bucket = bigramIndex.get(bigram);
    if (!bucket || !bucket.size) return [];

    const results = [];
    for (const key of bucket) {
      const anime = animeDatabase.get(key);
      if (!anime) continue;
      const namesToCheck = getAnimeNamesForIndex(anime);
      const matchedName = namesToCheck.find(name => findTitleMatches(name, query));
      if (matchedName) {
        results.push({ anime, matchedName });
      }
    }
    return results;
  }

  // === Persistence ================================================
  function scheduleSaveToStorage() {
    if (saveTimer) clearTimeout(saveTimer);
    saveTimer = setTimeout(() => {
      saveTimer = null;
      if (!dbDirty) return;
      dbDirty = false;
      try {
        const json = JSON.stringify({
          version: DB_STORAGE_VERSION,
          savedAt: Date.now(),
          animes: [...animeDatabase.values()]
        });
        if (json.length > DB_STORAGE_MAX_BYTES) {
          console.warn(
            `[AMQ Russian Dropdown] DB too large to persist (${json.length} bytes); skipping save.`
          );
          return;
        }
        localStorage.setItem(DB_STORAGE_KEY, json);
      } catch (error) {
        console.warn("[AMQ Russian Dropdown] Could not save DB to localStorage.", error);
      }
    }, SAVE_DEBOUNCE_MS);
  }

  function loadFromStorage() {
    try {
      const raw = localStorage.getItem(DB_STORAGE_KEY);
      if (!raw) return;
      const parsed = JSON.parse(raw);
      if (parsed?.version !== DB_STORAGE_VERSION || !Array.isArray(parsed.animes)) {
        return;
      }
      addToAnimeDatabase(parsed.animes);
      if (parsed.animes.length) {
        console.log(
          `[AMQ Russian Dropdown] Loaded ${parsed.animes.length} cached titles from localStorage.`
        );
      }
    } catch (error) {
      console.warn("[AMQ Russian Dropdown] Could not load DB from localStorage.", error);
    }
  }

  // === Prefetch ===================================================
  let prefetchStarted = false;
  async function prefetchPopularPrefixes() {
    if (prefetchStarted) return;
    prefetchStarted = true;
    if (animeDatabase.size >= PREFETCH_SKIP_THRESHOLD) return;

    for (const prefix of PREFETCH_PREFIXES) {
      try {
        const results = await requestCachedSearch(prefix);
        if (Array.isArray(results) && results.length) {
          addToAnimeDatabase(results);
        }
      } catch (error) {
        // ignore individual failures
      }
      await new Promise(resolve => setTimeout(resolve, PREFETCH_DELAY_MS));
    }
  }

  // === HTTP ======================================================
  function requestJson(url, options = {}) {
    return new Promise((resolve, reject) => {
      GM_xmlhttpRequest({
        method: options.method || "GET",
        url,
        headers: {
          Accept: "application/json",
          ...(options.body ? { "Content-Type": "application/json" } : {})
        },
        data: options.body,
        timeout: 8000,
        onload(response) {
          if (response.status < 200 || response.status >= 300) {
            const errorText = response.responseText ? `: ${response.responseText.substring(0, 50)}` : "";
            const error = new Error(
              `${new URL(url).hostname} returned HTTP ${response.status}${errorText}`
            );
            error.statusCode = response.status;
            reject(error);
            return;
          }
          try {
            resolve(JSON.parse(response.responseText));
          } catch (error) {
            reject(error);
          }
        },
        onerror() {
          reject(new Error(`Could not connect to ${new URL(url).hostname}`));
        },
        ontimeout() {
          reject(new Error(`Request timed out for ${new URL(url).hostname}`));
        }
      });
    });
  }

  async function requestJsonWithRetry(url, options, maxAttempts = 2) {
    for (let attempt = 1; ; attempt++) {
      try {
        return await requestJson(url, options);
      } catch (error) {
        const retryable =
          error.statusCode === 429 ||
          (error.statusCode >= 500 && error.statusCode <= 599);
        if (!retryable || attempt >= maxAttempts) throw error;
        await new Promise(resolve => setTimeout(resolve, 500 * attempt));
      }
    }
  }

  function asSingleItem(response) {
    return Array.isArray(response) ? response[0] : response;
  }

  function requestNameItemRussianTitle(annId, malId) {
    if (!annId && !malId) {
      return Promise.reject(new Error("No IDs provided"));
    }

    const cacheKey = malId ? `mal:${malId}` : `ann:${annId}`;
    if (nameItemRussianTitleCache.has(cacheKey)) {
      return nameItemRussianTitleCache.get(cacheKey);
    }

    const fetchVariant = async (params) => {
      const url = new URL(`${API_BASE}/api/name-item`);
      if (params.annId) url.searchParams.set("annId", String(params.annId));
      if (params.malId) url.searchParams.set("malId", String(params.malId));

      const response = await requestJson(url.href);
      const data = asSingleItem(response);

      const russianTitle = data?.["Anime Russian"] || data?.animeRussian || data?.russian;
      const aliases = data?.["Russian Alias"] || data?.russianAliases || [];

      if (russianTitle || (Array.isArray(aliases) && aliases.length > 0)) {
        return {
          animeRussian: typeof russianTitle === "string" ? russianTitle.trim() : null,
          russianAliases: Array.isArray(aliases)
            ? aliases.map(a => typeof a === "string" ? a.trim() : "").filter(Boolean)
            : []
        };
      }
      return null;
    };

    const lookup = (async () => {
      let result = null;

      if (annId && malId) {
        try { result = await fetchVariant({ annId, malId }); } catch (e) {}
      }
      if (!result && malId) {
        try { result = await fetchVariant({ malId }); } catch (e) {}
      }
      if (!result && annId) {
        try { result = await fetchVariant({ annId }); } catch (e) {}
      }

      return result || { animeRussian: null, russianAliases: [] };
    })();

    nameItemRussianTitleCache.set(cacheKey, lookup);
    lookup.catch(() => nameItemRussianTitleCache.delete(cacheKey));
    return lookup;
  }

  function requestCachedSearch(candidate) {
    const key = candidate.trim().toLowerCase();
    const cached = searchResultCache.get(key);
    if (cached && cached.expiresAt > Date.now()) {
      return Promise.resolve(cached.results);
    }
    const apiQuery = candidate.trim();
    return requestJson(
      `${API_BASE}/api/search?q=${encodeURIComponent(apiQuery)}`
    ).then(results => {
      if (searchResultCache.size >= SEARCH_CACHE_MAX_ENTRIES) {
        const oldest = [...searchResultCache.entries()]
          .sort((a, b) => a[1].expiresAt - b[1].expiresAt)[0];
        if (oldest) searchResultCache.delete(oldest[0]);
      }
      searchResultCache.set(key, {
        results,
        expiresAt: Date.now() + SEARCH_CACHE_TTL_MS
      });
      return results;
    });
  }

  async function requestSearchCandidates(rawQuery, onDatabaseResults) {
    const query = rawQuery.trim();
    const requestCandidate = candidate => requestCachedSearch(candidate);
    let databaseResults = [];

    const publishResults = () => {
      const results = mergeAnimeResults([databaseResults]);
      if (results.length) {
        onDatabaseResults(results);
      }
    };

    let directResults = [];
    try {
      directResults = await requestCandidate(query);
    } catch (error) {
      // ignore, will try fallbacks
    }
    databaseResults = mergeAnimeResults([directResults]);
    publishResults();

    if (hasUsableSearchMatch(databaseResults, query)) {
      return databaseResults;
    }

    const fallbackQueries = getCandidateSearchQueries(query)
      .filter(candidate => candidate !== query);

    await Promise.allSettled(
      fallbackQueries.map(candidate =>
        requestCandidate(candidate)
          .then(results => {
            if (Array.isArray(results) && results.length) {
              databaseResults = mergeAnimeResults([databaseResults, results]);
              publishResults();
            }
          })
          .catch(() => {})
      )
    );

    return databaseResults;
  }

  function requestMultipleChoiceRussianTitle(amqTitle) {
    if (multipleChoiceTitleCache.has(amqTitle)) {
      return multipleChoiceTitleCache.get(amqTitle);
    }
    const url = new URL(`${API_BASE}/api/title-translation`);
    url.searchParams.set("title", amqTitle);
    const lookup = requestJson(url.href)
      .then(response => {
        if (
          response?.russian !== null &&
          typeof response?.russian !== "string"
        ) {
          throw new Error("Title translation API returned an invalid response");
        }
        return response.russian?.trim() || null;
      })
      .catch(error => {
        console.warn(
          `[AMQ Russian Dropdown] Could not translate multiple-choice title "${amqTitle}".`,
          error
        );
        return null;
      });
    multipleChoiceTitleCache.set(amqTitle, lookup);
    return lookup;
  }

  function getAmqTitles() {
    const now = Date.now();
    if (
      amqTitlesCache &&
      now - amqTitlesCacheTimestamp < AMQ_TITLES_CACHE_TTL_MS
    ) {
      return amqTitlesCache;
    }

    const list =
      unsafeWindow.quiz?.answerInput?.typingInput?.autoCompleteController?.list;
    if (!Array.isArray(list) || !list.length) return [];
    amqTitlesCache = list
      .map(item => {
        if (typeof item === "string") {
          return { value: item, label: item };
        }
        const value =
          item?.value ??
          item?.label ??
          item?.name ??
          item?.title ??
          item?.animeName ??
          "";
        const label = item?.label ?? value;
        return {
          value: String(value).trim(),
          label: String(label).trim()
        };
      })
      .filter(item => item.value);
    amqTitlesCacheTimestamp = now;
    amqTitleIndexCache = null;
    exactAmqTitleIndexCache = null;
    amqExactStringIndexCache = null;
    return amqTitlesCache;
  }

  function getAmqTitleIndex() {
    if (amqTitleIndexCache) return amqTitleIndexCache;
    const titles = getAmqTitles();
    if (!titles.length) return null;
    const index = new Map();
    for (const item of titles) {
      const key = normalize(item.value);
      if (key && !index.has(key)) {
        index.set(key, item);
      }
    }
    amqTitleIndexCache = index;
    return amqTitleIndexCache;
  }

  function getExactAmqTitleIndex() {
    if (exactAmqTitleIndexCache) return exactAmqTitleIndexCache;
    const titles = getAmqTitles();
    if (!titles.length) return null;
    const index = new Map();
    for (const item of titles) {
      const key = normalizeAmqTitle(item.value);
      if (key && !index.has(key)) index.set(key, item);
    }
    exactAmqTitleIndexCache = index;
    return exactAmqTitleIndexCache;
  }

  function getAmqExactStringIndex() {
    if (amqExactStringIndexCache) return amqExactStringIndexCache;
    const titles = getAmqTitles();
    if (!titles.length) return null;
    const index = new Map();
    for (const item of titles) {
      const key = item.value.toLowerCase();
      if (key && !index.has(key)) index.set(key, item);
    }
    amqExactStringIndexCache = index;
    return amqExactStringIndexCache;
  }

  function mergeAnimeResults(responses) {
    const animes = new Map();
    for (const response of responses) {
      if (!Array.isArray(response)) continue;
      for (const anime of response) {
        if (!anime?.russian || !anime?.name) continue;
        const key =
          `${normalizeAmqTitle(anime.russian)}\u0000${normalizeAmqTitle(anime.name)}`;
        const current = animes.get(key);
        if (!current) {
          animes.set(key, anime);
        } else {
          animes.set(key, {
            ...current,
            ...anime,
            titlePriority: Math.max(
              Number(current.titlePriority) || 0,
              Number(anime.titlePriority) || 0
            )
          });
        }
      }
    }
    return [...animes.values()];
  }

  function hasUsableSearchMatch(animes, query) {
    return animes.some(anime => {
      if (!anime?.russian || !anime?.name) return false;
      const namesToCheck = [
        anime.russian,
        ...(Array.isArray(anime.russianAliases) ? anime.russianAliases : []),
        ...(Array.isArray(anime.synonyms) ? anime.synonyms : [])
      ];
      return namesToCheck.some(name => typeof name === "string" && findTitleMatches(name, query));
    });
  }

  function getCandidateSearchQueries(query) {
    const words = String(query || "")
      .toLowerCase()
      .match(/[\p{L}\p{N}]+/gu) || [];
    const longestWords = [...new Set(words.filter(word => word.length >= 2))]
      .sort((left, right) => right.length - left.length)
      .slice(0, 3);
    const queries = new Set(getTitleTransliterationVariants(query));
    for (const word of longestWords) {
      queries.add(word);
      for (const variant of getTitleTransliterationVariants(word)) {
        queries.add(variant);
      }
    }
    return [...queries].filter(candidate => candidate.length >= 2).slice(0, 8);
  }

  function getAmqTitleMatchesForAnime(anime) {
    const exactStringIndex = getAmqExactStringIndex();
    const exactTitleIndex = getExactAmqTitleIndex();
    const titleGroups = [
      {
        priority: 3,
        names: [
          ...(Array.isArray(anime?.romajiTitles) ? anime.romajiTitles : []),
          anime?.name,
          ...(Array.isArray(anime?.japanese) ? anime.japanese : [])
        ]
      },
      {
        priority: 2,
        names: [
          ...(Array.isArray(anime?.englishTitles) ? anime.englishTitles : []),
          ...(Array.isArray(anime?.english) ? anime.english : [])
        ]
      },
      {
        priority: 1,
        names: Array.isArray(anime?.synonyms) ? anime.synonyms : []
      }
    ];
    const matches = new Map();
    for (const group of titleGroups) {
      for (const name of group.names) {
        if (typeof name !== "string") continue;

        const exactStringMatch = exactStringIndex?.get(name.toLowerCase());
        if (exactStringMatch) {
          const key = normalizeAmqTitle(exactStringMatch.value);
          const current = matches.get(key);
          if (!current || group.priority > current.priority || (group.priority === current.priority && exactStringMatch.value.length > current.value.length)) {
            matches.set(key, { ...exactStringMatch, priority: group.priority });
          }
          continue;
        }

        const exactMatch = exactTitleIndex?.get(normalizeAmqTitle(name));
        if (exactMatch) {
          const key = normalizeAmqTitle(exactMatch.value);
          const current = matches.get(key);
          if (!current || group.priority > current.priority || (group.priority === current.priority && exactMatch.value.length > current.value.length)) {
            matches.set(key, { ...exactMatch, priority: group.priority });
          }
        }
      }
    }
    const sortedMatches = [...matches.values()].sort(
      (left, right) =>
        right.priority - left.priority ||
        right.value.length - left.value.length
    );
    return sortedMatches.length ? [sortedMatches[0]] : [];
  }

  function getAmqTitleMatchForAnime(anime) {
    return getAmqTitleMatchesForAnime(anime)[0] || null;
  }

  function getSearchResultRelevance(title, normalizedQuery) {
    const normalizedTitle = normalize(title);
    let score = 0;

    if (normalizedTitle === normalizedQuery) score += 2000;
    else if (normalizedTitle.startsWith(normalizedQuery)) score += 1000;
    else if (normalizedTitle.includes(` ${normalizedQuery}`)) score += 500;

    if (/\b\d+\b/.test(normalizedTitle) && !/\b\d+\b/.test(normalizedQuery)) {
      score -= 500;
    }

    if (/\b(?:ova|oav|special|recap|movie|film)\b/i.test(title)) {
      score -= 1000;
    }
    return score - normalizedTitle.length;
  }

  const COLORS = {
    variables: {
      textColor: "--textColor",
      panelBackground: "--primaryColor",
      accentColor: "--accentColor"
    },
    fallback: {
      textColor: "#f4f4f4",
      panelBackground: "#202124",
      accentColor: "#c084fc"
    },
    current: {
      textColor: "#f4f4f4",
      panelBackground: "#202124",
      accentColor: "#c084fc"
    }
  };

  const panel = document.createElement("div");
  panel.id = "amqRussianTitlePanel";
  panel.className = "amqRussianTitlePanel";

  const viewport = document.createElement("div");
  viewport.id = "amqRussianListViewport";
  viewport.className = "amqRussianListViewport";

  const scrollbarTrack = document.createElement("div");
  scrollbarTrack.id = "amqRussianScrollbarTrack";

  const scrollbarThumb = document.createElement("div");
  scrollbarThumb.id = "amqRussianScrollbarThumb";
  scrollbarTrack.appendChild(scrollbarThumb);

  panel.append(viewport, scrollbarTrack);

  let debounceTimer;
  let requestId = 0;
  let keyboardIndex = -1;
  let mouseIndex = -1;
  let currentResults = [];
  let lastKnownResults = [];
  let pendingManualSelection = null;
  let dragStartY = 0;
  let dragStartScrollTop = 0;
  let answerRound = 0;
  let lastQuery = "";
  let lastRawQuery = "";
  let lastRenderedRequestId = -1;
  let lastRenderedQuery = "";

  function getInput() {
    return document.querySelector("#qpAnswerInput");
  }

  function updateColors(input) {
    const nativeList = document.querySelector(
      "#qpAnswerInputContainer .awesomplete ul"
    );
    const selectedOption = nativeList?.querySelector(
      "li[aria-selected='true'], li:hover"
    );
    const variableElements = [];
    for (let element = input; element; element = element.parentElement) {
      variableElements.push(element);
    }
    if (document.body) variableElements.push(document.body);
    if (document.documentElement) variableElements.push(document.documentElement);
    function findColor(candidates) {
      for (const [element, property] of candidates) {
        if (!element) continue;
        const color = getComputedStyle(element)[property].trim();
        if (color && color !== "transparent" && color !== "rgba(0, 0, 0, 0)") {
          return color;
        }
      }
      return "";
    }
    for (const [key, variable] of Object.entries(COLORS.variables)) {
      let value = "";
      for (const element of variableElements) {
        value = getComputedStyle(element).getPropertyValue(variable).trim();
        if (value) break;
      }
      const candidates =
        key === "textColor"
          ? [[input, "color"], [nativeList, "color"], [selectedOption, "color"]]
          : key === "panelBackground"
            ? [[nativeList, "backgroundColor"], [input, "backgroundColor"]]
            : [
                [selectedOption, "backgroundColor"],
                [document.querySelector(".btn-primary"), "backgroundColor"],
                [input, "borderColor"]
              ].filter(([element]) => element);
      COLORS.current[key] =
        value || findColor(candidates) || COLORS.fallback[key];
    }
    panel.style.setProperty(
      "--amq-russian-accent",
      COLORS.current.accentColor
    );
  }

  function positionPanel() {
    const input = getInput();
    const wrapper = document.querySelector(
      "#qpAnswerInputContainer .awesomplete"
    );
    if (!input || !wrapper) return;
    updateColors(input);
    if (getComputedStyle(wrapper).position === "static") {
      wrapper.classList.add("amqRussianPositioned");
    }
    if (panel.parentElement !== wrapper) {
      wrapper.appendChild(panel);
    }
    panel.style.left = "0";
    panel.style.top = `${input.offsetHeight}px`;
    panel.style.width = `${wrapper.getBoundingClientRect().width}px`;
    panel.style.font = getComputedStyle(input).font;
    panel.style.backgroundColor = COLORS.current.panelBackground;
    panel.style.color = COLORS.current.textColor;
    updateScrollbar();
  }

  function updateScrollbar() {
    const visibleHeight = viewport.clientHeight;
    const contentHeight = viewport.scrollHeight;
    const trackHeight = scrollbarTrack.clientHeight;
    if (!visibleHeight || !trackHeight || contentHeight <= visibleHeight) {
      scrollbarThumb.style.display = "none";
      return;
    }
    scrollbarThumb.style.display = "block";
    const thumbHeight = Math.max(
      20,
      trackHeight * (visibleHeight / contentHeight) * 0.25
    );
    const maxThumbTop = trackHeight - thumbHeight;
    const maxScrollTop = contentHeight - visibleHeight;
    const thumbTop =
      maxScrollTop > 0
        ? (viewport.scrollTop / maxScrollTop) * maxThumbTop
        : 0;
    scrollbarThumb.style.height = `${thumbHeight}px`;
    scrollbarThumb.style.top = `${thumbTop}px`;
  }

  function hidePanel() {
    panel.style.display = "none";
    keyboardIndex = -1;
    mouseIndex = -1;
    currentResults = [];
    lastQuery = "";
    lastRawQuery = "";
    lastRenderedRequestId = -1;
    lastRenderedQuery = "";
    pendingManualSelection = null;
    requestId++;
  }

  function showNotice(message) {
    currentResults = [];
    viewport.replaceChildren();
    const row = document.createElement("div");
    row.className = "amqRussianNoticeRow";
    row.textContent = message;
    viewport.appendChild(row);
    positionPanel();
    panel.style.display = "block";
    updateScrollbar();
  }

  function appendHighlightedText(container, text, query) {
    const source = String(text || "");
    const matcher = new RegExp(buildFlexibleTitlePattern(query), "giu");
    let previousIndex = 0;
    let matchResult;
    if (!matcher.test(source)) {
      container.textContent = source;
      return;
    }
    matcher.lastIndex = 0;
    while ((matchResult = matcher.exec(source))) {
      if (matchResult.index > previousIndex) {
        container.append(
          document.createTextNode(source.slice(previousIndex, matchResult.index))
        );
      }
      const match = document.createElement("span");
      match.className = "amqRussianMatch";
      match.textContent = matchResult[0];
      container.append(match);
      previousIndex = matcher.lastIndex;
      if (matchResult[0].length === 0) matcher.lastIndex++;
    }
    if (previousIndex < source.length) {
      container.append(document.createTextNode(source.slice(previousIndex)));
    }
  }

  function styleButton(button, state) {
    const matches = button.querySelectorAll(".amqRussianMatch");
    let foreground;
    if (state === "mouse") {
      button.style.backgroundColor = COLORS.current.accentColor;
      foreground = COLORS.current.panelBackground;
      button.style.color = foreground;
    } else if (state === "keyboard") {
      button.style.backgroundColor =
        `color-mix(in srgb, ${COLORS.current.accentColor} 80%, black)`;
      foreground = COLORS.current.textColor;
      button.style.color = foreground;
    } else {
      button.style.backgroundColor = COLORS.current.panelBackground;
      foreground = COLORS.current.textColor;
      button.style.color = foreground;
    }
    matches.forEach(match => {
      match.style.color =
        state ? foreground : COLORS.current.accentColor;
    });
  }

  function refreshButtonStates() {
    const buttons = [...viewport.querySelectorAll("button[data-result-index]")];
    buttons.forEach((button, index) => {
      let state = "";
      if (index === mouseIndex) {
        state = "mouse";
      } else if (index === keyboardIndex) {
        state = "keyboard";
      }
      styleButton(button, state);
      button.setAttribute(
        "aria-selected",
        String(index === keyboardIndex || index === mouseIndex)
      );
    });
  }

  function setKeyboardIndex(index) {
    const buttons = [...viewport.querySelectorAll("button[data-result-index]")];
    if (!buttons.length) return;
    keyboardIndex = (index + buttons.length) % buttons.length;
    refreshButtonStates();
    const selected = buttons[keyboardIndex];
    const rowTop = selected.offsetTop;
    const rowBottom = rowTop + selected.offsetHeight;
    const visibleTop = viewport.scrollTop;
    const visibleBottom = visibleTop + viewport.clientHeight;
    if (rowTop < visibleTop) {
      viewport.scrollTop = rowTop;
    } else if (rowBottom > visibleBottom) {
      viewport.scrollTop = rowBottom - viewport.clientHeight;
    }
  }

  function showResults(results, query) {
    lastKnownResults = results;

    const isSameResults = results.length === currentResults.length && results.every((r, i) => r.amqValue === currentResults[i].amqValue && r.russian === currentResults[i].russian);
    if (isSameResults && lastRenderedQuery === query && panel.style.display !== "none") {
      return;
    }

    const selectedAmqTitle =
      keyboardIndex >= 0
        ? `${normalizeAmqTitle(currentResults[keyboardIndex]?.amqValue)}\u0000${normalizeAmqTitle(currentResults[keyboardIndex]?.russian)}`
        : "";
    currentResults = results;
    keyboardIndex = selectedAmqTitle
      ? results.findIndex(
          result => `${normalizeAmqTitle(result.amqValue)}\u0000${normalizeAmqTitle(result.russian)}` === selectedAmqTitle
        )
      : -1;
    mouseIndex = -1;
    viewport.replaceChildren();
    if (!results.length) {
      panel.style.display = "none";
      return;
    }
    results.forEach((result, index) => {
      const button = document.createElement("button");
      button.type = "button";
      button.className = "amqRussianResultButton";
      button.dataset.resultIndex = String(index);
      button.setAttribute("aria-selected", "false");
      const russianTitle = document.createElement("span");
      appendHighlightedText(russianTitle, result.russian, query);
      const separator = document.createElement("span");
      separator.className = "amqRussianResultSeparator";
      separator.textContent = " / ";
      const amqTitle = document.createElement("span");
      amqTitle.className = "amqRussianResultAmqTitle";
      amqTitle.textContent = result.amqValue;
      button.append(russianTitle, separator, amqTitle);
      button.addEventListener("pointerenter", () => {
        mouseIndex = index;
        refreshButtonStates();
      });
      button.addEventListener("pointerleave", () => {
        if (mouseIndex === index) {
          mouseIndex = -1;
          refreshButtonStates();
        }
      });
      button.addEventListener("pointerdown", event => {
        event.preventDefault();
      });
      button.addEventListener("click", event => {
        event.preventDefault();
        event.stopPropagation();
        fillInputWithResult(result);
      });
      viewport.appendChild(button);
    });
    positionPanel();
    panel.style.display = "block";
    updateScrollbar();
    refreshButtonStates();
    lastRenderedQuery = query;
  }

  function renderSearchResults(animes, rawQuery, currentRequest, titleIndex) {
    if (!Array.isArray(animes)) return;
    if (currentRequest !== requestId) return;
    if (currentRequest < lastRenderedRequestId) return;

    const targetQuery = rawQuery;
    const normalizedQuery = normalize(targetQuery);
    const isTrailingSpace = targetQuery.endsWith(" ");

    const matchedResults = [];
    for (const anime of animes) {
      if (!anime?.russian || !anime?.name) continue;

      const namesToCheck = [
        anime.russian,
        ...(Array.isArray(anime.russianAliases) ? anime.russianAliases : []),
        ...(Array.isArray(anime.synonyms) ? anime.synonyms : [])
      ];

      const matchedName = namesToCheck.find(name => typeof name === "string" && findTitleMatches(name, targetQuery));
      if (!matchedName) continue;

      const exactStringMatch = typeof anime.name === 'string' ? getAmqExactStringIndex()?.get(anime.name.toLowerCase()) : null;
      const match =
        getAmqTitleMatchForAnime(anime) ||
        exactStringMatch ||
        getExactAmqTitleIndex()?.get(normalizeAmqTitle(anime.name)) ||
        titleIndex?.get(normalize(anime.name)) ||
        { value: anime.name, label: anime.name };

      matchedResults.push({
        id: anime.id,
        malId: Number(anime.malId) || null,
        russian: matchedName,
        amqTitle: anime.preferredTitle || anime.name || match.label,
        amqValue: match.value,
        titlePriority: Number(anime.titlePriority) || 0,
        relevance: getSearchResultRelevance(matchedName, normalizedQuery)
      });
    }

    let shouldUngroup = false;
    if (isTrailingSpace && matchedResults.length > 0) {
      const uniqueAmqValues = new Set(matchedResults.map(r => normalizeAmqTitle(r.amqValue)));
      if (uniqueAmqValues.size === 1) {
        shouldUngroup = true;
      }
    }

    const bestResultByAmqTitle = new Map();
    for (const result of matchedResults) {
      const key = shouldUngroup
        ? `${normalizeAmqTitle(result.amqValue)}\u0000${normalizeAmqTitle(result.russian)}`
        : normalizeAmqTitle(result.amqValue);

      const current = bestResultByAmqTitle.get(key);
      if (
        !current ||
        result.titlePriority > current.titlePriority ||
        (
          result.titlePriority === current.titlePriority &&
          result.relevance > current.relevance
        )
      ) {
        bestResultByAmqTitle.set(key, result);
      }
    }

    const results = [...bestResultByAmqTitle.values()];
    results.sort(
      (a, b) =>
        b.titlePriority - a.titlePriority ||
        b.relevance - a.relevance ||
        a.russian.localeCompare(b.russian, "ru")
    );
    if (results.length) {
      showResults(results, targetQuery);
      lastRenderedRequestId = currentRequest;
    } else if (!currentResults.length) {
      panel.style.display = "none";
    }
  }

  function search(rawQuery, currentRequest) {
    const titleIndex = getAmqTitleIndex();
    const accumulatedResults = new Map();
    const addResults = animes => {
      if (!Array.isArray(animes) || !animes.length) return;
      addToAnimeDatabase(animes);
      for (const anime of animes) {
        if (!anime?.russian || !anime?.name) continue;
        const key = anime.malId
          ? `mal:${anime.malId}`
          : `${normalizeAmqTitle(anime.russian)}\u0000${normalizeAmqTitle(anime.name)}`;
        const current = accumulatedResults.get(key);
        if (!current || (!current.preferredTitle && anime.preferredTitle)) {
          accumulatedResults.set(key, anime);
        }
      }
      renderSearchResults(
        [...accumulatedResults.values()],
        rawQuery,
        currentRequest,
        titleIndex
      );
    };
    requestSearchCandidates(rawQuery, databaseResults => {
      addResults(databaseResults);
    }).catch(error => {
      if (
        currentRequest === requestId &&
        accumulatedResults.size === 0 &&
        currentResults.length === 0
      ) {
        showNotice(`Ошибка поиска: ${error.message}`);
      }
    });
  }

  let activeAnswerTitleRequest = 0;
  let answerRussianTitleListenerBound = false;

  function setAnswerRussianTitle(tooltip, animeRussian, aliases = []) {
    const content = tooltip.querySelector(".amqAnswerRussianTitleText");
    if (!content) return;

    content.replaceChildren();
    const lines = [
      animeRussian || "Русское название не найдено в базе",
      ...aliases
    ];
    lines.forEach((line, index) => {
      if (index) content.appendChild(document.createElement("br"));
      content.appendChild(document.createTextNode(line));
    });
  }

  async function autoAddAnimeToDatabase(malId, annId, romaji, english, tooltip, container, currentRequest) {
    if (!malId) {
      setAnswerRussianTitle(tooltip, "Ошибка: нет MAL ID");
      return;
    }

    setAnswerRussianTitle(tooltip, "Добавление в базу...");
    if (container.matches(":hover")) {
      showAnswerRussianTitleTooltip(container, tooltip);
    }

    try {
      const response = await requestJsonWithRetry(`${API_BASE}/api/manual-add`, {
        method: "POST",
        body: JSON.stringify({
          MALid: malId,
          ANNid: annId,
          "Anime English": english,
          "Anime Romaji": romaji
        })
      });

      if (currentRequest !== activeAnswerTitleRequest || !container.isConnected) {
        return;
      }

      if (response && response.ok) {
        if (response.russian) {
          setAnswerRussianTitle(tooltip, response.russian, []);
          nameItemRussianTitleCache.set(`mal:${malId}`, Promise.resolve({
            animeRussian: response.russian,
            russianAliases: []
          }));
        } else {
          setAnswerRussianTitle(tooltip, "Добавлено (нет перевода)");
        }
      } else {
        throw new Error("API rejected the data");
      }
    } catch (error) {
      if (currentRequest !== activeAnswerTitleRequest) return;
      console.error("[AMQ Russian Dropdown] Auto-add error:", error);
      setAnswerRussianTitle(tooltip, "Ошибка авто-добавления");
    }

    if (container.matches(":hover")) {
      showAnswerRussianTitleTooltip(container, tooltip);
    }
  }

  function showAnswerRussianTitleTooltip(container, tooltip) {
    tooltip.style.display = "flex";
    const containerRect = container.getBoundingClientRect();
    const tooltipRect = tooltip.getBoundingClientRect();
    const viewportPadding = 8;
    const minCenter = viewportPadding + tooltipRect.height / 2;
    const maxCenter = window.innerHeight - viewportPadding - tooltipRect.height / 2;
    const center = Math.min(
      Math.max(containerRect.top + containerRect.height / 2, minCenter),
      Math.max(minCenter, maxCenter)
    );
    tooltip.style.top = `${center - containerRect.top}px`;

    const arrow = tooltip.querySelector(".amqAnswerRussianTitleArrow");
    if (arrow) {
      const positionedTooltipRect = tooltip.getBoundingClientRect();
      const arrowCenter = containerRect.top + containerRect.height / 2;
      const arrowOffset = Math.min(
        Math.max(arrowCenter - positionedTooltipRect.top, 12),
        positionedTooltipRect.height - 12
      );
      arrow.style.top = `${arrowOffset}px`;
    }
  }

  function ensureAnswerRussianTitleTooltip(container) {
    const tooltipClass = "amqAnswerRussianTitle";
    let tooltip = container.querySelector(`.${tooltipClass}`);
    if (tooltip) return tooltip;
    tooltip = document.createElement("div");
    tooltip.className = tooltipClass;
    tooltip.setAttribute("role", "status");
    const content = document.createElement("span");
    content.className = "amqAnswerRussianTitleText";
    const arrow = document.createElement("div");
    arrow.className = "amqAnswerRussianTitleArrow";
    arrow.setAttribute("aria-hidden", "true");
    tooltip.append(content, arrow);
    if (getComputedStyle(container).position === "static") {
      container.classList.add("amqRussianPositioned");
    }
    container.appendChild(tooltip);
    container.addEventListener("mouseenter", () => {
      if (content.textContent.trim()) {
        showAnswerRussianTitleTooltip(container, tooltip);
      }
    });
    container.addEventListener("mouseleave", () => {
      tooltip.style.display = "none";
    });
    return tooltip;
  }

  function handleAnswerResults(data) {
    answerRound++;
    hidePanel();
    lastKnownResults = [];

    const rawAnnId = data?.songInfo?.siteIds?.annId;
    const rawMalId = data?.songInfo?.siteIds?.malId;
    const annId = (Number.isSafeInteger(rawAnnId) && rawAnnId > 0) ? rawAnnId : null;
    const malId = (Number.isSafeInteger(rawMalId) && rawMalId > 0) ? rawMalId : null;

    const animeNames = data?.songInfo?.animeNames || {};
    const romaji = animeNames.romaji || "";
    const english = animeNames.english || "";

    if (annId && malId) {
      annIdToMalIdMap.set(annId, malId);
    }

    const currentRequest = ++activeAnswerTitleRequest;
    const container = document.querySelector("#qpAnimeNameContainer");
    if (!container || (!malId && !annId)) return;

    const tooltip = ensureAnswerRussianTitleTooltip(container);

    const content = tooltip.querySelector(".amqAnswerRussianTitleText");
    if (content) content.textContent = "";
    tooltip.style.display = "none";

    requestNameItemRussianTitle(annId, malId)
      .then(result => {
        if (currentRequest !== activeAnswerTitleRequest || !container.isConnected) {
          return;
        }

        if (result.animeRussian || result.russianAliases.length > 0) {
            setAnswerRussianTitle(tooltip, result.animeRussian, result.russianAliases);
        } else {
            autoAddAnimeToDatabase(malId, annId, romaji, english, tooltip, container, currentRequest);
            return;
        }

        if (container.matches(":hover")) {
          showAnswerRussianTitleTooltip(container, tooltip);
        }
      })
      .catch(error => {
        if (currentRequest !== activeAnswerTitleRequest) return;
        autoAddAnimeToDatabase(malId, annId, romaji, english, tooltip, container, currentRequest);
      });
  }

  function setupAnswerRussianTitleListener() {
    if (answerRussianTitleListenerBound || typeof Listener !== "function") {
      return answerRussianTitleListenerBound;
    }
    new Listener("answer results", handleAnswerResults).bindListener();
    answerRussianTitleListenerBound = true;
    return true;
  }

  function getSongHistoryIds(container) {
    let annId = null;
    let malId = null;

    const malAnchor = container.querySelector(
      "a[href*='myanimelist.net/anime/']"
    );
    if (malAnchor) {
      const hrefMatch = malAnchor.href.match(/myanimelist\.net\/anime\/(\d+)/i);
      const textMatch = malAnchor.textContent.match(/\d+/);
      const parsed = Number(hrefMatch?.[1] || textMatch?.[0]);
      if (Number.isSafeInteger(parsed) && parsed > 0) malId = parsed;
    }

    const annAnchor = container.querySelector(
      "a[href*='animenewsnetwork.com/encyclopedia/anime.php?id=']"
    );
    if (annAnchor) {
      const hrefMatch = annAnchor.href.match(/id=(\d+)/i);
      const textMatch = annAnchor.textContent.match(/\d+/);
      const parsed = Number(hrefMatch?.[1] || textMatch?.[0]);
      if (Number.isSafeInteger(parsed) && parsed > 0) annId = parsed;
    }

    if (annId && annIdToMalIdMap.has(annId)) {
      if (!malId) malId = annIdToMalIdMap.get(annId);
    }

    return { annId: annId || null, malId: malId || null };
  }

  function ensureSongHistoryRussianEntry(container) {
    const entries = [...container.querySelectorAll("#shiAnimeRussianTitle")];
    const existingValue = entries.shift() || null;
    for (const duplicate of entries) {
      duplicate.closest(".shiEntry")?.remove();
    }
    if (existingValue) {
      const row = existingValue.closest(".shiEntry");
      if (row && container.firstElementChild !== row) {
        container.prepend(row);
      }
      return existingValue;
    }

    const row = document.createElement("div");
    row.className = "shiEntry";
    const label = document.createElement("div");
    label.className = "shiEntryTitle";
    label.setAttribute(
      "data-i18n",
      "song_history.song_window.anime_russian"
    );
    label.textContent = "Anime Russian";
    const value = document.createElement("div");
    value.className = "shiEntryValue";
    value.id = "shiAnimeRussianTitle";
    row.append(label, value);
    container.prepend(row);
    return value;
  }

  function updateSongHistoryRussianTitles() {
    const containers = [...document.querySelectorAll(".shiEntryContainer")];
    if (!containers.length) return;

    const allIds = containers.map(getSongHistoryIds);
    const ids = {
      annId: allIds.find(i => i.annId)?.annId || null,
      malId: allIds.find(i => i.malId)?.malId || null
    };

    if (!ids.annId && !ids.malId) {
      document.querySelectorAll("#shiAnimeRussianTitle").forEach(el => el.closest(".shiEntry").remove());
      document.querySelectorAll("[data-amq-russian-title], [data-amq-russian-alias]").forEach(el => el.remove());
      if (containers[0]) delete containers[0].dataset.amqLoadedMal;
      if (containers[2]) delete containers[2].dataset.amqLoadedMal;
      return;
    }

    const lookupKey = ids.malId ? `mal:${ids.malId}` : `ann:${ids.annId}`;
    const mainContainer = containers[0];
    const targetContainer = containers[2];

    const isMainLoaded = mainContainer && mainContainer.querySelector("#shiAnimeRussianTitle")?.dataset.loadedMal === lookupKey;
    const targetEntry = targetContainer ? targetContainer.querySelector(".shiEntry") : null;
    const isTargetLoaded = targetEntry && targetEntry.dataset.amqTargetLoadedMal === lookupKey;

    if (isMainLoaded && isTargetLoaded) return;

    if (mainContainer) {
      const mainValue = ensureSongHistoryRussianEntry(mainContainer);
      const label = mainValue.parentElement?.querySelector(
        '[data-i18n="song_history.song_window.anime_russian"]'
      );
      const languageText = document.querySelector("#smLanguageCurrentText")?.textContent.trim() || "";
      const labelText = languageText === "Русский язык" ? "Название (рус.)" : "Anime Russian";
      if (label && label.textContent !== labelText) label.textContent = labelText;

      if (mainValue.dataset.loadedMal !== lookupKey) {
        if (mainValue.textContent !== "Загрузка…") mainValue.textContent = "Загрузка…";
      }
    }

    let targetMultiRow = null;
    if (targetEntry) {
      targetMultiRow = targetEntry.querySelector(".shiEntryMultiRow");
      if (!targetMultiRow) {
        targetMultiRow = document.createElement("div");
        targetMultiRow.className = "shiEntryMultiRow";
        targetEntry.appendChild(targetMultiRow);
      }
    }

    if (mainContainer) {
      const mainValue = mainContainer.querySelector("#shiAnimeRussianTitle");
      if (mainValue && mainValue.dataset.isLoading === "true" && mainValue.dataset.loadingMal === lookupKey) {
        return;
      }
      if (mainValue) {
        mainValue.dataset.isLoading = "true";
        mainValue.dataset.loadingMal = lookupKey;
      }
    }

    requestNameItemRussianTitle(ids.annId, ids.malId)
      .then(result => {
        if (mainContainer) {
          const mainValue = mainContainer.querySelector("#shiAnimeRussianTitle");
          if (mainValue) {
            mainValue.dataset.isLoading = "false";
            mainValue.dataset.loadedMal = lookupKey;
            mainValue.textContent = result.animeRussian || "Нет в базе";
          }
        }

        if (targetEntry && targetMultiRow) {
          targetEntry.dataset.amqTargetLoadedMal = lookupKey;
          targetMultiRow.querySelectorAll("[data-amq-russian-title], [data-amq-russian-alias]").forEach(el => el.remove());

          if (result.animeRussian) {
            const div = document.createElement("div");
            div.className = "shiEntryValue";
            div.dataset.amqRussianTitle = "true";
            div.textContent = result.animeRussian;
            targetMultiRow.appendChild(div);
          }

          for (const alias of result.russianAliases) {
            const div = document.createElement("div");
            div.className = "shiEntryValue";
            div.dataset.amqRussianAlias = "true";
            div.textContent = alias;
            targetMultiRow.appendChild(div);
          }
        }
      })
      .catch(error => {
        if (mainContainer) {
          const mainValue = mainContainer.querySelector("#shiAnimeRussianTitle");
          if (mainValue) {
            mainValue.dataset.isLoading = "false";
            mainValue.textContent = "Ошибка загрузки";
          }
        }
        console.error("[AMQ Russian Dropdown] Could not load titles:", error);
      });
  }

  function getMultipleChoiceSourceTitle(entry, textElement) {
    return (
      entry.getAttribute("data-original-title") ||
      entry.getAttribute("title") ||
      textElement.textContent.trim()
    ).trim();
  }

  function translateMultipleChoiceTitles(root) {
    for (const entry of root.querySelectorAll(".qpMultipleChoiceEntryContainer")) {
      const textElement = entry.querySelector(".qpMultipleChoiceEntryText");
      if (!textElement) continue;
      const sourceTitle = getMultipleChoiceSourceTitle(entry, textElement);
      if (!sourceTitle) continue;
      if (
        textElement.dataset.amqRussianTitleSource === sourceTitle &&
        textElement.textContent.trim() !== sourceTitle
      ) {
        continue;
      }
      textElement.dataset.amqRussianTitleSource = sourceTitle;
      void requestMultipleChoiceRussianTitle(sourceTitle).then(russianTitle => {
        if (
          !russianTitle ||
          !entry.isConnected ||
          !textElement.isConnected ||
          getMultipleChoiceSourceTitle(entry, textElement) !== sourceTitle
        ) {
          return;
        }
        textElement.textContent = russianTitle;
      });
    }
  }

  function setupMultipleChoiceTitleTranslation() {
    const container = document.querySelector("#qpMultipleChoiceContainer");
    if (!container) return false;
    if (container.dataset.amqRussianTitleObserver) return true;
    container.dataset.amqRussianTitleObserver = "true";
    const observer = new MutationObserver(() => {
      translateMultipleChoiceTitles(container);
    });
    observer.observe(container, {
      childList: true,
      subtree: true,
      characterData: true,
      attributes: true,
      attributeFilter: ["data-original-title", "title"]
    });
    translateMultipleChoiceTitles(container);
    return true;
  }

  function submitSelectedTitleAndSkip(result) {
    const input = getInput();
    const answerInput = unsafeWindow.quiz?.answerInput;
    if (!input || typeof answerInput?.submitAnswer !== "function") {
      console.error(
        "[AMQ Russian Dropdown] AMQ answer submission is unavailable; selected title was not submitted."
      );
      return;
    }
    hidePanel();
    const selectionRound = answerRound;
    input.value = result.amqValue;
    input.focus();
    setTimeout(() => {
      if (selectionRound !== answerRound || input.value !== result.amqValue) {
        return;
      }
      try {
        answerInput.submitAnswer(true);
      } catch (error) {
        console.error(
          "[AMQ Russian Dropdown] AMQ could not submit the selected title and skip.",
          error
        );
      }
    }, 0);
  }

  function fillInputWithResult(result) {
    const input = getInput();
    if (!input || !result?.amqValue) return;
    hidePanel();
    input.value = result.amqValue;
    input.focus();
    pendingManualSelection = result;
  }

  function getQuizTimerElement() {
    const directSelectors = [
      "#qpTimer", ".qpTimer", ".qpTimerText", "#qpTimerText",
      "#quizTimer", ".quizTimer", "#timerBarNumber", ".timerBarNumber",
      "#qpInfoTimer", ".qpInfoTimer"
    ];
    const isTimerText = text => /^\d+(?:[.,:]\d+)*$/.test(text);

    for (const selector of directSelectors) {
      const el = document.querySelector(selector);
      if (el && isTimerText((el.textContent || "").trim().replace(",", "."))) {
        return el;
      }
    }
    const fallback = document.querySelectorAll(
      "#qpInfoText, .qpInfoText, #qpInfoLevel, .qpInfoLevel, #qpHiderText, .qpHiderText"
    );
    for (const el of fallback) {
      if (isTimerText((el.textContent || "").trim().replace(",", "."))) {
        return el;
      }
    }
    return null;
  }

  function parseQuizTimerValue(el) {
    if (!el) return null;
    const text = (el.textContent || "").trim().replace(",", ".");
    if (!text) return null;

    const clock = text.match(/^(\d+):(\d+(?:\.\d+)?)$/);
    if (clock) {
      const total = parseInt(clock[1], 10) * 60 + parseFloat(clock[2]);
      return Number.isFinite(total) ? total : null;
    }
    const match = text.match(/\d+(?:\.\d+)?/);
    if (!match) return null;
    const value = parseFloat(match[0]);
    return Number.isFinite(value) ? value : null;
  }

  function performAutoSubmit() {
    const input = getInput();
    if (!input) return;
    const inputValue = input.value.trim();
    if (!inputValue) return;

    let bestMatch = null;

    if (pendingManualSelection && pendingManualSelection.amqValue === inputValue) {
      bestMatch = pendingManualSelection;
    } else if (/[а-яё]/i.test(inputValue)) {
      if (keyboardIndex >= 0 && currentResults[keyboardIndex]) {
        bestMatch = currentResults[keyboardIndex];
      } else if (Array.isArray(currentResults) && currentResults.length > 0) {
        bestMatch = currentResults[0];
      } else if (Array.isArray(lastKnownResults) && lastKnownResults.length > 0) {
        bestMatch = lastKnownResults[0];
      }
    } else {
      return;
    }

    if (!bestMatch || !bestMatch.amqValue) return;

    input.value = bestMatch.amqValue;
    const answerInput = unsafeWindow.quiz?.answerInput;
    if (answerInput && typeof answerInput.submitAnswer === "function") {
      try {
        answerInput.submitAnswer(true);
      } catch (error) {
        console.error("[AMQ Russian Dropdown] Auto-submit failed:", error);
      }
    }
  }

  document.addEventListener(
    "wheel",
    event => {
      if (panel.style.display === "none" || !panel.contains(event.target)) {
        return;
      }
      event.preventDefault();
      event.stopImmediatePropagation();
      viewport.scrollTop += event.deltaY;
      updateScrollbar();
    },
    { capture: true, passive: false }
  );

  scrollbarThumb.addEventListener("pointerdown", event => {
    event.preventDefault();
    dragStartY = event.clientY;
    dragStartScrollTop = viewport.scrollTop;
    scrollbarThumb.classList.add("is-dragging");
    scrollbarThumb.setPointerCapture(event.pointerId);
  });

  scrollbarThumb.addEventListener("pointermove", event => {
    if (!scrollbarThumb.hasPointerCapture(event.pointerId)) return;
    const maxThumbTop =
      scrollbarTrack.clientHeight - scrollbarThumb.offsetHeight;
    const maxScrollTop = viewport.scrollHeight - viewport.clientHeight;
    if (maxThumbTop <= 0 || maxScrollTop <= 0) return;
    const delta = event.clientY - dragStartY;
    const newThumbTop = Math.max(
      0,
      Math.min(
        maxThumbTop,
        (dragStartScrollTop / maxScrollTop) * maxThumbTop + delta
      )
    );
    viewport.scrollTop = (newThumbTop / maxThumbTop) * maxScrollTop;
  });

  function stopDragging(event) {
    if (scrollbarThumb.hasPointerCapture(event.pointerId)) {
      scrollbarThumb.releasePointerCapture(event.pointerId);
    }
    scrollbarThumb.classList.remove("is-dragging");
  }

  scrollbarThumb.addEventListener("pointerup", stopDragging);
  scrollbarThumb.addEventListener("pointercancel", stopDragging);
  viewport.addEventListener("scroll", updateScrollbar);

  window.addEventListener(
    "keydown",
    event => {
      const input = getInput();
      if (!input || document.activeElement !== input) return;
      if (panel.style.display !== "block") return;
      const buttons = viewport.querySelectorAll("button[data-result-index]");
      if (!buttons.length) return;

      if (event.key === "ArrowDown") {
        event.preventDefault();
        event.stopImmediatePropagation();
        setKeyboardIndex(keyboardIndex < 0 ? 0 : keyboardIndex + 1);
      } else if (event.key === "ArrowUp") {
        event.preventDefault();
        event.stopImmediatePropagation();
        setKeyboardIndex(keyboardIndex < 0 ? 0 : keyboardIndex - 1);
      } else if (event.key === "Enter") {
        if (event.repeat) return;

        if (keyboardIndex >= 0 && currentResults[keyboardIndex]) {
          event.preventDefault();
          event.stopImmediatePropagation();
          submitSelectedTitleAndSkip(currentResults[keyboardIndex]);
          return;
        }

        const result = currentResults[0];
        if (result) {
          event.preventDefault();
          event.stopImmediatePropagation();
          submitSelectedTitleAndSkip(result);
        }
      }
    },
    true
  );

  function clearStaleResults() {
    panel.style.display = "none";
    keyboardIndex = -1;
    mouseIndex = -1;
    currentResults = [];
  }

  document.addEventListener("input", event => {
    if (!event.target.matches("#qpAnswerInput")) return;
    clearTimeout(debounceTimer);

    pendingManualSelection = null;

    const rawQuery = event.target.value;
    const query = rawQuery.trim();

    if (query.length > 0 && !/[а-яё]/i.test(query)) {
      hidePanel();
      return;
    }

    lastQuery = query;
    lastRawQuery = rawQuery;

    if (query.length < 2) {
      hidePanel();
      return;
    }

    const currentRequest = ++requestId;

    // Мгновенная локальная выдача из persistent DB
    const localMatches = searchLocalDatabase(rawQuery);
    if (localMatches.length > 0) {
      renderSearchResults(
        localMatches.map(match => match.anime),
        rawQuery,
        currentRequest,
        getAmqTitleIndex()
      );
    } else if (currentResults.length > 0) {
      // Fallback: фильтруем уже показанное, чтобы не мигало
      const filtered = currentResults.filter(result =>
        findTitleMatches(result.russian, rawQuery) ||
        findTitleMatches(result.amqValue, rawQuery)
      );
      if (filtered.length > 0) {
        showResults(filtered, rawQuery);
      } else {
        clearStaleResults();
      }
    }

    // Фоновый запрос к API — пополнит базу и обновит результаты
    debounceTimer = setTimeout(() => {
      search(rawQuery, currentRequest);
    }, SEARCH_DEBOUNCE_MS);
  });

  document.addEventListener("pointerdown", event => {
    if (
      !panel.contains(event.target) &&
      !event.target.matches("#qpAnswerInput")
    ) {
      hidePanel();
    }
  });

  window.addEventListener("resize", positionPanel);
  window.addEventListener("scroll", positionPanel, true);

  let autoSubmitArmed = false;
  let autoSubmitTimeout = null;

  setInterval(() => {
    const timerEl = getQuizTimerElement();

    if (!timerEl) {
      if (autoSubmitArmed) {
        autoSubmitArmed = false;
        if (autoSubmitTimeout) {
          clearTimeout(autoSubmitTimeout);
          autoSubmitTimeout = null;
        }
        performAutoSubmit();
      }
      return;
    }

    const time = parseQuizTimerValue(timerEl);
    if (time === null) return;

    if (time > 0 && time <= 3) {
      const input = getInput();
      if (input) {
        const value = input.value;
        const trimmed = value.trim();
        if (trimmed && /[а-яё]/i.test(trimmed)) {
          const sameQuery =
            normalizeAmqTitle(trimmed) === normalizeAmqTitle(lastRawQuery);
          const noResults =
            lastKnownResults.length === 0 && currentResults.length === 0;
          if (!sameQuery || noResults) {
            clearTimeout(debounceTimer);
            lastQuery = trimmed;
            lastRawQuery = value;
            const currentRequest = ++requestId;
            search(value, currentRequest);
          }
        }
      }
    }

    if (time > 0 && time <= 1 && !autoSubmitArmed) {
      autoSubmitArmed = true;
      const waitMs = Math.max(0, Math.round((time - 0.1) * 1000));
      if (autoSubmitTimeout) clearTimeout(autoSubmitTimeout);
      autoSubmitTimeout = setTimeout(() => {
        autoSubmitTimeout = null;
        autoSubmitArmed = false;
        const freshEl = getQuizTimerElement();
        const freshTime = freshEl ? parseQuizTimerValue(freshEl) : null;
        if (freshTime === null || freshTime <= 1) {
          performAutoSubmit();
        }
      }, waitMs);
    }

    if (time > 2 && autoSubmitArmed) {
      autoSubmitArmed = false;
      if (autoSubmitTimeout) {
        clearTimeout(autoSubmitTimeout);
        autoSubmitTimeout = null;
      }
    }
  }, 50);

  let listenerAttempts = 0;
  const answerTitleListenerInterval = setInterval(() => {
    listenerAttempts++;
    if (listenerAttempts > MAX_LISTENER_ATTEMPTS) {
      console.warn(
        "[AMQ Russian Dropdown] Listener setup timed out; some features may be unavailable."
      );
      clearInterval(answerTitleListenerInterval);
      return;
    }
    if (typeof Listener !== "function") return;
    if (!document.querySelector("#loadingScreen.hidden")) return;

    const listenerReady = setupAnswerRussianTitleListener();
    const multipleChoiceReady = setupMultipleChoiceTitleTranslation();
    updateSongHistoryRussianTitles();
    if (listenerReady && multipleChoiceReady) {
      clearInterval(answerTitleListenerInterval);
    }
  }, 500);

  let songHistoryUpdateFrame = 0;
  const songHistoryObserver = new MutationObserver(records => {
    const isGeneratedNode = node =>
      node.nodeType === Node.ELEMENT_NODE &&
      (
        node.matches("#shiAnimeRussianTitle, [data-amq-russian-alias], [data-amq-russian-title]") ||
        node.querySelector("#shiAnimeRussianTitle, [data-amq-russian-alias], [data-amq-russian-title]")
      );

    const isRelevantChange = records.some(record => {
      if (record.target.nodeType === Node.ELEMENT_NODE &&
          (record.target.matches("#shiAnimeRussianTitle, [data-amq-russian-alias], [data-amq-russian-title]") ||
           record.target.closest("#shiAnimeRussianTitle, [data-amq-russian-alias], [data-amq-russian-title]"))) {
        return false;
      }
      if (record.type === "attributes" && record.attributeName === "href") {
        return true;
      }
      return [...record.addedNodes].some(node => !isGeneratedNode(node));
    });

    if (!isRelevantChange || songHistoryUpdateFrame) return;
    songHistoryUpdateFrame = requestAnimationFrame(() => {
      songHistoryUpdateFrame = 0;
      updateSongHistoryRussianTitles();
    });
  });

  songHistoryObserver.observe(document.body, {
    childList: true,
    subtree: true,
    characterData: true,
    attributes: true,
    attributeFilter: ["href"]
  });

  const SCRIPT_CSS = `
    #amqRussianTitlePanel { display: none; position: absolute; z-index: 999999; border: 0; border-radius: 8px; box-shadow: 0 0 10px 2px #000; overflow: hidden; font-weight: 400; }
    .amqRussianPositioned { position: relative; }
    #amqRussianListViewport { position: relative; max-height: 260px; overflow-y: auto; overflow-x: hidden; overscroll-behavior: contain; scrollbar-width: none; -ms-overflow-style: none; }
    #amqRussianListViewport::-webkit-scrollbar { display: none; width: 0; height: 0; }
    #amqRussianScrollbarTrack { position: absolute; z-index: 3; top: 0; right: 0; bottom: 0; width: 8px; background: transparent; pointer-events: none; }
    #amqRussianScrollbarThumb { position: absolute; top: 0; right: 1px; width: 6px; min-height: 20px; background: rgba(255, 255, 255, 0.4); border-radius: 5px; pointer-events: auto; cursor: pointer; transform: scaleX(1); transform-origin: right center; transition: transform 120ms ease, background-color 120ms ease; }
    #amqRussianScrollbarThumb:hover, #amqRussianScrollbarThumb.is-dragging { background: color-mix(in srgb, var(--amq-russian-accent) 40%, transparent); transform: scaleX(1.5); }
    .amqAnswerRussianTitle { position: absolute; left: -253px; top: 50%; transform: translateY(-50%); box-sizing: border-box; width: 243px; min-height: 79px; padding: 12px 10px; display: none; align-items: center; justify-content: center; border-radius: 6px; background: var(--primaryColor, var(--primarycolor, rgba(0, 0, 0, .9))); color: #f0f0f0; font-size: 15px; font-weight: 400; line-height: 1.35; text-align: center; white-space: normal; overflow-wrap: anywhere; z-index: 1000; box-shadow: 0 2px 8px rgba(0, 0, 0, .25); }
    .amqAnswerRussianTitleText { max-height: calc(100vh - 40px); overflow-y: auto; scrollbar-width: none; -ms-overflow-style: none; }
    .amqAnswerRussianTitleText::-webkit-scrollbar { display: none; width: 0; height: 0; }
    .amqAnswerRussianTitleArrow { position: absolute; right: -10px; top: 50%; transform: translateY(-50%); width: 0; height: 0; border-top: 11px solid transparent; border-bottom: 11px solid transparent; border-left: 10px solid var(--primaryColor, var(--primarycolor, rgba(0, 0, 0, .9))); }
    .amqRussianNoticeRow { padding: 9px; text-align: center; font-weight: 400; white-space: normal; }
    .amqRussianResultButton { display: block; width: 100%; min-height: 6px; padding: 6px 12px; text-align: center; border: 0; cursor: pointer; font: inherit; font-weight: 400; line-height: 1.35; }
    .amqRussianResultSeparator, .amqRussianResultAmqTitle { opacity: .5; }
    .amqRussianMatch { color: var(--amq-russian-accent); font-weight: 400; }
  `;

  const scriptStyle = document.createElement("style");
  scriptStyle.textContent = SCRIPT_CSS;
  document.head.appendChild(scriptStyle);

  // === Инициализация базы и prefetch ==============================
  loadFromStorage();
  setTimeout(() => {
    prefetchPopularPrefixes().catch(error => {
      console.warn("[AMQ Russian Dropdown] Prefetch failed.", error);
    });
  }, PREFETCH_START_DELAY_MS);

})();
