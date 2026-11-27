// png-squeeze-01-run-20261127 — squeeze 1280x720 screenshots into the smallest lossless PNG.
//
// Approach: for each screenshot, screen the colour forms the contest's own scale compressor
// tries (palette by count / by luminance, grey / grey+alpha / RGB / RGBA, with a tRNS key when
// the image has a single transparent colour), pick each row's filter by the minimum-sum /
// fewest-pairs heuristics and by a per-row brute force weighed with zlib, then compress the
// winning filtered stream twice — once with a zopfli-style optimal-parsing DEFLATE written
// here in pure JS (shortest-path LZ77 with a cost-aware match finder, dynamic Huffman with
// zlib's length-limited code construction, block splitting with a fixed/dynamic choice per
// block) and once with Node's zlib at level 9 — and keep whichever stream is smaller.
// Everything is deterministic: fixed iteration counts, no clock reads, no randomness.
//
// Run: node main.ts (Node 22, erasable TS only, stdlib only). Reads /input/<id>/image.png
// (or $MAKEFUN_INPUT_DIR), writes /output/<id>/image.png (or $MAKEFUN_OUTPUT_DIR).

import { deflateSync, inflateSync } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// DEFLATE tables
// ---------------------------------------------------------------------------

/** DEFLATE length symbols 257-285: base lengths and extra bits. */
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
/** DEFLATE distance symbols 0-29: base distances and extra bits. */
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const MAX_MATCH = 258;
const MAX_CHAIN = 48;
const MAX_DIST = 32768;

function lenSym(len) {
  let lo = 0, hi = 28;
  while (lo < hi) { const m = (lo + hi + 1) >> 1; if (LEN_BASE[m] <= len) lo = m; else hi = m - 1; }
  return lo;
}
function distSym(d) {
  let lo = 0, hi = 29;
  while (lo < hi) { const m = (lo + hi + 1) >> 1; if (DIST_BASE[m] <= d) lo = m; else hi = m - 1; }
  return lo;
}

// ---------------------------------------------------------------------------
// PNG codec (written fresh; the contest's checker reads exactly this format)
// ---------------------------------------------------------------------------

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
const CHUNK_TYPES = ['IHDR', 'PLTE', 'tRNS', 'IDAT', 'IEND'];

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

/** A PNG file of `chunks`, each [type, data]: signature, then each chunk with length and CRC. */
function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

/** IHDR's data: width, height, bit depth 8, the colour type, compression 0, filter 0, no interlace. */
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

/** The Paeth predictor of PNG's filter 4. */
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

/** Row `cur` filtered by `type` into out[0, stride). `prev` is the row above or null. */
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

/** The sum of a filtered row's bytes read as signed (-128 to 127), absolute. */
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

/**
 * The image a PNG holds, as RGBA (4 bytes a pixel, rows top to bottom), or why it is not
 * one the contest reads. Only the chunk types the contest accepts are read.
 */
function decodePng(bytes) {
  const fail = (why) => ({ ok: false, why });
  if (!(bytes instanceof Uint8Array)) return fail('it is not bytes');
  if (bytes.length < SIGNATURE.length || SIGNATURE.some((b, i) => bytes[i] !== b)) return fail('it does not start with the PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = SIGNATURE.length;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let idatDone = false;
  let ended = false;
  while (at < bytes.length) {
    if (ended) return fail('it holds bytes after IEND');
    if (at + 12 > bytes.length) return fail('a chunk is cut short');
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return fail('a chunk claims bytes the file does not hold');
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (!/^[A-Za-z]{4}$/.test(type)) return fail('a chunk has no chunk type (four letters)');
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return fail(`the ${type} chunk fails its CRC`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (!CHUNK_TYPES.includes(type)) return fail(`it holds a ${type} chunk, and only ${CHUNK_TYPES.join(', ')} are read`);
    if (header === null && type !== 'IHDR') return fail('its first chunk is not IHDR');
    if (type !== 'IDAT' && idat.length > 0) idatDone = true;
    if (type === 'IHDR') {
      if (header !== null) return fail('it holds IHDR twice');
      if (len !== 13) return fail('its IHDR is not 13 bytes');
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9], compression: data[10], filter: data[11], interlace: data[12] };
      if (header.width === 0 || header.height === 0) return fail('its width or height is 0');
      if (header.depth !== 8) return fail('its bit depth is not 8');
      if (!Object.hasOwn(CHANNELS, header.colourType)) return fail('its colour type is not 0, 2, 3, 4 or 6');
      if (header.compression !== 0 || header.filter !== 0) return fail('its compression or filter method is not 0');
      if (header.interlace !== 0) return fail('it is interlaced');
    } else if (type === 'PLTE') {
      if (palette !== null) return fail('it holds PLTE twice');
      if (header.colourType !== 3) return fail('it holds PLTE with a colour type other than 3');
      if (idat.length > 0) return fail('its PLTE follows IDAT');
      if (len === 0 || len % 3 !== 0 || len > 768) return fail('its PLTE is not 1 to 256 entries of 3 bytes');
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null) return fail('it holds tRNS twice');
      if (idat.length > 0) return fail('its tRNS follows IDAT');
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null) return fail('its tRNS comes before PLTE');
        if (len > palette.length / 3) return fail('its tRNS holds more entries than its palette');
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) return fail('its tRNS is not the right size for its colour type');
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) return fail('its tRNS names a sample over 255');
      } else return fail('it holds tRNS with colour type 4 or 6');
      trns = data;
    } else if (type === 'IDAT') {
      if (idatDone) return fail('its IDAT chunks are not in a row');
      if (header.colourType === 3 && palette === null) return fail('its IDAT comes before PLTE');
      idat.push(data);
    } else {
      if (len !== 0) return fail('its IEND is not empty');
      ended = true;
    }
  }
  if (!ended) return fail('it has no IEND');
  if (idat.length === 0) return fail('it has no IDAT');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  } catch (err) {
    return fail(`its IDAT data is not one whole zlib stream (${String(err && err.message).split('\n')[0]})`);
  }
  if (raw.length !== expected) return fail(`its IDAT data inflates to ${raw.length} bytes, not ${expected}`);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return fail(`row ${y} has filter type ${ft}`);
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return fail(`pixel ${i} names palette entry ${e} of ${entries}`);
      rgba[d] = lut[e * 4]; rgba[d + 1] = lut[e * 4 + 1]; rgba[d + 2] = lut[e * 4 + 2]; rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { ok: true, width, height, colourType, rgba };
}

// ---------------------------------------------------------------------------
// What the image holds, and the colour forms it could be written in
// ---------------------------------------------------------------------------

/**
 * The image's shape: how many colours it holds, whether every colour is grey, what its
 * alpha is like, and which colours are fully transparent.
 */
function analyse(rgba) {
  const counts = new Map();
  let grey = true;
  let alphaMax = 0;
  let alphaMin = 255;
  let opaque = 0;
  let transparent = 0;
  let transparentValue = -1;
  for (let i = 0; i < rgba.length; i += 4) {
    const r = rgba[i], g = rgba[i + 1], b = rgba[i + 2], a = rgba[i + 3];
    if (r !== g || g !== b) grey = false;
    if (a > alphaMax) alphaMax = a;
    if (a < alphaMin) alphaMin = a;
    const key = (r << 24) | (g << 16) | (b << 8) | a;
    const c = (counts.get(key) ?? 0) + 1;
    counts.set(key, c);
    if (a === 255) opaque++;
    if (a === 0) {
      transparent++;
      transparentValue = (r << 16) | (g << 8) | b;
    }
  }
  const total = rgba.length / 4;
  const distinct = counts.size;
  let colourKey;
  let colourMax = 0;
  let colourMin = Infinity;
  for (const [key, count] of counts) {
    if ((key & 0xff) === 255) {
      if (count > colourMax) { colourMax = count; colourKey = key; }
      if (count < colourMin) colourMin = count;
    }
  }
  return {
    counts, total, distinct, grey, alphaMin, alphaMax, opaque, transparent,
    transparentValue,
    // Opaque all at once: every pixel has alpha 255. Mixed: alpha is mixed.
    alphaShape: alphaMin === 255 ? 'opaque' : alphaMin === 0 && alphaMax === 255 && transparent === total - opaque ? 'binary' : 'partial',
    // How many colours the image would have if its fully transparent pixels all shared
    // one colour: then the transparent colour can be named with tRNS and written as a key.
    transparentColourValue: distinct - 1,
    colourKey, colourMax, colourMin,
  };
}

/**
 * The RGBA value that is the image's single fully transparent colour, if there is one,
 * or null. A tRNS key only works when the value has no opaque pixel and is the only
 * fully transparent colour.
 */
function transparentKey(rgba, info) {
  if (info.transparent === 0) return null;
  const seen = new Set();
  for (let i = 0; i < rgba.length; i += 4) {
    if (rgba[i + 3] === 0) seen.add((rgba[i] << 16) | (rgba[i + 1] << 8) | rgba[i + 2]);
  }
  if (seen.size !== 1) return null;
  const value = [...seen][0];
  for (let i = 0; i < rgba.length; i += 4) {
    if (rgba[i + 3] === 255 && ((rgba[i] << 16) | (rgba[i + 1] << 8) | rgba[i + 2]) === value) return null;
  }
  return value;
}

/** The samples a colour form holds for this image: the first, then the second, and so on. */
function samplesOf(rgba, info, indexOf, colourType, width, height) {
  const n = width * height;
  if (colourType === 6) return rgba;
  if (colourType === 2) {
    const out = new Uint8Array(n * 3);
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 4, d += 3) {
      out[d] = rgba[s]; out[d + 1] = rgba[s + 1]; out[d + 2] = rgba[s + 2];
    }
    return out;
  }
  if (colourType === 0) {
    const out = new Uint8Array(n);
    for (let i = 0, s = 0; i < n; i++, s += 4) out[i] = rgba[s];
    return out;
  }
  if (colourType === 4) {
    const out = new Uint8Array(n * 2);
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 4, d += 2) { out[d] = rgba[s]; out[d + 1] = rgba[s + 3]; }
    return out;
  }
  const out = new Uint8Array(n);
  for (let i = 0, s = 0; i < n; i++, s += 4) out[i] = indexOf.get((rgba[s] << 24) | (rgba[s + 1] << 16) | (rgba[s + 2] << 8) | rgba[s + 3]);
  return out;
}

/**
 * The palette of the image's colours, in the order `by` names: 'count' (most pixels first,
 * the most compressible order) or 'luminance' (dark to light). Entries that are fully
 * transparent come first: they compress better and their colour is forced to a canonical
 * value in the palette so the stream is deterministic.
 */
function paletteOrder(info, by) {
  const entries = [];
  for (const [key, count] of info.counts) {
    const a = key & 0xff;
    entries.push({ key, count, alpha: a, rgb: (key >>> 8) & 0xffffff, lum: ((key >>> 24) & 0xff) * 299 + ((key >>> 16) & 0xff) * 587 + ((key >>> 8) & 0xff) * 114 });
  }
  entries.sort((x, y) => {
    if (x.alpha === 0 && y.alpha !== 0) return -1;
    if (x.alpha !== 0 && y.alpha === 0) return 1;
    if (by === 'luminance') return x.lum - y.lum;
    return y.count - x.count;
  });
  return entries;
}

/** A palette form of the image: the palette bytes, the tRNS bytes, and the index samples. */
function paletteForm(rgba, info, width, height, by) {
  const entries = paletteOrder(info, by);
  const indexOf = new Map();
  const palette = new Uint8Array(entries.length * 3);
  const trns = new Uint8Array(entries.length);
  let trnsLen = 0;
  let alpha = false;
  for (let e = 0; e < entries.length; e++) {
    const { key } = entries[e];
    const r = (key >>> 24) & 0xff, g = (key >>> 16) & 0xff, b = (key >>> 8) & 0xff, a = key & 0xff;
    // A fully transparent pixel's colour is never seen, so force it to black in the palette:
    // every transparent entry then shares one value and compresses better.
    const rr = a === 0 ? 0 : r, gg = a === 0 ? 0 : g, bb = a === 0 ? 0 : b;
    palette[e * 3] = rr; palette[e * 3 + 1] = gg; palette[e * 3 + 2] = bb;
    trns[e] = a;
    if (a !== 255) { alpha = true; trnsLen = e + 1; }
    indexOf.set(key, e);
  }
  const samples = samplesOf(rgba, info, indexOf, 3, width, height);
  return {
    colourType: 3, bpp: 1, samples, palette,
    trns: alpha ? trns.subarray(0, trnsLen) : null,
    form: `palette-${by}`,
  };
}

/**
 * The colour forms this image could be written in, cheapest first by a rough shape of the
 * image: a palette (two orders, when it holds 256 colours or fewer), grey or grey+alpha
 * (when every colour is grey), and RGB / RGBA as the fallback. A tRNS key replaces the
 * alpha channel when the image has one single fully transparent colour.
 */
function formsOf(rgba, width, height) {
  const info = analyse(rgba);
  const forms = [];
  const key = transparentKey(rgba, info);
  if (info.distinct <= 256) {
    forms.push(paletteForm(rgba, info, width, height, 'count'));
    forms.push(paletteForm(rgba, info, width, height, 'luminance'));
  }
  if (info.grey) {
    if (info.alphaShape === 'opaque') {
      if (key !== null) {
        forms.push({ colourType: 0, bpp: 1, samples: samplesOf(rgba, info, null, 0, width, height), palette: null, trns: Uint8Array.of(0, (key >>> 16) & 0xff), form: 'grey-key' });
      }
      forms.push({ colourType: 0, bpp: 1, samples: samplesOf(rgba, info, null, 0, width, height), palette: null, trns: null, form: 'grey' });
    } else if (info.alphaShape === 'binary') {
      if (key !== null) {
        forms.push({ colourType: 0, bpp: 1, samples: samplesOf(rgba, info, null, 0, width, height), palette: null, trns: Uint8Array.of(0, (key >>> 16) & 0xff), form: 'grey-key' });
      }
      forms.push({ colourType: 4, bpp: 2, samples: samplesOf(rgba, info, null, 4, width, height), palette: null, trns: null, form: 'grey-alpha' });
    } else {
      forms.push({ colourType: 4, bpp: 2, samples: samplesOf(rgba, info, null, 4, width, height), palette: null, trns: null, form: 'grey-alpha' });
    }
  }
  if (info.alphaShape === 'opaque') {
    if (key !== null) {
      forms.push({ colourType: 2, bpp: 3, samples: samplesOf(rgba, info, null, 2, width, height), palette: null, trns: Uint8Array.of(0, (key >>> 16) & 0xff, 0, (key >>> 8) & 0xff, 0, key & 0xff), form: 'rgb-key' });
    }
    forms.push({ colourType: 2, bpp: 3, samples: samplesOf(rgba, info, null, 2, width, height), palette: null, trns: null, form: 'rgb' });
  }
  forms.push({ colourType: 6, bpp: 4, samples: samplesOf(rgba, info, null, 6, width, height), palette: null, trns: null, form: 'rgba' });
  return forms;
}

// ---------------------------------------------------------------------------
// Filters: fixed, minimum-sum, fewest-pairs, and per-row brute force
// ---------------------------------------------------------------------------

const BRUTE_LEVEL = 4;

/** The filtered rows of a form's samples: `choice` names a filter, or a rule that picks one a row. */
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const data = new Uint8Array(height * (stride + 1));
  const buf = new Uint8Array(stride);
  const trial = [new Uint8Array(stride + 1), new Uint8Array(stride + 1), new Uint8Array(stride + 1), new Uint8Array(stride + 1), new Uint8Array(stride + 1)];
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y > 0 ? samples.subarray((y - 1) * stride, y * stride) : null;
    const o = y * (stride + 1);
    let f;
    if (typeof choice === 'number') f = choice;
    else if (choice === 'minsum') {
      let best = Infinity;
      for (let t = 0; t < 5; t++) {
        filterRow(t, cur, prev, bpp, trial[t].subarray(1));
        const s = signedSum(trial[t].subarray(1));
        if (s < best) { best = s; f = t; }
      }
    } else if (choice === 'pairs') {
      let best = -1;
      for (let t = 0; t < 5; t++) {
        filterRow(t, cur, prev, bpp, trial[t].subarray(1));
        // A row whose bytes come in runs of the same value compresses best: count the pairs.
        let p = 0;
        const row = trial[t].subarray(1);
        for (let i = 0; i + 1 < row.length; i++) if (row[i] === row[i + 1]) p++;
        if (p > best) { best = p; f = t; }
      }
    } else if (choice === 'brute') {
      const before = data.subarray(Math.max(0, o - 32768), o);
      let best = Infinity;
      for (let t = 0; t < 5; t++) {
        trial[t][0] = t;
        filterRow(t, cur, prev, bpp, trial[t].subarray(1));
        const cost = deflateSync(trial[t], { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
        if (cost < best) { best = cost; f = t; }
      }
    } else {
      throw new Error(`unknown filter choice ${choice}`);
    }
    data[o] = f;
    filterRow(f, cur, prev, bpp, buf);
    data.set(buf, o + 1);
  }
  return data;
}

// ---------------------------------------------------------------------------
// Huffman codes: length-limited, zlib's own construction
// ---------------------------------------------------------------------------

/** Bit-length code lengths for a frequency table, capped at `maxLen`. A faithful port of zlib's gen_bitlen. */
function buildLengths(freq, maxLen) {
  const n = freq.length;
  const f = new Float64Array(n);
  for (let i = 0; i < n; i++) f[i] = freq[i];
  let symbols = 0, firstZero = -1;
  for (let i = 0; i < n; i++) { if (f[i] > 0) symbols++; else if (firstZero < 0) firstZero = i; }
  if (symbols === 0) return new Uint8Array(n);
  if (symbols === 1) { f[firstZero] = 1; symbols = 2; } // zlib build_tree forces at least 2 codes
  // A heap of [frequency, depth, id], smallest first.
  const heap = new Array(2 * n);
  let hs = 0;
  const push = (fr, d, id) => { heap[hs] = [fr, d, id]; let i = hs++; while (i > 0) { const p = (i - 1) >> 1; if (heap[p][0] < heap[i][0] || (heap[p][0] === heap[i][0] && heap[p][1] <= heap[i][1])) break; const t = heap[p]; heap[p] = heap[i]; heap[i] = t; i = p; } };
  const pop = () => { const top = heap[0]; heap[0] = heap[--hs]; let i = 0; for (;;) { let c = i * 2 + 1; if (c >= hs) break; if (c + 1 < hs && (heap[c + 1][0] < heap[c][0] || (heap[c + 1][0] === heap[c][0] && heap[c + 1][1] < heap[c][1]))) c++; if (heap[i][0] < heap[c][0] || (heap[i][0] === heap[c][0] && heap[i][1] <= heap[c][1])) break; const t = heap[c]; heap[c] = heap[i]; heap[i] = t; i = c; } return top; };
  for (let i = 0; i < n; i++) if (f[i] > 0) push(f[i], 0, i);
  const dad = new Int32Array(2 * n).fill(-1);
  const depth = new Int32Array(2 * n);
  const freqOf = new Float64Array(2 * n);
  for (let i = 0; i < n; i++) freqOf[i] = f[i];
  let nodes = n;
  while (hs > 1) {
    const a = pop(), b = pop();
    const id = nodes++;
    dad[a[2]] = id; dad[b[2]] = id;
    depth[id] = Math.max(depth[a[2]], depth[b[2]]) + 1;
    freqOf[id] = a[0] + b[0];
    push(freqOf[id], depth[id], id);
  }
  const root = pop()[2];
  const Len = new Uint8Array(2 * n);
  let overflow = 0;
  Len[root] = 0;
  for (let id = nodes - 2; id >= n; id--) {
    let bits = Len[dad[id]] + 1;
    if (bits > maxLen) { bits = maxLen; overflow++; }
    Len[id] = bits;
  }
  const sorted = [];
  for (let i = 0; i < n; i++) if (f[i] > 0) sorted.push(i);
  sorted.sort((a, b) => f[a] - f[b] || a - b);
  const blCount = new Int32Array(maxLen + 2);
  for (const s of sorted) {
    let bits = Len[dad[s]] + 1;
    if (bits > maxLen) { bits = maxLen; overflow++; }
    Len[s] = bits;
    blCount[bits]++;
  }
  if (overflow === 0) return Len.slice(0, n);
  // Too many long codes: shorten the longest ones, one bit at a time, as zlib does.
  do {
    let bits = maxLen - 1;
    while (bits > 0 && blCount[bits] === 0) bits--;
    if (bits === 0) break; // cannot happen for n < 2^maxLen; guard anyway
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  } while (overflow > 0);
  // Reassign: longest lengths to the least frequent (sorted ascending).
  const out = new Uint8Array(n);
  let i = 0;
  for (let b = maxLen; b >= 1; b--) {
    for (let k = 0; k < blCount[b] && i < sorted.length; k++) out[sorted[i++]] = b;
  }
  return out;
}

/** Canonical Huffman codes from lengths: [code, length] per symbol, code reversed for the wire. */
function canonicalCodes(lengths) {
  const n = lengths.length;
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lengths[i] > maxLen) maxLen = lengths[i];
  const count = new Int32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) count[lengths[i]]++;
  const nextCode = new Int32Array(maxLen + 2);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + count[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len === 0) { codes[i] = 0; continue; }
    let c = nextCode[len]++;
    let rev = 0;
    for (let b = 0; b < len; b++) { rev = (rev << 1) | (c & 1); c >>>= 1; }
    codes[i] = rev;
  }
  return { codes, maxLen };
}

/** The fixed (static) Huffman code lengths DEFLATE ships with. */
const FIXED_LIT_LEN = (() => {
  const a = new Uint8Array(288);
  for (let i = 0; i < 288; i++) a[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
  return a;
})();
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** Per-symbol bit costs for a lit/len and a distance code, plus a table of match costs by length. */
function costTables(litLen, distLen) {
  // A symbol with length 0 costs 0 here, as in the prototype: the cost model only ever
  // prices symbols that occur, and an unused symbol's price never enters the parse.
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = litLen[i];
  const distCost = new Float64Array(30);
  for (let i = 0; i < 30; i++) distCost[i] = distLen[i];
  const lenCostByLen = new Float64Array(259);
  for (let len = 3; len <= 258; len++) {
    const s = lenSym(len);
    lenCostByLen[len] = litCost[257 + s] + LEN_EXTRA[s];
  }
  const distCostByDist = new Float64Array(MAX_DIST + 1);
  for (let d = 1; d <= MAX_DIST; d++) {
    const s = distSym(d);
    distCostByDist[d] = distCost[s] + DIST_EXTRA[s];
  }
  return { litCost, distCost, lenCostByLen, distCostByDist };
}

// ---------------------------------------------------------------------------
// The optimal parser: shortest-path tokenization over LZ77 matches
// ---------------------------------------------------------------------------

/**
 * Tokenize `data` into literals and matches, cheapest under `ct`'s costs. The shortest
 * path over positions: at each position the literal and the best matches found by the
 * hash chains (the longest, and the one that saves the most over the literals it covers).
 * A match's saving is measured against the average literal cost, so short matches of
 * cheap bytes are skipped. Returns {lit, len, dist, count} token arrays.
 */
function tokenize(data, ct, litAvg) {
  const n = data.length;
  const costs = new Float64Array(n + 1);
  costs.fill(Infinity);
  costs[0] = 0;
  const enterLen = new Uint16Array(n + 1);
  const enterDist = new Uint16Array(n + 1);
  const prev = new Int32Array(n).fill(-1);
  const head = new Int32Array(32768).fill(-1);
  const buf = new Uint8Array(n + 8);
  buf.set(data);
  const words = new Uint32Array(buf.buffer, 0, (n + 8) >> 2);
  const { litCost, lenCostByLen, distCostByDist } = ct;
  let prevLen = 0, prevDist = 0, prevCapped = false;
  for (let i = 0; i < n; i++) {
    const ci = costs[i];
    // Longest + best-saving match at i (the chain holds positions < i).
    let longLen = 0, longDist = 0, saveLen = 0, saveDist = 0, saveVal = -Infinity;
    if (i + 2 < n) {
      const maxL = Math.min(MAX_MATCH, n - i);
      if (prevCapped) {
        // The match at i-1 was length-capped, so the same-distance match at i is capped
        // too: it is at least prevLen-1 long, and one byte may extend it.
        let len = Math.min(prevLen - 1, maxL);
        if (len < maxL && buf[i + len] === buf[i - prevDist + len]) len++;
        if (len >= 3) {
          longLen = len; longDist = prevDist;
          saveVal = len * litAvg - (lenCostByLen[len] + distCostByDist[prevDist]);
          saveLen = len; saveDist = prevDist;
        }
        // A closer match may still beat it; scan a few recent candidates only when far.
        if (prevDist > 256) {
          const h = ((buf[i] << 10) ^ (buf[i + 1] << 5) ^ buf[i + 2]) & 0x7fff;
          let cand = head[h];
          let tries = 0;
          while (cand >= 0 && tries++ < 4) {
            const dist = i - cand;
            if (dist > MAX_DIST) break;
            let len2 = 0;
            while (len2 < maxL && buf[i + len2] === buf[cand + len2]) len2++;
            if (len2 >= 3) {
              if (len2 > longLen || (len2 === longLen && dist < longDist)) { longLen = len2; longDist = dist; }
              const v = len2 * litAvg - (lenCostByLen[len2] + distCostByDist[dist]);
              if (v > saveVal) { saveVal = v; saveLen = len2; saveDist = dist; }
            }
            cand = prev[cand];
          }
        }
      } else {
        // Reuse the previous match shifted by one when it was long.
        if (prevLen > 4) {
          const len = prevLen - 1;
          longLen = len; longDist = prevDist;
          saveVal = len * litAvg - (lenCostByLen[len] + distCostByDist[prevDist]);
          saveLen = len; saveDist = prevDist;
        }
        // Walk the chain unless the reused match is already excellent.
        const reusedGreat = longLen >= 64 && longDist <= 256;
        if (!reusedGreat && longLen < 200) {
          const h = ((buf[i] << 10) ^ (buf[i + 1] << 5) ^ buf[i + 2]) & 0x7fff;
          let cand = head[h];
          let tries = 0;
          while (cand >= 0 && tries++ < MAX_CHAIN) {
            const dist = i - cand;
            if (dist > MAX_DIST) break;
            let len = 0;
            if ((cand & 3) === (i & 3)) {
              let p = i, c = cand;
              while (len < maxL && (p & 3) !== 0 && buf[i + len] === buf[cand + len]) { p++; c++; len++; }
              while (len + 4 <= maxL && words[p >> 2] === words[c >> 2]) { p += 4; c += 4; len += 4; }
              while (len < maxL && buf[i + len] === buf[cand + len]) len++;
            } else {
              while (len < maxL && buf[i + len] === buf[cand + len]) len++;
            }
            if (len >= 3) {
              if (len > longLen || (len === longLen && dist < longDist)) { longLen = len; longDist = dist; }
              const v = len * litAvg - (lenCostByLen[len] + distCostByDist[dist]);
              if (v > saveVal) { saveVal = v; saveLen = len; saveDist = dist; }
            }
            if (longLen >= maxL && saveDist <= 64) break;
            cand = prev[cand];
          }
        }
      }
      prevLen = longLen; prevDist = longDist;
      prevCapped = longLen >= maxL && longLen > 0;
      // Insert i into the chain.
      const h = ((buf[i] << 10) ^ (buf[i + 1] << 5) ^ buf[i + 2]) & 0x7fff;
      prev[i] = head[h];
      head[h] = i;
    } else { prevLen = 0; prevDist = 0; prevCapped = false; }
    if (ci === Infinity) continue;
    // Literal.
    const lc = ci + litCost[buf[i]];
    if (lc < costs[i + 1]) { costs[i + 1] = lc; enterLen[i + 1] = 1; enterDist[i + 1] = 0; }
    // Matches: longest and best-saving (if distinct).
    if (longLen >= 3) {
      const mc = ci + lenCostByLen[longLen] + distCostByDist[longDist];
      const j = i + longLen;
      if (mc < costs[j]) { costs[j] = mc; enterLen[j] = longLen; enterDist[j] = longDist; }
    }
    if (saveLen >= 3 && (saveLen !== longLen || saveDist !== longDist)) {
      const mc = ci + lenCostByLen[saveLen] + distCostByDist[saveDist];
      const j = i + saveLen;
      if (mc < costs[j]) { costs[j] = mc; enterLen[j] = saveLen; enterDist[j] = saveDist; }
    }
  }
  // Walk back from the end, following the cheapest entry to each position.
  let count = 0;
  for (let p = n; p > 0;) {
    count++;
    p -= enterLen[p] === 0 ? 1 : enterLen[p];
  }
  const lit = new Uint16Array(count);
  const len = new Uint16Array(count);
  const dist = new Uint16Array(count);
  let idx = count;
  for (let p = n; p > 0;) {
    const l = enterLen[p] === 0 ? 1 : enterLen[p];
    idx--;
    if (l === 1) { lit[idx] = data[p - 1]; len[idx] = 0; dist[idx] = 0; }
    else { lit[idx] = 0; len[idx] = l; dist[idx] = enterDist[p]; }
    p -= l;
  }
  return { lit, len, dist, count, cost: costs[n] };
}

/** Symbol frequencies of the tokens in [from, to): literal/length (288) and distance (30). */
function freqsOf(tokens, from, to) {
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  for (let i = from; i < to; i++) {
    if (tokens.len[i] === 0) litFreq[tokens.lit[i]]++;
    else {
      litFreq[257 + lenSym(tokens.len[i])]++;
      distFreq[distSym(tokens.dist[i])]++;
    }
  }
  litFreq[256] = 1;
  return { litFreq, distFreq };
}

/** A bit writer: bits go LSB first, bytes accumulate in a growing array. */
class Bits {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  put(code, len) {
    this.acc |= code << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  putSym(sym, codes, lens) { this.put(codes[sym], lens[sym]); }
  flush() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 0xff); this.acc = 0; this.nbits = 0; }
  }
  get length() { return this.bytes.length; }
}

/**
 * The dynamic header for these two code lengths: its bit cost, the trimmed HLIT/HDIST/
 * HCLEN counts, the RLE'd code-length sequence, and the code-length code's own lengths.
 * A block's header is what a dynamic block pays over a fixed one, so this is the
 * number the fixed/dynamic choice turns on.
 */
function dynamicHeaderBits(litLen, distLen) {
  // Trim trailing zero lengths: HLIT counts all lit/len symbols, HDIST all distance ones.
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  // RLE the lengths into [symbol, extra] pairs (extra null when none).
  const cl = [];
  for (let i = 0; i < seq.length;) {
    const v = seq[i];
    if (v === 0) {
      let run = 0;
      while (i + run < seq.length && seq[i + run] === 0 && run < 138) run++;
      if (run >= 3) {
        if (run <= 10) { cl.push([17, run - 3]); i += run; }
        else { cl.push([18, run - 11]); i += run; }
      } else { for (let k = 0; k < run; k++) cl.push([0, null]); i += run; }
    } else {
      cl.push([v, null]); i++;
      let run = 0;
      while (i + run < seq.length && seq[i + run] === v && run < 6) run++;
      if (run >= 3) { cl.push([16, run - 3]); i += run; }
    }
  }
  const clf = new Float64Array(19);
  for (const [s] of cl) clf[s]++;
  const clLen = buildLengths(clf, 7);
  let bits = 3 + 5 + 5 + 4; // bfinal/btype + hlit + hdist + hclen
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  bits += 3 * hclen;
  for (const [s] of cl) bits += clLen[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0);
  return { bits, hlit, hdist, hclen, cl, clLen };
}

/** Bits of the tokens in [from, to) under `litLen`/`distLen`, end-of-block included. */
function blockBits(tokens, from, to, litLen, distLen) {
  let b = 0;
  for (let t = from; t < to; t++) {
    if (tokens.len[t] === 0) b += litLen[tokens.lit[t]];
    else {
      const ls = lenSym(tokens.len[t]), ds = distSym(tokens.dist[t]);
      b += litLen[257 + ls] + LEN_EXTRA[ls] + distLen[ds] + DIST_EXTRA[ds];
    }
  }
  b += litLen[256];
  return b;
}

/** Emit the tokens in [from, to) as one DEFLATE block, dynamic or fixed as told. */
function emitBlock(out, tokens, from, to, litLen, distLen, dynamic, last) {
  const { codes: litCode } = canonicalCodes(litLen);
  const { codes: distCode } = canonicalCodes(distLen);
  out.put(last ? 1 : 0, 1);
  if (dynamic) {
    const h = dynamicHeaderBits(litLen, distLen);
    out.put(2, 2);
    out.put(h.hlit - 257, 5);
    out.put(h.hdist - 1, 5);
    out.put(h.hclen - 4, 4);
    const { codes: clCode } = canonicalCodes(h.clLen);
    for (let k = 0; k < h.hclen; k++) out.put(h.clLen[CL_ORDER[k]], 3);
    for (const [sym, extra] of h.cl) {
      out.put(clCode[sym], h.clLen[sym]);
      if (sym === 16) out.put(extra, 2);
      else if (sym === 17) out.put(extra, 3);
      else if (sym === 18) out.put(extra, 7);
    }
  } else {
    out.put(1, 2);
  }
  for (let t = from; t < to; t++) {
    if (tokens.len[t] === 0) out.put(litCode[tokens.lit[t]], litLen[tokens.lit[t]]);
    else {
      const ls = lenSym(tokens.len[t]);
      out.put(litCode[257 + ls], litLen[257 + ls]);
      if (LEN_EXTRA[ls] > 0) out.put(tokens.len[t] - LEN_BASE[ls], LEN_EXTRA[ls]);
      const ds = distSym(tokens.dist[t]);
      out.put(distCode[ds], distLen[ds]);
      if (DIST_EXTRA[ds] > 0) out.put(tokens.dist[t] - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  out.put(litCode[256], litLen[256]);
}

/**
 * The optimal-parsing DEFLATE of `data`, wrapped as a zlib stream (0x78 0x9C header, Adler-32).
 * Two shortest-path passes: the first with literal costs from the data's byte histogram
 * (that first model is worth more than a second pass on the skewed data of palette
 * screenshots), the second with costs from the first pass's own token frequencies. Each
 * pass's token stream is split into ~128 KiB blocks at input boundaries; each block picks
 * fixed or dynamic by exact bits, and the split stream is kept only when it beats one
 * block. The pass whose stream emits smaller wins. Matches never cross a block, since
 * the split cuts the token stream itself.
 */
function deflateOptimal(data) {
  const hist = new Float64Array(256);
  for (let i = 0; i < data.length; i++) hist[data[i]]++;
  const hf = new Float64Array(288);
  for (let b = 0; b < 256; b++) hf[b] = hist[b];
  hf[256] = 1;
  const hl = buildLengths(hf, 15);
  const ct = costTables(hl, FIXED_DIST_LEN);
  const litAvgOf = (c) => {
    let s = 0;
    for (let b = 0; b < 256; b++) s += hist[b] * c.litCost[b];
    return s / data.length;
  };
  const emitTokens = (tokens) => {
    const ntok = tokens.count;
    // Block boundaries by input bytes (~128 KiB).
    const bounds = [0];
    let acc = 0;
    for (let t = 0; t < ntok; t++) {
      acc += tokens.len[t] === 0 ? 1 : tokens.len[t];
      if (acc >= 131072 && t + 1 < ntok) { bounds.push(t + 1); acc = 0; }
    }
    bounds.push(ntok);
    const emit = (bs, split) => {
      const out = new Bits();
      out.put(0x78, 8);
      out.put(0x9c, 8);
      const nb = split ? bs.length - 1 : 1;
      for (let b = 0; b < nb; b++) {
        const from = split ? bs[b] : 0, to = split ? bs[b + 1] : ntok;
        const { litFreq, distFreq } = freqsOf(tokens, from, to);
        const ll = buildLengths(litFreq, 15), dl = buildLengths(distFreq, 15);
        const dynData = blockBits(tokens, from, to, ll, dl);
        const dynHead = dynamicHeaderBits(ll, dl).bits;
        const fixData = blockBits(tokens, from, to, FIXED_LIT_LEN, FIXED_DIST_LEN);
        const last = b === nb - 1;
        if (dynData + dynHead < fixData + 3) {
          emitBlock(out, tokens, from, to, ll, dl, true, last);
        } else {
          emitBlock(out, tokens, from, to, FIXED_LIT_LEN, FIXED_DIST_LEN, false, last);
        }
      }
      out.flush();
      const ad = adler32(data);
      out.bytes.push((ad >>> 24) & 0xff, (ad >>> 16) & 0xff, (ad >>> 8) & 0xff, ad & 0xff);
      return Uint8Array.from(out.bytes);
    };
    const splitOut = emit(bounds, true);
    const singleOut = emit([0, ntok], false);
    return splitOut.length <= singleOut.length ? splitOut : singleOut;
  };
  const tokens1 = tokenize(data, ct, litAvgOf(ct));
  const out1 = emitTokens(tokens1);
  // Second pass: costs from the first pass's token frequencies.
  const { litFreq, distFreq } = freqsOf(tokens1, 0, tokens1.count);
  const ll = buildLengths(litFreq, 15), dl = buildLengths(distFreq, 15);
  const ct2 = costTables(ll, dl);
  const tokens2 = tokenize(data, ct2, litAvgOf(ct2));
  const out2 = emitTokens(tokens2);
  return out1.length <= out2.length ? out1 : out2;
}

/** The smaller of the optimal parser's stream and zlib level 9's, for the same data. */
function bestDeflate(data) {
  const mine = deflateOptimal(data);
  const z9 = deflateSync(data, { level: 9 });
  return mine.length <= z9.length ? mine : z9;
}

// ---------------------------------------------------------------------------
// The program: one instance at a time
// ---------------------------------------------------------------------------

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

/**
 * A form's filter candidates, cheapest first by a zlib level 6 screen. Fixed filters 1-4
 * are left out: minsum and pairs already pick a filter a row, and either beats any one
 * fixed filter on the rows it matters for. Palette forms get the two cheap choices only.
 */
function screenForm(form, width, height) {
  const choices = form.colourType === 3 ? [0, 'minsum'] : [0, 'minsum', 'pairs'];
  let best = null;
  for (const choice of choices) {
    const data = filtered(form.samples, width, height, form.bpp, choice);
    const size = deflateSync(data, { level: 6 }).length;
    if (best === null || size < best.size) best = { choice, data, size };
  }
  return best;
}

/** The chunks of a finished PNG for one form and one compressed stream. */
function chunksOf(form, width, height, zdata) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.palette !== null) chunks.push(['PLTE', form.palette]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', zdata]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return chunks;
}

/**
 * Compress one instance's RGBA image into its smallest PNG bytes. Every form is screened
 * with zlib level 6, the per-row brute force is tried on the winning form, and the winning
 * filtered stream is compressed twice — the optimal parser and zlib level 9 — keeping
 * whichever stream is smaller. The form is picked on the whole file, palette and tRNS
 * overhead included, so a palette form only wins when it really is smaller.
 */
function squeeze(rgba, width, height) {
  const forms = formsOf(rgba, width, height);
  let best = null;
  for (const form of forms) {
    const s = screenForm(form, width, height);
    const overhead = (form.palette === null ? 0 : 12 + form.palette.length) + (form.trns === null ? 0 : 12 + form.trns.length);
    const total = s.size + overhead;
    if (best === null || total < best.total) best = { form, data: s.data, size: s.size, total, overhead };
  }
  const bruteData = filtered(best.form.samples, width, height, best.form.bpp, 'brute');
  const bruteSize = deflateSync(bruteData, { level: 6 }).length;
  if (bruteSize < best.size) best = { form: best.form, data: bruteData, size: bruteSize, total: bruteSize + best.overhead, overhead: best.overhead };
  const zdata = bestDeflate(best.data);
  return pngOf(chunksOf(best.form, width, height, zdata));
}

function main() {
  const ids = readdirSync(INPUT_DIR, { withFileTypes: true })
    .filter((e) => e.isDirectory())
    .map((e) => e.name)
    .sort();
  for (const id of ids) {
    const bytes = readFileSync(join(INPUT_DIR, id, 'image.png'));
    const img = decodePng(new Uint8Array(bytes));
    if (!img.ok) throw new Error(`input ${id} is not a PNG this program reads: ${img.why}`);
    const out = squeeze(img.rgba, img.width, img.height);
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'image.png'), out);
    console.error(`${id}: ${bytes.length} -> ${out.length}`);
  }
}

main();
