// Googology workbench core: ordinal readings, notation converters, parser.
// Pure logic, no DOM. Works in Node (tests) and the browser (bundled).
// Usage: const core = makeCore(MetaNum, { format, formatFull, gammaArgOf });
'use strict';
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory;
  else root.makeCore = factory;
})(typeof self !== 'undefined' ? self : this, function makeCore(M, F) {
  // exact SGH engine (src/sgh.js): global makeSGH in the browser, require() in Node
  // SGH: three files from ../sgh. sgh-engine.js is exact below Γ₀ (two-argument Veblen), sgh-veblen.js
  // carries the notation and values on to level ω^ω (several arguments), and sgh-inverse.js reads any
  // value up to MetaNum's ceiling.
  const SGHinv = (typeof makeSGHInverse === 'function' ? makeSGHInverse : require('../../sgh/sgh-inverse.js'))(M);
  const SGHv = SGHinv.veblen, SGHe = SGHv.engine;
  // the notation the page uses: the several-argument one (a superset), plus the fundamental sequences of the two-argument one
  const SGHlib = Object.assign({}, SGHv, { fs: (a, n) => { if (!SGHv.isBinary(a)) throw new Error('fundamental sequences are shown for two-argument terms only'); return SGHe.fs(a, n); } });
  const sghEngines = new Map();
  // one object per base with what the page needs: g, explain, walk, base levels, and the inverse
  function sghEngine(b) {
    if (sghEngines.has(b)) return sghEngines.get(b);
    const inv = SGHinv.forBase(b), ve = inv.veblen, eng = ve.eng;
    const api = {
      b, inv, eng, veblen: ve,
      g: (a) => (SGHv.isBinary(a) ? eng.g(a) : Object.assign({ approx: false }, ve.g(a))), // may carry marker: true and a note
      explain: (a) => (SGHv.isBinary(a) ? eng.explain(a) : []),
      walk: (a, n) => (SGHv.isBinary(a) ? eng.walk(a, n) : []),
      base: (L) => eng.base(L), maxOrdInt: (n) => eng.maxOrdInt(n), limit: () => eng.limit(),
      // the largest ordinal with g ≤ v, anywhere below the ceiling; `trace` is filled below Γ₀ only
      maxOrd: (v, opt) => {
        const big = num(v);
        if (opt && opt.trace && big.isFinite() && big.lt(eng.limit()) && SGHv.top(big).kind !== 'layer') { const r = eng.maxOrd(big, opt); r.kind = 'exact'; r.text = SGHv.text(r.ord) + (r.trunc ? ' + …' : ''); r.fgh = inv.fgh(big); return r; }
        return inv.read(big, opt);
      },
    };
    sghEngines.set(b, api);
    return api;
  }
  const MSI = Number.MAX_SAFE_INTEGER;
  const TWO53 = 2 ** 53;
  const LOG10 = Math.log10;
  const num = (x) => (x instanceof M ? x : new M(x));
  const safe = (fn, fallback = null) => { try { const r = fn(); return r === undefined ? fallback : r; } catch (e) { return fallback; } };
  const isFiniteM = (v) => v instanceof M && v.isFinite() && !v.isNaN();
  const fmt = (v, p) => safe(() => (typeof v === 'number' ? F.format(new M(v), p) : F.format(v, p)), String(v));

  // ───────────────────────── ordinals (display objects) ─────────────────────────
  // {k:'n', v}                         finite (v may carry a fraction)
  // {k:'sum', terms:[{e, c}], frac, trunc}   Σ ω^e·c  (e=null → constant term; c=null → unknown coefficient)
  // {k:'eps', sub, r}                  ε_sub, then r Buchholz nestings (r=1 → ε², r≥2 → ε↑↑r)
  // {k:'phi', a, sub, r}               φ(a, sub)  (a=1 ε, 2 ζ, 3 η)
  // {k:'txt', s}
  const N = (v) => ({ k: 'n', v });
  const TXT = (s) => ({ k: 'txt', s });
  const SUB = '₀₁₂₃₄₅₆₇₈₉';
  const subDigits = (n) => String(n).split('').map((c) => (c >= '0' && c <= '9' ? SUB[+c] : c)).join('');
  const roundNice = (x, d = 4) => (Number.isInteger(x) ? String(x) : String(+x.toPrecision(d)));

  function ordIsNat(o) { return o && o.k === 'n'; }
  // an exponent that needs no parentheses: a single term like ω, ω^ω, ω^ω^2, ε₁
  function ordSimple(o) {
    if (!o) return true;
    if (o.k === 'n') return Number.isInteger(o.v) || true;
    if (o.k === 'sum') return o.terms.length === 1 && !o.frac && !o.trunc && (o.terms[0].c === null || o.terms[0].c === 1) && o.terms[0].e !== null;
    return o.k !== 'txt';
  }
  // plain-text rendering (for copy / tooltips)
  function ordText(o) {
    if (!o) return '?';
    switch (o.k) {
      case 'n': return roundNice(o.v, 6);
      case 'txt': return o.t || o.s;
      case 'sum': {
        const parts = o.terms.map((t) => {
          if (t.e === null) return String(t.c);
          let base;
          if (ordIsNat(t.e) && t.e.v === 1) base = 'ω';
          else if (ordSimple(t.e)) base = 'ω^' + ordText(t.e);
          else base = 'ω^(' + ordText(t.e) + ')';
          if (t.c === null) return base;
          return t.c === 1 ? base : base + '·' + t.c;
        });
        let s = parts.join('+') || '0';
        if (o.frac) s += '+' + roundNice(o.frac, 3);
        if (o.trunc) s += '+…';
        return s;
      }
      case 'eps': return epsName(o, false);
      case 'phi': return phiName(o, false);
      case 'tower': return 'ω↑↑' + o.h;
    }
    return '?';
  }
  function subText(sub, html) {
    if (ordIsNat(sub) && Number.isInteger(sub.v)) return html ? '<sub>' + sub.v + '</sub>' : subDigits(sub.v);
    return html ? '<sub>' + ordHTML(sub) + '</sub>' : ordSimple(sub) ? '_' + ordText(sub) : '_(' + ordText(sub) + ')';
  }
  function towerSuffix(base, r, html) {
    if (!r || r < 1) return base;
    const ri = Math.floor(r);
    let s = ri === 1 ? (html ? base + '<sup>2</sup>' : base + '²') : base + '↑↑' + ri;
    const f = r - ri;
    if (f > 0.01) s += html ? ' <span class="dim">(+' + f.toFixed(2) + ' lvl)</span>' : ' (+' + f.toFixed(2) + ' lvl)';
    return s;
  }
  function epsName(o, html) { return towerSuffix('ε' + subText(o.sub, html), o.r, html); }
  function phiName(o, html) {
    const letter = { 1: 'ε', 2: 'ζ', 3: 'η' }[o.a];
    const base = letter ? letter + subText(o.sub, html) : 'φ(' + o.a + ', ' + (html ? ordHTML(o.sub) : ordText(o.sub)) + ')';
    if (!o.r || o.r < 1) return base;
    const t = ' (+' + o.r.toFixed(1) + ' nestings toward the next)';
    return base + (html ? '<span class="dim">' + t + '</span>' : t);
  }
  // Nested sub/superscripts become unreadable past a few levels: deeper parts are written as plain text
  // (ε_(…), ω^(…)) and the whole reading is available as a tooltip.
  let htmlDepth = 0;
  const escH = (t) => String(t).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  function ordHTML(o) {
    if (htmlDepth >= 3) { const t = ordText(o); return '<span class="flat">' + escH(t.length > 60 ? t.slice(0, 58) + '…' : t) + '</span>'; }
    htmlDepth++;
    try {
      const h = ordHTMLraw(o);
      return htmlDepth === 1 && /class="flat"/.test(h) ? '<span title="' + escH(ordText(o)) + '">' + h + '</span>' : h;
    } finally { htmlDepth--; }
  }
  function ordHTMLraw(o) {
    if (!o) return '?';
    switch (o.k) {
      case 'n': return roundNice(o.v, 6);
      case 'txt': return o.s;
      case 'sum': {
        const parts = o.terms.map((t) => {
          if (t.e === null) return String(t.c);
          const base = ordIsNat(t.e) && t.e.v === 1 ? 'ω' : 'ω<sup>' + ordHTML(t.e) + '</sup>';
          if (t.c === null) return base;
          return t.c === 1 ? base : base + '·' + t.c;
        });
        let s = parts.join(' + ') || '0';
        if (o.frac) s += ' + ' + roundNice(o.frac, 3);
        if (o.trunc) s += ' <span class="dim">+ …</span>';
        return s;
      }
      case 'eps': return epsName(o, true);
      case 'phi': return phiName(o, true);
      case 'tower': return 'ω↑↑' + o.h + ' <span class="dim">(ω^ω^…, ' + o.h + ' ω\'s)</span>';
    }
    return '?';
  }

  // ───────────────────────── hereditary base-b (= max-ordinal SGH inverse below ε₀) ─────────────────────────
  function hereditaryInt(n, b, maxTerms) {
    if (n < b) return N(n);
    const digits = [];
    let k = 0, m = n;
    while (m > 0) { const d = m % b; if (d) digits.push([k, d]); m = Math.floor(m / b); k++; }
    digits.reverse();
    const terms = [];
    let trunc = false;
    for (const [e, d] of digits) {
      if (terms.length >= maxTerms) { trunc = true; break; }
      terms.push({ e: e === 0 ? null : hereditaryInt(e, b, maxTerms), c: d });
    }
    return { k: 'sum', terms, trunc };
  }
  // v < b↑↑b. Exact below 2^53; above, only the digits that float precision supports.
  function hereditary(v, b, maxTerms = 8, depth = 0) {
    v = num(v);
    if (v.lt(TWO53)) {
      const n = v.toNumber();
      const i = Math.floor(n);
      const r = hereditaryInt(i, b, maxTerms);
      const f = n - i;
      if (f > 1e-9 && n < 1e12) { if (r.k === 'n') return N(n); r.frac = f; }
      return r;
    }
    if (depth >= 5) {
      // collapse the rest of a tall tower: b↑↑h ↔ ω↑↑h
      const h = safe(() => v.slog(b));
      return { k: 'tower', h: h ? (h.lt(1e15) ? roundNice(h.toNumber(), 6) : fmt(h)) : '?' };
    }
    const L = v.log10().div(LOG10(b)); // log_b v
    if (L.lt(TWO53)) {
      const Ln = L.toNumber();
      const E = Math.floor(Ln);
      let m = Math.pow(b, Ln - E); // mantissa in [1, b)
      // error in Ln is ~Ln·2^-52; relative error of the mantissa is ln(b)·that
      const relErr = Math.max(Ln, 1) * 2.3e-16 * Math.log(b);
      const trust = Math.max(1, Math.floor(-Math.log(relErr) / Math.log(b)));
      const terms = [];
      for (let i = 0; i < trust && terms.length < maxTerms && E - i >= 0; i++) {
        let d = Math.floor(m + 1e-9);
        if (d >= b) d = b - 1;
        m = (m - d) * b;
        if (d > 0) terms.push({ e: E - i === 0 ? null : hereditary(E - i, b, maxTerms, depth + 1), c: d });
      }
      return { k: 'sum', terms, trunc: E >= trust };
    }
    // the exponent itself is past 2^53: the coefficient is invisible, only the exponent survives
    return { k: 'sum', terms: [{ e: hereditary(L, b, maxTerms, depth + 1), c: null }], trunc: true };
  }

  // ───────────────────────── SGH reading g_α(b) ≈ v ─────────────────────────
  // Exact (hereditary base b) below b↑↑b. Above: model with Buchholz FS and the
  // "ψ₀(Ω)[n] = ω↑↑n" convention: tower height of g(ε_α) ≈ b·(1+g(α)),
  // arrow height of g(φ(k,α)) ≈ (b+1)·(1+g(α)) for k ≥ 2.
  const sghCache = new Map();
  function sghBands(b) {
    if (sghCache.has(b)) return sghCache.get(b);
    const B = new M(b);
    const bands = {
      eps0: B.tetr(b),
      zeta0: B.arrow(3)(b + 1),
      // φ(ω,0)[b] = φ(b,0) ≈ b↑^(b+1)(b+1). Past it, φ(k,0) with k > b has a bigger value
      // but a smaller ordinal, so the max-ordinal reading leaves finite φ levels here.
      phiw0: B.arrow(b + 1)(b + 1),
      gamma0: safe(() => B.expande(b)),
      svo: safe(() => B.iterate(b)),
      lvo: safe(() => B.itermult(b)),
      bho: safe(() => M.epsilonate(b, b)),
    };
    bands.b = b;
    sghCache.set(b, bands);
    return bands;
  }
  // engine ordinal → display object (CNF stays structured for the nested sub/superscript display)
  function engineToDisp(a, trunc) {
    const isCNF = (x) => x.every((t) => t.lam.length === 0 && !(t.hi && t.hi.length) && !(t.tf && t.tf.length) && isCNF(t.arg));
    if (!a.length) return N(0);
    if (isCNF(a)) {
      const conv = (x) => {
        if (!x.length) return N(0);
        const terms = x.map((t) => ({ e: t.arg.length === 0 ? null : conv(t.arg), c: t.c }));
        if (terms.length === 1 && terms[0].e === null) return N(terms[0].c);
        return { k: 'sum', terms };
      };
      const d = conv(a);
      if (trunc) { if (d.k === 'sum') d.trunc = true; else return { k: 'sum', terms: [{ e: null, c: d.v }], trunc: true }; }
      return d;
    }
    return { k: 'txt', s: SGHlib.html(a) + (trunc ? ' <span class="dim">+ …</span>' : ''), t: SGHlib.text(a) + (trunc ? ' + …' : '') };
  }
  function sghRead(v, b) {
    v = num(v);
    if (!isFiniteM(v)) return { ord: TXT('∞ (past metanum)'), exact: false, note: '' };
    if (v.lt(1)) return { ord: N(0), exact: true, note: 'g₀ = 0' };
    const bands = sghBands(b);
    if (v.lt(bands.eps0)) {
      const o = hereditary(v, b);
      return { ord: o, exact: v.lt(TWO53), note: v.lt(TWO53) ? 'exact (hereditary base ' + b + ')' : 'leading digits only (float precision)' };
    }
    // the SGH inverse: exact below Γ₀, row counts up to level ω^ω, the level's name above that
    const r = safe(() => sghEngine(b).maxOrd(v, { ms: 400, budget: 200 }), null);
    if (r) {
      const NOTE = { exact: 'two-argument Veblen, every stored digit read', counts: 'several-argument Veblen: the top row\'s level and count are read', level: r.note || 'above level ω^ω: the level MetaNum\'s marker stands for' };
      const ord = r.ord ? engineToDisp(r.ord, r.trunc) : TXT(r.text);
      return { ord, exact: false, engine: true, trunc: r.trunc, kind: r.kind, fgh: r.fgh,
        note: NOTE[r.kind] + (r.trunc && r.kind !== 'level' ? '; lower terms are below MetaNum\'s precision' : '') };
    }
    return { ord: TXT(bandName(v, bands)), exact: false, note: 'landmark band (model): the inverse could not read this value' };
  }
  function bandName(v, bd) {
    const seq = [['φ(ω,0)', bd.phiw0], ['Γ₀', bd.gamma0], ['SVO ψ₀(Ω^Ω^ω)', bd.svo], ['LVO ψ₀(Ω^Ω^Ω)', bd.lvo], ['BHO ψ₀(Ω₂)', bd.bho]];
    let last = 'φ(ω,0)';
    for (const [name, val] of seq) { if (val && v.gte(val)) last = name; }
    if (bd.bho && v.gte(bd.bho)) {
      // past BHO: tower height y of the ε₀-level ≈ b·g(η) for ψ₀(Ω₂·η)
      const y = safe(() => v.i_epsl(10));
      if (y && y.lt(TWO53)) {
        const yn = y.toNumber();
        const b = bd.b || 10;
        if (yn >= 2 * b) return 'ψ₀(Ω₂·η), g(η) ≈ ' + roundNice(yn / b, 4) + ' → η ≈ ' + ordText(hereditary(Math.floor(yn / b), b, 4));
        return 'just past BHO: ψ₀(Ω₂ + …)';
      }
      return 'past BHO (model)';
    }
    const idx = seq.findIndex((s) => s[0] === last);
    const next = seq[idx + 1];
    return '≥ ' + last + (next ? ', < ' + next[0] : '');
  }

  // forward SGH for CNF readings (used by the "g at base b" op): Σ c·b^g(e)
  function sghEvalOrd(o, b) {
    if (o.k === 'n') return new M(o.v);
    if (o.k === 'sum') {
      let acc = new M(0);
      for (const t of o.terms) {
        const c = t.c === null ? 1 : t.c;
        acc = acc.add(t.e === null ? new M(c) : new M(b).pow(sghEvalOrd(t.e, b)).mul(c));
      }
      if (o.frac) acc = acc.add(o.frac);
      return acc;
    }
    throw new Error('only Cantor-normal-form readings can be re-based');
  }
  // "Goodstein base change": read x hereditarily in base `from`, evaluate at base `to`
  function rebase(v, from, to) { return sghEvalOrd(hereditary(v, from, 64), to); }

  // ───────────────────────── Hardy / FGH reading H_β(10) ≈ v ─────────────────────────
  // metanum.hardy(y) = H_{ord(y)}(10), where ord(y) reads y's decimal digits hereditarily.
  // Bisect y = 10↑↑t (monotone; checked).
  function hardyRead(v) {
    v = num(v);
    if (!isFiniteM(v) || v.lt(10)) return null;
    const H = (t) => M.hardy(new M(10).tetr(t));
    let lo = 0, hi = 4;
    while (H(hi).lt(v)) { lo = hi; if (hi >= MSI) return null; hi = Math.min(hi * 8, MSI); }
    for (let i = 0; i < 64; i++) { const mid = (lo + hi) / 2; if (mid === lo || mid === hi) break; if (H(mid).lt(v)) lo = mid; else hi = mid; }
    let y = new M(10).tetr(hi);
    // metanum.hardy is not monotone at digit-count boundaries (hardy(1e11) = hardy(9e10) < hardy(9.99e10)),
    // so the bisection can stop just past a jump. Prefer the shortest rounded y that reproduces v exactly.
    let exact = M.hardy(y).eq(v);
    if (!exact && y.lt(1e300)) {
      const ys = [y.toNumber(), new M(10).tetr(lo).toNumber()];
      search: for (let d = 1; d <= 16; d++) for (const yy of ys) {
        const c = Number(yy.toPrecision(d));
        if (c >= 10 && M.hardy(c).eq(v)) { y = new M(c); exact = true; break search; }
      }
    }
    const beta = hereditary(y, 10, 6);
    return { t: hi, y, beta, exact, chain: fghChain(beta), at: M.hardy(y) };
  }
  // H_{ω^α₁·c₁ + ω^α₂·c₂ + … + c}(n) = f_α₁^c₁(f_α₂^c₂(…(n + c)))
  function fghChain(beta) {
    if (beta.k === 'n') return [{ f: null, c: beta.v }];
    if (beta.k !== 'sum') return [];
    return beta.terms.map((t) => ({ f: t.e, c: t.c }));
  }
  function fghChainHTML(chain, trunc) {
    let s = '';
    let tail = '10';
    for (const step of chain) {
      if (step.f === null) { tail = '10 + ' + roundNice(step.c, 4); continue; }
      const lvl = ordHTML(step.f);
      const pow = step.c === null ? '<sup>?</sup>' : step.c === 1 ? '' : '<sup>' + step.c + '</sup>';
      s += 'f<sub>' + lvl + '</sub>' + pow + '∘';
    }
    if (!s) return 'H(10) = ' + tail;
    return s.replace(/∘$/, '') + '(' + tail + ')' + (trunc ? ' <span class="dim">∘ … (lower terms lost)</span>' : '');
  }

  // ───────────────────────── metanum internal decoder ─────────────────────────
  function rowOrdinal(row) {
    // row = [count, a1, a2, …, ap] → ω^(p-1)·ap + … + ω·a2 + a1
    const coefs = row.slice(1);
    const terms = [];
    for (let i = coefs.length - 1; i >= 0; i--) {
      const c = coefs[i];
      if (!c) continue;
      terms.push({ e: i === 0 ? null : N(i), c });
    }
    if (!terms.length) return N(0);
    if (terms.length === 1 && terms[0].e === null) return N(terms[0].c);
    return { k: 'sum', terms };
  }
  const opName = (k) => (k === 1 ? '10↑' : k === 2 ? '10↑↑' : k === 3 ? '10↑↑↑' : '10{' + k + '}');
  function decode(v) {
    const j = v.toJSON();
    const rows = [];
    const r0 = j.array[0] || [];
    rows.push({ idx: 0, raw: JSON.stringify(r0), meaning: r0.length === 1 ? 'base value ' + r0[0] : 'r₀=' + roundNice(r0[0], 8) + ' then ' + r0.slice(1).map((c, i) => (c ? '(' + opName(i + 1) + ')^' + c : null)).filter(Boolean).reverse().join(' ') });
    for (let i = 1; i < j.array.length; i++) {
      const row = j.array[i];
      const o = rowOrdinal(row);
      rows.push({ idx: i, raw: JSON.stringify(row), meaning: '(10{' + ordText(o) + '})^' + row[0], ord: o, count: row[0] });
    }
    let formula;
    if (j.layer === 0) {
      const outer = j.array.slice(1).map((row) => '(10{' + ordText(rowOrdinal(row)) + '})^' + row[0]).reverse().join(' ');
      const inner = r0.slice(1).map((c, i) => (c ? '(' + opName(i + 1) + ')^' + c : null)).filter(Boolean).reverse().join(' ');
      formula = [outer, inner, roundNice(r0[0], 10)].filter(Boolean).join(' ');
    } else {
      const poly = [];
      for (let i = j.array.length - 1; i >= 1; i--) { const row = j.array[i]; poly.push('ω^(' + ordText(rowOrdinal(row)) + ')·' + row[0]); }
      for (let k = r0.length - 1; k >= 0; k--) { if (r0[k]) poly.push(k === 0 ? roundNice(r0[0], 6) : (k === 1 ? 'ω' : 'ω^' + k) + '·' + r0[k]); }
      const tower = j.layer - 1 <= 6 ? 'ω^'.repeat(j.layer - 1) : 'ω^ω^…^(' + (j.layer - 1).toLocaleString('en-US') + ' ω\'s)^';
      formula = '10{' + tower + (j.layer > 1 ? '(' : '') + poly.join('+') + (j.layer > 1 ? ')' : '') + '}10   (layer ' + j.layer + ': ' + (j.layer - 1) + ' extra ω^ on top)';
    }
    return { json: j, rows, formula, sign: j.sign, layer: j.layer };
  }

  // ───────────────────────── dominant level: v ≈ 10{α}x ─────────────────────────
  // α < ω^ω as BEAF entries [c, d, e, …] meaning {10, x, c, d, e, …} = 10{… + ω²(e-1) + ω(d-1) + c}x
  function beafEntriesFromRow(row) {
    const a = row.slice(1); // a1 (const), a2 (ω), …
    if (a.length === 1) return [a[0]];
    return [a[0], ...a.slice(1).map((c) => c + 1)];
  }
  function levelText(entries) {
    if (entries.length === 1) return String(entries[0]);
    const terms = [];
    for (let i = entries.length - 1; i >= 1; i--) { const c = entries[i] - 1; if (c) terms.push((i === 1 ? 'ω' : 'ω^' + i) + (c === 1 ? '' : '·' + c)); }
    if (entries[0]) terms.push(String(entries[0]));
    return terms.join('+') || '0';
  }
  function solveArg(v, evalAt) {
    // find x in [1, 9e15] with evalAt(x) ≈ v (monotone); bisect on log10 x
    if (evalAt(9e15).lt(v)) return null;
    let lo = 0, hi = 15.95;
    if (evalAt(1).gte(v)) return 1;
    for (let i = 0; i < 70; i++) { const mid = (lo + hi) / 2; if (evalAt(Math.pow(10, mid)).lt(v)) lo = mid; else hi = mid; }
    return Math.pow(10, (lo + hi) / 2);
  }
  // dominant() solves for the argument by bisection and can take ~0.5 s at ω^ω; every panel asks for it,
  // so the answer is kept per value.
  const domCache = new Map();
  function dominant(v) {
    v = num(v);
    const key = JSON.stringify(v.toJSON());
    if (!domCache.has(key)) { if (domCache.size > 500) domCache.clear(); domCache.set(key, dominantRaw(v)); }
    return domCache.get(key);
  }
  function dominantRaw(v) {
    const j = v.toJSON();
    if (j.layer > 0) return { kind: 'layer', text: 'level ≥ ω^ω (layer ' + j.layer + ')' };
    const r0 = j.array[0];
    if (j.array.length === 1) {
      let k = r0.length - 1;
      while (k > 0 && !r0[k]) k--;
      if (k === 0) return { kind: 'plain', x: r0[0] };
      for (let lvl = Math.max(1, k); lvl <= k + 3; lvl++) {
        const x = lvl === 1 ? safe(() => v.log10().toNumber()) : safe(() => F.gammaArgOf(v, lvl, 70));
        if (x !== null && isFinite(x) && x < 9e15) return { kind: 'finite', level: lvl, x, entries: [lvl] };
      }
      return { kind: 'unknown' };
    }
    const top = j.array[j.array.length - 1];
    let entries = beafEntriesFromRow(top);
    for (let bump = 0; bump < 3; bump++) {
      const ent = entries.slice();
      const x = safe(() => solveArg(v, (y) => M.BEAF(10, y, ...ent)));
      if (x !== null) return { kind: 'ordinal', entries: ent, x, levelText: levelText(ent) };
      entries[0] = entries[0] + 1;
    }
    return { kind: 'unknown' };
  }

  // ───────────────────────── other notations ─────────────────────────
  function notations(v) {
    v = num(v);
    const out = [];
    const j = v.toJSON();
    const r0 = j.array[0];
    const plainOnly = j.layer === 0 && j.array.length === 1;
    out.push({ name: 'JS double', value: v.lt('1.7976931348623157e308') ? String(v.toNumber()) : '— (past 1.8e308)' });
    out.push({ name: 'metanum toString', value: safe(() => v.toString(), '—') });
    out.push({ name: 'dlsdl letter (format)', value: fmt(v), cls: 'big' });
    out.push({ name: 'dlsdl letter (formatFull)', value: safe(() => F.formatFull(v), '—') });
    const pc = psiCubed(v);
    out.push({ name: 'PsiCubed letter', value: pc.best || '—', note: pc.note });
    out.push({ name: 'ExpantaNum-style toString', value: expantaString(v) });
    out.push({ name: 'OmegaNum array', value: plainOnly ? '[' + r0.map((x) => roundNice(x, 10)).join(', ') + ']' : '— (past 10{1000}9e15-style flat arrays)' });
    out.push({ name: 'break_eternity (layer, mag)', value: plainOnly && r0.length <= 2 ? 'layer ' + (r0[1] || 0) + ', mag ' + roundNice(r0[0], 10) : '— (needs ↑↑↑ or more)' });
    const d = dominant(v);
    if (d.kind === 'plain') {
      out.push({ name: 'Knuth / BEAF', value: roundNice(d.x, 12) + '   = {' + roundNice(d.x, 12) + '}' });
    } else if (d.kind === 'finite') {
      const x = roundNice(d.x, 8);
      const arrows = d.level <= 5 ? '↑'.repeat(d.level) : '↑^' + d.level;
      out.push({ name: 'Knuth arrows', value: '10 ' + arrows + ' ' + x });
      out.push({ name: 'Conway chain', value: '10 → ' + x + ' → ' + d.level });
      out.push({ name: 'BEAF', value: '{10, ' + x + ', ' + d.level + '}' });
      out.push({ name: 'Ordinal arrows', value: '10{' + d.level + '}' + x });
      out.push({ name: 'Hyper-E', value: hyperE(v, d) });
    } else if (d.kind === 'ordinal') {
      const x = roundNice(d.x, 8);
      out.push({ name: 'Knuth arrows', value: '— (level ' + d.levelText + ' is past finite arrows)' });
      out.push({ name: 'Conway chain', value: d.entries.length === 2 && d.entries[1] === 2 ? '≈ 10 → ' + x + ' → ' + d.entries[0] + ' → 2  (4-chains sit at ω+c)' : '—' });
      out.push({ name: 'BEAF', value: '{10, ' + x + ', ' + d.entries.join(', ') + '}' });
      out.push({ name: 'Ordinal arrows', value: '10{' + d.levelText + '}' + x });
      out.push({ name: 'Hyper-E', value: '—' });
    } else {
      out.push({ name: 'BEAF', value: j.layer > 0 ? '≈ X↑↑' + (j.layer + 1) + ' & 10 region (dimensional / tetrational arrays)' : '—' });
      out.push({ name: 'Ordinal arrows', value: decode(v).formula });
    }
    return out;
  }
  function hyperE(v, d) {
    if (d.level === 1) return 'E' + roundNice(d.x, 8);
    if (d.level === 2) { const n = Math.floor(d.x); return 'E' + roundNice(Math.pow(10, d.x - n), 6) + '#' + n; }
    return safe(() => v.toHyperE(), '—');
  }
  function expantaString(v) {
    const j = v.toJSON();
    if (j.layer > 0) return '— (past ExpantaNum: needs level ≥ ω^ω)';
    let J = 0;
    for (let i = 1; i < j.array.length; i++) {
      const row = j.array[i];
      if (row.length === 3 && row[1] === 0 && row[2] === 1) J += row[0];
      else if (row.length === 2) return '— (finite level ' + row[1] + ' stored as a row; ExpantaNum writes 10{' + row[1] + '}…)';
      else return '— (level ' + ordText(rowOrdinal(row)) + ' > ω: past ExpantaNum {10,9e15,1,2})';
    }
    const r0 = j.array[0];
    let s = J ? (J < 3 ? 'J'.repeat(J) : 'J^' + J + ' ') : '';
    for (let i = r0.length - 1; i >= 2; i--) {
      const c = r0[i];
      const q = i >= 5 ? '{' + i + '}' : '^'.repeat(i);
      if (c > 1) s += '(10' + q + ')^' + c + ' ';
      else if (c === 1) s += '10' + q;
    }
    const op0 = r0[0], op1 = r0[1] || 0;
    if (!op1) s += String(op0);
    else if (op1 < 3) s += 'e'.repeat(op1 - 1) + roundNice(Math.pow(10, op0 - Math.floor(op0)), 8) + 'e' + Math.floor(op0);
    else if (op1 < 8) s += 'e'.repeat(op1) + roundNice(op0, 10);
    else s += '(10^)^' + op1 + ' ' + roundNice(op0, 10);
    return (J ? '≈ ' : '') + s;
  }

  // ───────────────────────── structural reducers ─────────────────────────
  // The stored value is (10{α_m})^c_m … (10{α_1})^c_1 [(10{n})^r_n … (10↑)^r_1 r_0] (layer 0).
  // topOp: the outermost operator and its application count.
  function topOp(v) {
    const j = num(v).toJSON();
    if (j.layer > 0) return { kind: 'layer', layer: j.layer };
    if (j.array.length > 1) {
      const row = j.array[j.array.length - 1];
      const o = rowOrdinal(row);
      return { kind: 'row', row, count: row[0], ord: o, key: ordText(o), finiteLevel: row.length === 2 ? row[1] : null };
    }
    const r0 = j.array[0];
    let k = r0.length - 1;
    while (k > 0 && !r0[k]) k--;
    if (k === 0) return { kind: 'plain' };
    return { kind: 'r0', level: k, count: r0[k], finiteLevel: k, key: String(k) };
  }
  // undo ONE application of the outermost operator: exact inverse of 10{α}x at that level
  function peel(v) {
    const j = num(v).toJSON();
    if (j.layer > 0) return null;
    const arr = j.array.map((r) => r.slice());
    if (arr.length > 1) {
      const top = arr[arr.length - 1];
      top[0] -= 1;
      if (top[0] < 1) { if (top[0] > 0) return null; arr.pop(); }
    } else {
      const r0 = arr[0];
      let k = r0.length - 1;
      while (k > 0 && !r0[k]) k--;
      if (k === 0) return null;
      r0[k] -= 1;
      if (r0[k] < 0) return null;
      while (r0.length > 1 && !r0[r0.length - 1]) r0.pop();
    }
    return M.fromObject({ sign: j.sign, array: arr, layer: 0 });
  }
  // remove ALL applications of the outermost operator (what is left underneath)
  function stripTop(v) {
    const j = num(v).toJSON();
    if (j.layer > 0) return null;
    const arr = j.array.map((r) => r.slice());
    if (arr.length > 1) arr.pop();
    else {
      const r0 = arr[0];
      let k = r0.length - 1;
      while (k > 0 && !r0[k]) k--;
      if (k === 0) return null;
      r0.length = k;
    }
    return M.fromObject({ sign: j.sign, array: arr, layer: 0 });
  }

  // ───────────────────────── PsiCubed2 letter notation ─────────────────────────
  // E..H: 10↑x … 10↑↑↑↑x (continuous: Γx = (prev)^int(x)(10^frac(x)))
  // J: Jx = 10{x}10 with x|10 = (int(x)+1)|2·5^frac(x); Jx = Gx for x < 2
  // K, L: iterate J, K.   M: Mx = {10,10,x,2} = 10{ω+x}10.   N: Nx = 10{ω·int(x)+10·frac(x)}10
  // (J≡dlsdl Aa, K≡Ab, L≡Ac, M≡Ba, N≡Aaa)
  const PC = {};
  PC.E = (x) => new M(10).pow(x);
  PC.F = (x) => new M(10).tetr(x);
  PC.G = (x) => new M(10).arrow(3)(x);
  PC.H = (x) => new M(10).arrow(4)(x);
  PC.J = (x) => { if (x < 2) return PC.G(x); const n = Math.floor(x); return new M(10).arrow(n + 1)(2 * Math.pow(5, x - n)); };
  // J, K on a metanum argument: exact below 2^53, else metanum's ω / ω+1 operators
  // (10{ω}y = 10{y}y vs Jy = 10{y}10 — indistinguishable once y is huge)
  const Jm = (w) => (w.lt(TWO53) ? PC.J(w.toNumber()) : new M(10).aperiote(w));
  const Km = (w) => (w.lt(TWO53) ? PC.K(w.toNumber()) : new M(10).expande(w));
  const iterLetter = (innerM) => (x) => { const n = Math.floor(x); let w = new M(Math.pow(10, x - n)); for (let i = 0; i < n; i++) w = innerM(w); return w; };
  // past ~1000 iterations, hand over to the BEAF form (Kx = {10,x,1,2}, Lx = {10,x,2,2}) instead of looping
  PC.K = (x) => (x > 1000 ? M.BEAF(10, x, 1, 2) : iterLetter(Jm)(x));
  PC.L = (x) => (x > 1000 ? M.BEAF(10, x, 2, 2) : iterLetter(Km)(x));
  // any letter on a metanum argument (huge arguments go straight to metanum's operators)
  PC.apply = (letter, w) => {
    w = num(w);
    if (w.lt(TWO53)) return PC[letter](w.toNumber());
    if (letter === 'J') return new M(10).aperiote(w);
    if (letter === 'K') return new M(10).expande(w);
    if (letter === 'L') return M.BEAF(10, w, 2, 2);
    if (letter === 'M') return M.BEAF(10, 10, w, 2);
    if (letter === 'N') return M.BEAF(10, 10, 10, w);
    return PC[letter](w.toNumber());
  };
  PC.M = (x) => { if (x < 2) return PC.L(x); const n = Math.floor(x); return M.BEAF(10, 2 * Math.pow(5, x - n), n + 1, 2); };
  PC.N = (x) => { const n = Math.floor(x), f = x - n; if (f < 1e-12) return M.BEAF(10, 10, 10, Math.max(1, n)); return M.BEAF(10, 10, 10 * f, n + 1); };
  const bisectReal = (f, v, lo, hi, it = 64) => { if (f(hi).lt(v)) return null; for (let i = 0; i < it; i++) { const mid = (lo + hi) / 2; if (f(mid).lt(v)) lo = mid; else hi = mid; } return (lo + hi) / 2; };
  function intSearch(f, v, lo, hiMax) { // largest integer n in [lo, hiMax] with f(n) ≤ v
    if (f(lo).gt(v)) return null;
    let hi = lo + 1;
    while (hi <= hiMax && f(hi).lte(v)) { lo = hi; hi = Math.min(hi * 2, hiMax + 1); }
    while (hi - lo > 1) { const mid = Math.floor((lo + hi) / 2); if (f(mid).lte(v)) lo = mid; else hi = mid; }
    return lo;
  }
  const PCinv = {};
  PCinv.E = (v) => v.log10().toNumber();
  PCinv.F = (v) => F.gammaArgOf(v, 2, 70);
  PCinv.G = (v) => F.gammaArgOf(v, 3, 70);
  PCinv.H = (v) => F.gammaArgOf(v, 4, 70);
  PCinv.J = (v) => {
    if (v.lte(10)) return null;
    if (v.lt(new M(10).tetr(10))) return PCinv.G(v); // J < 2 is G
    if (v.gte(new M(10).arrow(1e15)(10))) {
      // huge J argument: if the outermost operator is metanum's ω level, one J⁻¹ ≈ one peel
      const t = topOp(v);
      return t.kind === 'row' && t.key === 'ω' ? peel(v) : null;
    }
    const n = intSearch((k) => new M(10).arrow(k)(10), v, 2, 1e15);
    if (n === null) return null;
    const y = bisectReal((yy) => new M(10).arrow(n + 1)(yy), v, 2, 10);
    return y === null ? null : n + Math.log(y / 2) / Math.log(5);
  };
  // Kx = J^int(x)(10^frac x): count J⁻¹ steps down to ≤ 10. A stored row of c applications of
  // the matching metanum level (ω for J, ω+1 for K) is counted in one go — same growth, the
  // low digits differ slightly because metanum's 10{ω}y is 10{y}y, not 10{y}10.
  const iterInv = (innerInv, rowKey, cap) => (v) => {
    let w = v, count = 0;
    for (let guard = 0; w.gt(10); guard++) {
      if (guard > cap) return null;
      const t = topOp(w);
      if (t.kind === 'row' && t.key === rowKey && t.count >= 2) { count += Math.floor(t.count) - 1; const nw = M.fromObject(Object.assign(w.toJSON(), {})); const j = nw.toJSON(); j.array[j.array.length - 1][0] = t.count - Math.floor(t.count) + 1; w = M.fromObject(j); continue; }
      const x = innerInv(w);
      if (x === null || (typeof x === 'number' && !isFinite(x))) return null;
      w = num(x);
      count++;
    }
    return count + LOG10(Math.max(1, w.toNumber()));
  };
  const viaRow = (key, fallback) => (v) => { const t = topOp(v); return t.kind === 'row' && t.key === key ? peel(v) : fallback(v); };
  // metanum's 10{ω+1}y ≈ K(y) and 10{ω+2}y ≈ L(y): one peel inverts the letter directly
  PCinv.K = viaRow('ω+1', iterInv(PCinv.J, 'ω', 400));
  PCinv.L = viaRow('ω+2', iterInv((w) => PCinv.K(w), 'ω+1', 200));
  PCinv.M = (v) => {
    const n = intSearch((k) => M.BEAF(10, 10, k, 2), v, 2, 1e15);
    if (n === null) return null;
    const y = bisectReal((yy) => M.BEAF(10, yy, n + 1, 2), v, 2, 10);
    return y === null ? null : n + Math.log(y / 2) / Math.log(5);
  };
  PCinv.N = (v) => {
    const n = intSearch((k) => M.BEAF(10, 10, 10, k), v, 1, 1e6);
    if (n === null) return null;
    const f = bisectReal((ff) => M.BEAF(10, 10, 10 * ff, n + 1), v, 1e-9, 1);
    return f === null ? null : n + f;
  };
  const PC_ORDER = ['E', 'F', 'G', 'H', 'J', 'K', 'L', 'M', 'N'];
  function psiCubed(v) {
    v = num(v);
    if (v.lt(1e10)) return { best: roundNice(v.toNumber(), 10), forms: [], note: 'plain below 1e10' };
    const forms = [];
    for (const L of PC_ORDER) {
      let x = safe(() => PCinv[L](v));
      if (x instanceof M) x = x.lt(TWO53) ? x.toNumber() : x;
      if (x instanceof M) { if (isFiniteM(x)) forms.push({ letter: L, x, huge: true }); continue; }
      if (x !== null && isFinite(x) && x >= 1) forms.push({ letter: L, x });
    }
    const pick = forms.find((f) => !f.huge && f.x < (f.letter === 'E' ? 1e10 : 10)) || forms[forms.length - 1];
    let best = null;
    if (pick && pick.huge) best = pick.letter + '(' + fmt(pick.x) + ')';
    else if (pick) {
      const xr = +pick.x.toPrecision(12);
      const n = Math.floor(xr), f = xr - n;
      const diag = pick.letter === 'J' || pick.letter === 'M';
      const mant = diag ? 2 * Math.pow(5, f) : pick.letter === 'N' ? 1 + 9 * f : Math.pow(10, f);
      best = pick.letter === 'E' ? 'E' + roundNice(pick.x, 8) : mant.toFixed(3) + pick.letter + n + '   (= ' + pick.letter + roundNice(pick.x, 8) + ')';
    }
    const top = forms.length && forms[forms.length - 1].letter;
    const note = !forms.length ? 'past N (PsiCubed continues to P…R)' : top === 'N' && forms[forms.length - 1].x > 10 ? 'past N canonical range' : '';
    return { best, forms, note };
  }

  // ───────────────────────── reducers ─────────────────────────
  const INV_OPS = [
    ['inv_aperiote', '10{ω}y → y'], ['inv_expande', '10{ω+1}y → y'], ['inv_aperioexpande', '10{ω·2}y → y'],
    ['inv_aperionate', '10{ω²}y → y'], ['inv_iterate', '10{ω^ω}y → y'], ['inv_epsilonate', '10{ε₀}y → y'],
  ];
  function reducers(v) {
    v = num(v);
    const out = [];
    const show = (fn) => safe(() => { const r = fn(); if (r instanceof M && !isFiniteM(r)) return '—'; return r instanceof M ? fmt(r) + (r.lt(TWO53) ? '  (' + roundNice(r.toNumber(), 12) + ')' : '') : r === null ? '—' : roundNice(r, 12); }, '—');
    const add = (name, fn, what) => out.push({ name, what, value: show(fn) });
    // slow ones (metanum's ordinal-level inverses can take ~0.3 s): computed later by the UI
    const addLazy = (name, fn, what) => out.push({ name, what, value: '…', lazy: () => show(fn) });
    const t = topOp(v);
    const topName = t.kind === 'row' ? '10{' + t.key + '}' : t.kind === 'r0' ? opName(t.level) : null;
    if (topName) {
      add('peel: undo one ' + topName, () => peel(v), 'exact: x with ' + topName + 'x = v (' + t.count + ' applications stored)');
      add('strip all ' + topName, () => stripTop(v), 'the value underneath the ' + t.count + ' applications');
    }
    add('log₁₀', () => v.log10(), 'undo one 10^');
    add('ln', () => v.ln(), 'natural log');
    add('log₁₀ log₁₀', () => v.log10().log10(), 'undo two 10^');
    add('slog₁₀ (metanum closed form)', () => v.slog(10), 'tetration height (approx. branch)');
    for (let k = 1; k <= 6; k++) add('hyper_log₁₀ at ' + k + ' arrow' + (k > 1 ? 's' : ''), () => v.hyper_log(10)(k), 'x with 10{' + k + '}x = v (Γ-canonical argument)');
    for (const [m, what] of INV_OPS) addLazy(m + '(10)', () => v[m](10), what);
    return out;
  }
  function discrete(v) {
    const d = decode(num(v));
    const r0 = d.json.array[0];
    const items = [];
    items.push(['layer (ω-tower height above the rows)', d.layer]);
    r0.slice(1).forEach((c, i) => { if (c) items.push(['applications of ' + opName(i + 1), c]); });
    for (const row of d.rows.slice(1)) items.push(['applications of 10{' + ordText(row.ord) + '}', row.count]);
    items.push(['innermost r₀', roundNice(r0[0], 12)]);
    return items;
  }

  // ───────────────────────── expression parser ─────────────────────────
  // numbers & metanum strings (1e100, ee100, E100#2, F5, Aa100, !Aa3…), + - * / ^, ^^/↑↑ arrows,
  // a{n}b and a{ordinal}b, a→b→c, {a,b,c,…} BEAF, functions f(x[,y]).
  const ORD_METHODS = [
    ['ω', 'aperiote'], ['ω+1', 'expande'], ['ω+2', 'multiexpande'], ['ω+3', 'powerexpande'], ['ω·2', 'aperioexpande'], ['ω·2+1', 'explode'],
    ['ω·3', 'aperioexplode'], ['ω²', 'aperionate'], ['ω²+1', 'megote'], ['ω³', 'aperiatote'], ['ω^ω', 'iterate'], ['ω^ω+1', 'itermult'],
    ['ω^(ω+1)', 'expoiter'], ['ω^(ω²)', 'trixxate'], ['ω^ω^ω', 'aperixxate'], ['ε₀', 'epsilonate'],
  ];
  const normOrd = (s) => s.replace(/\s+/g, '').replace(/w/g, 'ω').replace(/\*/g, '·').replace(/ω\^2/g, 'ω²').replace(/ω\^3/g, 'ω³').replace(/e0|ε0/g, 'ε₀');
  function ordinalArrow(a, lvl, b) {
    const key = normOrd(lvl);
    const hit = ORD_METHODS.find(([k]) => k === key);
    if (hit) return num(a)[hit[1]](b);
    // generic α < ω^ω written as Σ ω^k·c  → BEAF
    const coef = [];
    for (const term of key.split('+')) {
      let m;
      if ((m = term.match(/^(\d+)$/))) coef[0] = (coef[0] || 0) + +m[1];
      else if ((m = term.match(/^ω(?:\^(\d+)|([²³]))?(?:·(\d+))?$/))) { const k = m[1] ? +m[1] : m[2] ? (m[2] === '²' ? 2 : 3) : 1; coef[k] = (coef[k] || 0) + (m[3] ? +m[3] : 1); }
      else throw new Error('unsupported ordinal level "' + lvl + '" (use Σ ω^k·c, or one of: ' + ORD_METHODS.map((x) => x[0]).join(', ') + ')');
    }
    const ent = [coef[0] || 0];
    for (let k = 1; k < coef.length; k++) ent.push((coef[k] || 0) + 1);
    return M.BEAF(num(a).toNumber(), b, ...ent);
  }
  // f_α(10) with α read from x's digits: H_{ω^α}(10) = hardy(10^x)
  const fgh = (x, b) => (!b || b.eq(10) ? M.hardy(new M(10).pow(x)) : M.fgh(x, b.toNumber()));
  const FUNCS = {
    exp: (x) => x.exp(), ln: (x) => x.ln(), log: (x, b) => (b ? x.log10().div(b.log10()) : x.log10()), log10: (x) => x.log10(),
    sqrt: (x) => x.sqrt(), fact: (x) => x.fact(), gamma: (x) => x.gamma(),
    slog: (x, b) => x.slog(b ? b.toNumber() : 10), tetr: (a, b) => a.tetr(b), pent: (a, b) => a.pent(b),
    arrow: (a, n, b) => a.arrow(n.toNumber())(b), chain: (a, b, c) => a.chain(b, c.toNumber()),
    hardy: (x) => M.hardy(x), H: (x) => M.hardy(x), fgh: (x, b) => fgh(x, b), f: (x, b) => fgh(x, b),
    eps: (y, a) => M.epsilonate(a ? a.toNumber() : 10, y), rebase: (x, from, to) => rebase(x, from.toNumber(), to.toNumber()),
    beaf: (...a) => M.BEAF(...a.map((x) => x.toNumber())),
    max: (a, b) => a.max(b), min: (a, b) => a.min(b),
  };
  for (const L of ['J', 'K', 'L', 'M', 'N']) FUNCS['pc' + L] = (x) => PC[L](x.toNumber());
  function tokenize(s) {
    const t = [];
    let i = 0;
    while (i < s.length) {
      const c = s[i];
      if (/\s/.test(c)) { i++; continue; }
      if (c === '→') { t.push({ t: 'chain' }); i++; continue; }
      if (s.startsWith('->', i)) { t.push({ t: 'chain' }); i += 2; continue; }
      if (c === '^' || c === '↑') { let n = 0; while (s[i] === '^' || s[i] === '↑') { n++; i++; } t.push({ t: 'arrows', n }); continue; }
      if (c === '{') {
        // either a{level}b (after an operand) or a BEAF array {a,b,c}
        const close = s.indexOf('}', i);
        if (close < 0) throw new Error('missing }');
        const inner = s.slice(i + 1, close);
        const prev = t[t.length - 1];
        const afterOperand = prev && (prev.t === 'num' || prev.t === ')');
        if (afterOperand) t.push({ t: 'level', s: inner }); else t.push({ t: 'beaf', s: '{' + inner + '}' });
        i = close + 1;
        continue;
      }
      if ('+-*/×·(),'.includes(c)) { t.push({ t: c === '×' || c === '·' ? '*' : c }); i++; continue; }
      let m = s.slice(i).match(/^[A-Za-z_][A-Za-z0-9_]*(?=\()/);
      if (m) { t.push({ t: 'fn', s: m[0] }); i += m[0].length; continue; }
      m = s.slice(i).match(/^[0-9A-Za-z.!@#$%&ε]+/);
      if (m) { t.push({ t: 'num', s: m[0] }); i += m[0].length; continue; }
      throw new Error('unexpected "' + c + '"');
    }
    return t;
  }
  function literal(s, letterMode) {
    if (/^\d+(\.\d+)?$/.test(s)) return new M(s);
    if (letterMode === 'psicubed') {
      const m = s.match(/^(\d*\.?\d*)([EFGHJKLMN])(\d+(\.\d+)?)$/);
      if (m) { const mant = m[1] ? +m[1] : null; let x = +m[3]; const L = m[2]; if (mant) x += L === 'J' || L === 'M' ? Math.log(mant / 2) / Math.log(5) : L === 'N' ? (mant - 1) / 9 : LOG10(mant); return PC[L](x); }
    }
    if (s === 'MSI') return new M(MSI);
    if (s === 'pi') return new M(Math.PI);
    if (s === 'e') return new M(Math.E);
    // metanum's fromString turns arbitrary words into numbers ("junk" → a 10↑¹⁸ value); refuse those
    if (/[a-df-z]/.test(s) && !/[A-Z]/.test(s)) throw new Error('could not read "' + s + '"');
    if (/[A-Z]/.test(s) && letterMode !== 'psicubed') { const lv = parseLetterString(s); if (lv) return lv; }
    const v = M.fromString(s);
    if (!isFiniteM(v) || (v.eq(0) && !/^0+(\.0*)?$/.test(s))) throw new Error('could not read "' + s + '"');
    return v;
  }
  function parse(src, opts = {}) {
    src = String(src).replace(/(\d),(?=\d{3}(?!\d))/g, '$1'); // 1,234,567 → 1234567 (a comma before 3 digits is a thousands separator)
    if (opts.letterMode !== 'psicubed' && /[A-Zε]/.test(src) && !/[(){}+*\/→]|->|\s[+\-]\s/.test(src)) {
      const lv = parseLetterString(src);
      if (lv) return lv;
    }
    const toks = tokenize(src);
    let p = 0;
    const peek = () => toks[p];
    const eat = (t) => { if (!toks[p] || toks[p].t !== t) throw new Error('expected ' + t); return toks[p++]; };
    function chainExpr() {
      const parts = [add()];
      while (peek() && peek().t === 'chain') { p++; parts.push(add()); }
      if (parts.length === 1) return parts[0];
      if (parts.length === 2) return parts[0].pow(parts[1]);
      if (parts.length === 3) return parts[0].chain(parts[1], parts[2].toNumber());
      throw new Error('only 2- and 3-entry Conway chains are supported');
    }
    function add() {
      let v = mul();
      while (peek() && (peek().t === '+' || peek().t === '-')) { const op = toks[p++].t; const r = mul(); v = op === '+' ? v.add(r) : v.sub(r); }
      return v;
    }
    function mul() {
      let v = power();
      while (peek() && (peek().t === '*' || peek().t === '/')) { const op = toks[p++].t; const r = power(); v = op === '*' ? v.mul(r) : v.div(r); }
      return v;
    }
    function power() {
      const base = unary();
      const t = peek();
      if (t && t.t === 'arrows') { p++; const r = power(); return t.n === 1 ? base.pow(r) : t.n === 2 ? base.tetr(r) : base.arrow(t.n)(r); }
      if (t && t.t === 'level') {
        p++;
        const r = power();
        if (/^\d+$/.test(t.s.trim())) return base.arrow(+t.s)(r);
        return ordinalArrow(base, t.s, r);
      }
      return base;
    }
    function unary() {
      const t = peek();
      if (t && t.t === '-') { p++; return unary().neg(); }
      return primary();
    }
    function primary() {
      const t = toks[p++];
      if (!t) throw new Error('unexpected end');
      if (t.t === 'num') return literal(t.s, opts.letterMode);
      if (t.t === 'beaf') return M.fromBeaf(t.s);
      if (t.t === '(') { const v = chainExpr(); eat(')'); return v; }
      if (t.t === 'fn') {
        const f = FUNCS[t.s];
        if (!f) throw new Error('unknown function ' + t.s + '(…)');
        eat('(');
        const args = [];
        if (peek() && peek().t !== ')') { args.push(chainExpr()); while (peek() && peek().t === ',') { p++; args.push(chainExpr()); } }
        eat(')');
        return f(...args);
      }
      throw new Error('unexpected token ' + t.t);
    }
    const v = chainExpr();
    if (p < toks.length) throw new Error('unexpected trailing input');
    return v;
  }

  // ───────────────────────── landmarks ─────────────────────────
  const T = (x) => new M(10).tetr(x);
  const LANDMARKS = [
    { name: 'googol', make: () => new M('1e100'), expr: '1e100', note: 'g_{ω²}(10) exactly' },
    { name: '2⁵³ (exact integers end)', make: () => new M(TWO53), expr: '2^53', note: 'metanum keeps +1 exact only below here' },
    { name: 'double max', make: () => new M('1.7976931348623157e308'), expr: '1.7976931348623157e308', note: 'JS Number limit' },
    { name: 'googolplex', make: () => new M('ee100'), expr: 'ee100', note: '= E100#2' },
    { name: 'break_infinity max', make: () => new M('e9e15'), expr: 'e9e15', note: '1e9e15' },
    { name: '10↑↑5', make: () => T(5), expr: '10^^5', note: '' },
    { name: '10↑↑10 = g_{ε₀}(10)', make: () => T(10), expr: '10^^10', note: 'SGH ε₀ at b=10 (your convention)' },
    { name: '10↑↑20 ≈ g_{ε₁}(10)', make: () => T(20), expr: '10^^20', note: 'any standard ε₁ ladder gives 10↑↑19–20' },
    { name: 'break_eternity max', make: () => new M(10).tetr(1.79e308), expr: '10^^1.79e308', note: '10↑↑1.8e308' },
    { name: '10↑↑↑12 = g_{ζ₀}(10)', make: () => new M(10).arrow(3)(12), expr: '10^^^12', note: 'exact rules (SGH engine): ζ₀ = 10↑↑↑12 at b = 10' },
    { name: 'tridecal J10 = 10{10}10', make: () => new M(10).arrow(10)(10), expr: '10{10}10', note: 'PsiCubed J10 = K2 = dlsdl N10' },
    { name: 'f_ω(10)', make: () => M.hardy(1e10), expr: 'hardy(1e10)', note: '= H_{ω^ω}(10) = f₁₀(10)' },
    { name: '10{ω}10 (metanum)', make: () => new M(10).aperiote(10), expr: '10{ω}10', note: '= 10{10}10 by n{λ}b = n{λ[b]}b' },
    { name: 'Graham\'s number', make: () => M.GRAHAMS_NUMBER, expr: '', note: '≈ f_{ω+1}(64)' },
    { name: 'f_{ω+1}(10) ≈ g_{Γ₀}(10)', make: () => M.hardy(1e11), expr: 'hardy(1e11)', note: 'Γ₀ ≈ f_{ω+1} (SGH)' },
    { name: 'ExpantaNum max', make: () => M.BEAF(10, 9e15, 1, 2), expr: '{10,9e15,1,2}', note: '{10,9e15,1,2} = J^9e15 10' },
    { name: '10{ω·2}10', make: () => new M(10).aperioexpande(10), expr: '10{ω·2}10', note: 'PsiCubed M-region' },
    { name: '10{ω²}10', make: () => new M(10).aperionate(10), expr: '10{ω^2}10', note: 'PsiCubed N-region / dlsdl Aaa' },
    { name: '10{ω^ω}10 ≈ g_{SVO}(10)', make: () => new M(10).iterate(10), expr: '10{ω^ω}10', note: 'dlsdl !Aa; BEAF {10,10(1)2}' },
    { name: '10{ω^ω^ω}10', make: () => new M(10).aperixxate(10), expr: '10{ω^ω^ω}10', note: 'dlsdl @Aa' },
    { name: 'f_{ε₀}(10) ≈ g_{BHO}(10)', make: () => M.epsilonate(10, 10), expr: 'eps(10)', note: 'Girard / Cichon–Wainer' },
    { name: 'metanum ceiling', make: () => M.epsilonate(10, MSI), expr: 'eps(MSI)', note: 'ε9.007e15; one more → Infinity' },
  ];

  const LIBS = [
    { name: 'JS double', max: () => new M('1.7976931348623157e308') },
    { name: 'break_infinity', max: () => new M('e9e15') },
    { name: 'break_eternity', max: () => new M(10).tetr(1.79e308) },
    { name: 'OmegaNum', max: () => new M(10).arrow(1000)(9e15) },
    { name: 'ExpantaNum', max: () => M.BEAF(10, 9e15, 1, 2) },
    { name: 'MetaNum', max: () => M.epsilonate(10, MSI) },
  ];


  // ───────────────────────── corrected elementary functions ─────────────────────────
  // metanum 2.2.0 mishandles log10/ln/sqrt/pow/fact once the outermost operator is ↑↑ or higher
  // (it acts on the innermost r₀ as if the value were 10^r₀), returns x! = x for 1e16 ≤ x, and its
  // slog jumps to negative values just above 10. These versions apply the honest rule: at ↑↑ and above,
  // one exponential at the top is all these functions can change.
  function topLevelNum(v) { const t = topOp(v); return t.kind === 'plain' ? 0 : t.kind === 'r0' ? t.level : Infinity; }
  const LOG10E = Math.LOG10E;
  // 10^x done structurally: metanum turns 10^(10↑↑y) for y ≥ 1e16 into 10↑↑(10^10^…) (wrong level)
  function pow10(x) {
    x = num(x);
    const L = topLevelNum(x);
    if (L <= 1) return new M(10).pow(x);
    if (L === 2) return new M(10).tetr(peel(x).add(1)); // 10^(10↑↑y) = 10↑↑(y+1)
    return x; // past ↑↑: one more exponential is invisible
  }
  const fixed = {
    pow10,
    log10(v) {
      v = num(v);
      const L = topLevelNum(v);
      if (L <= 1) return v.log10();
      if (L === 2) return new M(10).tetr(peel(v).sub(1)); // log10(10↑↑y) = 10↑↑(y−1)
      return v; // ↑↑↑ and above: one 10^ less is below metanum's resolution
    },
    ln(v) { v = num(v); return topLevelNum(v) <= 1 ? v.ln() : fixed.log10(v); },
    // x^p and e^x: at ↑↑ and above a power or one exponential changes nothing visible
    pow(v, p) { v = num(v); p = num(p); return topLevelNum(v) <= 1 && topLevelNum(p) <= 1 ? v.pow(p) : topLevelNum(v) >= 2 ? v : pow10(fixed.log10(v).mul(p)); },
    sqrt(v) { v = num(v); return topLevelNum(v) <= 1 ? v.sqrt() : v; },
    exp(v) { v = num(v); return topLevelNum(v) <= 1 ? v.exp() : pow10(v); },
    fact(v) {
      v = num(v);
      if (v.lt(1e15)) return v.fact();
      const L = topLevelNum(v);
      if (L >= 2) return pow10(v); // x! ≈ 10^(x·log x): one exponential up, which is all that is visible
      // Stirling: log10(x!) ≈ x·(log10 x − log10 e) + ½·log10(2πx)
      const lg = v.log10();
      return pow10(v.mul(lg.sub(LOG10E)).add(lg.add(Math.log10(2 * Math.PI)).div(2)));
    },
    slog(v) {
      v = num(v);
      if (v.gt(1e10)) return v.slog(10);
      let x = v.toNumber(), n = 0; // linear approximation, continuous: slog(x) = x − 1 on (0, 1]
      if (x <= 0) return new M(-1);
      while (x > 1) { x = Math.log10(x); n++; }
      return new M(n + x - 1);
    },
  };

  // ───────────────────────── dlsdl letter strings as input ─────────────────────────
  // Accepts metanum's own output: "1.000Ac222", "Aaa1.000Ac222" (prefix letters applied to a core),
  // "AaaAcAbAaE^6 222", "E^6 222", "!2.000Aa3", "2.000Aaaa10ε98", with commas in numbers.
  const LSYMS = '!@#$%&~<>?';
  function letterLevel(tok) {
    if (/^[E-Z]$/.test(tok)) return { finite: tok.charCodeAt(0) - 68 };
    const m = tok.match(/^([A-Z])([a-z]+)$/);
    if (!m) return null;
    const big = [m[1].charCodeAt(0) - 64, ...m[2].split('').map((c) => c.charCodeAt(0) - 97)]; // Aa = ω, Ab = ω+1, Ba = ω·2, Aaa = ω²
    return { coef: big.reverse() }; // little-endian: coef[k] multiplies ω^k
  }
  function applyLevel(lvl, x) {
    if (lvl.finite) return lvl.finite === 1 ? new M(10).pow(x) : lvl.finite === 2 ? new M(10).tetr(x) : M.BEAF(10, x, lvl.finite);
    const c = lvl.coef;
    const ent = [c[0] || 0];
    for (let k = 1; k < c.length; k++) ent.push((c[k] || 0) + 1);
    return M.BEAF(10, x, ...ent); // BEAF(10, x, c₀, c₁+1, c₂+1, …) = 10{… + ω·c₁ + c₀}x
  }
  const goodM = (v, s) => v instanceof M && isFiniteM(v) && !v.isNaN() && !(v.eq(0) && !/^0+(\.0*)?$/.test(s));
  // Two readers: metanum's fromString and ours. Prefer whichever reproduces the string under format;
  // fromString misreads mantissas on F…Z cores ("4.202F5" → 4.202·(10↑↑5)) and returns 0 on prefixes.
  function parseLetterString(src) {
    const s = String(src).trim().replace(/(\d),(?=\d{3})/g, '$1');
    let ours = null, theirs = null;
    try { ours = parseLetterOwn(s); } catch (e) { if (/repeated/.test(e.message)) throw e; }
    try { const v = M.fromString(s); if (goodM(v, s)) theirs = v; } catch (e) { /* unparseable */ }
    if (!theirs) return ours;
    if (!ours) return theirs;
    const target = F.format(ours) === F.format(theirs) ? null : safe(() => F.format(M.fromString(s)));
    if (target === null) return ours;
    const src2 = String(src).trim();
    if (safe(() => F.format(ours)) === src2) return ours;
    if (target === src2) return theirs;
    return ours;
  }
  function parseLetterOwn(src) {
    const s = src;
    if (!s) return null;
    let m = s.match(/^(.+)ε(\d+)$/);
    if (m) {
      const inner = parseLetterString(m[1]);
      if (!inner) return null;
      const j = inner.toJSON();
      if (j.layer) return null;
      return M.fromObject({ sign: j.sign, array: j.array, layer: +m[2] });
    }
    if (LSYMS.includes(s[0])) {
      const inner = parseLetterString(s.slice(1));
      if (!inner) return null;
      const j = inner.toJSON();
      return M.fromObject({ sign: j.sign, array: j.array, layer: (j.layer || 0) + LSYMS.indexOf(s[0]) + 1 });
    }
    // core "a L h": mantissa a, level L, height h — the height carries log10(a) as its fraction
    // (format writes 10↑↑5.5 as 3.162F5). metanum's fromString reads these as a·(10↑↑5), so parse them here.
    m = s.match(/^(\d+(?:\.\d*)?)([A-Z][a-z]*)(\d+(?:\.\d*)?(?:e\d+)?)$/);
    if (m) {
      const lvl = letterLevel(m[2]);
      if (!lvl) return null;
      const a = +m[1], h = +m[3];
      if (lvl.finite === 1) return new M(10).pow(h).mul(a);
      // ordinal-level cores: the mantissa is not a log-fraction there (format prints 10{ω+1}4 as 1.841Ab4),
      // so take the height as given, one step up, matching how format counts it
      return applyLevel(lvl, new M(lvl.finite ? h + Math.log10(a) : h + 1));
    }
    m = s.match(/^([A-Z][a-z]*)(?:\^(\d+))?\s*(.+)$/);
    if (!m) {
      if (/^[\d.]+(e[+-]?\d+)?$/i.test(s)) return new M(s);
      try { const v = M.fromString(s); if (goodM(v, s)) return v; } catch (e) { /* unparseable */ }
      return null;
    }
    const lvl = letterLevel(m[1]);
    if (!lvl) return null;
    const inner = parseLetterString(m[3]);
    if (!inner) return null;
    const times = m[2] ? +m[2] : 1;
    if (times > 1000) throw new Error('prefix repeated too often');
    let v = inner;
    for (let i = 0; i < times; i++) v = applyLevel(lvl, v);
    return v;
  }

  // ───────────────────────── a tiered display for games ─────────────────────────
  // 12,345 → 1.234 M / 12.34 B / 123.45 T → 1.234e33 → e1.234e100 → ee1.234e100
  // → 10↑↑1.2345 (or F1.2345, or 1.2345F5) → 10↑³ 2.4567 … → BEAF {10, 9.8765, 1, 2} for ordinal levels below ω^ω.
  // Always one level plus a continuous height. Digits are truncated, never rounded up, so the display never overstates.
  const SUFFIX = ['', 'K', 'M', 'B', 'T', 'q', 'Q', 's', 'S', 'O', 'N']; // short scale up to 1e30, then e-notation
  const SUP = (n) => String(n).replace(/\d/g, (d) => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
  // truncate, with a 1/1000-of-a-digit allowance so float noise (9.99999999 for 10) doesn't show as 9.9999
  const floorFix = (x, dp) => { const p = Math.pow(10, dp); return (Math.floor(x * p + 1e-3) / p).toFixed(dp); };
  const commas = (x) => Math.floor(x).toLocaleString('en-US');
  // 1.234 / 12.34 / 123.45 (4–5 significant digits)
  const mant3 = (m) => floorFix(m, m < 10 ? 3 : 2);
  // heights: 1.2345 / 12.345 / 123.45 / 12,345 / 1.2345e20 / e1.2345e9
  const snap = (x) => (Math.abs(x - Math.round(x)) < 1e-9 * Math.max(1, Math.abs(x)) ? Math.round(x) : x);
  function fmtHeight(h) {
    h = num(h);
    if (h.lt(1e6)) { const x = snap(h.toNumber()); return x < 10 ? floorFix(x, 4) : x < 100 ? floorFix(x, 3) : x < 1000 ? floorFix(x, 2) : commas(x); }
    return eChain(h, 4);
  }
  // m·10^E with E < 1e6, or e…e(that) — at most `maxE` leading e's; null if more would be needed
  function eChain(v, dp = 3, maxE = 3) {
    let x = v, es = 0;
    while (x.gte(1e6) && es <= maxE) { x = x.log10(); es++; }
    if (es > maxE) return null;
    const ex = x.toNumber(), E = Math.floor(ex);
    let m = floorFix(Math.pow(10, ex - E), dp), E2 = E;
    if (+m >= 10) { m = (1).toFixed(dp); E2 += 1; }
    return 'e'.repeat(es - 1) + m + 'e' + commas(E2);
  }
  const LETTER = (k) => (k >= 1 && k <= 22 ? String.fromCharCode(68 + k) : null); // E = 10↑, F = 10↑↑, … Z = 10↑²²
  function levelForm(k, h, style) {
    h = num(h);
    const L = LETTER(k);
    if (style === 'mantissa' && L && k >= 2 && h.lt(1e6)) {
      // aFn = 10↑↑(n + log10 a): the format-metanum convention
      const x = snap(h.toNumber());
      let n = Math.floor(x), m = floorFix(Math.pow(10, x - n), 4);
      if (+m >= 10) { n += 1; m = '1.0000'; }
      return m + L + commas(n);
    }
    if ((style === 'letter' || style === 'mantissa') && L && k >= 2) return L + fmtHeight(h);
    return k === 1 ? '10^' + fmtHeight(h) : k === 2 ? '10↑↑' + fmtHeight(h) : '10↑' + SUP(k) + ' ' + fmtHeight(h);
  }
  // BEAF entries [c0, c1+1, c2+1, …] ⇔ ordinal ω²·c2 + ω·c1 + c0 (metanum: BEAF(10, y, …ent) = 10{α}y)
  // Height y is solved on metanum's own continuous ordinal hyperoperation (BEAF itself is stepwise in y).
  // metanum's own inverses for the levels that have one (exact and ~1 ms); others are solved by bisection
  const ORD_INV = { '1,1': 'inv_expande', '2,1': 'inv_multiexpande', '3,1': 'inv_powerexpande', '0,2': 'inv_aperioexpande', '1,2': 'inv_explode',
    '2,2': 'inv_multiexplode', '0,3': 'inv_aperioexplode', '1,3': 'inv_detonate', '0,4': 'inv_aperiodetonate', '0,0,1': 'inv_aperionate' };
  const ordHMemo = new Map();
  function ordinalHeight(v, ent, x0) {
    const cf = [ent[0], ...ent.slice(1).map((e) => e - 1)];
    const key = cf.join(',') + '|' + JSON.stringify(v.toJSON());
    if (ordHMemo.has(key)) return ordHMemo.get(key);
    const f = (y) => M._hyperopFromOrdinal(10, y, cf);
    let res = x0;
    const inv = ORD_INV[cf.join(',')];
    const yi = inv ? safe(() => v[inv](10).toNumber()) : null;
    if (yi !== null && isFinite(yi) && yi >= x0 - 1.5 && yi <= x0 + 2.5) res = yi;
    else {
      let lo = Math.max(1, Math.floor(x0) - 1), hi = x0 + 2;
      if (safe(() => f(lo).lte(v) && f(hi).gte(v))) {
        // width 3 / 2^16 ≈ 5e-5, then snap up to the next 4th decimal if that still fits
        for (let i = 0; i < 16; i++) { const mid = (lo + hi) / 2; if (f(mid).lte(v)) lo = mid; else hi = mid; }
        const up = Math.ceil(lo * 1e4) / 1e4;
        res = safe(() => f(up).lte(v)) ? up : lo;
      }
    }
    if (ordHMemo.size > 500) ordHMemo.clear();
    ordHMemo.set(key, res);
    return res;
  }
  // limit levels have no valid BEAF form with a 0 entry: use the diagonal α[y] (ω·k → ω·(k−1)+y, ω² → ω·y, …)
  function beafDisplay(ent, y) {
    let c = [ent[0], ...ent.slice(1).map((e) => e - 1)];
    while (c[0] === 0 && c.some((e, i) => i > 0 && e > 0)) {
      const i = c.findIndex((e, j) => j > 0 && e > 0);
      c[i] -= 1;
      c[i - 1] = y;
    }
    const entries = [c[0], ...c.slice(1).map((e) => e + 1)];
    while (entries.length > 1 && entries[entries.length - 1] === 1) entries.pop();
    const show = (e) => (Number.isInteger(e) ? String(e) : fmtHeight(e));
    return '{10, ' + fmtHeight(y) + ', ' + entries.map(show).join(', ') + '}';
  }
  // 20+ arrows: metanum's fractional heights are unreliable there (non-monotone), so read the integer height only
  function intArrowHeight(v, k) {
    const f = (n) => M.arrow(10, k, n);
    if (f(2).gt(v)) return { n: 1, exact: false };
    let lo = 2, hi = 4;
    while (f(hi).lte(v) && hi < 2 ** 50) { lo = hi; hi *= 2; }
    while (hi - lo > 1) { const mid = Math.floor((lo + hi) / 2); if (f(mid).lte(v)) lo = mid; else hi = mid; }
    return { n: lo, exact: f(lo).eq(v) };
  }
  const gdMemo = new Map(), domMemo = new Map();
  function gameDisplay(v, opts = {}) {
    if (typeof opts === 'boolean') opts = { noSuffix: opts };
    v = num(v);
    const key = (opts.style || '') + (opts.noSuffix ? '!' : '') + (opts.maxE || '') + '|' + JSON.stringify(v.toJSON());
    if (gdMemo.has(key)) return gdMemo.get(key);
    const out = gameDisplayRaw(v, opts);
    if (gdMemo.size > 500) gdMemo.clear();
    gdMemo.set(key, out);
    return out;
  }
  function gameDisplayRaw(v, opts) {
    const style = opts.style || 'arrow';
    if (v.lt(0)) return '−' + gameDisplay(v.neg(), opts);
    if (v.lt(1000)) { const x = v.toNumber(); return x === Math.floor(x) ? String(x) : floorFix(x, x < 10 ? 3 : 2).replace(/\.?0+$/, ''); }
    if (v.lt(1e6)) return commas(v.toNumber());
    if (v.lt(1e33) && !opts.noSuffix) {
      const lg = Math.log10(v.toNumber());
      let k = Math.floor(lg / 3), m = v.toNumber() / Math.pow(10, 3 * k);
      if (m >= 1000) { k++; m /= 1000; }
      return mant3(m) + ' ' + SUFFIX[k];
    }
    if (topLevelNum(v) <= 1) { const e = eChain(v, 3, opts.maxE === undefined ? 3 : opts.maxE); if (e) return e; }
    if (topLevelNum(v) <= 2) {
      const h = safe(() => v.slog(10));
      // stay on 10↑↑ while the height itself fits e1.2345e999,999; past that, 10↑³ reads better
      if (h && topLevelNum(h) <= 1 && h.lt('ee6')) return levelForm(2, h, style);
    }
    const dk = JSON.stringify(v.toJSON());
    if (!domMemo.has(dk)) { if (domMemo.size > 500) domMemo.clear(); domMemo.set(dk, safe(() => dominant(v))); }
    const d = domMemo.get(dk); // shared by the three styles: dominant() can take ~0.5 s at ω^ω
    if (d && d.kind === 'finite') return levelForm(d.level, d.x, style);
    if (d && d.kind === 'ordinal') {
      if (d.entries.length === 1) {
        // 20+ finite arrows are stored as rows; only integer heights can be trusted there (see the issue drafts, #5)
        const k = d.entries[0], r = intArrowHeight(v, k);
        const L = LETTER(k), h = commas(r.n) + (r.exact ? '' : '+');
        return (style !== 'arrow' && L ? L + h : '10↑' + SUP(k) + ' ' + h);
      }
      const y = ordinalHeight(v, d.entries, d.x);
      if (d.entries.length <= 6) return beafDisplay(d.entries, y);
      return '10{' + d.levelText + '}' + fmtHeight(y);
    }
    return fmt(v);
  }

  return {
    M, F, MSI, TWO53, num, safe, fmt, roundNice,
    ordText, ordHTML, hereditary, hereditaryInt, sghRead, sghBands, hardyRead, fghChain, fghChainHTML, rebase,
    decode, dominant, notations, topOp, peel, stripTop, fgh, expantaString, psiCubed, PC, PCinv, reducers, discrete, parse, LANDMARKS, LIBS, rowOrdinal,
    SGH: SGHlib, sghEngine, engineToDisp, fixed, parseLetterString, gameDisplay,
  };
});
