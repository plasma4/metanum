// letter-notation.js — letter notation with real arguments, for MetaNum.
// See docs/letter-notation.md.
//
//   E x = 10^x      F x = 10^^x      G x = 10^^^x      …      Z x = 10{22}x
//
// The argument may be any real number: F2.5 = 10^^2.5, evaluated with MetaNum's own fractional-height
// rule 10{k}(n+f) = (10{k-1})^n (10^f). The other direction uses the matching inverses (log10, slog,
// hyper_log), so toLetter and fromLetter undo each other.
//
//   var L = require("./letter-notation.js")(MetaNum);
//   L.fromLetter("F2.5")            // 10^^2.5
//   L.fromLetter("3.162F5")         // mantissa form: F(5 + log10 3.162) = 10^^5.5
//   L.fromLetter("EEF2.5")          // 10^10^(10^^2.5)
//   L.toLetter(MetaNum(10).tetr(5.5))                        // "F5.5"
//   L.toLetter(MetaNum(10).tetr(5.5), { form: "mantissa" })  // "3.1622776601683795F5"
(function (root, factory) {
  if (typeof module === "object" && module.exports) module.exports = factory;
  else root.MetaNumLetters = factory;
})(typeof self !== "undefined" ? self : this, function (MetaNum) {
  "use strict";
  if (!MetaNum) throw new Error("letter-notation: pass the MetaNum constructor");
  var MSI = Number.MAX_SAFE_INTEGER;
  var FIRST = 69, LAST = 90; // "E" … "Z"  →  1 … 22 arrows
  var TEN = function () { return MetaNum(10); };

  function levelOf(ch) {
    var c = ch.charCodeAt(0);
    if (c < FIRST || c > LAST) throw new Error('letter-notation: "' + ch + '" is not one of E…Z');
    return c - FIRST + 1;
  }
  function letterOf(k) { return String.fromCharCode(FIRST + k - 1); }

  // 10{k}h for real h (h may be a number or a MetaNum)
  function up(k, h) {
    h = MetaNum(h);
    if (k === 1) return TEN().pow(h);
    if (k === 2) return TEN().tetr(h);
    return TEN().arrow(k)(h);
  }
  // The h with 10{k}h = x, as a MetaNum. Uses MetaNum's inverse (log10, slog, hyper_log) and checks
  // it against the forward map; where the inverse has no answer (hyper_log returns NaN for some
  // shapes) or does not reproduce x, h is found by bisection on the forward map, which is monotone.
  function down(k, x) {
    x = MetaNum(x);
    var h = k === 1 ? x.log10() : k === 2 ? x.slog(10) : x.hyper_log(10)(k);
    if (!h.isNaN() && h.isFinite() && up(k, h).cmp(x) === 0) return h;
    if (x.gte(up(k, MSI))) return h.isNaN() ? x : h; // argument beyond a double: nothing to refine
    var lo = 0, hi = 1;
    while (up(k, hi).lt(x)) { lo = hi; hi *= 2; }
    for (var i = 0; i < 200; i++) {
      var mid = lo + (hi - lo) / 2;
      if (mid === lo || mid === hi) break;
      if (up(k, mid).lt(x)) lo = mid; else hi = mid;
    }
    return MetaNum(hi); // the smallest double with 10{k}hi >= x
  }

  // ── string → number ──
  // value    := [mantissa] letters argument
  // letters  := ( LETTER [ "^" count ] )+          "EEF", "F^3 ", "E^2 F"
  // argument := number | value                      "2.5", "1e20", "1,000", "F2.5"
  // A "^count" must be followed by a space or another letter, so that "F^3 2" (F three times on 2)
  // cannot be confused with "F^32". A mantissa m in front of the LAST letter means that letter's
  // argument is n + log10(m), so 3.162F5 = F5.5. Letters apply right to left.
  var VALUE = /^(\d+(?:\.\d+)?)?((?:[E-Z](?:\^\d+(?=\s|[E-Z]))?\s*)+)(.*)$/;
  function fromLetter(input) {
    var s = String(input).trim().replace(/(\d),(?=\d)/g, "$1");
    var neg = false;
    if (s[0] === "-") { neg = true; s = s.slice(1).trim(); }
    var v = read(s, input);
    if (v.isNaN()) throw new Error("letter-notation: cannot read " + input);
    return neg ? v.neg() : v;
  }
  function read(s, input) {
    if (isPlain(s)) return plainNumber(s);
    var m = s.match(VALUE);
    if (!m) throw new Error('letter-notation: cannot read "' + s + '"');
    var arg = read(m[3].trim(), input);
    var ops = [];
    m[2].replace(/([E-Z])(?:\^(\d+))?/g, function (_, ch, count) {
      var n = count === undefined ? 1 : parseInt(count, 10);
      if (!(n >= 1) || n > 1e6) throw new Error("letter-notation: bad repeat count in " + input);
      for (var i = 0; i < n; i++) ops.push(levelOf(ch));
      return "";
    });
    if (m[1] !== undefined) {
      var mant = Number(m[1]);
      if (!(mant >= 1 && mant < 10)) throw new Error("letter-notation: mantissa must be in [1, 10): " + input);
      arg = arg.add(Math.log10(mant));
    }
    for (var j = ops.length - 1; j >= 0; j--) arg = up(ops[j], arg);
    return arg;
  }
  // an ordinary number: "12345", "2.5", "1e20", "2.5E3" (here E is the exponent marker, not the letter)
  function isPlain(s) { return /^(?:\d+(?:\.\d+)?(?:[Ee][+-]?\d+)?|Infinity)$/.test(s); }
  function plainNumber(s) {
    if (!isPlain(s)) throw new Error('letter-notation: "' + s + '" is not a number');
    var n = Number(s);
    return isFinite(n) && Math.abs(n) <= MSI ? MetaNum(n) : MetaNum(s);
  }

  // ── number → string ──
  // Picks the lowest letter whose argument is below `maxArgument`. Options:
  //   form        "argument" (default)  F5.5          "mantissa"  3.1622776601683795F5
  //   digits      significant digits of the argument; default: all of them
  //   plainBelow  below this the value is printed as an ordinary number (default 1e10)
  //   maxArgument default 2^53, the largest argument a double holds exactly, so a whole argument such
  //               as G1000000000000000 is printed as it is. For display pass 1e10 (E up to E1e10 = F3,
  //               F up to F1e10 = G3, …).
  // The result reads back (fromLetter) to the same number whenever the argument is a double that
  // 10{k}· maps exactly onto x — always the case for values that were built from a letter form. A
  // value that needs more digits than one double argument can carry (for example 2{4}5, a tower of
  // 65534 exponentials with its own 16-digit top) reads back to the nearest such number instead.
  function toLetter(x, opts) {
    opts = opts || {};
    x = MetaNum(x);
    if (x.isNaN()) return "NaN";
    if (x.sign === -1 || x.sign === -2) return "-" + toLetter(x.neg(), opts);
    if (!x.isFinite()) return "Infinity";
    var plainBelow = opts.plainBelow === undefined ? 1e10 : opts.plainBelow;
    var maxArgument = opts.maxArgument === undefined ? MSI + 1 : opts.maxArgument;
    if (x.lt(plainBelow)) return num(x.toNumber(), opts.digits);
    for (var k = 1; k <= LAST - FIRST + 1; k++) {
      if (x.gte(up(k, maxArgument))) continue; // this letter's argument would be too large
      var h = down(k, x);
      if (h.isNaN()) break;
      {
        var hn = h.toNumber();
        if (opts.form === "mantissa" && hn >= 1) {
          var whole = Math.floor(hn);
          return num(Math.pow(10, hn - whole), opts.digits) + letterOf(k) + whole;
        }
        return letterOf(k) + num(hn, opts.digits);
      }
    }
    return x.toString(); // above Z: MetaNum's own notation
  }
  function num(v, digits) {
    if (digits === undefined) return String(v);
    return String(Number(v.toPrecision(digits)));
  }

  // The letter and argument without formatting: { letter, level, argument } or null above Z.
  function decompose(x, maxArgument) {
    x = MetaNum(x);
    if (maxArgument === undefined) maxArgument = MSI + 1;
    for (var k = 1; k <= LAST - FIRST + 1; k++) {
      if (x.gte(up(k, maxArgument))) continue;
      var h = down(k, x);
      if (h.isNaN()) return null;
      return { letter: letterOf(k), level: k, argument: h.toNumber() };
    }
    return null;
  }

  return { fromLetter: fromLetter, toLetter: toLetter, decompose: decompose, up: up, down: down, MSI: MSI };
});
