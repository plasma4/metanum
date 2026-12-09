// node test_letter.js — tests for letter-notation.js (same PASS/FAIL/GATE format as test_mixed.js)
"use strict";
var MetaNum = require("./metanum.js");
var L = require("./letter-notation.js")(MetaNum);
var fail = 0, pass = 0;
function check(label, ok, detail) {
  if (ok) pass++; else fail++;
  if (!ok) console.log("FAIL | " + label + (detail ? " | " + detail : ""));
  else if (process.argv.indexOf("--verbose") !== -1) console.log("PASS | " + label);
}
function show(x) { return JSON.stringify(x.array).slice(0, 80); }
// same structure, bottom mantissa within tol
function close(a, b, tol) {
  if (a.cmp(b) === 0) return true;
  if (a.layer !== b.layer || a.array.length !== b.array.length) return false;
  for (var i = 0; i < a.array.length; i++) {
    if (a.array[i].length !== b.array[i].length) return false;
    for (var j = 0; j < a.array[i].length; j++) {
      var u = a.array[i][j], v = b.array[i][j];
      if (i === 0 && j === 0) { if (Math.abs(u - v) > tol * Math.max(1, Math.abs(u))) return false; }
      else if (u !== v) return false;
    }
  }
  return true;
}

// fractional arguments mean the library's own fractional heights
[["F2.5", MetaNum(10).tetr(2.5)], ["F5.5", MetaNum(10).tetr(5.5)], ["G4.5", MetaNum(10).arrow(3)(4.5)], ["H3.25", MetaNum(10).arrow(4)(3.25)],
  ["Z2.5", MetaNum(10).arrow(22)(2.5)], ["E100", MetaNum("1e100")], ["EEF2.5", MetaNum(10).tetr(4.5)], ["E^2 F 2.5", MetaNum(10).tetr(4.5)],
  ["F^3 2", MetaNum(10).tetr(MetaNum(10).tetr(MetaNum(10).tetr(2)))], ["F1,000", MetaNum(10).tetr(1000)], ["2.5E3", MetaNum(2500)],
  ["1e20", MetaNum(1e20)], ["12345", MetaNum(12345)], ["-F2.5", MetaNum(10).tetr(2.5).neg()]].forEach(function (c) {
  var v = L.fromLetter(c[0]);
  check('fromLetter("' + c[0] + '")', v.cmp(c[1]) === 0, show(v) + " vs " + show(c[1]));
});
// mantissa form: m F n = F(n + log10 m)
check('fromLetter("3.1622776601683795F5") = 10^^5.5', close(L.fromLetter("3.1622776601683795F5"), MetaNum(10).tetr(5.5), 1e-12));
check('fromLetter("1F5") = 10^^5', L.fromLetter("1F5").cmp(MetaNum(10).tetr(5)) === 0);
// ambiguous or malformed input is refused, never read as 0
["F^32", "F", "2.5F", "Aa5", "12F5", "junk", ""].forEach(function (s) {
  var threw = false;
  try { L.fromLetter(s); } catch (e) { threw = true; }
  check('fromLetter("' + s + '") throws', threw);
});
// toLetter picks the lowest letter whose argument is below 1e10
[[MetaNum("1e100"), "E100"], [MetaNum(10).tetr(5.5), "F5.5"], [MetaNum(10).arrow(3)(4.5), "G4.5"], [MetaNum(12345), "12345"],
  [MetaNum(10).tetr(1000), "F1000"], [MetaNum(10).arrow(4)(3.25), "H3.25"]].forEach(function (c) {
  check("toLetter → " + c[1], L.toLetter(c[0]) === c[1], L.toLetter(c[0]));
});
check("toLetter mantissa form", L.toLetter(MetaNum(10).tetr(5.5), { form: "mantissa", digits: 5 }) === "3.1623F5", L.toLetter(MetaNum(10).tetr(5.5), { form: "mantissa", digits: 5 }));
check("toLetter digits", L.toLetter(MetaNum(10).tetr(5.123456789), { digits: 4 }) === "F5.123", L.toLetter(MetaNum(10).tetr(5.123456789), { digits: 4 }));
check("decompose", JSON.stringify(L.decompose(MetaNum(10).arrow(3)(4.5))) === '{"letter":"G","level":3,"argument":4.5}', JSON.stringify(L.decompose(MetaNum(10).arrow(3)(4.5))));
// round trip: toLetter then fromLetter returns the value, at every letter and across the letter boundaries
var exact = 0, total = 0;
for (var k = 1; k <= 22; k++) {
  [1.0001, 1.5, 2, 2.25, 3.999, 5.5, 9.99, 10, 77.7, 12345.678, 999999999.5].forEach(function (h) {
    var v = L.up(k, h), s = L.toLetter(v), back = L.fromLetter(s);
    total++;
    if (back.cmp(v) === 0) exact++;
    check("round trip 10{" + k + "}" + h + ' via "' + s + '"', close(back, v, 1e-9), show(v) + " vs " + show(back));
  });
}
[MetaNum("ee1e20"), MetaNum(10).tetr(1e20), MetaNum(10).tetr(MetaNum(10).tetr(2.5)), MetaNum(10).arrow(3)(1e15), MetaNum(10).arrow(5)(MetaNum("1e100")),
  MetaNum(3).tetr(7.5), MetaNum(2).arrow(4)(5), MetaNum(7).pow(MetaNum(7).pow(7.5))].forEach(function (v, i) {
  var s = L.toLetter(v), back = L.fromLetter(s);
  // these need more digits than one double argument carries: same structure, nearest mantissa
  check("round trip mixed #" + i + ' via "' + s + '"', close(back, v, 1e-5), show(v) + " vs " + show(back));
});
// display rule: arguments stay below 1e10
check("toLetter maxArgument 1e10", /^G2\.3251/.test(L.toLetter(MetaNum(10).tetr(1e20), { maxArgument: 1e10 })), L.toLetter(MetaNum(10).tetr(1e20), { maxArgument: 1e10 }));
check("toLetter default keeps whole arguments", L.toLetter(MetaNum(10).arrow(3)(1e15)) === "G1000000000000000", L.toLetter(MetaNum(10).arrow(3)(1e15)));
// order is preserved by the argument within a letter
var prev = null, ordered = true;
for (var a = 1.05; a < 9; a += 0.37) { var cur = L.fromLetter("G" + a); if (prev && cur.lt(prev)) ordered = false; prev = cur; }
check("G<a> increases with a", ordered);
console.log("round trips exact: " + exact + "/" + total);
console.log("GATE | PASS=" + pass + " FAIL=" + fail + " => exit code " + (fail ? 1 : 0));
process.exitCode = fail ? 1 : 0;
