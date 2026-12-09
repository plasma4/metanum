# Letter notation with real arguments (`letter-notation.js`)

A small add-on, separate from `metanum.js`, that reads and writes the single-letter notation
with any real argument:

```
E x = 10^x     F x = 10^^x     G x = 10^^^x     H x = 10{4}x     …     Z x = 10{22}x
```

`MetaNum("F5.5")` does not mean `10^^5.5` (it parses to a different value between F5 and F6), and
`format()` output such as `3.162F5` does not parse back to the number it was printed from. This
file gives both directions one meaning, built only on public MetaNum calls.

```js
var MetaNum = require("./metanum.js");
var L = require("./letter-notation.js")(MetaNum);   // browser: MetaNumLetters(MetaNum)

L.fromLetter("F2.5");        // 10^^2.5 = 10^10^(10^0.5)
L.fromLetter("3.162F5");     // mantissa form: F(5 + log10 3.162), about 10^^5.5
L.fromLetter("EEF2.5");      // letters apply right to left: 10^10^(10^^2.5) = 10^^4.5
L.fromLetter("F^3 2");       // F three times on 2

L.toLetter(MetaNum(10).tetr(5.5));                                    // "F5.5"
L.toLetter(MetaNum(10).tetr(5.5), { form: "mantissa", digits: 5 });   // "3.1623F5"
L.toLetter(MetaNum(10).tetr(1e20), { maxArgument: 1e10 });            // "G2.3251640030478242"
L.decompose(MetaNum(10).arrow(3)(4.5));                               // { letter: "G", level: 3, argument: 4.5 }
```

## How it works

**Reading.** A fractional argument uses MetaNum's own fractional-height rule,
`10{k}(n+f) = (10{k-1})^n (10^f)`: `fromLetter("G2.5")` is `MetaNum(10).arrow(3)(2.5)`. Nothing new
is defined. A mantissa `m` in `[1, 10)` in front of the last letter adds `log10(m)` to its
argument, which is the same rule read the other way (`10^f = m`).

**Writing.** `toLetter(x)` needs the argument `h` with `10{k}h = x`. That is the inverse of the
forward map: `log10` for E, `slog` for F, `hyper_log(10)(k)` above. The answer is checked against
the forward map. Where the library's inverse has no answer or does not reproduce `x`, `h` is found
by bisection on the forward map, which is monotone. The letter is the lowest one whose argument
is below `maxArgument`.

## Round trip

`fromLetter(toLetter(x))` is `x` whenever one double argument can carry the value, which
includes every value built from a letter form (241 of 242 on the test grid across E…Z are exact;
the last differs in the 15th digit of the bottom mantissa). A value that holds more digits than one
double — `2{4}5` is a tower of 65,534 exponentials with its own 16-digit top — reads back to the
nearest value with the same structure. For exact storage use `toJSON()` / `fromJSON()`.

## Limits

- Letters E to Z only (1 to 22 arrows). Above Z, `toLetter` returns MetaNum's own `toString()`,
  and `fromLetter` throws: `Aa`, `!` and the other multi-letter forms have their own rules.
- Base 10 only. A value built on another base is written by its base-10 letter and argument.
- Malformed or ambiguous input (`"F^32"`, `"junk"`, `""`) throws instead of returning 0.
- Accuracy is that of the library's fractional heights. `arrow(k)(h)` with a fractional `h` is
  only reliable up to 30 arrows in 2.2.1; this file stops at 22.

## Tests

```bash
node test_letter.js
```
