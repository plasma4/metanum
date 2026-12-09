# Notation viewer

A single-page workbench for MetaNum values: how a value is stored, how the common notations write it,
and what ordinal it is in the fast-growing, Hardy and slow-growing hierarchies.

```bash
node tools/notation-viewer/build.mjs      # → tools/notation-viewer/dist/notation-viewer.html
open tools/notation-viewer/dist/notation-viewer.html
```

The build inlines this repository's `metanum.js` and `format-metanum.js`, the three files in
`../sgh/`, and `src/`. The result is one self-contained HTML file (about 640 KB) that needs no
server. `dist/` is not committed.

- `src/core.js`: parsing, notations, hierarchy readings (no DOM).
- `src/app.js`: the page.
- `src/notes.js`: the notes shown at the bottom.

The page shows the current value first; the landmark ladder at the bottom is filled in one landmark at
a time while the page is idle (it used to be computed in one 2.5-second block at load).

## Tests

```bash
node tools/notation-viewer/test-core.cjs      # core functions, in Node
node tools/notation-viewer/test-ui.mjs        # the bundle against a stub DOM
node tools/notation-viewer/test-browser.mjs   # headless Chromium: every calculator button (several minutes)
```
