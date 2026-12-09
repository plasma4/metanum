// node tools/notation-viewer/build.mjs → dist/notation-viewer.html (single self-contained file; inlines ../../metanum.js and ../sgh/*.js)
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const here = dirname(fileURLToPath(import.meta.url));
const read = (p) => readFileSync(join(here, p), 'utf8');
let html = read('src/index.html');
html = html.replace(/\/\*INLINE:([^*]+)\*\//g, (_, p) => {
  const body = read(p.trim());
  // keep inlined scripts from closing the <script> tag early
  return p.endsWith('.js') ? body.replace(/<\/script/gi, '<\\/script') : body;
});
mkdirSync(join(here, 'dist'), { recursive: true });
const out = join(here, 'dist', 'notation-viewer.html');
writeFileSync(out, html);
console.log('wrote', out, (html.length / 1024).toFixed(0) + ' KB');
