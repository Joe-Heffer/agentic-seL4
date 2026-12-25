// node build.mjs narration          write build/narration.json
// node build.mjs sheet <n>          contact sheet: the end of every beat (build/<n>-sheet.png)
// node build.mjs render <n>         render build/out/<n>-<slug>.mp4 with captions
import { createServer } from 'node:http';
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import path from 'node:path';

const root = import.meta.dirname;
const out = path.join(root, 'build');
const FPS = 25;
const [cmd, id] = process.argv.slice(2);
const load = async (n) => (await import(`./episodes/${n}.js`)).default;
const split = (s) => s.match(/[^.?!]+[.?!]+/g).map((x) => x.trim());

if (cmd === 'narration') {
  mkdirSync(out, { recursive: true });
  const eps = [];
  for (const n of [1, 2, 3, 4, 5, 6]) {
    const e = await load(n);
    eps.push({ id: e.id, title: e.title, beats: e.beats.map((b) => split(b.say)) });
  }
  writeFileSync(path.join(out, 'narration.json'), JSON.stringify(eps, null, 1));
  process.exit();
}

const episode = await load(id);
const timing = JSON.parse(readFileSync(path.join(out, `${id}.json`), 'utf8'));
const types = { '.html': 'text/html', '.js': 'text/javascript', '.json': 'application/json', '.woff2': 'font/woff2' };
const server = createServer((req, res) => {
  const file = path.join(root, path.normalize(new URL(req.url, 'http://x').pathname));
  try {
    const body = readFileSync(file);
    res.writeHead(200, { 'content-type': types[path.extname(file)] ?? 'application/octet-stream' }).end(body);
  } catch { res.writeHead(404).end(); }
}).listen(0, '127.0.0.1');
await once(server, 'listening');

const { chromium } = createRequire(import.meta.url)('playwright');
const browser = await chromium.launch();
async function openStage(width) {
  const page = await browser.newPage({ viewport: { width, height: (width * 9) / 16 } });
  page.on('pageerror', (e) => { console.error(String(e)); process.exit(1); });
  await page.goto(`http://127.0.0.1:${server.address().port}/stage.html`);
  await page.evaluate(async ([n, timing]) => {
    const { build } = await import('./engine.js');
    const ep = (await import(`./episodes/${n}.js`)).default;
    window.scene = build(document.getElementById('stage'), ep, timing);
    await document.fonts.load('700 40px Gabarito');
  }, [id, timing]);
  return page;
}

if (cmd === 'sheet') {
  const page = await openStage(960);
  const shots = [];
  for (const b of timing.beats) {
    for (const t of [(b.sentences[0].start + b.end) / 2, b.end - 0.15]) {
      await page.evaluate((x) => window.scene.seek(x), t);
      shots.push((await page.screenshot({ type: 'jpeg', quality: 85 })).toString('base64'));
    }
  }
  const sheet = await browser.newPage({ viewport: { width: 1940, height: 600 } });
  await sheet.setContent(`<body style="margin:0;display:grid;grid-template-columns:repeat(4,480px);gap:5px;background:#fff">${shots.map((s) => `<img width=480 src="data:image/jpeg;base64,${s}">`).join('')}`);
  await sheet.screenshot({ path: path.join(out, `${id}-sheet.png`), fullPage: true });
} else {
  mkdirSync(path.join(out, 'out'), { recursive: true });
  const name = path.join(out, 'out', `${id}-${episode.slug}`);
  const stamp = (s) => new Date(s * 1000).toISOString().slice(11, 23);
  const cues = timing.beats.flatMap((b) => b.sentences).flatMap((s) => {
    // Break long sentences into captions of at most about 80 characters.
    const parts = [''];
    const limit = s.text.length / Math.ceil(s.text.length / 80) + 6;
    for (const w of s.text.split(' ')) {
      if (parts.at(-1) && parts.at(-1).length + w.length > limit) parts.push('');
      parts[parts.length - 1] = `${parts.at(-1)} ${w}`.trim();
    }
    // A caption starts with its first word, if words are timed.
    let k = 0;
    const starts = parts.map((p) => {
      const mark = s.marks?.find(([at]) => at >= k);
      const t = mark ? mark[1] : s.start + ((s.end - s.start) * k) / s.text.length;
      k += p.length + 1;
      return t;
    });
    return parts.map((p, i) => [starts[i], starts[i + 1] ?? s.end, p]);
  });
  writeFileSync(`${name}.vtt`, `WEBVTT\n\n${cues.map(([a, b, s]) => `${stamp(a)} --> ${stamp(b)}\n${s}\n`).join('\n')}`);
  // Optional music (build/music.mp3): quiet, quieter still under the voice, faded at both ends.
  const music = path.join(out, 'music.mp3');
  const voice = 'loudnorm=I=-16:TP=-1.5,aresample=48000';
  const mix = existsSync(music)
    ? ['-stream_loop', '-1', '-i', music, '-filter_complex', `[1:a]${voice},asplit[v][key];
      [3:a]aresample=48000,loudnorm=I=-29,aresample=48000,atrim=0:${timing.length},afade=in:d=1,afade=out:st=${timing.length - 2.5}:d=2.5[m];
      [m][key]sidechaincompress=threshold=0.03:ratio=3:attack=80:release=600[low];
      [v][low]amix=inputs=2:duration=longest:normalize=0,alimiter=limit=0.8:level=false[a]`, '-map', '[a]']
    : ['-map', '1:a', '-af', voice];
  const ff = spawn('ffmpeg', ['-y', '-loglevel', 'error', '-f', 'image2pipe', '-c:v', 'mjpeg', '-framerate', FPS, '-i', '-',
    '-i', path.join(out, `${id}.wav`), '-i', `${name}.vtt`, ...mix, '-map', '0:v', '-map', '2:s',
    '-vf', 'scale=1920:1080:out_color_matrix=bt709:out_range=tv,format=yuv420p', '-colorspace', 'bt709', '-color_primaries', 'bt709', '-color_trc', 'bt709',
    '-c:v', 'libx264', '-preset', 'medium', '-crf', '20', '-tune', 'animation',
    '-ar', '48000', '-c:a', 'aac', '-b:a', '128k', '-c:s', 'mov_text', '-metadata:s:s:0', 'language=eng',
    '-metadata', `title=${episode.title}`, '-movflags', '+faststart', `${name}.mp4`], { stdio: ['pipe', 'inherit', 'inherit'] });
  const page = await openStage(1920);
  const frames = Math.ceil(timing.length * FPS);
  for (let f = 0; f < frames; f++) {
    await page.evaluate((x) => window.scene.seek(x), f / FPS);
    if (!ff.stdin.write(await page.screenshot({ type: 'jpeg', quality: 95 }))) await once(ff.stdin, 'drain');
  }
  ff.stdin.end();
  const [code] = await once(ff, 'close');
  console.log(`${name}.mp4`, code === 0 ? 'done' : `ffmpeg failed (${code})`);
  process.exitCode = code;
}
await browser.close();
server.close();
