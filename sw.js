// Heat City without internet. Online the newest version always comes from the web, the saved copy is only for when there is none.
const KEEP = 'heat-city', LIB = /^https:\/\/(cdnjs\.cloudflare\.com|cdn\.jsdelivr\.net)\//;
addEventListener('install', () => skipWaiting());
addEventListener('activate', e => e.waitUntil(clients.claim()));
addEventListener('fetch', e => {
  const q = e.request, lib = LIB.test(q.url); if (q.method !== 'GET' || !lib && !q.url.startsWith(registration.scope)) return;
  const key = q.mode === 'navigate' ? registration.scope : q.url;
  e.respondWith((async () => {
    const box = await caches.open(KEEP), old = await box.match(key); if (old && lib) return old; // libraries never change, their version is in the address
    const web = (lib ? fetch(q.url, { mode: 'cors', credentials: 'omit' }) : fetch(q)).then(r => { if (r.status === 200) { const c = r.clone(); e.waitUntil(box.put(key, c).catch(() => {})); } return r; });
    if (!old) return web;
    return Promise.race([web.catch(() => old), new Promise(r => setTimeout(r, 8000, old))]); // a very slow web must not stop the game
  })());
});
