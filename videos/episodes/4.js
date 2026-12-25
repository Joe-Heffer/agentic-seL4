import { C } from '../engine.js';
import { closing, opening, title } from './common.js';

let bars, clean, room, agent, secret, key, link, webKey, mailKey, web, mail, lWeb, lMail;

export default {
  id: 4, slug: 'you-cannot-unread-a-secret', title: title(4),
  beats: [
    opening(4),
    {
      say: 'Suppose the agent needs to read a password to do its job. Later, you take away its key to the password file.',
      draw(S, b) {
        room = S.room(960, 570, 560, 560, 'Agent').in(b.t);
        agent = S.agent(960, 660, 120).in(b.t + 0.1);
        secret = S.page(330, 570, 230, 290, { secret: true }).in(b.at('a password'));
        key = S.key(960, 440, { scale: 0.75 }).in(b.at('a password') + 0.2);
        link = S.arrow(660, 570, 475, 570, { color: C.agent, width: 14 }).in(b.at('to do'));
        agent.to({ lx: -1 }, b.at('a password'));
        [key, link].forEach((i) => i.out(b.at('take away')));
      },
    },
    {
      say: 'That is too late. The password is already in the agent’s memory. Taking back a key does not erase what was read.',
      draw(S, b) {
        const copy = S.page(330, 570, 230, 290, { secret: true });
        copy.fade(b.at('already'), 0.1).to({ x: 1110, y: 450, s: 0.55 }, b.at('already'), 0.8);
        const dots = [[1025, 545, 13], [1058, 515, 18]].map(([x, y, r]) => S.add(x, y, `<circle r="${r}" fill="${C.soft}"/>`).in(b.at('already') + 0.8));
        dots.forEach((i) => i.out(b.end));
        copy.out(b.end);
        agent.to({ lx: 0.6, ly: -1 }, b.at('already') + 0.6).to({ lx: 0, ly: 0 }, b.end);
        S.head('Too late', b.t);
      },
    },
    {
      say: 'So the monitor tracks what the agent may have seen. Think of a secret as dye. As soon as the agent is allowed to read one, it is marked with that colour. The mark is called a taint.',
      draw(S, b) {
        const drip = S.arrow(475, 570, 800, 640, { color: C.secret, width: 22 }).in(b.at('As soon'));
        agent.to({ dye: 1 }, b.at('is marked'), 1.6);
        S.head('Taint', b.at('called'));
        drip.out(b.end);
      },
    },
    {
      say: 'Every way out has a clearance, which says what colours it accepts. The open internet accepts none. So the moment the agent is tainted, the monitor cuts off its keys to the web and to email.',
      draw(S, b) {
        S.head('Clearance', b.at('clearance'));
        web = S.globe(1580, 390, 95).in(b.t);
        mail = S.envelope(1580, 740, { s: 1.4 }).in(b.t + 0.1);
        lWeb = S.arrow(1260, 480, 1455, 410, { width: 14 }).in(b.t + 0.2);
        lMail = S.arrow(1260, 660, 1440, 725, { width: 14 }).in(b.t + 0.3);
        webKey = S.key(840, 440, { scale: 0.6 }).in(b.t + 0.2);
        mailKey = S.key(1080, 440, { scale: 0.6 }).in(b.t + 0.3);
        S.text(1580, 545, 'accepts no secrets', 40).fade(b.at('accepts none'));
        S.text(1580, 870, 'accepts no secrets', 40).fade(b.at('accepts none'));
        secret.out(b.at('So the') - 0.3);
        S.monitor(330, 560, 1.2).in(b.at('the monitor')).to({ lx: 1 }, b.at('cuts off') - 0.4);
        S.arrow(500, 520, 740, 455, { color: C.monitor, width: 14 }).in(b.at('cuts off') - 0.3);
        [webKey, mailKey].forEach((k) => k.shake(b.at('cuts off') - 0.3).out(b.at('cuts off') + 0.3));
        [lWeb, lMail].forEach((l) => l.out(b.at('cuts off') + 0.3));
        S.cross(1355, 445).in(b.at('to the web'));
        S.cross(1355, 695).in(b.at('to email'));
        agent.to({ lx: 1 }, b.at('cuts off'));
      },
    },
    {
      say: 'A taint never washes out. Even if the agent persuades the supervisor to ask for the web again, the monitor says no.',
      draw(S, b) {
        S.clear(b.t);
        S.head('Taint never washes out', b.t + 0.2);
        const a = S.agent(330, 560, 130).in(b.t + 0.2);
        a.to({ dye: 1 }, 0, 0.01).to({ evil: 1, lx: 1 }, b.at('persuades'));
        S.supervisor(900, 560, 1.3).in(b.at('Even if')).to({ lx: 1 }, b.at('to ask'));
        S.arrow(490, 560, 715, 560, { color: C.secret, width: 14 }).in(b.at('persuades'));
        const m = S.monitor(1540, 540, 1.4).in(b.at('Even if'));
        S.arrow(1095, 560, 1345, 560, { width: 14 }).in(b.at('to ask'));
        S.bubble(1540, 290, 'No.', { w: 220, size: 60, tail: 'mid' }).in(b.at('says no'));
        m.to({ lx: -1 }, b.at('to ask')).shake(b.at('says no'));
        S.text(330, 760, 'Agent', 46).fade(b.t + 0.3);
        S.text(900, 760, 'Supervisor', 46).fade(b.at('Even if'));
        S.text(1540, 760, 'Monitor', 46).fade(b.at('Even if'));
      },
    },
    {
      say: 'Some work still has to get out, such as a report with the passwords removed. A tainted agent can send it through one place, the sanitiser. That is a trusted filter which checks what leaves.',
      draw(S, b) {
        S.clear(b.t);
        const a = S.agent(300, 580, 125).in(b.t + 0.2);
        a.to({ dye: 1 }, 0, 0.01).to({ lx: 1 }, b.at('one place'));
        S.room(960, 580, 420, 480, 'Sanitiser', { fill: C.monitor, size: 52 }).in(b.at('one place'));
        bars = S.add(960, 610, [-120, -60, 0, 60, 120].map((x) => `<path d="M${x} -120V120" stroke="${C.ink}" stroke-width="12" stroke-linecap="round"/>`).join(''));
        S.globe(1620, 580, 115).in(b.at('get out'));
        const t = b.at('trusted filter');
        const dirty = S.page(300, 580, 170, 210, { secret: true });
        dirty.fade(t - 0.6, 0.1).to({ x: 940 }, t - 0.6, 1).to({ o: 0 }, t + 0.5, 0.2);
        clean = S.page(960, 580, 170, 210);
        clean.to({ o: 1 }, t + 0.5, 0.2).to({ x: 1380 }, t + 0.7, 1);
        S.svg.append(bars.g);
        bars.in(b.at('one place') + 0.1);
        S.head('The sanitiser', b.at('the sanitiser'));
      },
    },
    {
      say: 'The filter is only as good as its rules. If it misses a secret, the secret gets out. The test suite includes a case where that happens, so the limit stays visible.',
      draw(S, b) {
        const t = b.at('If it misses');
        clean.to({ x: 1620, s: 0.2, o: 0 }, b.t);
        const leak = S.page(300, 580, 170, 210, { secret: true });
        S.svg.append(bars.g);
        leak.fade(t, 0.1).to({ x: 960 }, t, 0.9).to({ x: 1380 }, t + 0.9, 0.9);
        S.head('A known limit', b.at('The test suite'));
        closing(S, b.end + 0.1, 4);
      },
    },
  ],
};
