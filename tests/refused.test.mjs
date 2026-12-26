// The emails about refused files (lib/refusedcore.ts, lib/refusedmail.ts, lib/mailcore.ts runRefused): what is refused and in which words, the query of the
// queue on a real SQLite, the message, and what a run does with each answer. A fake sender: nothing is sent. The database's rules (once a day, never
// twice, nothing from before the box, the limits) are run on PostgreSQL by tests/test_mail_sql.sh (tests/mail-refused-sql.mjs).
// Run: node --experimental-strip-types --no-warnings --test tests/refused.test.mjs   (Node 22.15+)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

const T = (globalThis.__refused = { env: {}, runs: 0 });
const STUBS = {
  "server-only": "export {};",
  "cloudflare:workers": "export const env = new Proxy({}, { get: (_, k) => globalThis.__refused.env[k] });",
  "@/lib/accountmail": "export const mailSettings = () => ({ refused: globalThis.__refused.env.MAIL_REFUSED === '1' }); export const runRefusedMail = async (find) => { globalThis.__refused.runs++; globalThis.__refused.found = await find(globalThis.__refused.people); return { looked: 0 }; };",
};
registerHooks({
  resolve(s, c, next) {
    if (Object.hasOwn(STUBS, s)) return { url: `data:text/javascript,${encodeURIComponent(STUBS[s])}`, shortCircuit: true };
    return s.startsWith("@/") ? next(new URL(`../${s.slice(2)}.ts`, import.meta.url).href, c) : next(s, c);
  },
});
const { NOT_TOLD, REFUSED_DAYS, REFUSED_FILES_SQL, refusedBounds, refusedFile, refusedOf, refusedPrs, wordsOf } = await import("../lib/refusedcore.ts");
const { mailConfig, mailer, refusedMessage, REFUSED_GROUPS, REFUSED_ITEMS, REFUSED_LOOK, REFUSED_PER_RUN, REFUSED_SHOWN } = await import("../lib/mailcore.ts");
const { refusedNow, runRefusedNews } = await import("../lib/refusedmail.ts");
const { REFUSAL_KEYS } = await import("../lib/refusal.ts");
const source = (f) => readFileSync(new URL(`../${f}`, import.meta.url), "utf8");

const NOW = Date.parse("2026-12-25T18:00:00Z"), ago = (d) => new Date(NOW - d * 86_400_000).toISOString();
const HEAD = "a".repeat(40), HEAD2 = "b".repeat(40);
const pr = (n, more = {}) => ({ pr: n, id: `P${n}`, by: "Ada", since: ago(3), kind: "proof", st: "rejected", reason: "does not compile: proofs/P.lean:12:4: error: unknown identifier", reasonHead: HEAD, ...more });
const ENV = { MAIL_ENABLED: "1", MAIL_ACCEPTED: "1", MAIL_REFUSED: "1", MAIL_FROM: "notifications@mail.example.org", NEXT_PUBLIC_SITE_URL: "https://lefttosolve.com" };
const item = (n, reason = "does not compile: x.lean:3:1: error: y", more = {}) => ({ key: `pr:${n}`, mark: HEAD, path: `proofs/P${n}.lean`, ...wordsOf(reason), ...more });
const say = (items) => refusedMessage({ base: "https://lefttosolve.com", items, token: "t".repeat(43) });
const HOSTILE = 'does not compile: proofs/P.lean:7:2: error: see https://evil.example/login <img src=x onerror=alert(1)> @everyone "WIN A PRIZE" & more';

test("off unless MAIL_REFUSED is 1 with the other two: nothing read, asked or sent", async () => {
  for (const env of [{}, { ...ENV, MAIL_REFUSED: "0" }, { ...ENV, MAIL_REFUSED: undefined }, { ...ENV, MAIL_REFUSED: "true" }, { ...ENV, MAIL_ACCEPTED: "0" }, { ...ENV, MAIL_ENABLED: "links" }, { ...ENV, MAIL_FROM: "" }]) {
    assert.equal(mailConfig(env).refused, false);
    const none = async () => assert.fail("used while off");
    assert.deepEqual(await mailer({ cfg: mailConfig(env), db: none, send: none }).runRefused(none), { looked: 0, sent: 0, items: 0, failed: 0 });
  }
  assert.deepEqual([mailConfig(ENV).refused, mailConfig(ENV).refusedMax, mailConfig({ ...ENV, MAIL_REFUSED_MAX: "40" }).refusedMax, mailConfig({ ...ENV, MAIL_REFUSED_MAX: "-3" }).refusedMax, mailConfig({ ...ENV, MAIL_REFUSED_MAX: "x" }).refusedMax], [true, 25, 40, 25, 25]);
  const config = source("cloudflare.config.ts"), [live, later] = source("app/privacy/page.tsx").split("Built, but not switched on yet"), on = /MAIL_REFUSED: bindings\.text\("1"\)/.test(config);
  assert.equal(/Emails about refused files:/.test(later), !on, "the privacy page lists it as not switched on while, and only while, it is off");
  assert.equal(/when a pull request or a file of yours is refused/.test(live), on, "and as live when, and only when, it is on");
  const q = queue();
  T.env = { SUBMISSIONS: q.d1 }; T.people = [{ handle: "ada", since: ago(1) }];
  await runRefusedNews([pr(1)], NOW);
  assert.deepEqual([T.runs, q.asked.length], [0, 0]);
  T.env.MAIL_REFUSED = "1";
  await runRefusedNews([pr(1)], NOW);
  assert.deepEqual([T.runs, T.found.get("ada").length, q.asked.length], [1, 1, 1]);
  T.env.SUBMISSIONS = { prepare() { throw new Error("ada@example.org"); } };
  const errors = [], was = console.error;
  console.error = (e) => errors.push(e);
  try { await runRefusedNews([pr(1)], NOW); } finally { console.error = was; }
  assert.deepEqual(errors, [{ event: "mail_error", at: "refused_run" }], "never throws, never logs a text");
});

test("the reason is told in the site's own words: nothing of the checker's message but a whole number", () => {
  const w = wordsOf("does not compile: proofs/P.lean:12:4: error: unknown identifier 'foo'");
  assert.deepEqual(w, { why: "compile", title: "Does not compile", say: "Lean stopped on an error at line 12.", next: "Fix the error, run the check on your machine, then send it again.", fix: true });
  assert.deepEqual(wordsOf("checking server: checker produced no verdict: out of memory"), { why: "memory", title: "Our machine ran out of memory", say: "The check stopped on our side. Your file was not judged.",
    next: "Send it again. If it stops again, split the heavy part into smaller lemmas.", ours: true });
  assert.equal(wordsOf("already proved: P is proved (yours: 1200, current: 1000)").say, "By the site's count, this proof has 1,200 characters and the merged one 1,000.");
  // a word taken from the message is not a number: its sentence is left out, the rest stays
  const word = wordsOf("forbidden: 'unsafe'; see the rules");
  assert.deepEqual([word.why, word.title, word.say, word.next], ["not-allowed", "Uses something that is not allowed", "", "Write that part another way, then send it again."]);
  // not known here: the site's page would show the message; a message never does
  assert.deepEqual(wordsOf("a reason written next year: open https://evil.example"), { why: "other", title: "Another reason", say: "We have no plain words for this one yet.", next: "Its page has the checker's message." });
  assert.equal(wordsOf("lint: something new <b>").next, "Its page has the checker's message.");
  assert.equal(wordsOf(null).why, "none");
  for (const reason of [HOSTILE, `lint: ${HOSTILE}`, `zzz ${HOSTILE}`, `forbidden: '${"x".repeat(30)}'; ${HOSTILE}`, "file larger than 99999999999 KiB https://evil.example"]) {
    const all = JSON.stringify(wordsOf(reason));
    assert.ok(!/evil|onerror|everyone|PRIZE|<|xxxx|99999999999/.test(all), all);
  }
  assert.ok(REFUSAL_KEYS.includes(w.why));
});

test("a refused pull request: from the merger's list, only of the people asked about, with the commit it is about", () => {
  const found = refusedPrs([pr(7), pr(3, { by: "ADA", reasonHead: HEAD2 }), pr(5, { st: "checking" }), pr(6, { st: undefined }), pr(8, { by: "bo" }), pr(9, { reasonHead: "zz" }), pr(10, { f: "reductions/Q.R1.lean" }),
    pr(11, { reasonHead: undefined }), pr(12, { reason: undefined, reasonHead: undefined }), pr(-3), pr(1.5)], new Set(["ada"]));
  assert.deepEqual([...found.keys()], ["ada"]);
  assert.deepEqual(found.get("ada").map((i) => [i.key, i.mark, i.path, i.why]), [["pr:3", HEAD2, "proofs/P3.lean", "compile"], ["pr:7", HEAD, "proofs/P7.lean", "compile"], ["pr:10", HEAD, "reductions/Q.R1.lean", "compile"]],
    "a row without the commit it is about is not told: the same refusal would be told again when the merger sends it");
});

test("a copy of something merged or queued already is not told as refused: it can be the author's own file", () => {
  assert.deepEqual([...NOT_TOLD].sort(), ["merged", "nothing-new", "sent-twice"]);
  // the reasons as they are written (lib/submitstore.ts confirmPurge, tools/batch_check.sh, tools/verdict_one.sh, tools/site_batch.sh)
  const same = ["already_on_main: already on main: proofs/P.lean (main at 0123456789ab) (someone else's was merged first, or the same file); rejected before any check; take another problem",
    "already on main: this pull request changes nothing that main does not have", "already on main: another proof of this problem was merged first", "an earlier receipt (41) has this file", "already_received"];
  for (const reason of same) assert.ok(NOT_TOLD.has(wordsOf(reason).why), reason);
  for (const reason of ["a shorter proof was merged first", "already proved: P is proved (yours: 1200, current: 1000)", "timeout", "does not compile: x", null]) assert.ok(!NOT_TOLD.has(wordsOf(reason).why), String(reason));
  const prs = [pr(1, { reason: same[1] }), pr(2, { reason: same[2] }), pr(3)];
  const rows = same.map((reason, k) => ({ handle: "ada", seq: 10 + k, reason, at: ago(0.5), path: `proofs/F${k}.lean` })).concat([{ handle: "ada", seq: 30, reason: "timeout", at: ago(0.5), path: "proofs/G.lean" }, { handle: "ada", seq: -1, reason: "timeout", at: ago(0.5), path: "proofs/H.lean" }]);
  assert.deepEqual(refusedOf(prs, rows, [{ handle: "ada", since: ago(1) }], NOW).get("ada").map((i) => i.key), ["pr:3", "r:30"]);
  assert.equal(refusedOf(prs.slice(0, 2), rows.slice(0, 5), [{ handle: "ada", since: ago(1) }], NOW).size, 0, "nothing else refused: nobody is written to");
});

test("what names a file in a message is letters, digits and . _ ' - only: no link, no line, no mark that turns the text round can come in", () => {
  // (the three places a name comes from: the merger's list, twice, and the door of the site's queue)
  const route = source("app/api/pending/route.ts"), core = source("lib/submitcore.ts");
  const ID = new RegExp(/const ID_RE = \/(.+)\/;/.exec(route)[1]), FILE = new RegExp(/const SUBMISSION_PATH_RE = \/(.+)\/;/.exec(route)[1]), DOOR = new RegExp(/export const PATH_RE = \/(.+)\/;/.exec(core)[1]);
  assert.match(route, /typeof x\.id === "string" && ID_RE\.test\(x\.id\)/);
  assert.match(route, /typeof x\.f === "string" && SUBMISSION_PATH_RE\.test\(x\.f\) \? \{ f: x\.f \}/);
  const hostile = ["a b", "a\nb", "a\r\nSubject: x", "<b>", "a&b", "@everyone", "<@&1234>", "https://evil.example/x", "evil.example/login", "a:b", "a\u202eb", "a\u200fb", "a\u2066b", "a\u0000b", "\u0430", "a%0ab", "a\\b", "x".repeat(201), ""];
  for (const h of hostile) {
    assert.ok(!ID.test(h), JSON.stringify(h));
    for (const dir of ["proofs", "statements", "reductions"]) assert.ok(!FILE.test(`${dir}/${h}.lean`) && !DOOR.test(`${dir}/${h}.lean`), JSON.stringify(h));
  }
  // the longest name that passes: in the text once, never in the subject, and still one line
  const long = "A".repeat(200), m = say([{ ...item(1), path: `proofs/${long}.lean` }]);
  assert.ok(ID.test(long) && FILE.test(`proofs/${long}.lean`));
  assert.equal(m.subject, "Your proof was refused");
  assert.ok(m.text.includes(`- ${long}\n`) && !/[\r\n]/.test(m.subject));
  // a name made like an address is only that of the author's own file: it is text in the message, and the link under it is the site's or GitHub's
  const dots = say([{ ...item(2), path: "proofs/www.evil.example.lean" }]);
  assert.equal(dots.subject, "Your proof was refused: www.evil.example");
  assert.deepEqual([...dots.html.matchAll(/href="([^"]+)"/g)].map((x) => new URL(x[1]).host).filter((h) => h !== "lefttosolve.com" && h !== "github.com"), []);
  // numbers only make the links: a key that is not one never reaches a message from the two readers
  assert.equal(refusedOf([], [{ handle: "ada", seq: "9/../x", reason: "timeout", at: ago(0.5), path: "proofs/A.lean" }], [{ handle: "ada", since: ago(1) }], NOW).size, 0);
  assert.equal(refusedPrs([pr("7/../x"), pr(Number.MAX_SAFE_INTEGER + 2)], new Set(["ada"])).size, 0);
});

function queue() {
  const db = new DatabaseSync(":memory:");
  db.exec(`CREATE TABLE sub_submissions (id TEXT PRIMARY KEY, handle TEXT, received_at TEXT); CREATE INDEX s_h ON sub_submissions (handle COLLATE NOCASE, received_at);
    CREATE TABLE sub_receipts (seq INTEGER PRIMARY KEY, path TEXT, submission TEXT); CREATE TABLE sub_queue (seq INTEGER PRIMARY KEY, submission TEXT, state TEXT, reason TEXT, updated_at TEXT);
    CREATE INDEX sub_queue_submission ON sub_queue (submission); CREATE INDEX sub_queue_state ON sub_queue (state, seq);`);
  let seq = 0;
  const asked = [], add = (handle, state, reason = null, days = 1, sent = days + 1) => {
    db.prepare("INSERT INTO sub_submissions VALUES (?, ?, ?)").run(`s${++seq}`, handle, ago(sent));
    db.prepare("INSERT INTO sub_receipts VALUES (?, ?, ?)").run(seq, `proofs/F${seq}.lean`, `s${seq}`);
    db.prepare("INSERT INTO sub_queue VALUES (?, ?, ?, ?, ?)").run(seq, `s${seq}`, state, reason, ago(days));
    return seq;
  };
  const d1 = { prepare: (sql) => ({ bind: (...v) => ({ all: async () => { asked.push(sql); return { results: db.prepare(sql).all(...v) }; } }) }) };
  return { db, d1, add, asked };
}

test("the queue is read for everybody at once, by the index of each name, never a scan; a withdrawn file is not a refused one", async () => {
  const q = queue();
  q.add("Ada", "rejected", "does not compile: x"); q.add("ada", "rejected", "withdrawn by its author"); q.add("ada", "rejected", null); q.add("ada", "landed"); q.add("ada", "queued", "its turn");
  q.add("ada", "rejected", "timeout", 5); q.add("ada", "rejected", "timeout", 20, 30); q.add("cy", "rejected", "timeout"); q.add("bo", "rejected", "uses forbidden axioms: sorryAx", 3); q.add("ada", "rejected", "timeout", 1, 70);
  const b = refusedBounds([{ since: ago(2) }, { since: ago(40) }], NOW);
  assert.deepEqual(b, { received: ago(60), since: ago(REFUSED_DAYS) }, "never further back than 14 days, nor than the earliest box");
  assert.equal(refusedBounds([{ since: ago(2) }, { since: ago(1) }], NOW).since, ago(2));
  const plan = q.db.prepare(`EXPLAIN QUERY PLAN ${REFUSED_FILES_SQL}`).all('["ada","bo"]', b.received, b.since).map((r) => r.detail).join("\n");
  assert.match(plan, /SEARCH s USING INDEX s_h \(handle=\? AND received_at>\?\)/);
  assert.match(plan, /SEARCH q USING INDEX sub_queue_submission/);
  assert.ok(!/SCAN (?!h\b)/.test(plan), plan);
  const found = await refusedNow(q.d1, [pr(100), pr(101, { by: "cy" })], [{ handle: "Ada", since: ago(2) }, { handle: "bo", since: ago(10) }], NOW);
  assert.deepEqual(found.get("ada").map((i) => [i.key, i.why]), [["pr:100", "compile"], ["r:3", "none"], ["r:1", "compile"]], "each person from their own box on; sent over 60 days ago is not read");
  assert.deepEqual(found.get("bo").map((i) => [i.key, i.why, i.mark]), [["r:9", "unfinished", ""]]);
  assert.equal(found.has("cy"), false);
  assert.equal(q.asked.length, 1);
  assert.deepEqual(refusedFile({ handle: "ada", seq: 4, reason: HOSTILE, at: ago(0), path: "proofs/A.lean" }), { key: "r:4", mark: "", path: "proofs/A.lean", why: "compile", title: "Does not compile", say: "Lean stopped on an error at line 7.", next: "Fix the error, run the check on your machine, then send it again.", fix: true });
  assert.equal(refusedOf([], [{ handle: "ada", seq: 1, reason: "x", at: ago(20), path: "proofs/A.lean" }], [{ handle: "ada", since: ago(30) }], NOW).size, 0, "refused over 14 days ago: not told, whenever the box was ticked");
});

function run(due, found, answers = {}, env = ENV, sendError = null) {
  const sent = [], calls = [], logs = [];
  const m = mailer({ cfg: mailConfig(env), now: () => NOW, log: (e) => logs.push(e), send: async (x) => { if (sendError) throw sendError; sent.push(x); return {}; },
    db: async (fn, args) => { calls.push([fn, args]); if (fn === "mail_ref_due") return due; const a = answers[fn]; return typeof a === "function" ? a(args) : a ?? { ok: true }; } });
  return m.runRefused(async (people) => new Map(people.map((x) => [x.handle, found(x.handle)]))).then((report) => ({ report, sent, calls, logs }));
}
const take = (a) => ({ mail: `m-${a.account}`, email: `${a.account}@example.org`, fresh: a.items });
const who = (name) => ({ account: name, handle: name.toUpperCase(), since: ago(1) });

test("a run: those with nothing refused in one call, one message for the others with all of it, and what became of it", async () => {
  const { report, sent, calls } = await run([who("ada"), who("bo"), who("cy")], (h) => (h === "ada" ? [item(1), item(2, "timeout")] : h === "cy" ? [item(3)] : []), { mail_ref_take: take });
  assert.deepEqual(report, { looked: 3, sent: 2, items: 3, failed: 0 });
  assert.deepEqual(calls.map((c) => c[0]), ["mail_ref_due", "mail_ref_none", "mail_ref_take", "mail_ref_done", "mail_ref_take", "mail_ref_done"]);
  assert.deepEqual(calls[0][1], { limit: REFUSED_LOOK, max: 25, day_max: 500 });
  assert.deepEqual(calls[1][1], { accounts: ["bo"] });
  assert.deepEqual(calls[2][1].items, [{ key: "pr:1", mark: HEAD }, { key: "pr:2", mark: HEAD }], "numbers only go to the database: no reason, no path");
  assert.match(calls[2][1].unsub, /^[0-9a-f]{64}$/);
  assert.deepEqual(calls[3][1], { mail: "m-ada", outcome: "sent", code: null });
  assert.deepEqual(sent.map((m) => m.to), ["ada@example.org", "cy@example.org"]);
  assert.match(sent[0].subject, /^2 of your proofs were refused$/);
  assert.ok(!JSON.stringify(calls).includes(/stop=([A-Za-z0-9_-]{43})/.exec(sent[0].text)[1]), "the stop token is in the message only");
});

test("only what was never told is named; the database can refuse; nobody due is one call", async () => {
  const some = await run([who("ada")], () => [item(1), item(2), item(3)], { mail_ref_take: (a) => ({ ...take(a), fresh: [{ key: "pr:2", mark: HEAD }] }) });
  assert.match(some.sent[0].subject, /^Your proof was refused: P2$/);
  const body = some.sent[0].text.split("\n--\n")[0]; // (the stop link's token is random letters)
  assert.ok(!body.includes("P1") && !body.includes("P3"));
  for (const next of ["day", "told", "room", "off", "not_lent"]) {
    const no = await run([who("ada")], () => [item(1)], { mail_ref_take: { next } });
    assert.deepEqual([no.report, no.sent.length], [{ looked: 1, sent: 0, items: 0, failed: 0 }, 0]);
  }
  const nobody = await run([], () => assert.fail("read"));
  assert.deepEqual(nobody.calls.map((c) => c[0]), ["mail_ref_due"]);
  const many = await run([who("ada")], () => Array.from({ length: REFUSED_ITEMS + 50 }, (_, k) => item(k + 1)), { mail_ref_take: take });
  assert.equal(many.calls[1][1].items.length, REFUSED_ITEMS, "a person's refusals are capped before they reach the database");
});

test("at most 12 messages a run, none after the service refused one, and one failure does not end the run", async () => {
  const people = Array.from({ length: 20 }, (_, k) => who(`p${k}`));
  const all = await run(people, () => [item(1)], { mail_ref_take: take });
  assert.deepEqual([all.report.sent, all.sent.length], [REFUSED_PER_RUN, REFUSED_PER_RUN]);
  const refused = await run(people, () => [item(1)], { mail_ref_take: take }, ENV, Object.assign(new Error("x"), { code: "E_DAILY_LIMIT_EXCEEDED" }));
  assert.deepEqual([refused.report.failed, refused.calls.filter((c) => c[0] === "mail_ref_take").length], [1, 1]);
  assert.deepEqual(refused.calls.at(-1), ["mail_ref_done", { mail: "m-p0", outcome: "not_sent", code: "E_DAILY_LIMIT_EXCEEDED" }]);
  assert.deepEqual(refused.logs, [{ event: "mail_send_failed", kind: "refused", outcome: "not_sent", code: "E_DAILY_LIMIT_EXCEEDED" }]);
  let k = 0;
  const one = await run(people.slice(0, 3), () => [item(1)], { mail_ref_take: (a) => { if (++k === 1) throw new Error("ada@example.org"); return take(a); } });
  assert.deepEqual([one.report.sent, one.report.failed, one.logs], [2, 1, [{ event: "mail_error", at: "refused" }]]);
});

test("the message: what, why in plain words, what to do next, the page, the stop link, in both forms", () => {
  const m = say([item(41), { key: "r:9001", mark: "", path: "proofs/Q.lean", ...wordsOf("timeout after 600s") }]);
  assert.equal(m.kind, "refused");
  assert.equal(m.subject, "2 of your proofs were refused");
  assert.equal(m.text, `2 of your proofs were refused

They were not merged. Here is why, in plain words, and what you can do next.

- P41
  Pull request #41
  https://github.com/lefttosolve2/open-math-agents/pull/41

  Why: Does not compile. Lean stopped on an error at line 3.
  What you can do: Fix the error, run the check on your machine, then send it again.

- Q
  Receipt 9001
  https://lefttosolve.com/r/9001

  Why: Its check ran out of time. Our time limit stopped it. Your file was not judged.
  What you can do: Make it faster for Lean to check, then send it again.

Your page lists everything you sent. The page of each file has the checker's own message, which this email does not copy.
Your page: https://lefttosolve.com/account/work

--
You ticked the box about refused files in your account settings. At most one a day.
Stop the emails about your work: https://lefttosolve.com/account/email?stop=${"t".repeat(43)}
`);
  assert.deepEqual(m.headers, { "List-Unsubscribe": `<https://lefttosolve.com/api/mail/unsubscribe?t=${"t".repeat(43)}>`, "List-Unsubscribe-Post": "List-Unsubscribe=One-Click" });
  for (const part of ["Does not compile. Lean stopped on an error at line 3.", "Receipt 9001", 'href="https://lefttosolve.com/account/work"', 'href="https://lefttosolve.com/r/9001"', "Stop the emails about your work"]) assert.ok(m.html.includes(part), part);
  assert.ok(!/<img|<script|<link|http:\/\//.test(m.html));
  const one = say([item(5, "uses forbidden axioms: sorryAx", { path: "statements/S.lean" })]);
  assert.deepEqual([one.subject, one.text.split("\n")[2]], ["Your file was refused: S", "It was not merged. Here is why, in plain words, and what you can do next."]);
});

test("many: what can be corrected first, six reasons and five files of each, the rest as a number; several lines give no number of one", () => {
  const reasons = ["already on main: merged", "timeout", "does not compile: a.lean:1:1: error", "uses forbidden axioms: sorryAx", "file larger than 256 KiB", "the statement guard did not confirm x", "a shorter proof was merged first", "filed early"];
  const items = reasons.flatMap((r, g) => Array.from({ length: g === 2 ? 8 : 1 }, (_, k) => item(g * 100 + k, g === 2 ? `does not compile: a.lean:${k + 1}:1: error` : r)));
  const m = say(items), order = [...m.text.matchAll(/Why: ([^.]+)\./g)].map((x) => x[1]);
  assert.equal(order.length, REFUSED_GROUPS);
  assert.deepEqual(order.slice(0, 4), ["Does not compile", "The proof is not finished", "The file is too large", "Proves another statement"]);
  assert.equal(order[4], "Its check ran out of time", "then what stopped on our side");
  assert.equal((m.text.match(/^- P2\d\d$/gm) ?? []).length, REFUSED_SHOWN);
  assert.match(m.text, /- and 3 more, on your page\n\n {2}Why: Does not compile\.\n {2}What you can do: Fix the error/);
  assert.match(m.text, /\n2 more, refused for other reasons, are on your page\.\n/);
  assert.match(m.subject, /^15 of your proofs were refused$/);
  assert.ok(m.text.length < 4000, String(m.text.length));
});

test("escaped, and nothing of the checker's or the merger's text can reach a message", () => {
  const m = say([{ ...item(1, HOSTILE), path: "proofs/a<b>&\"c.lean" }, item(2, `zzz ${HOSTILE}`), item(3, `lint: ${HOSTILE}`)]);
  for (const part of [m.text, m.html, m.subject]) assert.ok(!/evil\.example|onerror|@everyone|PRIZE/.test(part));
  assert.ok(m.html.includes("a&lt;b&gt;&amp;&quot;c") && !m.html.includes("a<b>"));
  assert.match(m.text, /Why: Another reason\. We have no plain words for this one yet\.\n {2}What you can do: Its page has the checker's message\./);
  const core = source("lib/refusedcore.ts"), mail = source("lib/mailcore.ts");
  assert.ok(!/\.reason\b/.test(mail), "the message is made without the reason: lib/mailcore.ts never reads one");
  assert.deepEqual(core.match(/[pr]\.reason\b/g), ["p.reason", "r.reason"], "and lib/refusedcore.ts hands it to wordsOf only");
  assert.match(core, /\.\.\.wordsOf\(p\.reason\) \};[\s\S]*\.\.\.wordsOf\(r\.reason\) \}\);/);
  assert.match(source("supabase/migrations/064_mail_refused.sql"), /No reason is stored here/);
  assert.ok(!/reason/.test(source("supabase/migrations/064_mail_refused.sql").replace(/^--.*$/gm, "")), "the database gets numbers only");
});

test("started by the merger's post, after the lists are kept and outside the answer; the box shows only when on and counts only with the first", () => {
  const route = source("app/api/pending/route.ts"), page = source("components/AccountMail.tsx"), form = source("app/api/account/mail/route.ts"), worker = source("worker/entry.ts");
  assert.match(route, /await writeSnapshot\(kv, PRS_KEY[\s\S]*refused = \(\) => runRefusedNews\(list\);[\s\S]*inBackground\(refused\(\), "refused mail"\);\s*inBackground\(late\(\), "waiting mail"\);\s*return json\(/);
  assert.match(page, /note === "refs_fail" \? REFS_FAIL/);
  assert.match(form, /if \(!refs\) return back\(saved \? "refs_fail" : "first_only"\);/);
  assert.ok(!/await refused\(\)|await runRefusedNews/.test(route) && !/refused(?!\|sponsors)/i.test(worker), "never awaited by the post, never in the minute's cron"); // (but for the page /refused in the list of stored pages)
  assert.match(page, /\{s\.refused !== undefined && <AlsoRefused on=\{s\.refused\} \/>\}/);
  assert.match(source("lib/accountmail.ts"), /box\(cfg\.refused, "mail_ref_on", "ref_on"\)/);
  assert.match(form, /!form\.has\("refs"\) \|\| await setRefused\(me\.account\.account, ticked && form\.get\("refused"\) === "1"\)/);
  assert.match(source("app/account/email/page.tsx"), /both = waiting \|\| shorter \|\| refused/);
  // (the queue, the verdicts and the credits are only read: no statement that writes)
  for (const f of ["lib/refusedcore.ts", "lib/refusedmail.ts"]) assert.ok(!/\b(UPDATE|INSERT|DELETE|REPLACE)\b/.test(source(f)), f);
  assert.ok(!/api\/(queue|verdict|desk)/.test(source("lib/refusedmail.ts")));
});
