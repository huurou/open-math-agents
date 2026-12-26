import "server-only";
import { env } from "cloudflare:workers";
import { mailSettings, runRefusedMail } from "@/lib/accountmail";
import type { RefusedItem } from "@/lib/mailcore";
import { REFUSED_FILES_SQL, refusedBounds, refusedOf, type RefusedPr, type RefusedRow } from "@/lib/refusedcore";

/**
 * "Your file was refused": what each person looked at has refused, for the emails of lib/mailcore.ts runRefused (docs/account-mail.md).
 * Started by the merger's own post of the open pull requests (app/api/pending/route.ts, every 15 minutes), after its answer and outside the minute's
 * cron, as the emails about a long wait: the list is already read there. A run costs one database call when nobody is due or no message may leave;
 * else one question to D1 for everybody together, one call for those with nothing refused, and three calls a message.
 * The queue, the verdicts and the credits are only read.
 *
 * Off unless MAIL_REFUSED is "1", with MAIL_ENABLED and MAIL_ACCEPTED: then nothing is read, asked or sent.
 */
type D1 = { prepare(sql: string): { bind(...v: unknown[]): { all<T>(): Promise<{ results: T[] }> } } };

/** What is refused of these people now (GitHub names in lower case, each with the time nothing before which is told). */
export async function refusedNow(db: D1, prs: readonly RefusedPr[], people: readonly { handle: string; since: string }[], now: number): Promise<Map<string, RefusedItem[]>> {
  const names = [...new Set(people.map((p) => p.handle.toLowerCase()))], b = refusedBounds(people, now);
  const { results } = await db.prepare(REFUSED_FILES_SQL).bind(JSON.stringify(names), b.received, b.since).all<RefusedRow>();
  return refusedOf(prs, results, people, now);
}

/** Never throws; never logs a name, an address or a reason. */
export async function runRefusedNews(prs: readonly RefusedPr[], now = Date.now()): Promise<void> {
  const db = (env as unknown as { SUBMISSIONS?: D1 }).SUBMISSIONS;
  if (!mailSettings().refused || !db) return;
  try {
    const r = await runRefusedMail((people) => refusedNow(db, prs, people, now));
    if (r.looked) console.log({ event: "mail_refused_run", ...r });
  } catch {
    console.error({ event: "mail_error", at: "refused_run" });
  }
}
