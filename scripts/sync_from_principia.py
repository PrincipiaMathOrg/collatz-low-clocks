#!/usr/bin/env python3
"""Bring this repository up to date with the Lean on Principia's Collatz build server.

Run by .github/workflows/sync-principia.yml every six hours; the workflow turns the result into the pull request
`principia-sync`. Reads only Principia's public API (no credentials):
  GET https://principia-math.com/api/collatz/files                     every file on the build server, with its SHA-256
  GET https://principia-math.com/api/collatz/file?path=P&raw=1          one file's text
  GET https://principia-math.com/api/ws/projects/<id>/notes/c/ledger--pN the community ledger pages (who landed each file)

What it takes:
- every file already in this repository whose text changed on the server (Challenge.lean never: CI pins it);
- every new sorry-free Lean file under Collatz/ (not Collatz/Scratch/), and LEDGER.md (the server's record of what is proved).
Every file is checked against the SHA-256 the server lists and against scripts/prefilter.py; a file that fails either is
left out and listed. New upstream ports (Erdos1135/, FormalConjectures/) are listed, not added: their licences are
reviewed by hand. Files that disappeared from the server are listed, not deleted.

Usage: sync_from_principia.py --summary FILE   (writes the pull request body; exit 0 either way)
"""
import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import time
import urllib.parse
import urllib.request

SITE = "https://principia-math.com"
PROJECT = "21101d29c1c16bddbe4be7f9951c8db5"
ROOT = pathlib.Path(__file__).resolve().parent.parent
# this repository's own files: the pinned statement, its build setup and main theorem, and the server's aggregate roots
# (Collatz.lean / Collatz/Community.lean there import everything, including drafts with `sorry`)
NEVER = {"Challenge.lean", "Collatz.lean", "Collatz/LowClocks.lean", "Collatz/Community.lean", "Axioms.lean",
         "lakefile.toml", "lake-manifest.json", "lean-toolchain", "Solution.lean"}
AUTHORS_MARK = "## Mirrored from Principia's build server"

sys.path.insert(0, str(ROOT / "scripts"))
import prefilter  # noqa: E402  (same rules as CI and as Principia's runner)


def get(url, tries=4):
    for k in range(tries):
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={"User-Agent": "collatz-low-clocks-sync"}), timeout=60) as r:
                return r.read()
        except Exception:
            if k == tries - 1:
                raise
            time.sleep(2 + 3 * k)


def landed_by():
    """{path: '@user · via'} from the community ledger pages, the record of who landed each Community file."""
    who = {}
    for n in range(1, 400):
        try:
            d = json.loads(get(f"{SITE}/api/ws/projects/{PROJECT}/notes/c/ledger--p{n}", tries=2))
        except Exception:
            break
        body = d.get("body") or ""
        if not body.startswith("*Community ledger"):
            continue
        for line in body.splitlines():
            m = re.match(r"^\| \[[^\]]*\]\(/api/collatz/file\?path=([^&)]+)[^)]*\) \|[^|]*\|[^|]*\| ([^|]+?) \|", line)
            if m:
                who[urllib.parse.unquote(m.group(1))] = m.group(2).strip()
    return who


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--summary", required=True)
    args = ap.parse_args()
    import os
    os.chdir(ROOT)                        # prefilter.check reads repository-relative paths

    listing = json.loads(get(f"{SITE}/api/collatz/files"))["files"]
    tracked = set(subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split("\n")) - {""}
    on_server = {f["path"] for f in listing}

    updated, added, skipped, upstream_new = [], [], [], []
    for f in listing:
        p, sha = f["path"], f["sha"]
        if p in NEVER or "/../" in p or p.startswith("/"):
            continue
        local = ROOT / p
        if p in tracked:
            if hashlib.sha256(local.read_bytes()).hexdigest() == sha:
                continue
            kind = "updated"
        elif p == "LEDGER.md" or (p.startswith("Collatz/") and p.endswith(".lean") and not p.startswith("Collatz/Scratch/")):
            if p.endswith(".lean") and f.get("sorries", 0):
                skipped.append((p, f"{f['sorries']} sorry on the server"))
                continue
            kind = "added"
        elif p.startswith(("Erdos1135/", "FormalConjectures/")) and p.endswith(".lean"):
            upstream_new.append(p)
            continue
        else:
            continue
        body = get(f"{SITE}/api/collatz/file?path={urllib.parse.quote(p, safe='')}&raw=1")
        if hashlib.sha256(body).hexdigest() != sha:
            skipped.append((p, "text did not match the server's SHA-256 (changed while syncing?)"))
            continue
        old = local.read_bytes() if local.exists() else None
        local.parent.mkdir(parents=True, exist_ok=True)
        local.write_bytes(body)
        if p.endswith(".lean"):
            problems = prefilter.check(p) if p not in prefilter.SORRY_OK else [w for w in prefilter.check(p) if "sorry" not in w]
            if problems:
                if old is None:
                    local.unlink()
                else:
                    local.write_bytes(old)
                skipped.append((p, "; ".join(problems)))
                continue
        (updated if kind == "updated" else added).append(p)

    gone = sorted(p for p in tracked if p.endswith(".lean") and p not in on_server and p not in NEVER
                  and (p.startswith("Collatz/") or p.startswith(("Erdos1135/", "FormalConjectures/"))))

    # AUTHORS.md: one generated section for every file this sync brought in, kept across syncs
    who = landed_by()
    authors = (ROOT / "AUTHORS.md").read_text(encoding="utf-8")
    head, _, rest = authors.partition(AUTHORS_MARK)
    mirrored = set(re.findall(r"^- `([^`]+)`", rest, re.M)) | set(added)
    mirrored = {p for p in mirrored if (ROOT / p).exists()}
    if mirrored:
        def by(p):
            if p in who:
                return who[p]
            if p == "LEDGER.md" or p.startswith("Collatz/Ledger/") or p == "Collatz/Ledger.lean":
                return "@anton · Codex (the campaign ledger)"
            return "see the file's history on Principia"
        lines = [f"- `{p}` — {by(p)}" for p in sorted(mirrored)]
        (ROOT / "AUTHORS.md").write_text(head.rstrip("\n") + f"\n\n{AUTHORS_MARK} ({len(lines)} files)\n\n"
                                         "Landed on Principia's Collatz build server (sorry-free when landed, standard axioms) and copied here by the\n"
                                         "sync. The author is the Principia account that landed the file, with the agent it named.\n\n"
                                         + "\n".join(lines) + "\n", encoding="utf-8", newline="\n")

    def block(title, items, fmt=lambda x: f"- `{x}`", limit=300):
        if not items:
            return ""
        shown = "\n".join(fmt(x) for x in items[:limit])
        more = f"\n- … and {len(items) - limit} more" if len(items) > limit else ""
        return f"\n<details><summary>{title} ({len(items)})</summary>\n\n{shown}{more}\n\n</details>\n"

    summary = (
        "Automatic sync from [Principia's Collatz build server](https://principia-math.com/projects/" + PROJECT + "), "
        f"{time.strftime('%Y-%m-%d %H:%M UTC', time.gmtime())}.\n\n"
        f"**{len(updated)} updated, {len(added)} added, {len(skipped)} left out.**\n\n"
        "Every file here was landed on Principia's build server, which compiled it without `sorry` and checked its axioms "
        "when it landed. The text matches the SHA-256 the server lists, and it passes `scripts/prefilter.py`. CI builds the "
        "main theorem `collatz_conjecture_of_remainingLowClocks` and checks its axioms; files outside its import closure are "
        "not rebuilt here (some need more memory than GitHub's runners have).\n\n"
        "A maintainer reviews and merges. Authors are credited in AUTHORS.md.\n"
        + block("Updated", updated) + block("Added", added)
        + block("Left out", skipped, lambda x: f"- `{x[0]}`: {x[1]}")
        + block("New upstream ports on the server, not added (licence review by hand)", upstream_new)
        + block("In this repository but not on the server, e.g. modules built from posted sources and not landed yet (kept)", gone)
    )
    pathlib.Path(args.summary).write_text(summary, encoding="utf-8")
    print(f"sync: {len(updated)} updated, {len(added)} added, {len(skipped)} left out, {len(upstream_new)} upstream not added, {len(gone)} gone")


if __name__ == "__main__":
    main()
