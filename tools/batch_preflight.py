"""Prepare a Lane E notice. Operates on local commit objects, never checks out PR code."""
import argparse
from collections import defaultdict
from functools import cache
import json
from pathlib import Path
import re
import subprocess

REPO = "higher-category-formalization/higher-topos-theory"
ROOT = Path(__file__).resolve().parents[1]
DECL = re.compile(
    r"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:public|noncomputable|protected|unsafe|partial)\s+)*"
    r"(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque)\s+"
    r"([\w'.]+[!?]?)"
)


def git(*args, lines=None):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True, input=lines).strip()


def commit(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}")


def stack_order(log, heads):
    """Parents before children. Preserve PRs pointing to the same commit."""
    by_sha = defaultdict(list)
    for p in heads:
        by_sha[p["headRefOid"]].append(p["number"])
    return [n for sha in log for n in sorted(by_sha[sha])]


def names(patch, prefix="+"):
    """Added, single-line declaration headers, keyed by last component."""
    found = defaultdict(set)
    path = None
    for line in patch.splitlines():
        if line.startswith("diff --git "):
            path = None
        elif line.startswith(("+++ b/", "--- a/")):
            path = line[6:]
        elif path and line.startswith(prefix) and (m := DECL.match(line[1:])):
            found[m[1].rsplit(".", 1)[-1]].add(path)
    return found


def diff(base, head):
    return git("diff", "--no-ext-diff", "--no-textconv", "--no-renames", "-U0",
               base, head, "--", "HigherToposTheory/*.lean")


def additions(base, head):
    # Suppress header edits and names already present in this file on main.
    patch = diff(base, head)
    removed = names(patch, "-")
    return {n: paths - removed[n] for n, paths in names(patch).items() if paths - removed[n]}


def compare(batch, other):
    for name in sorted(batch.keys() & other.keys()):
        for a in sorted(batch[name] - other[name]):
            for b in sorted(other[name] - batch[name]):
                yield name, a, b


@cache
def outer_namespace(sha, path):
    """A triage hint only. Nested namespaces and section boundaries can differ."""
    source = git("show", sha + ":" + path)
    m = re.search(r"^namespace\s+([\w.']+)", source, re.MULTILINE)
    return m[1] if m else None


def preview(base, candidate, pulls):
    log = git("rev-list", "--topo-order", "--reverse", candidate, "^" + base).splitlines()
    order = stack_order(log, pulls)
    yield "# Proposed HTT integration · preflight only"
    yield f"\nBook main **{base}** · candidate **{candidate}**"
    if git("merge-base", base, candidate) != base:
        yield "\n**Hold.** Reconcile with main, regenerate the root and repeat verification."
    yield "\nOpen heads in ancestry order (parents first, draft marked D)"
    draft = {p["number"] for p in pulls if p["isDraft"]}
    yield "\n" + (", ".join(f"#{n}" + (" (D)" if n in draft else "") for n in order)
                  or "No matching open heads.")
    yield "\nPlease coordinate changes against these SHAs. A base or head move needs a new notice."
    yield "\n## Possible public name overlaps"
    groups = {True: [], False: []}
    outside = [p for p in pulls if not p["isDraft"] and p["number"] not in order]
    batch = additions(base, candidate)
    hits = 0
    for p in outside:
        for name, left, right in compare(batch, additions(base, p["headRefOid"])):
            ns1 = outer_namespace(candidate, left)
            ns2 = outer_namespace(p["headRefOid"], right)
            groups[ns1 == ns2 or not ns1 or not ns2].append(
                f"| #{p['number']} | `{name}` | `{left}` | `{right}` |")
            hits += 1
    yield f"\nScanned {len(outside)} outside non-drafts. Found {hits} cross-file name pairs relative to main."
    for priority, rows in groups.items():
        heading = "Same or unknown first namespace" if priority else "Different first namespaces"
        yield f"\n### {heading} · {len(rows)}\n"
        yield "| Open non-draft | Name | Candidate file | Other file |"
        yield "|---|---|---|---|"
        yield from rows
    yield ("\nCheck namespaces, comments, private sections, signatures and dependencies by hand. "
           "The scan can miss split headers, same-file edits, generated names and rebased stacks. "
           "Review each included head, any handoff constraints, remaining drafts, "
           "the combined diff and all gates before integration.")
    yield "\n## Exact open heads in the candidate"
    for p in sorted(pulls, key=lambda row: row["number"]):
        if p["number"] in order:
            yield f"- #{p['number']} · " + p["headRefOid"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate")
    args = parser.parse_args()
    if git("rev-parse", "--is-shallow-repository") != "false":
        raise SystemExit("Fetch full history first.")
    base, candidate = commit("origin/main"), commit(args.candidate)
    pulls = json.loads(subprocess.check_output([
        "gh", "pr", "list", "--repo", REPO, "--limit", "1000",
        "--json", "number,isDraft,headRefOid"]))
    if len(pulls) >= 1000 or len({p["number"] for p in pulls}) != len(pulls):
        raise SystemExit("Queue truncated or changed during pagination.")
    heads = [p["headRefOid"] for p in pulls]
    kinds = git("cat-file", "--batch-check=%(objecttype)", lines="\n".join(heads)).splitlines()
    if kinds != ["commit"] * len(heads):
        raise SystemExit("Missing PR commits. Refresh pull refs and retry.")
    report = list(preview(base, candidate, pulls))
    fresh = json.loads(subprocess.check_output([
        "gh", "pr", "list", "--repo", REPO, "--limit", "1000",
        "--json", "number,isDraft,headRefOid"]))
    if sorted(pulls, key=lambda p: p["number"]) != sorted(fresh, key=lambda p: p["number"]):
        raise SystemExit("Queue changed during scan. Update local refs and retry.")
    if git("ls-remote", "origin", "refs/heads/main").split()[0] != base:
        raise SystemExit("Remote main moved. Fetch, rebuild the candidate and rerun.")
    print(*report, sep="\n")


if __name__ == "__main__":
    main()
