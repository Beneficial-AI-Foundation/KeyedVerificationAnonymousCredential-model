#!/usr/bin/env python3
"""Apply the issue operations of docs/ISSUE_CLOSURE_PLAN.md with the gh CLI.

The script prints every operation and changes nothing unless it runs with
--apply. Each operation checks the current state first, so a second run
skips what the first one did. Comments carry a hidden marker for that check.

The script leaves out what the plan assigns to people. Those are the
decisions of Phase 4, the owners of #101, #223, #224 and #280, the Part A
entries and the #283 PR. It prints them at the end.

Usage
    python3 scripts/issue_closure.py            # dry run
    python3 scripts/issue_closure.py --apply    # perform the operations
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys

REPO = "Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model"
PLAN = "docs/ISSUE_CLOSURE_PLAN.md"

APPLY = False


def gh(*args: str, input_json: dict | None = None) -> str:
    """Run gh and return its standard output."""
    cmd = ["gh", *args]
    data = json.dumps(input_json) if input_json is not None else None
    if input_json is not None:
        cmd += ["--input", "-"]
    res = subprocess.run(cmd, input=data, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"{' '.join(cmd)}\n{res.stderr.strip()}")
    return res.stdout


def api(path: str, method: str = "GET", body: dict | None = None) -> object:
    out = gh("api", "-X", method, f"repos/{REPO}/{path}", input_json=body)
    return json.loads(out) if out.strip() else None


def issue(n: int) -> dict:
    return api(f"issues/{n}")


def parent_of(n: int) -> int | None:
    try:
        return api(f"issues/{n}/parent")["number"]
    except RuntimeError:
        return None


def marker(key: str) -> str:
    return f"<!-- issue-closure-plan:{key} -->"


def has_comment(n: int, key: str) -> bool:
    out = gh("api", "--paginate", f"repos/{REPO}/issues/{n}/comments",
             "--jq", ".[].body")
    return marker(key) in out


def act(msg: str) -> bool:
    """Print the operation and say whether to perform it."""
    print(("APPLY  " if APPLY else "DRY    ") + msg)
    return APPLY


def skip(msg: str) -> None:
    print("SKIP   " + msg)


def comment(n: int, key: str, text: str) -> None:
    if has_comment(n, key):
        skip(f"#{n} already has comment {key}")
        return
    if act(f"comment on #{n} ({key})"):
        api(f"issues/{n}/comments", "POST",
            {"body": f"{text}\n\nFrom `{PLAN}`.\n{marker(key)}"})


def close(n: int, key: str, text: str, reason: str = "completed") -> None:
    if issue(n)["state"] == "closed":
        skip(f"#{n} is already closed")
        return
    comment(n, key, text)
    if act(f"close #{n} as {reason}"):
        api(f"issues/{n}", "PATCH", {"state": "closed", "state_reason": reason})


def reopen(n: int, key: str, text: str) -> None:
    if issue(n)["state"] == "open":
        skip(f"#{n} is already open")
    elif act(f"reopen #{n}"):
        api(f"issues/{n}", "PATCH", {"state": "open"})
    comment(n, key, text)


def link(parent: int, child: int | None) -> None:
    """Make child a sub-issue of parent, moving it from any other parent."""
    if child is None:
        skip(f"sub-issue of #{parent} not created yet")
        return
    cur = parent_of(child)
    if cur == parent:
        skip(f"#{child} is already a sub-issue of #{parent}")
        return
    move = f", moving it from #{cur}" if cur else ""
    if act(f"link #{child} as a sub-issue of #{parent}{move}"):
        api(f"issues/{parent}/sub_issues", "POST",
            {"sub_issue_id": issue(child)["id"], "replace_parent": cur is not None})


def create(title: str, body: str) -> int | None:
    """Open an issue unless one with the same title exists, and return its number."""
    out = gh("issue", "list", "-R", REPO, "--state", "all", "--limit", "1000",
             "--json", "number,title,state")
    for it in json.loads(out):
        if it["title"] == title:
            if it["state"] != "OPEN":
                raise RuntimeError(f"#{it['number']} has the title {title!r} "
                                   "but is closed. Stop for review.")
            skip(f"issue #{it['number']} already has the title {title!r}")
            return it["number"]
    if not act(f"open issue {title!r}"):
        return None
    created = api("issues", "POST", {"title": title, "body": f"{body}\n\nFrom `{PLAN}`."})
    print(f"       opened #{created['number']}")
    return created["number"]


def ref(n: int | None, placeholder: str) -> str:
    return f"#{n}" if n else placeholder


# Phase 1. Close now, with evidence. Every text below quotes the plan.

def phase1() -> None:
    print("\n## Phase 1")
    close(6, "p1-6",
          "`Construction.lean`, `Credential.lean` and `CredentialCorrectness.lean` "
          "exist. `μCMZCredential_correctRO` has no `sorry`. The issue reopened "
          "only for #163, and #163 is closed.")

    proofs = create(
        "Proofs of omufDLReductionU, omufDLReductionEta, omuf_claim_5_12, "
        "omuf_claim_5_13 and agm_omuf_le",
        "`omufDLReductionU`, `omufDLReductionEta`, `omuf_claim_5_12`, "
        "`omuf_claim_5_13` and `agm_omuf_le` in `Statements.lean` still use "
        "`sorry`. This issue tracks their proofs. It follows #182 and cites #251.")

    link(184, 205)
    close(182, "p1-182",
          "`Statements.lean` states Claims 5.12 to 5.14, `agm_omuf_le_n1` and "
          "`agm_omuf_le`. Its sub-issue #205, the lifting lemma, moved under #184. "
          f"{ref(proofs, 'The new proof issue')} tracks the proofs of "
          "`omufDLReductionU`, `omufDLReductionEta`, `omuf_claim_5_12`, "
          "`omuf_claim_5_13` and `agm_omuf_le`.")
    close(251, "p1-251",
          "Rows A1.4, A1.7 and A1.8 of Part A of `FINDINGS_AND_LESSONS.md` record "
          "it. Row A1.8 records the extraction step of Claim 5.12, row A1.4 that "
          "of Claim 5.13 and row A1.7 that of Claim 5.14. "
          f"{ref(proofs, 'The new proof issue')} tracks the proofs.")


# Phase 2. Replace issues that no longer match the code.

def phase2() -> None:
    print("\n## Phase 2")
    comment(280, "p2-280",
            "This issue takes the keygen task of #116 and the Verify and Help "
            "steps of #108. #108 closed on 15 December, and `SignCoupling.lean` "
            "defers those couplings. It becomes a sub-issue of #80.")
    link(80, 280)
    close(116, "p2-116",
          "Superseded by #280. Issues #110 to #116 each ask for a file that does "
          "not exist on main.", reason="not_planned")

    sz = create(
        "redFull_szBit_le, the adaptive Schwartz–Zippel bound 3/p",
        "Two `sorry`s remain for Lemma 5.4 in `AGMReduction/SecurityN1.lean`. "
        "This issue tracks `redFull_szBit_le` (line 190), the adaptive "
        "Schwartz–Zippel bound 3/p. It supersedes #110 to #115. The paper's "
        "Lemma 5.4 statement stays as it is. Only the tracking changes.")
    link(80, sz)
    for n in range(110, 116):
        close(n, f"p2-{n}",
              f"Superseded by {ref(sz, 'the new Schwartz–Zippel issue')}. Issues "
              "#110 to #116 each ask for a file that does not exist on main.",
              reason="not_planned")


# Phase 4. The two dispositions that need no decision.

def phase4() -> None:
    print("\n## Phase 4")
    comment(148, "p4-148",
            "#291 states Theorem 5.8 over a group family indexed by λ. What "
            "remains is a shared group family and the per-λ forms of Lemma 5.4 "
            "and Theorem 5.1.")
    comment(240, "p4-240",
            "The done condition is that the findings report records the "
            "classification of the extractors and of the efficiency parameters. "
            "Entry A6.6 says that only the comments of the issue hold it. #281 "
            "closed the coin gap of the UF-CMVA forgers.")


# Phase 5. Keep open with a done condition.

def phase5() -> None:
    print("\n## Phase 5")
    reopen(175, "p5-175",
           "The proof of Lemma 5.5, `agm_ufcmva_le_explicit`, still uses `sorry`, "
           "and #175 closed with the statement. Reopened as a sub-issue of #8 "
           "for that proof.")
    link(8, 175)

    link(11, 179)
    link(11, 180)
    thm52 = create(
        "Proof of Theorem 5.2",
        "This issue tracks the proof of Theorem 5.2 under #11. It starts after "
        "#179 and #180 close. Issue #11 closes when that proof has no `sorry`.")
    link(11, thm52)

    comment(205, "p5-205",
            "This issue also takes the proof of `omufAdvRO_lift` in "
            "`OracleCarrier.lean`, which still uses `sorry`. Its issue #183 is "
            "closed.")


LEFT_TO_PEOPLE = [
    "Phase 4. Decide #3, #43, #55 with #103, and #17.",
    "Phase 4. Open the #283 PR, Correct findings report attribution, sources and lessons.",
    "Phase 5. Assign owners to #101, #223, #224 and #280.",
    "Part A. Add the rows for #272 (D1) and #282 (D2) to the findings report.",
]


def main() -> int:
    global APPLY
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--apply", action="store_true", help="perform the operations")
    APPLY = p.parse_args().apply
    phase1()
    phase2()
    phase4()
    phase5()
    print("\n## Left to people")
    for line in LEFT_TO_PEOPLE:
        print("       " + line)
    return 0


if __name__ == "__main__":
    sys.exit(main())
