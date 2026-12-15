# Plan for closing the open issues

Repository Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model, `origin/main` at 83f3a00, 43 open issues. The plan sorts them into six phases. Each closure carries a comment that cites the Lean declaration, the merged PR or the findings row that delivers it.

## Phase 1. Stop new drift

Add a pull request template with a required `Closes #N` or `Part of #N` line. A new required workflow checks that line. It has no path filter and runs on the `opened`, `edited` and `synchronize` events of a pull request. The existing Docs CI cannot host the check, since its `paths` filter skips some PRs. Of the last 40 merged PRs, 33 closed no issue.

## Phase 2. Close now, with evidence

| Issue | Evidence for the closing comment |
| --- | --- |
| #6 | `Construction.lean`, `Credential.lean` and `CredentialCorrectness.lean` exist. `μCMZCredential_correctRO` has no `sorry`. The issue reopened only for #163, and #163 is closed. |
| #109 | `RedFull.lean` defines `redFull`. The lemma `redFull_badBit_of_winBit_of_not_recBit` in `SecurityN1.lean` proves that a win without extraction sets the bad bit. |
| #182 | `Statements.lean` states Claims 5.12 to 5.14, `agm_omuf_le_n1` and `agm_omuf_le`. Its open sub‑issue #205, the lifting lemma, moves under #184 before the closure. |
| #251 | Rows A1.4, A1.7 and A1.8 of Part A of `FINDINGS_AND_LESSONS.md` record it. Row A1.8 records the extraction step of Claim 5.12, row A1.4 that of Claim 5.13 and row A1.7 that of Claim 5.14. |
| #217 | Part A records candidates 16, 17 and 19 to 22. Item A5.2 records candidate 18, as `AttributeCollapse.lean` line 29 states. |

## Phase 3. Replace issues that no longer match the code

Issues #108 and #110 to #116 each ask for a file that does not exist on main. Two `sorry`s remain for Lemma 5.4 in `SecurityN1.lean`.

| Lemma | Issue that tracks it |
| --- | --- |
| `AGM_UF_CMVAGame_evalDist_eq` (line 82) | #280 already states it as its task. Link #280 as a sub‑issue of #80, then close #108 and #116 as superseded by it. |
| `redFull_szBit_le` (line 187) | None. Open one issue for the adaptive Schwartz–Zippel bound 3/p under #80, then close #110 to #115 as superseded by it. |

The paper's Lemma 5.4 statement stays as it is. Only the tracking changes.

## Phase 4. Issues that a merge of an open PR closes

| Issue | PR |
| --- | --- |
| #235 | #278 already carries `Closes`. |
| #269 | #281 already carries `Closes`. |
| #179 | #242 references it without `Closes`. Add the keyword. |
| #272 | #288 keeps `μCMZ_anonymity` at `R_cmz.is` exactly. Commit b0e69ad gives the reason in the docstrings of `Anonymity.lean`. Decision D1 of `decisions-annex.md`, attached to #274, declines the proposal of #272. Before the closure, add a Part A row for the departure from the printed R ⊇ R_cmz (Theorem 5.8, p. 40) that cites D1, and add `Closes #272` to #288. |
| #240 | #275 and #276 reference it without `Closes`. #240 needs a stated done condition first. |

## Phase 5. Decisions that belong to the user

| Issue | Proposed disposition |
| --- | --- |
| #3 | No module on main defines Fiat–Shamir or straight‑line extraction (O24 §9). Keep the issue open with an owner, or close it as out of scope for the §5 results. |
| #43 | PR #54 implements the extractor decision and is merged. `Core/NIZKP/Basic.lean` still uses `SecurityModel`. Split that refactor into its own issue and close #43. |
| #55, #103 | Last updated on 15 July and 29 September. `docs/PLAN.md`, `docs/TRACKS.md` and 31 README checkboxes still exist. Either do #103 now or close both as not planned. |
| #148 | Deferred by the 12 October comment. Create a `deferred` label and apply it. |
| #17 | Wave 4, unchanged since 8 May. Keep it as future work under the same label, or close it as not planned. |
| #274 | The issue tracks the written proof of Theorem 5.8, not the Lean proof. PRs #285, #286, #288 and #289 keep `Part of #274`. Close the issue when its author confirms that the version of 14 December is final. |
| #282, #283 | Findings that Part A does not record yet. Close each through the PR that records it, with `Closes`. |

## Phase 6. Keep open with a done condition

The umbrella issues #5, #8 and #11 stay open. Issue #8 closes when its sub‑issues close. Issue #5 waits on #104 (`disclosePred`, Definition 4.2) and on the lemma that Definition 4.5 implies CMZ14 unforgeability. No declaration under `KVAC/` names CMZ14.

Issue #11 has no GitHub sub‑issues, so link #179 and #180 to it. Both ask for statements only. Issue #11 closes when a proof of Theorem 5.2 has no `sorry`. No declaration on main states Theorem 5.2.

Issues #60, #80, #101, #104, #180, #184, #205, #223, #224, #253 to #255 and #280 stay open. Assign owners to #101, #223, #224 and #280, which have none.
