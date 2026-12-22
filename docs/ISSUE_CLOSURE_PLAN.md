# Plan for closing the open issues

On 18 December 2026, Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model had 39 open issues with `origin/main` at `83f3a00`. Each closure carries a comment that cites the Lean declaration, the merged PR or the findings row that delivers it.

Since the original inventory, #108, #109, #217, #272 and #282 have closed and #293 has opened. Part A of `docs/findings/FINDINGS_AND_LESSONS.md` already records candidate 18 of #217 in A5.2. The two outstanding report entries for closed issues are listed after Phase 6.

## Phase 1. Stop new drift

Add a pull request template with a required `Closes #N` or `Part of #N` line. A new required workflow checks that line. It has no path filter and runs on the `opened`, `edited` and `synchronize` events of a pull request. The existing Docs CI cannot host the check, since its `paths` filter skips some PRs. Of the last 40 merged PRs, 33 closed no issue.

## Phase 2. Close now, with evidence

| Issue | Evidence for the closing comment |
| --- | --- |
| #6 | `Construction.lean`, `Credential.lean` and `CredentialCorrectness.lean` exist. `μCMZCredential_correctRO` has no `sorry`. The issue reopened only for #163, and #163 is closed. |
| #182 | `Statements.lean` states Claims 5.12 to 5.14, `agm_omuf_le_n1` and `agm_omuf_le`. Its open sub‑issue #205, the lifting lemma, moves under #184 before the closure. |
| #251 | Rows A1.4, A1.7 and A1.8 of Part A of `FINDINGS_AND_LESSONS.md` record it. Row A1.8 records the extraction step of Claim 5.12, row A1.4 that of Claim 5.13 and row A1.7 that of Claim 5.14. |

## Phase 3. Replace issues that no longer match the code

Issues #110 to #116 each ask for a file that does not exist on main. Two `sorry`s remain for Lemma 5.4 in `SecurityN1.lean`.

| Lemma | Issue that tracks it |
| --- | --- |
| `AGM_UF_CMVAGame_evalDist_eq` (line 82) | #280 already states it as its task. Link #280 as a sub‑issue of #80, then close #116 as superseded by it. |
| `redFull_szBit_le` (line 187) | None. Open one issue for the adaptive Schwartz–Zippel bound 3/p under #80, then close #110 to #115 as superseded by it. |

The paper's Lemma 5.4 statement stays as it is. Only the tracking changes.

## Phase 4. Issues linked to open PRs

| Issue | PR |
| --- | --- |
| #235 | #278 already carries `Closes`. |
| #269 | #281 already carries `Closes`. |
| #179 | #242 references it without `Closes`. Add the keyword. |
| #240 | #275 and #276 reference it without `Closes`. #240 needs a stated done condition first. |
| #293 | #291 states the region hypotheses of Theorem 5.8 per algorithm at the fixed credential crs `H`. Semar Augusto owns the remaining work on the three general predicates, `DomainSeparated.sim_confined`, `dsP` and `dsIs`. Keep #293 open until these use the single-crs formulation and #285, #286 and #289 still build. |

Two wording comments on #291 are separate from issue closure. [Clarify the exactness requirement](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/pull/291#discussion_r4967209866) by distinguishing the three equations checked in H₃ from the two used in H₄ and none in H₅. [State the disjointness of `Piu` and `Pp`](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/pull/291#discussion_r4968191557) alongside confinement in the blueprint's H₂ explanation.

## Phase 5. Decisions that belong to the user

| Issue | Proposed disposition |
| --- | --- |
| #3 | No module on main defines Fiat–Shamir or straight‑line extraction (O24 §9). Keep the issue open with an owner, or close it as out of scope for the §5 results. |
| #43 | PR #54 implements the extractor decision and is merged. `Core/NIZKP/Basic.lean` still uses `SecurityModel`. Split that refactor into its own issue and close #43. |
| #55, #103 | Last updated on 15 July and 29 September. `docs/PLAN.md`, `docs/TRACKS.md` and 31 README checkboxes still exist. Either do #103 now or close both as not planned. |
| #148 | Deferred by the 12 October comment. Create a `deferred` label and apply it. |
| #17 | Wave 4, unchanged since 8 May. Keep it as future work under the same label, or close it as not planned. |
| #274 | #292 contains the written proof of 14 December, its annexes and the 18 December note on correspondence with Lean. Keep `Part of #274` on the Lean work in #285, #286, #288, #289 and #291. After #288, #289 and #291 merge, close #274 when the author confirms the written proof is final. |
| #283 | Open a dedicated PR titled **Correct findings report attribution, sources and lessons**. It applies the 15 corrections listed in the section *Corrections of #283* below. Link the PR number here and on #283 before closure. Use `Closes #283` in that PR. |

## Phase 6. Keep open with a done condition

The umbrella issues #5, #8 and #11 stay open. Issue #8 closes when its sub‑issues close. Issue #5 waits on #104 (`disclosePred`, Definition 4.2) and on the lemma that Definition 4.5 implies CMZ14 unforgeability. No declaration under `KVAC/` names CMZ14.

Issue #11 has no GitHub sub‑issues, so link #179 and #180 to it. Both ask for statements only. Issue #11 closes when a proof of Theorem 5.2 has no `sorry`. No declaration on main states Theorem 5.2.

Issues #60, #80, #101, #104, #180, #184, #205, #223, #224, #253 to #255 and #280 stay open. Assign owners to #101, #223, #224 and #280, which have none.

## Part A entries outstanding after closure

Christiano Braga owns both additions to `docs/findings/FINDINGS_AND_LESSONS.md`. Cite the decisions in `docs/theorem58/decisions-annex.md` from #292, originally attached to #274.

| Closed issue | Part A entry to add |
| --- | --- |
| [#272](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/issues/272#issuecomment-7824261968) | Cite D1. The printed Theorem 5.8 permits R ⊇ R_cmz. A witness for a larger relation can fail Eq. 10. The corrected statement requires the exact issuer relation, which guarantees agreement on every statement that reaches extraction. |
| [#282](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/issues/282#issuecomment-7823294663) | Cite D2. Record how `TraceExtractor.toKSND` turns the straight-line extractor into a `KSNDExtractor` that ignores the adversary argument. The anonymity simulator has access to the statement, proof and pre-verification oracle transcript but lacks the issuer's code and coins. |

## Corrections of #283

Christiano Braga owns the PR. Oana gave points 1 to 12 in the issue of 14 November and points 13 to 15 in the comment of 15 November. Each point applies to `docs/findings/FINDINGS_AND_LESSONS.md`, except point 3.

| Point | Correction |
| --- | --- |
| 1 | Move A3.4 and A3.5 from Christiano's list to the sentence on Oana's report in the Sources paragraph. Set their Origin cells to "#149, analysis of 22 September and actions of 24 September, PR 216". |
| 2 | Add A3.3 to the sentence on Oana's report. |
| 3 | In `docs/findings/kvac-findings-lessons-christiano.md`, table A3, rows 14 and 15, set Origin to "#149, Oana's analysis of 22 September. The actions comment of 24 September restates it." Mark both rows *shared*. |
| 4 | Credit Part B lesson 6 to lesson 2 of Oana's report. The sampling-domain sentence stays credited to lesson 9 of Jin's report. |
| 5 | Credit Part B lesson 12 to lesson 3 of Oana's report. The last sentence stays credited to lesson 4 of Jin's report. |
| 6 | Credit Part B lesson 9 to Semar's report. |
| 7 | Restore three attributions in Part A6. Tom Shrimpton raised *Extractor and simulator exhibited existentially* (#43). The design of *Structured hash domains* is Jin's (#57). The obligation of *Conditioned η masks* is Oana's. |
| 8 | Recompute the lesson numbers of the Sources paragraph from the credits Part B prints after points 4 to 6. |
| 9 | Set the Source cell of A5.2 to "Candidate 18 of #217". Cite the design entry in the Origin cell as the record that A5.2 corrects. |
| 10 | Jin confirms the recipient of erratum 7. A3.1, Part B lesson 14 and erratum 7 then name the same recipient. |
| 11 | In Part B lesson 15, write that #235 opened on 13 October and decided the question on 23 October. |
| 12 | In A3.4, add "once r is drawn from ℤ_p^× (errata 8)" after "the real U′ = rU is never 0". |
| 13 | Restore in Part B lesson 6 the second half of Oana's lesson 2, the three code findings that the Lean model does not show. |
| 14 | Restore in Part B lesson 12 the second half of the heading of Oana's lesson 3 and its #240 example. |
| 15 | Restore in Part D lesson 2 the first half of the heading of Oana's lesson 4, "Post only what you have verified yourself". |
