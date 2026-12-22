# Plan for closing the open issues

On 22 December 2026, Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model had 36 open issues with `origin/main` at `1e860ae`. Each closure carries a comment that cites the Lean declaration, the merged PR or the findings row that delivers it.

Since the original inventory at `83f3a00`, #108, #109, #217, #235, #269, #272, #274 and #282 have closed and #293 has opened. PRs #285, #286, #288, #289 and #291 merged on 21 December. PRs #277, #278, #281, #292 and #294 merged on 22 December. PRs #242, #273, #275 and #276 closed unmerged on 22 December. Part A of `docs/findings/FINDINGS_AND_LESSONS.md` already records candidate 18 of #217 in A5.2. The two outstanding report entries for closed issues are listed after Phase 5.

## Phase 1. Close now, with evidence

| Issue | Evidence for the closing comment |
| --- | --- |
| #6 | `Construction.lean`, `Credential.lean` and `CredentialCorrectness.lean` exist. `μCMZCredential_correctRO` has no `sorry`. The issue reopened only for #163, and #163 is closed. |
| #182 | `Statements.lean` states Claims 5.12 to 5.14, `agm_omuf_le_n1` and `agm_omuf_le`. Its open sub‑issue #205, the lifting lemma, moves under #184 before the closure. No open issue tracks the proofs of `omufDLReductionU`, `omufDLReductionEta`, `omuf_claim_5_12`, `omuf_claim_5_13` and `agm_omuf_le`, which still use `sorry`. Open one issue for these proofs that cites #251, then close #182. |
| #251 | Rows A1.4, A1.7 and A1.8 of Part A of `FINDINGS_AND_LESSONS.md` record it. Row A1.8 records the extraction step of Claim 5.12, row A1.4 that of Claim 5.13 and row A1.7 that of Claim 5.14. Close it after the proof issue of the #182 row opens. |

## Phase 2. Replace issues that no longer match the code

Issues #110 to #116 each ask for a file that does not exist on main. Two `sorry`s remain for Lemma 5.4 in `AGMReduction/SecurityN1.lean`.

| Lemma | Issue that tracks it |
| --- | --- |
| `AGM_UF_CMVAGame_evalDist_eq` (line 84) | #280 already states it as its task. #280 lists #108 as its dependency for the Verify and Help steps. #108 closed on 15 December, and `SignCoupling.lean` defers those couplings. Move the keygen task of #116 and the Verify and Help steps of #108 into #280. Link #280 as a sub‑issue of #80, then close #116 as superseded by it. |
| `redFull_szBit_le` (line 190) | None. Open one issue for the adaptive Schwartz–Zippel bound 3/p under #80, then close #110 to #115 as superseded by it. Issues #110 to #116 are sub‑issues of #8, as is #80. |

The paper's Lemma 5.4 statement stays as it is. Only the tracking changes.

## Phase 3. Issues that follow merged PRs

No open PR carries an issue. PR #278 closed #235 and PR #281 closed #269.

| Issue | PR |
| --- | --- |
| #293 | #291, merged, states the region hypotheses of Theorem 5.8 per algorithm at the fixed credential crs `H`. Semar Augusto owns the remaining work on the three general predicates, `DomainSeparated.sim_confined`, `dsP` and `dsIs`. Keep #293 open until these use the single-crs formulation. |

## Phase 4. Decisions for the maintainer

| Issue | Proposed disposition |
| --- | --- |
| #3 | No module on main defines Fiat–Shamir or straight‑line extraction (O24 §9). Keep the issue open with an owner, or close it as out of scope for the §5 results. |
| #43 | PR #54 implements the extractor decision and is merged. `Core/NIZKP/Basic.lean` still uses `SecurityModel`. Split that refactor into its own issue and close #43. |
| #55, #103 | Last updated on 15 July and 29 September. `docs/PLAN.md`, `docs/TRACKS.md` and 31 README checkboxes still exist. Either do #103 now or close both as not planned. |
| #148 | Keep it open. #291 states Theorem 5.8 over a group family indexed by λ. State on the issue what remains, a shared group family and the per‑λ forms of Lemma 5.4 and Theorem 5.1. |
| #240 | No open PR carries it since #275 and #276 closed on 22 December. Its done condition is that the findings report records the classification of the extractors and of the efficiency parameters. Entry A6.6 says that only the comments of the issue hold it. #281 closed the coin gap of the UF-CMVA forgers. |
| #17 | Wave 4, unchanged since 8 May. Keep it as future work under the same label, or close it as not planned. |
| #283 | Open a dedicated PR titled **Correct findings report attribution, sources and lessons**. It applies the 15 corrections listed in the section *Corrections of #283* below. Link the PR number here and on #283 before closure. Use `Closes #283` in that PR. |

## Phase 5. Keep open with a done condition

The umbrella issues #5, #8 and #11 stay open. Issue #8 closes when its sub‑issues close. The proof of Lemma 5.5, `agm_ufcmva_le_explicit`, still uses `sorry`, and #175 closed with the statement. Reopen #175 as a sub‑issue of #8 for that proof. Issue #5 waits on #104 (`disclosePred`, Definition 4.2) and on the lemma that Definition 4.5 implies CMZ14 unforgeability. No declaration under `KVAC/` names CMZ14.

Issue #11 has no GitHub sub‑issues, so link #179 and #180 to it. Both ask for statements only. Open one issue for the proof of Theorem 5.2 under #11, to start after #179 and #180 close. Issue #11 closes when that proof has no `sorry`. No declaration on main states Theorem 5.2.

Issues #60, #80, #101, #104, #179, #180, #184, #205, #223, #224, #253 to #255 and #280 stay open. Each closes when the task its body describes is done. Issue #80 closes with its two sub‑issues of Phase 2. Issue #205 also takes the proof of `omufAdvRO_lift` in `OracleCarrier.lean`, which still uses `sorry`. Its issue #183 is closed. Issue #179 waits on #293. Its next PR states Theorem 5.10 with explicit reductions and carries `Closes #179`. Assign owners to #101, #223, #224 and #280, which have none.

## Part A entries outstanding after closure

Christiano Braga owns both additions to `docs/findings/FINDINGS_AND_LESSONS.md`. Cite the decisions in `docs/theorem58/decisions-annex.md`, which #292 added. Main at `1e860ae` has neither entry.

| Closed issue | Part A entry to add |
| --- | --- |
| [#272](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/issues/272#issuecomment-7824261968) | Cite D1. The printed Theorem 5.8 assumes a proof system for R ⊇ R_cmz (p. 40). Its extractor may then return a witness in R that fails Eq. 10, and the bound of H₃ no longer holds. The corrected statement takes R_cmz.iu, R_cmz.is and R_cmz.p exactly, as `μCMZ_anonymity` does. |
| [#282](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/issues/282#issuecomment-7823294663) | Cite D2. The knowledge-soundness extractor of Theorem 5.8 is straight-line. It reads the crs, the statement, the proof and the query–answer pairs of its oracle region recorded before verification. It receives neither the code nor the coins of the adversary, which is narrower than §3.3 as printed. `KSNDExtractor` has this form, and `μCMZ_anonymity` takes it as `extIs`. |

## Corrections of #283

Christiano Braga owns the PR. Oana gave points 1 to 12 in the issue of 14 November and points 13 to 15 in the comment of 15 November. Each point applies to `docs/findings/FINDINGS_AND_LESSONS.md`, except point 3.

| Point | Correction |
| --- | --- |
| 1 | Move A3.4 and A3.5 from Christiano's list to the sentence on Oana's report in the Sources paragraph. Set their Origin cells to "#149, analysis of 22 September and actions of 24 September, PR 216". |
| 2 | Add A3.3 to the sentence on Oana's report. |
| 3 | Void. The repository no longer holds `kvac-findings-lessons-christiano.md`. The Origin cells of A3.4 and A3.5 read "#149, Oana's analysis of 22 September and the actions comment of 24 September, which restates it, PR 216". |
| 4 | Credit Part B lesson 6 to lesson 2 of Oana's report. The sampling-domain sentence stays credited to lesson 9 of Jin's report. |
| 5 | Credit Part B lesson 12 to lesson 3 of Oana's report. The last sentence stays credited to lesson 4 of Jin's report. |
| 6 | Credit Part B lesson 9 to Semar's report. |
| 7 | Restore three attributions in Part A6. Tom Shrimpton raised *Extractor and simulator exhibited existentially* (#43). The design of *Structured hash domains* is Jin's (#57). The obligation of *Conditioned η masks* is Oana's. |
| 8 | Recompute the lesson numbers of the Sources paragraph from the credits Part B prints after points 4 to 6. |
| 9 | Set the Source cell of A5.2 to "Candidate 18 of #217". Cite the design entry in the Origin cell as the record that A5.2 corrects. |
| 10 | Settled on 22 December by Christiano, since Jin no longer contributes. The item went to Rolfe on 20 August. Erratum 7 now names Rolfe, as A3.1 and Part B lesson 14 do. Jin's report keeps its own wording. |
| 11 | In Part B lesson 15, write that #235 opened on 13 October and decided the question on 23 October. |
| 12 | In A3.4, add "once r is drawn from ℤ_p^× (errata 8)" after "the real U′ = rU is never 0". |
| 13 | Restore in Part B lesson 6 the second half of Oana's lesson 2, the three code findings that the Lean model does not show. |
| 14 | Restore in Part B lesson 12 the second half of the heading of Oana's lesson 3 and its #240 example. |
| 15 | Restore in Part D lesson 2 the first half of the heading of Oana's lesson 4, "Post only what you have verified yourself". |
