# FVS Crypto Review Record
- Iteration: n1
- Target: initial-plan
- Author runtime: claude
- Observed author marker(s): Claude Code
- Requested reviewer: claude
- Requested model: claude-fable-5-2
- Requested effort: high
- Provenance: same-runtime, fresh reviewer
- Stage settings: {"stage":"crypto_review","route":"external-claude-cli","requested":{"runtime":"claude","provider":"unknown","model":"claude-fable-5-2","effort":"high","source":"confirmed selection/packet"},"resolved":{"runtime":"claude","provider":"unknown","model":"claude-fable-5-2","effort":"high","source":"selected route launch controls"},"observed":{"runtime":{"value":"unknown","reason":"runtime identity not independently reported by the child","source":"provider-envelope.json modelUsage"},"provider":{"value":"unknown","reason":"provider identity not independently reported by the child","source":"provider-envelope.json modelUsage"},"model":{"value":"claude-fable-5-2","source":"provider-envelope.json modelUsage"},"effort":{"value":"unknown","reason":"effort not independently reported; CLI argument and launch-derived thinking are resolved inputs only","source":"provider-envelope.json modelUsage"}}}
- Runtime-reported models: claude-fable-5-2
- Runtime-reported effort: not reported; verify in triage
- Reviewer wall time: 616857 ms
- Validation warnings: Findings are not ordered by severity, then CONTENT before PROCESS
- Pi dispatch evidence: not applicable
- Review packet: .formalising/fv-plans/Theorem58/reviews/PLAN_REVIEW_n1-PACKET-LB2j3G
- Input hashes: packet.json

# FVS Crypto Plan Review

- Topic: Theorem58 (`.formalising/fv-plans/Theorem58`)
- Iteration: n1
- Target: initial-plan
- Date: 2026-12-09

Provenance: same-runtime, fresh reviewer (claude / claude-fable-5-2 / high). Reviewed at `microcmz-thm58-3-named-statement`, `bf095aba65b900a43485eb4339e83128a19aa750`. Plan hashes as supplied: `PLAN_n1.md` `e58a5888…`, `EXEC_PLAN_n1.md` `8b14da85…` (both re-computed and equal).

## Authority hierarchy

The plan does not state an order. The one I derived and used:

1. **O24 (ePrint 2024/1552) as printed**: Theorem 5.8, Definition 4.4, §3.3, Eqs. 9–11, Figure 9, Remark 5.9. Only `orru.txt` (sha256 `6c9b5ce9…`, verified) was readable. `orru.pdf` could not be opened here (`pdftoppm` is not installed), so displayed formulas rest on garbled text.
2. **Oana's corrected statement and proof, and the decisions annex D1–D3** (sha256 `f857f4cf…`, `708ab671…`, both verified). These are the project's reference for the correction. They are human-authored and "in progress" (PLAN §5 risk 6). They rank below the print on what the print says, and they are the reference for what the corrected theorem says.
3. **Immutable repository formalisation at bf095ab**: the statement, the reductions, the simulator, the §3.3 games and the tracked departure records.
4. **Human rulings by semar**. These exist only in the untracked `THEOREM58-EXECUTION-PLAN.md` (question table L576–591, A10 L384 ff.).
5. **The two plans under review.**

Conflicts and gaps:

- **(a)** Item 4 is neither tracked nor pinned, yet the executor may use it to close a question (F-1).
- **(b)** Items 1 and 2 give different statuses for the same row in at least eight rows, and the result format has one status column (F-2).
- **(c)** Oana L122 says the advantage is `|p0 − p_sim|` "by Definition 4.4". The tracked `KVAC/Framework/Anonymity.lean:91–94` says the paper "writes the advantage as a signed difference". I could not settle this without the PDF (F-2).

## Findings

### F-1 — MAJOR
Class: PROCESS
**Claim:** Stop condition 2 and V2 pin three files, but six further untracked files are audited objects or decision authority in this run, so a change to any of them passes every gate and leaves the affected rows and closed questions unverifiable.

**Evidence:**
- EXEC §6 stop 2 and §7 V2 hash only `oana-THEOREM58-latex.md`, `oana-decisions-annex.md` and `orru.txt`. Appendix C's header records "Sources: <three checksums>".
- Rows H1–H5 audit drafts inside `THEOREM58-EXECUTION-PLAN.md` by line (`EP L1295–1297`, `L1360–1379`, `L1431–1434`, `L1608–1632`, …).
- Rows N1–N2 audit `.thm58-spike-T/SpikeT/Issue272.lean` (`trivialPS`, `issuer0`, `anonGameReal_eq_one`, …).
- Appendix A step 4 lets five unpinned locations suppress a question: "If it is decided there, cite the place … and do not open a question". Rows G4, G5 and B7 are already marked "already decided" on that basis. semar's answers exist only in that file (EP L576–591).
- PLAN §0 lists the execution plan with pin "untracked" and the other three records with no pin.
- The execution plan is a living file: EXEC §7's gate table cites its "session log of 2026-12-07".
- Locator drift is already present. I read the file at its current hash:

| Cited in | Cited locator | Actual |
|---|---|---|
| PLAN §2.6 G4; EXEC Appendix B G4 | "question 6 (L581)" | question 6 is at L583; L581 is question 4 |
| EXEC §2.4 reason 3 | "execution plan L134" (never edit `errata.md`) | L136 |
| EXEC §2.4 reason 1; PLAN §5 risk 1 | "L441–447" | L442–447 |
| PLAN §3 | "A11, L449–454" (what is spec) | L451–456 |

- Hashes observed at review time (the authoring seat must confirm these are the versions the planner read):

```
995cd873c7cd5cb901d111ecee8d82c4f5f35d7a3c8fb961af609e8e53df2336  THEOREM58-EXECUTION-PLAN.md
a98342ce32caa4be839cc00f316bba7919c492ba6fb175ab0b3ff229274e8d97  THEOREM58-PROOF-PLAN.md
290efa4c46a3d93233fbb66429dab112a9f45f35030ca7312a4d980ac90af6df  THEOREM58-DECISIONS-TO-REVISIT.md
88e0a1ea3e1ebb927bd232920b288d51c325074f4dd6df11ef726a21eb276615  CONTEXT.md
4a451dcf73143929e397a179836126e4658097fadb8f7ea7d231ee847cc2bc21  .thm58-spike-T/SpikeT/Issue272.lean
395e49e56f532ed0d0fd5e344332e5e827e83f1bc1bf0364bedaf6ed2d01ea81  .thm58-spike-T/REPORT.md
```

**Minimal suggested edit:**
1. EXEC §7 V2: add the six paths to the `sha256sum` command and the six expected lines to its comment.
2. EXEC §6 stop 2: replace "the three of V2" with "the nine of V2".
3. Appendix C header: "Sources: <nine checksums>".
4. PLAN §0 table: put the four record hashes in the Pin column and add rows for `Issue272.lean` and `REPORT.md`.
5. Correct the four locators in the table above.

**Non-binding alternative:** copy the six files into `sources/` at dispatch and cite the copies.

### F-2 — MINOR
Class: CONTENT
**Claim:** Rows compared against two references have one "Final status" cell and no stated precedence, so the status counts and the "Agrees with provisional?" mark are ill-defined, and one print-side unknown is already settled by a tracked file the row does not cite.

**Evidence:**
- EXEC Appendix C has a single "Final status" column with four values.
- The provisional statuses are compound: A1 "M (DD from print)", B2 "DD on the Lean side; reference mismatch", B4 "M for D2; DD for the two details", B5 "M (weaker)", B6 "M in content; DU in range", C1 "M against Oana; print side U", C4 "M against Oana; DD from print", C5 "M (narrower simulator)".
- Neither plan says which reference decides the cell. The verdict asks for "Rows per final status" and "Rows where the final status differs from the provisional one".
- Row C1: PLAN §2.3 and §6 leave the print side unknown ("the absolute value is not checked against the PDF").
  - `KVAC/Framework/Anonymity.lean:91–94` (tracked) reads: "**Absolute value.** The paper writes the advantage as a signed difference of the two probabilities. `AnonAdv` is `boolDistAdvantage`, their absolute difference".
  - By the plan's own vocabulary that is `deviates-documented` against the print.
  - It also disagrees with Oana L122 ("`= |p0 − p_sim|` by Definition 4.4"), which is a note for the reference in the sense of P4.
  - `orru.txt` L2288–2306 shows only "Pr … − …", and I could not open the PDF.
- Row D1 has the same shape: `Security.lean:202–203` writes `|Pr − Pr|` and `orru.txt` L2068–2070 shows "Pr … − Pr … ≤ negl".

**Minimal suggested edit:**
1. Appendix C checklist: replace "Final status" with two columns, "Status vs Oana/Annex" and "Status vs O24 print", with "—" where a reference has no counterpart. Give "Agrees with provisional?" and the verdict counts per column.
2. Add one sentence to PLAN §0 and EXEC Appendix C: the print decides what the paper says; Oana's text and the annex decide what the corrected theorem says; a row never reduces the two to one status.
3. Row C1: add `FwA:91–94` to the Lean locator and set the provisional print status to DD. Add Oana L122 to P4.
4. Row D1: add `Sec:202–203` and state the print side explicitly.

**Non-binding alternative:** keep one column and define it as the worst status over the references, naming the reference in the Note.

### F-3 — MINOR
Class: CONTENT
**Claim:** Appendix B has no row for the two simulation-oracle definitions that the statement's type names, and row D11's provisional reading is imprecise at exactly that point.

**Evidence:**
- EXEC §3 freezes `riuSimulationOracleP` (`Reductions.lean:56–61`) and uses `riuSimulationOracle` (`Anonymity.lean:284–289`) in the types of `dsIs`, `dsP`, `anonPRedSim` and `anonIsRedSim`.
- No Appendix B row cites `Anon:280–289`, `Red:50–61` or the structure `SimulationOracle` (`Composition.lean:126–133`). A `grep` of both plans for those locators returns nothing.
- Stop condition 9 forbids new rows.
- Both definitions have `impl := fun {secParam} H' x => simIu (secParam := secParam) H' x`. Inside D′ and A″ the simulator of `ZKP_cmz.iu` runs at the game's crs `H'`, not at the statement's `H`.
- Row D11 records "algorithms at `H`; the game's crs as index only (Red:29–33)" as M. The two agree only because every view's setup is `fun _ => pure H` (`Anonymity.lean:183, 188, 193`). The effect matches Oana convention 4 (L108); the mechanism is not what the row and the docstring say.

**Minimal suggested edit:** add one row to Group E:

`| E0 | Anon:280–289; Red:50–61; Comp:126–133 | Oana L181, L220; Annex L35–36 | the simulation oracle's query type, answer type and implementation; at which crs the simulator of ZKP_cmz.iu runs inside D′ and A″, and why it equals H | M in effect; the crs is the game's, equal to H by the setup of the views |`

Also add `Anon:284–289; Red:56–61` to row D11's Lean locator.

### F-4 — MINOR
Class: PROCESS
**Claim:** "D1", "D2", "D3" name both Oana's annex decisions and checklist rows, so statuses and the "Rows:" field of a finding can be read two ways.

**Evidence:**
- PLAN §1.2 and §2.2 use "D1 Annex L5–15", "D2 Annex L17–27", "D3 Annex L42".
- PLAN row B4 and EXEC row B4 read "matches D2" / "M for D2" (annex decision).
- PLAN row D3's source cell reads "Oana L41; D2; paper L2049–2054" (annex decision D2 inside checklist row D3).
- Rows D4–D6 read "matches, except D8, D9" (checklist rows).
- Appendix C findings carry "Rows:" and P2 cites "D1's reason".

**Minimal suggested edit:** rename Group D rows to R1–R11 in PLAN §2.4, EXEC Appendix B and every cross-reference (D4–D6 notes, P1 "rows B2, D11", P4 "D8, D10", the D7 call counts).

**Non-binding alternative:** keep the rows and write the annex decisions as "Annex-D1/2/3" everywhere.

### F-5 — MINOR
Class: CONTENT
**Claim:** The reuse audit omits the bridge from `gen ≠ 0` / `H ≠ 0` to bijectivity of `x ↦ x • gen`, which every listed sampling lemma needs, although a tracked file records both the fact and a known obstacle; row A2 can cite that file now.

**Evidence:**
- The statement carries `hgen : gen ≠ 0` and `hH : H ≠ 0` (`Statements.lean:50`).
- The lemmas the reuse table marks "reuse or extend" take `[Fact (Function.Bijective (fun x : F => x • gen))]` (`TwoDLReduction.lean:399, 428–429`) or an explicit `hf : Function.Bijective f` (VCVio `SampleableType.lean:209–213`).
- `KVAC/Schemes/MicroCMZ/AlgebraicMAC.lean:66–71` (tracked) says: "In a prime-order group this holds for any nonzero `gen`; we carry it as a hypothesis because re-deriving surjectivity sends `IsSimpleAddGroup` / `LinearMap.range` instance search non-terminating in this import context."
- No lemma in `KVAC/` derives it: the only hits for `smul_left_injective` are injectivity uses at `AGMReduction/Core.lean:169, 533`.
- The execution plan relies on `smul_bijective_of_ne_zero` from `.thm58-probes/SchemeSnippets.lean` (EP L212, L2050–2052). PLAN §6 says that directory is not in this checkout.
- PLAN §6 calls the cardinality fact "my inference", and row A2 leaves the bijection "U until you cite it".
- By hand the statement is sound: `SampleableGroup F G` (`Group.lean:95–96, 125–127`) makes `G` a simple finite `F`-module, so `x ↦ x • g` is injective for `g ≠ 0` and its image is a nonzero subgroup of a simple group.

**Minimal suggested edit:**
1. PLAN reuse table, new row: `smul_bijective_of_ne_zero (S6a; consumers pedersen_bij, the C_V shift, uniform U′) | project convention: Fact hypothesis, AlgebraicMAC.lean:66–71; injectivity by Mathlib smul_left_injective (precedent AGMReduction/Core.lean:169) | justified new lemma; the tracked note on instance search is a known risk; the scratch copy is not in this checkout`.
2. EXEC row A2: add `AlgebraicMAC.lean:64–71` to the Lean locator.
3. PLAN §5: add the instance-search note as a risk of S6a.

### F-6 — OBSERVATION
Class: PROCESS
**Claim:** Four small inconsistencies that do not change an outcome.

**Evidence:**
- **Row sets differ.** PLAN §0 says the executor "checks the map of section 2 row by row". EXEC Appendix B also audits groups F (7 rows), H (5), N (3) and rows G6, G7, which have no row in PLAN §2. Group H corresponds to PLAN §3.
- **Line count.** V6's comment expects "the same three lines as V1". V1 prints two lines when the tree is clean (branch, hash).
- **Write scope.** EXEC §2.1 says "Nothing else is written". V3 (`lake build`) may write under `.lake/build`. V3 has no time bound and assumes the Mathlib cache is present.
- **Proposal coverage.** The pre-drafted PR-1 covers 2 sentences (`Statements.lean:43`, `DocMicroCMZ.lean:1087`). Row G7 lists three more places with the related claim "its proof holds under the Remark's condition" (`Anonymity.lean:84–86, 265–267`; `Composition.lean:31–33`), left to the executor's wording.

**Minimal suggested edit:** none

## Content coverage statement

- **The Lean statement against Oana's corrected statement (L33–45), conventions 1–4, differences 1–10 and annex D1–D3.** I read `Statements.lean`, `Reductions.lean` and `Anonymity.lean` in full, with the games in `Framework/Anonymity.lean:97–313`, `Composition.lean`, `Security.lean:100–211` and `Extraction.lean:59–104`. The plan's map rows A, B, C, D, E describe the code as it is, including the deviations it records. The exceptions are F-2 (C1, D1) and F-3 (D11).
- **Relations.** `riuRel`, `risRel`, `rpRel` (`Relations.lean:195–196, 365–368, 548–551`) equal Eqs. 9–11 (`orru.txt` L2522–2551) conjunct by conjunct.
- **Paper locators.** Theorem 5.8 L3189–3197 (p. 40), Definition 4.4 L2280–2312 (p. 30), §3.3 L2049–2077 (p. 26) and Figure 9 L2596 ff. (p. 34) are confirmed from the page markers in `orru.txt`. L2511 does print `sH` (row F1).
- **Statement-level soundness by hand trace, no proof attempted.**
  - *Trivial instance (rows N1, N2).* Regions `fun _ => false`: `Confined` holds for a query-free computation because `P.merge (P.restrict c) c = c`; `Disjoint` holds; `ext0` ignores the table. Left side: 1. Right side: 0 + 0 + 1, since `issuer0` answers `(gen, 0, ())`, the trivial verifier accepts, and `risRel … (0, 0)` is false for `gen ≠ 0`. The hypotheses are jointly satisfiable and the bound is tight there.
  - *Randomised extractor.* With a correct witness returned with probability 1/2: left side 1/2, third term 1/2.
  - *Table snapshot.* `simI₂` reads the table before the verifier runs (`Anonymity.lean:347–350`), as `ksndGame` and `ksndSimGame` do (`Extraction.lean:94–96`, `Composition.lean:157–159`).
  - I found no input that falsifies the statement.
- **Unused hypotheses.** `dsIs` and `dsP` consume exactly the fields PLAN row B7 says. `hiu`, `hp.verify_confined`, `his.prove_confined` and `his_p` are unused, consistent with Annex L48.
- **Not settled.**
  - Anything that needs the PDF: the absolute value in Definition 4.4 and §3.3, and Figure 9's layout.
  - The GitHub issues.
  - `.thm58-probes/`.
  - The execution-plan hybrid drafts beyond locator spot checks.
  - Whether `lake build` replays exactly 12 warnings; I read one trace file only. The plan's fallback in stop condition 3 covers it.

## Cleared surfaces

1. **Source fidelity.** The quoted printed and corrected theorem (PLAN §1.1, §1.2) match `orru.txt` and Oana L33–45. The change table of §1.2 matches the code row by row. Findings P1 (own crs: `ProofSystemFor` has `Crs := G`, setup `fun _ => pure H`, against Oana L35, L112), P2 and P3 (`ConfinedSystem` ranges over every `crs : G` and every `secParam`) are real and correctly classed. Annex locators L5–51 are correct.
2. **Internal consistency.** EXEC §3's verbatim statements and line tags equal the tree (`Statements.lean:48–78`; `Composition.lean:287–293, 413–417`; `Reductions.lean:56, 71, 95, 117, 126, 149, 177, 208, 240`; `Composition.lean:300, 306, 315, 326, 339, 361, 369, 377, 388`). The twelve `sorry` of §5 equal the `grep` result exactly. Coverage of the freeze list is complete except F-3.
3. **Statement-level soundness.** See the coverage statement: satisfiable, non-vacuous, tight on one instance, no falsifier found. All 30 constants of `Axioms.lean` resolve. The three `sorry` theorems carry `sorryAx`; none of the 27 others does. The constants omitted from the list (`AnonIssuer`, `Policy`, `Key`, `Region`, …) are covered transitively through `AnonAdv`, `μCMZAnonSimulator`, `keygen` and `Region.Disjoint`.
4. **Semantic closure.** Not applicable: no invariant or transition system is proposed.
5. **Precedent and interface realism.** The reuse-audit signatures and locators are correct at VCVio `5ed119b`: `SecExp.lean:139–140`, `SampleableType.lean:89–93, 194–197, 209–213`, `Relational/SimulateQ.lean:872–886`, `CachingOracle.lean:49, 57`, `QueryBound.lean:230, 1480`, and project `TwoDLReduction.lean:403–406, 428–429`.
6. **Gates.**
   - V1 and V6 are runnable and catch any tracked change. Current output is the branch and `bf095ab…`.
   - V2's three checksums match.
   - V3 reads `${PIPESTATUS[0]}` correctly under `pipefail`; the default target is `KVAC`.
   - V4 runs as written (exit 0 in my probe).
   - V5's expectation matches the tree: 3 `sorry` at the stated lines, no other reserved word, 3 `set_option autoImplicit false`.
   - Gap: F-1.
7. **Boundedness and safety.** One pass, at most ten extra observations, three name corrections, no tracked edit, no git mutation, no `sorry` or axiom added. Stop conditions 4 and 5 route a spec defect to a human ruling without repair. Project material stays local.
8. **Roadmap coherence.** An audit before S0-T3 matches the user's stated scope and the execution plan's own reason for its order (EP L545–549). The delivery criterion of PLAN §4 correctly requires both composition lemmas. No roadmap expansion.
9. **Initial-plan specifics.** PLAN and EXEC agree on scope, on "no tracked change", and on P1–P4. EXEC audits a superset of PLAN §2 (F-6).
10. **Reuse audit and scope economy.** Present in both plans. n1 proposes no declaration, so the empty grounding `declarations` list is consistent. No fork or wrapper. One omission for a later phase (F-5).

## Probe log

All commands were run from the repository root, read-only except for scratch files.

1. `git rev-parse --abbrev-ref HEAD; git rev-parse HEAD; git status --porcelain [--untracked-files=no]; git log --oneline -12; git rev-parse origin/main` → branch and `bf095ab…`; no tracked change; stack and `83f3a00` as the plan states.
2. `sha256sum` of the three sources and the two plans → all five equal the stated values. `wc -l` → 337, 51, 6936, 2387, 1181, 524, 55.
3. Reads (`Read`, `cat -n`, `sed -n`, `awk`): both Oana files in full; `Statements.lean`, `Reductions.lean`, `Anonymity.lean`, `Composition.lean` in full; parts of `Framework/Anonymity.lean`, `Security.lean`, `Extraction.lean`, `Credential.lean`, `Construction.lean`, `ProofSystems.lean`, `Relations.lean`, `Hash.lean`, `Group.lean`, `AlgebraicMAC.lean`; `orru.txt` at the cited ranges; `DocMicroCMZ.lean`, `DocCore.lean`, `DESIGN_ALTERNATIVES.md` headings, `errata.md` headings; `Issue272.lean`; execution-plan ranges 55–68, 120–141, 256–262, 293–312, 382–392, 439–455, 539–592.
4. `git show 83f3a00:KVAC/Schemes/MicroCMZ/Anonymity.lean | awk 'NR>=372 && NR<=418'` → binders L387–401 equal the stack's; the conclusion is `∃ A' D' A''` (row A0 holds).
5. V5's four `grep` commands, replayed verbatim → 3 `sorry` (`Statements.lean:78`, `Composition.lean:293, 417`), 3 `set_option autoImplicit false`, 12 `^\s*sorry` lines equal to EXEC §5.
6. Scratch `AxiomsProbe.lean`, a verbatim copy of the plan's `Axioms.lean`. Question: do the names resolve and is V4 runnable? Command: `set -o pipefail; LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" nice -n 19 lake env lean "$SCR/AxiomsProbe.lean" 2>&1 | tee "$SCR/AxiomsProbe.out"` → `lean status=0`. Lines 1–3 print `[propext, sorryAx, Classical.choice, Quot.sound]`; the other 27 print `[propext, Classical.choice, Quot.sound]`. Code and output are saved in scratch.
7. `cat lakefile.toml lean-toolchain`; `git -C .lake/packages/VCVio rev-parse HEAD` → default target `KVAC`, Lean v4.30.0, VCVio `5ed119b1…`.
8. `sed -n` on the six VCVio files and `TwoDLReduction.lean` at the reuse-audit locators → all present with the stated signatures.
9. `grep -rn "Bijective (fun" KVAC`; `grep -rn "smul_left_injective|IsSimpleAddGroup|…" KVAC` → only `Fact` hypotheses and two injectivity uses; the tracked note at `AlgebraicMAC.lean:66–71`.
10. `sha256sum` of the six untracked inputs → the values in F-1.
11. `grep -n` on both plans for `Anon:28x`, `Red:5x`, `Comp:126–133`, `Con:166`, `AlgebraicMAC` → no hit (F-3, F-5). `grep` for the `D<n>` uses → the collisions of F-4.
12. `awk` for page-number lines in `orru.txt` → markers 25–43 at L2010–L3467, confirming pp. 26, 30, 33, 34, 40.
13. `Read orru.pdf pages 30, 40–41` → failed: `pdftoppm is not installed`. Blocked check, not a finding.

Not run: `lake build` (the plan changes no Lean; the oleans are present), any tactic or proof attempt.

## Resolution map

| Finding | Suggested edit | Destination plan/section |
|---|---|---|
| F-1 | Pin the six untracked inputs in V2, stop condition 2, the Appendix C header and the PLAN §0 table; correct four execution-plan locators | EXEC §6 stop 2, §7 V2, §2.4, Appendix B G4, Appendix C; PLAN §0, §2.6 G4, §3, §5 |
| F-2 | Two status columns (vs Oana/Annex, vs print) and one authority sentence; cite `FwA:91–94` in C1 and `Sec:202–203` in D1; add Oana L122 to P4 | EXEC Appendix B (C1, D1), Appendix C; PLAN §0, §2.3 C1, §2.7 P4 |
| F-3 | Add row E0 for the simulation oracles; extend D11's locator | EXEC Appendix B Groups D, E; PLAN §2.4 D11, §2.5 |
| F-4 | Rename Group D rows to R1–R11 (or write "Annex-D1/2/3") | PLAN §1.2, §2.2, §2.4, §2.7; EXEC Appendix B, "Expected findings" |
| F-5 | Add the `smul_bijective_of_ne_zero` reuse row and the S6a risk; cite `AlgebraicMAC.lean:64–71` in A2 | PLAN Reuse audit, §5; EXEC Appendix B A2 |
| F-6 | none | — |

VERDICT: APPROVE-WITH-EDITS
