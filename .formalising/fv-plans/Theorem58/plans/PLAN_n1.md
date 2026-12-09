Authoring runtime: Claude Code
KB: degraded -- not configured
Stage settings: {"stage": "crypto_plan", "route": "in-runtime Claude Code Agent tool, subagent fvs:fvs-crypto-thinker (fresh child, read-only tools)", "requested": {"runtime": "claude-code", "provider": "anthropic", "model": "fable", "effort": "max", "source": "quality profile/catalog (authority tier), confirmed by user as 'Continue once' 2026-12-09"}, "resolved": {"runtime": "claude-code", "provider": "anthropic", "model": "fable", "effort": "max", "source": "Agent tool call arguments model=fable, effort=max"}, "observed": {"runtime": {"value": "unknown", "reason": "not independently reported by the child's completion", "source": "Agent completion notification"}, "provider": {"value": "unknown", "reason": "not independently reported by the child's completion", "source": "Agent completion notification"}, "model": {"value": "unknown", "reason": "not independently reported by the child's completion", "source": "Agent completion notification"}, "effort": {"value": "unknown", "reason": "not independently reported by the child's completion", "source": "Agent completion notification"}}}

# Theorem58, iteration n1 — high-level plan

Faithfulness audit first, then the road to a sorry-free `KVAC.Schemes.MicroCMZ.μCMZ_anonymity`.

## 0. Scope, sources, conventions

**Repository.** `/home/agent/orca/workspaces/kvac/weakfish` (all paths below are relative to it). Branch `microcmz-thm58-3-named-statement`, `HEAD` bf095ab, the tip of the spec stack C3a, S1a, S2 over `origin/main` 83f3a00.

**Goal (user).** A faithful Lean formalization of O24 Theorem 5.8 that ends in `KVAC.Schemes.MicroCMZ.μCMZ_anonymity` without `sorry`, with `#print axioms` showing only `propext`, `Classical.choice`, `Quot.sound` (delivery 1).

**Scope of n1 (user's choice).** A bounded faithfulness audit of the committed statement and spec stack against Oana's corrected proof, her decisions annex and the paper, before more proof work.

**What n1 does.** The executor checks the map of section 2 row by row against the code and the sources and writes one findings file. It changes no tracked file; EXEC_PLAN_n1 §2.4 gives the reasons.

**Sources read, all local.** The knowledge base is not available and nothing was fetched from the network.

| Short name | File | Pin |
|---|---|---|
| Oana L*n* | `.formalising/fv-plans/Theorem58/sources/oana-THEOREM58-latex.md` (337 lines, read in full) | sha256 `f857f4cf…da98d42b` |
| Annex L*n* | `.formalising/fv-plans/Theorem58/sources/oana-decisions-annex.md` (51 lines, read in full; it holds Annex-D1, Annex-D2, Annex-D3 and no further decision) | sha256 `708ab671…3d124c42` |
| paper L*n* | `orru.txt` (text of ePrint 2024/1552, 6936 lines) | sha256 `6c9b5ce9…80b69c25` |
| execution plan L*n* | `THEOREM58-EXECUTION-PLAN.md` (2387 lines, read in full) | untracked; sha256 `995cd873…53df2336` |
| — | `THEOREM58-PROOF-PLAN.md` | untracked; read in part, see section 6; sha256 `a98342ce…274e8d97` |
| — | `THEOREM58-DECISIONS-TO-REVISIT.md` | untracked; read in part; sha256 `290efa4c…c90af6df` |
| — | `CONTEXT.md` | untracked; sha256 `88e0a1ea…eb276615` |
| — | `.thm58-spike-T/SpikeT/Issue272.lean` | untracked scratch; sha256 `4a451dcf…7cc2bc21` |
| — | `.thm58-spike-T/REPORT.md` | untracked scratch; sha256 `395e49e5…2d01ea81` |

Page numbers are those given by Oana's documents and by the tracked docs. I did not open `orru.pdf`.

**Naming.** `Annex-D1`, `Annex-D2`, `Annex-D3` are Oana's annex decisions; `D1`–`D11` are checklist rows of group D.

**Status vocabulary.**
- `matches`: the Lean item says what the source item says.
- `deviates-documented`: it differs, and a tracked file at bf095ab records the difference (a docstring, `docs/DESIGN_ALTERNATIVES.md`, `errata.md`, a blueprint node).
- `deviates-undocumented`: it differs, and no tracked file records it. A record only in the untracked `THEOREM58-*.md` files or in Oana's documents is named in the note.
- `unknown-needs-audit`: I could not decide by reading.

**Two references, two statuses.** The O24 print decides what the paper says; Oana's text and the annex decide what the corrected theorem says. A row never reduces the two to one status: each row carries a status against each reference, with "—" where a reference has no counterpart, and the verdict counts rows per status for each column separately.

**The statuses below are provisional.** They are my reading of both sides. No Lean was compiled in this planning session; the one permitted compile probe was not used, because nothing in n1 hinges on an elaboration unknown.

## 1. The theorem as printed and as corrected

**1.1 Printed** (paper L3189–3197, p. 40). "If ZKP a proof system for the relation R ⊇ R_cmz, then µCMZ is anonymous for n = poly(λ) attributes with advantage Adv^anon_{µCMZ,A,D}(λ, n) ≤ Adv^zk_{ZKP_cmz.iu,A′}(λ) + Adv^zk_{ZKP_cmz.p,D′}(λ) + Adv^ksnd_{ZKP_cmz.is,A″}(λ), where A, D are adversaries in the anonymity game and A′, A″, D′ are described in the proof."

**1.2 Corrected** (Oana L33–45). µCMZ is the scheme of Figure 9 with H ←$ G^× and r ←$ Z_p^× at issuance and presentation; the crs H ∈ G^× is fixed. Three hypotheses:
1. Three proof systems for the relations of Eqs. 9–11 at this H, exactly, each with a crs of its own, with simulators Sim_iu and Sim_p.
2. A straight-line extractor Ext_is for ZKP_cmz.is.
3. One programmable random oracle with three pairwise disjoint regions.

Conclusion: there is a simulator Sim = (Sim.I, Sim.P) such that for all p.p.t. A, D the printed bound holds, with the knowledge-soundness term indexed by Ext_is and with A′, D′, A″ built in the proof, each running A and D at most once.

| Change to the printed statement | Oana | Lean at bf095ab |
|---|---|---|
| H ←$ G^×; r ←$ Z_p^× at issuance and presentation | statement L33; notes 1, 2 (L314–320) | `hH : H ≠ 0`; `uniformUnits` in `credIssueUsr₂` and `credPresentCoins` |
| crs fixed first; the three advantages at this H | convention 4 (L103–112) | views with setup `fun _ => pure H` (departure 5); no crs of their own, finding P1 |
| three proof systems for the exact relations | hypothesis 1 (L35); **Annex-D1** (Annex L5–15) | `riuNIZKP`, `risNIZKP`, `rpNIZKP` over `riuRel`, `risRel`, `rpRel` |
| Sim_iu, Sim_p named | hypothesis 1; difference 4 (L56) | parameters `simIu`, `simP` |
| straight-line extractor; Adv^ksnd indexed by it | hypothesis 2 (L36); **Annex-D2** (Annex L17–27) | parameter `extIs`; `KSNDAdv … (TraceExtractor.toKSND …)` |
| one random oracle, three pairwise disjoint regions | hypothesis 3 (L37); **Annex-D3** (Annex L29–51); convention 3 | `Piu Pis Pp` and the nine hypotheses `hiu` to `his_p` |
| Definition 4.4 with the queried predicate φ′ and ⊥ after a failed issuance | conventions 1, 2 (L81–88); notes 17, 18 | `anonPresentImpl`, `anonIssuance` |
| ∃ Sim before ∀ A, D written out | L39; difference 9 (L61) | one closed simulator term |
| A′, D′, A″ built in the proof; at most one run of A and D; p.p.t. note | L43–45; difference 10 (L62) | three named reductions; no running-time statement |
| second term charged to ZKP_cmz.p | note 11 (L329); errata 16 | `rpNIZKP` in the second term |
| absolute differences in place of the printed one-sided steps | note 12 (L330) | `ProbComp.boolDistAdvantage` |

**1.3 The Lean statement** (`KVAC/Schemes/MicroCMZ/Anonymity/Statements.lean:48–77`, proof `sorry` at :78).
- **Parties.** The issuer adversary A is `issuer`, with two runs `prepare` and `respond`. D is the distinguisher. The user side is the honest user or the simulator. The three reductions are `anonIuRed`, `(anonPRedSim …).toZK (dsP …)` and `(anonIsRedSim …).toKSND (dsIs …)`.
- **Quantifier order.** `simIu`, `simP`, `extIs` come first. Then `gen`, `secParam`, `n`, `H`, keys, `m`, `φ`, `issuer`, `D`, the regions and their hypotheses. The simulator term `μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs` names none of the later ones.
- **Normalization.** `AnonAdv` and `ZKAdv` are the absolute difference of the two probabilities of output `true`, real-valued. `KSNDAdv` is a win probability in `ℝ≥0∞`, taken `.toReal`.
- **What it claims.** The inequality at one instance. No negligibility and no efficiency claim (execution plan L57–67).

## 2. Faithfulness map

### 2.1 Instance and quantifiers

| ID | Lean (bf095ab) | Source | Status | Note |
|---|---|---|---|---|
| A0 | binders of the theorem, Statements.lean:48–62 | the theorem on main, `git show 83f3a00:KVAC/Schemes/MicroCMZ/Anonymity.lean` L387–401 | matches | same binders in the same order; main concludes `∃ A' D' A''`, the named form supplies the three witnesses (execution plan A10 item 1) |
| A1 | `(H : G) (hH : H ≠ 0)`, :50 | Oana L33, note 2 L319–320; Figure 9 prints H ←$ G (paper L2598) | matches Oana; deviates-documented from print | departure 6 (`Anonymity.lean:137–148`), errata 13 |
| A2 | `hgen : gen ≠ 0`, :50 | Oana L252, L273; paper L897 | matches | tacit in print; departure 6 |
| A3 | `hkeys`, :51; `keygen`, `Construction.lean:220–227` | Definition 4.4, paper L2282; Figure 9, paper L2600 | matches | |
| A4 | `(m) (φ) (hφ : φ m = true)`, :52 | paper L2282–2286; Oana L77 | matches | Φ is every Boolean predicate (`Policy`, `Relations.lean:156–158`) |
| A5 | `issuer`, `D` with no efficiency predicate, :53–54 | Oana L39, difference 10 L62 | matches for the inequality | p.p.t. is not a Lean notion in delivery 1 |
| A6 | `{secParam n : ℕ}`, one instance | Oana L33 ("n = poly(λ)"), L39 | deviates-documented | the clause "µCMZ is anonymous" is O1 or delivery 2; `docs/DESIGN_ALTERNATIVES.md:515–535` |
| A7 | issuer as `prepare` and `respond`; `respond` may answer `none`; `Framework/Anonymity.lean:166–178` | paper L2288–2302; Oana L77 | deviates-documented | `docs/DESIGN_ALTERNATIVES.md:537–551`; the `none` answer is a Lean-only case |
| A8 | initial table `∅`, :65 | convention 3 L94 | deviates-documented | departure 7 (`Anonymity.lean:150–158`) |

### 2.2 Hypotheses on the proof systems

| ID | Lean | Source | Status | Note |
|---|---|---|---|---|
| B1 | exact relations: `riuNIZKP`, `risNIZKP`, `rpNIZKP` (`Anonymity.lean:181–193`); `riuRel`, `risRel`, `rpRel` (`Relations.lean:195–196, 365–368, 548–551`) | hypothesis 1 L35; Annex-D1, Annex L5–15; Eqs. 9–11, paper L2522–2550 | matches (code) | the prose is finding P2 |
| B2 | no crs beyond `H`: `ProofSystemFor` with `Crs := G` (`ProofSystems.lean:43–52, 81–92`), setup `fun _ => pure H` | hypothesis 1 L35 ("each has a crs of its own, sampled by its setup independently of H"); convention 4 L107, L112 | deviates-documented on the Lean side | Lean is the case of an empty own crs (departure 5; `Reductions.lean:29–30`; `docs/DESIGN_ALTERNATIVES.md:884–900`). Oana L112 describes main otherwise. Finding P1 |
| B3 | `simIu`, `simP` as parameters, :48–49; `Anonymity.lean:225–230, 237–244` | hypothesis 1 L35; difference 4 L56 | matches | |
| B4 | `extIs : RisExtractor HS πis`, :49; `Anonymity.lean:233–234, 247–249`; `TraceExtractor.toKSND`, `Composition.lean:82–90` | hypothesis 2 L36; Annex-D2, Annex L17–27 | matches Annex-D2; deviates-documented in two details | it reads the oracle table, a partial map without order (docstring of `HashSpec.Cache`, `Core/Hash.lean`), and may sample; departure 1; `docs/DESIGN_ALTERNATIVES.md:967–993` |
| B5 | `Piu Pis Pp`, :55; `hiu_is hiu_p his_p`, :62; `Region.Disjoint`, `Composition.lean:187–188` | hypothesis 3 L37 ("partitioned"); Annex-D3, Annex L42, L51 | matches, weaker in one point | pairwise disjoint, no covering asked |
| B6 | `hiu his hp` (:56, 58, 60; `ConfinedSystem`, `Composition.lean:207–216`), `hiuSim hpSim` (:57, 61; :219–221), `hext` (:59; :198–201) | hypothesis 3 L37; Annex-D3, Annex L42 | matches in content; deviates-undocumented in range | every field ranges over every crs value and every security parameter, and setup is confined too. Recorded only in `THEOREM58-PROOF-PLAN.md` (L296–300). Finding P3 |
| B7 | `hiu`, `hp.verify_confined`, `his.prove_confined`, `his_p` are not consumed by `dsP` or `dsIs` (`Reductions.lean:71–110`) | Annex-D3, Annex L48 | matches Oana's statement | already in the execution plan (S7: report, do not drop) |

### 2.3 Left side: the anonymity advantage and the simulator

| ID | Lean | Source | Status | Note |
|---|---|---|---|---|
| C1 | `AnonAdv`, `Framework/Anonymity.lean:307–313` | Definition 4.4, paper L2280–2312; Oana L122 | matches Oana | the displayed formula is garbled in `orru.txt` L2288–2306; the absolute value is not checked against the PDF |
| C2 | `anonGameReal` :275–284, `anonIssuance` :232–251 | Definition 4.4, left experiment; H0, Oana L124–125 | matches | |
| C3 | `anonGameSim` :292–298 | Definition 4.4, right experiment | matches | |
| C4 | `anonPresentImpl` :205–216 | paper L2308–2312; conventions 1, 2 L81–88; notes 17, 18 | matches Oana; deviates-documented from print | `docs/DESIGN_ALTERNATIVES.md:585–599` |
| C5 | one lazy oracle on a shared table; `AnonSimulator` :137–150; `anonROImpl` :221–224 | convention 3 L90–101, L95 | matches, narrower simulator | the Lean simulator reads and programs the table during its own moves only; `docs/DESIGN_ALTERNATIVES.md:570–583` |
| C6 | one simulator term, `Anonymity.lean:330–368` | Oana L39, difference 9 L61; paper L2281–2286 | matches | |
| C7 | `simI₁` :335–338 | Sim.I, Oana L74; note 4 | matches | |
| C8 | `simI₂` :340–356 | Sim.I, Oana L74; notes 5–7 L323–325; convention 2 L86 | matches | `U' = 0` is rejected first, as in Figure 9 (paper L2655, L2660) and `credIssueUsr₂` (`Credential.lean:146–157`); the extractor reads the table from before the verifier, as `ksndGame` does (`Extraction.lean:90–97`). Oana's text fixes neither point |
| C9 | `simP` :359–368 | Sim.P, Oana L75; notes 1, 8, 9, 16; errata 14, 15 | matches | |
| C10 | `μCMZSimState := Params G n × G × F`, :324 | st_Sim = (x₀, X_r, X⃗), Oana L74–75 | deviates-documented (representation) | `Anonymity.lean:318–320` |

### 2.4 Right side: the three terms and the reductions

| ID | Lean | Source | Status | Note |
|---|---|---|---|---|
| D1 | first term, :66–68; `ZKAdv`, `Security.lean:207–211` | Oana L41; §3.3, paper L2057–2075 | matches | `Prove` answers `none` off the relation: `docs/DESIGN_ALTERNATIVES.md:59–76` |
| D2 | second term, :69–72 | Oana L41; note 11 L329; errata 16 | matches | |
| D3 | third term, :73–77; `ksndGame`, `Extraction.lean:90–97` | Oana L41; Annex-D2; paper L2049–2054 | matches | |
| D4 | `anonIuRed`, `anonIuRedPresentImpl`, `Reductions.lean:126–167` | A′, Oana L130–152 | matches, except D8, D9 | |
| D5 | `anonPRedSim`, `anonPRedSimPresentImpl` :177–228, with `toZK` (`Composition.lean:361–394`) | D′, Oana L171–191 | matches, except D8, D9 | |
| D6 | `anonIsRedSim` :240–255, with `toKSND` (`Composition.lean:251–274`) | A″, Oana L214–223; note 19 | matches, except D8, D10 | |
| D7 | one `issuer.prepare`, one `issuer.respond`, one `D.run` per body (none in `anonIsRedSim`) | Oana L43, L152, L191, L223 | matches by reading | not a Lean statement |
| D8 | routing: `anonIuRed` forwards every oracle query (:165–166); `toZK` and `toKSND` keep a local table for `Piu` only | Oana L151, L190, L222; Annex L44–46 | deviates-documented | same distributions; `Reductions.lean:29–35`, `DocCore.lean:209–225` |
| D9 | `false` at :159 and `none` at :194 when `Prove` answers `none` | no counterpart (Oana L132–136, L173–177) | deviates-documented | dead branches; docstrings :145–146, :175 |
| D10 | `((0, 0, 0, 0), defaultRisProof HS πis H)` at :254 | no counterpart | deviates-documented | docstrings :112–116, :235–236 |
| D11 | algorithms at `H`; the game's crs is an index only (:29–33); the simulation oracles `riuSimulationOracle` (`Anonymity.lean:284–289`) and `riuSimulationOracleP` (:56–61) run `simIu` at the game's crs `H'` | convention 4 L108 | matches in effect | `H' = H` because every view's setup is `fun _ => pure H` (`Anonymity.lean:183, 188, 193`); EXEC row E0 |

### 2.5 The composition layer

| ID | Lean | Source | Status |
|---|---|---|---|
| E1 | `dsIs`, `Reductions.lean:71–86` | Annex L48 (H3) | matches |
| E2 | `dsP`, :95–110 | Annex L48 (H2) | matches |
| E3 | statement of `ksndSimAdv_le_ksndAdv_of_domainSeparated`, `Composition.lean:287–293`; `ksndSimGame` :152–160 | Oana L214–216, L234–235; Annex L36 | matches; proof `sorry` (phase C2) |
| E4 | statement of `zkSimAdv_eq_zkAdv_of_domainSeparated`, :413–417; `zkSimRun`, `ZKSimAdv`, `ZKDomainSeparated` :315–357 | Oana L193–201; Annex L35, L45 | matches; proof `sorry` (phase C3b) |
| E5 | `zkRun` (`Security.lean:174–179`); `ksndGame`; `KSNDExtractor` without adversary coins (`Extraction.lean:79–82`) | paper L2049–2075 | deviates-documented (`docs/DESIGN_ALTERNATIVES.md:109–140`; issue #282 as described in `THEOREM58-PROOF-PLAN.md:123–125`); no effect here |

### 2.6 Tracked prose about the theorem

| ID | Text | Against | Status | Note |
|---|---|---|---|---|
| G1 | "The printed theorem has no such hypothesis and holds for any proof system for `R ⊇ R_cmz`" (`Statements.lean:42–44`; `docs/KVACDocs/DocMicroCMZ.lean:1087–1088`) | Annex-D1, Annex L11, L15 | deviates-undocumented (prose) | "holds" asserts the printed theorem; the same sentence says no proof of the printed form exists. Finding P2 |
| G2 | seven departures, `Anonymity.lean:20–159` | Oana's ten differences, L49–62 | partly | no numbered departure for exact relations (difference 3, Annex-D1): the section text :171–178 cites "the reading of issue #176". None for difference 10 |
| G3 | regions called "the condition of Remark 5.9" (`Statements.lean:42`; `Anonymity.lean:72–125, 254–278`; `Composition.lean:276–286`) | Oana L308–310; Annex L31, L51 | deviates-documented (framing) | same hypothesis, other attribution |
| G4 | lead paragraph, `DocMicroCMZ.lean:984–988` | execution plan, question 6 (L583) | already decided | replaced in S7 |
| G5 | old file path in `docs/DESIGN_ALTERNATIVES.md:886, 997` and `errata.md:247` | execution plan L903–912, question 5, rule A3 | already decided | kept |

### 2.7 Provisional findings and their route

No finding changes a Lean declaration under the committed model. Each is a question to semar or a note; none is applied in n1.

- **P1, own crs (B2).** Lean proof systems have no crs beyond `H`. Oana's hypothesis 1 grants each one a crs of its own, and L112 says main's games sample it. For semar: keep the model and relay the mismatch to Oana, or generalize the proof-system type. I do not decide it; the plan proceeds under the committed model.
- **P2, prose on exact relations (G1, G2).** "holds for" in two places, and no departure records exactness with Annex-D1's reason. For semar.
- **P3, range of confinement (B6).** Stronger than "at this H"; not said in a tracked file. For semar.
- **P4, notes on the reference, for Oana.** The routing of D8. The simulator interface of C5. "Transcript" against table (B4). "Partitioned" against pairwise disjoint (B5). The table snapshot and check order of C8. The `none` reply and default output (A7, D10). The annex describes main at 83f3a00, where the conclusion is existential. Oana L122 calls the advantage `|p0 − p_sim|` "by Definition 4.4", while `Framework/Anonymity.lean:91–94` records that the paper writes a signed difference (row C1).

## 3. Hybrid map

Oana's proof has H0 to H5 and the simulated experiment. The execution plan has H0 to H3 and the simulated world. The two agree step for step up to H3. The plan's single equality "H3 = simulated world" composes Oana's three equalities p3 = p4, p4 = p5, p5 = p_sim, so no term of the bound is lost. Hybrids are proof-only objects (execution plan A11, L451–456); none is in the committed stack.

| Oana step | Bound | Lean objects | Phase (scratch step) | Spec objects | Hypotheses consumed | State |
|---|---|---|---|---|---|---|
| H0, L124–125 | — | `anonGameReal` | — | — | — | on main |
| H0 to H1, L127–162 | abs(p0 − p1) ≤ Adv^zk_iu(A′) | `hybridH1` over `h1Usr₁`; `zkGameReal_anonIuRed`, `zkGameSim_anonIuRed`, `advantage_H0_H1` | S1b, S3 (T8) | `anonIuRed` | `hφ` | not started |
| H1 to H2, L168–201 | abs(p1 − p2) ≤ Adv^zk_p(D′) | `hybridH2` over `h2Pres`; `advantage_H1_H2`; `zkSimAdv_eq_zkAdv_of_domainSeparated` | S1b, S4 (T5), C3b (T3), C1 (T1, T2) | `anonPRedSim`, `toZK`, `dsP` | `hiuSim`, `hp.setup_confined`, `hp.prove_confined`, `hpSim`, `hiu_p` | T1, T2 green in scratch; rest not started |
| H2 to H3, L207–235 | abs(p2 − p3) ≤ Pr[Bad] ≤ Adv^ksnd_is(A″) | `hybridH3` over `h3Usr₂`; `mx`, `k₂`, `k₃`, `bad`; `advantage_H2_H3`; `ksndSimAdv_le_ksndAdv_of_domainSeparated` | S1b, S5 (T6), C2 (T4), C1 | `anonIsRedSim`, `toKSND`, `dsIs` | `hiuSim`, `his.setup_confined`, `his.verify_confined`, `hext`, `hiu_is` | not started |
| H3 to H4, L241–257 | p4 = p3 | no Lean hybrid; `pedersen_bij`, `extract_unblind_eq`, `x0_pin` inside `hybridH3_eq_anonGameSim` | S6a, S6c (T9) | `simI₁`, `simI₂` | `hgen`, `hH`, `hkeys` | not started |
| H4 to H5, L263–285 | p5 = p4 | no Lean hybrid; `present_dist_eq`, its lift, the twin at the stored state `none` | S6a, S6b (T7) | `simP` | `hgen`, `hH`, `hkeys` | not started |
| H5 = simulated, L291–298 | p5 = p_sim | the join over the common prefix `pfx` | S6c (T9) | `anonGameSim` | — | not started |
| Sum, L122, L300–306 | the statement | `ProbComp.boolDistAdvantage_triangle`, three times | S7 | — | — | not started |

**Correspondence inside the last step** (execution plan L1608–1671).
- `hped` is Oana L252.
- `pfx` is L253 and L294.
- `hunb` is L254 and L277.
- `hx0` is "x₀ is the unique value", L74.
- `hpres` is L272–283.
- The twin at `none` is convention 2.
- The threaded table is L296.

The route never builds Oana's H4 credential from (x₀, u). It shows that the H3 credential is a valid MAC code on U, which is the identity of L254 read the other way.

## 4. Road to delivery 1

The execution plan's phases and order stand (L541–556). n1 is a reading step in front of S0-T3, for the reason the execution plan gives for its own order: a spec declaration that has to change is changed before a proof is written on it.

| Unit | What | Base | State on 2026-12-09 |
|---|---|---|---|
| C3a, S1a, S2 | the spec stack | `origin/main`, C3a, S1a | committed; tips 77f0f3f, 294e31c, bf095ab; PRs not opened |
| **n1** | **this audit** | no branch; no tracked change | this iteration |
| S0-T1, T2 | `Region` identities, one simulation-oracle query, one hash query | scratch | green; open until semar has read the report |
| S0-T3, T4, T5, T6, T8, T7, T9 | scratch proofs of the risky steps, in this order | scratch | not started |
| S1b | hybrids and guard lemmas | S1a | not started |
| S6a, S6b, S6c | algebra; one presentation and its lift; H3 = simulated world | `origin/main`; S1b and S6a; S6b | not started |
| C1, C2, C3b | oracle split; the two composition lemmas | `origin/main`; C1; C2 and C3a | not started |
| S3, S4, S5 | the three advantage steps | S1b; S1b and C3b; S1b and C2 | not started |
| S7 | assembly; the `sorry` of `μCMZ_anonymity` goes; docs edits | S2, S3, S4, S5, S6c | not started |

**Criterion of delivery 1.** After S7, C2 and C3b: guarded build green, and `#print axioms KVAC.Schemes.MicroCMZ.μCMZ_anonymity` prints `propext`, `Classical.choice`, `Quot.sound` only. The two composition lemmas must be proved too, or their `sorry` reaches the theorem through S4 and S5.

**Later iterations of this loop.** Each takes the next unit of the order above as one bounded executor plan, with the files and the branch the phase text names.

**Gates before n2.**
1. semar's answers to the audit's questions, if any is marked as needed before proof work.
2. semar has read `.thm58-spike-T/REPORT.md` for T1 and T2.
3. The write scope of the scratch steps: the execution plan compiles them in `.thm58-spike-T/`, which is outside this loop's stated write scope. The user decides where they are written.
4. Question 14 of the execution plan (base branch of the phases with code on two branches) before S6b.

**Later, out of scope now.** Delivery 2 (P3a, P1, P2, P3b): query budgets and the end theorem for efficient families, started after delivery 1. O1 (`AnonymousPoly`) is optional and only with semar.

## 5. Risks

1. **A late spec change.** If semar answers P1 or P3 with a type change, `ProofSystemFor` or `ConfinedSystem` on main changes, the stack is restacked and every scratch file is recompiled (execution plan L442–447). The audit is placed first to make this cheap.
2. **The two composition lemmas.** Their statements equate or bound games through a table split by regions. T3 and T4 have not run.
3. **The perfect step.** The execution plan gives no estimate before T7 and T9 (L565–567); the two equalities are argued on paper only.
4. **Unused hypotheses.** `hiu`, `hp.verify_confined`, `his.prove_confined`, `his_p` are not used by the proof. Whether the linter reports them at S7 is not checked.
5. **Claims in prose.** The lead paragraph and the "holds for" sentence say more than the inequality. The execution plan's rule on what each delivery claims (L57–67) applies to every later text.
6. **A moving reference.** Oana's proof is in progress. The pins of section 0 identify the version audited; a new version needs the diff re-audited.
7. **Text extraction.** `orru.txt` garbles displayed formulas. Rows that depend on them are marked.
8. **Base branches.** Six phases need code from two branches (question 14, open).
9. **Bijectivity of `· • gen` (S6a).** Deriving it from `gen ≠ 0` sent instance search non-terminating in another import context (`AlgebraicMAC.lean:66–71`), and the project otherwise carries it as a `Fact` hypothesis.

## Reuse audit

n1 proposes no declaration. Its scratch file holds `#print axioms` lines only. The table covers the road, so that later plans start from existing API. Searches were by name in VCVio at 5ed119b and in `KVAC/`; a search by name can miss an analog.

| Planned declaration (phase, consumer) | Existing API | Verdict |
|---|---|---|
| triangle step (S7) | `ProbComp.boolDistAdvantage_triangle (p q r : ProbComp Bool) : p.boolDistAdvantage r ≤ p.boolDistAdvantage q + q.boolDistAdvantage r`, VCVio `CryptoFoundations/SecExp.lean:139–140` | reuse |
| `abs_probOutput_sub_le_of_bad` (S5, `advantage_H2_H3`) | VCVio `identical_until_bad_with_flag`, `ProgramLogic/Relational/SimulateQ.lean:872–886`: two oracle implementations over `σ × Bool` under `[IsUniformSpec spec]`, conclusion on `tvDist` | justified local lemma: H2 and H3 differ in the continuation after a common prefix, not in an oracle implementation. Compiled in scratch, `.thm58-spike-T/SpikeT/Glue.lean:61–72`. VCVio `StateSeparating/IdenticalUntilBad.lean` was seen by theorem names only: re-check at S5 |
| `evalDist_bind_uniform_bijective`, `pedersen_bij` (S6a, S6c) | VCVio `OracleComp/Constructions/SampleableType.lean`: `evalDist_map_bijective_uniform_cross` (:194–197), `probOutput_bind_bijective_uniform_cross` (:89–93), `evalDist_bind_bijective_add_right_uniform (f) (hf : Function.Bijective f) (m : β) (cont) : 𝒟[do let x ← ($ᵗ α); cont (f x + m)] = 𝒟[do let y ← ($ᵗ β); cont y]` (:209–213) | adapter first: the commitment is `f s + m` with `f s = s • gen`, up to `add_comm`. Port the old-branch helper only for what these do not give |
| `smul_bijective_of_ne_zero` (S6a; consumers `pedersen_bij`, the C_V shift, uniform `U'`) | project convention: a `Fact (Function.Bijective (· • gen))` hypothesis, `KVAC/Schemes/MicroCMZ/AlgebraicMAC.lean:64–71`; injectivity by Mathlib `smul_left_injective` (precedent `AGMReduction/Core.lean:169`) | justified new lemma deriving bijectivity from `gen ≠ 0`; the tracked note at `AlgebraicMAC.lean:66–71` records that re-deriving surjectivity sent `IsSimpleAddGroup` / `LinearMap.range` instance search non-terminating (risk 9); the scratch copy in `.thm58-probes/SchemeSnippets.lean` is not in this checkout |
| `mulRightNonzero_bij`, uniform `U'` (S6a, S6b) | project, `KVAC/Schemes/MicroCMZ/OneMoreUnforgeability/TwoDLReduction.lean`: `evalDist_map_uniformNonzero (f : A → B) (hf : Function.Bijective f) (h0 : f 0 = 0) : 𝒟[f <$> uniformNonzero A] = 𝒟[uniformNonzero B]` (:403–406); `evalDist_uniformUnits_smul_gen : 𝒟[(fun η : F => η • gen) <$> uniformUnits F] = 𝒟[uniformNonzero G]` (:428–429, under `[Fact (Function.Bijective (fun x : F => x • gen))]`) | reuse or extend. They sit in another track's file: the import direction is a question for semar at S6a |
| the two `roImpl` lemmas (C2) | VCVio `QueryImpl.withCaching_run_some`, `withCaching_run_none`, `OracleComp/QueryTracking/CachingOracle.lean:49, 57` | reuse (already used in scratch per `.thm58-spike-T/REPORT.md`) |
| `simulateQ_split_eq_gen`, `simulateQ_split_eq`, five `Region` identities (C1; consumers C2, C3b) | VCVio theorem names with `split`, `run_merge`, `restrict`: one unrelated hit, `euf_cma_split_bound` | no analog found by name; justified new lemmas |
| query budgets (delivery 2) | VCVio `IsQueryBoundP` (`OracleComp/QueryTracking/QueryBound.lean:230`), `IsQueryBoundP.simulateQ_of_step` (:1480) | out of scope now |

## 6. What I did not verify

- `orru.pdf` was not opened. Page numbers are second-hand. The absolute value in Definition 4.4 and the layout of Eqs. 9–11 and Figure 9 rest on `orru.txt` and on Oana's transcription.
- Issues #3, #148, #149, #176, #272, #274, #282 were not read online. What I say about them comes from local files.
- No Lean was compiled by me. The build baseline (status 0, 3422 jobs, 12 `sorry` warnings) is the dispatch's.
- Read in part: `THEOREM58-PROOF-PLAN.md` (L1–360 of 1181), `THEOREM58-DECISIONS-TO-REVISIT.md` (L1–250 of 524), `.thm58-spike-T/REPORT.md` (L1–60), `errata.md` (items 13–17), `docs/DESIGN_ALTERNATIVES.md` (L515–600, 884–902, 967–1036), `docs/KVACDocs/DocCore.lean` (L100–240), `docs/KVACDocs/DocMicroCMZ.lean` (L972–1128), `Relations.lean` (the definitions cited).
- Not read: `KVAC/Core/NIZKP/Basic.lean`, `KVAC/Core/NIZKP/Construction.lean`.
- That `F` and `G` have the same number of elements under `SampleableGroup F G` is my inference from the class (`KVAC/Core/Group.lean:96`), not a cited lemma.
- `.thm58-probes/` and `agm-bridge-on-main` are not in this checkout. Statements the execution plan calls "compiled" there are unverified here.
