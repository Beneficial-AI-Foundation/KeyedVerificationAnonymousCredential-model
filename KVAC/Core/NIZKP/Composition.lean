/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Christiano Braga
-/
import KVAC.Core.NIZKP.Extraction
import VCVio.CryptoFoundations.Asymptotics.Negligible

/-!
# Knowledge soundness in the presence of other simulated proofs (Remark 5.9)

Hybrid H3 of Theorem 5.8 (§5.4, p. 41) extracts from a proof `π_is` that
the issuer produced after receiving a simulated `π_iu`. The §3.3 game
`ksndGame` offers the adversary no simulated proofs, so the property H3 uses is
`KSNDSimAdv`, knowledge soundness with a simulation oracle for another
proof system over the same random oracle. Remark 5.9 (§5.4, p. 42) names the
mirror case, `π_iu` after simulated `π_is`, the case of Theorem 5.10, and
asserts that knowledge soundness suffices for Schnorr proofs because "the
vector sizes mismatch". The lemma `ksndSimAdv_le_ksndAdv_of_domainSeparated`
states that assertion for any proof system, with the mismatch as the disjoint
regions of the random-oracle domain of `DomainSeparated`.
Hybrid H2 needs the same condition, since its reduction runs the simulator of
`ZKP_cmz.iu` inside the zero-knowledge game of `ZKP_cmz.p`.
The property H2 uses is `ZKSimAdv`, zero knowledge with a simulation oracle for
another proof system over the same random oracle. The lemma
`zkSimAdv_eq_zkAdv_of_domainSeparated` states that it equals the §3.3 advantage
`ZKAdv` of the reduction `ZKSimAdversary.toZK`, under the disjoint regions of
`ZKDomainSeparated`, which confines the prover and the simulator of the proof
system where `DomainSeparated` confines its verifier and its extractor.

**The discrepancy.** Theorem 5.8 (p. 40) is printed for any "proof system for
the relation R ⊇ R_cmz", and its proof holds under a condition of the kind that
the Remark describes, in the direction of hybrids H2 and H3: a proof of
`ZKP_cmz.p` or `ZKP_cmz.is` after simulated proofs of `ZKP_cmz.iu`. The Remark
treats the mirror case, extracting from `π_iu` after simulated `π_is` as in
Theorem 5.10, and asserts, without proof, that knowledge soundness suffices for
Schnorr proofs. The proof of Theorem 5.8 also needs the relation of `ZKP_cmz.is`
to agree with `R_cmz.is` (Eq. 10) on every statement that reaches extraction,
and `risNIZKP` takes `R_cmz.is` exactly: hybrid H3 (p. 41) checks the three
equations of Eq. 10 on the pair `(x₀, u)` that the extractor returns, and an
accepted `π_is` whose pair fails the check is charged to `Adv^ksnd`; H4 uses
two of the equations. Knowledge soundness for a larger relation gives a pair of
that relation only, which need not satisfy them. The formal theorem
`μCMZ_anonymity` makes the conditions used by this argument explicit.
`DomainSeparated` is the Remark's "different random oracles" within one oracle,
the mechanism the Remark names, and is wider than the Schnorr instance. The Remark's own
requirement, that the simulated proofs "cannot be turned into proofs" of the
other relation, and the Schnorr instance have no formal counterpart. The
instance waits for the compiled Σ-protocols of issue #3.

## Trace extractors

The knowledge-soundness extractor of §3.3 (p. 26) is white-box. It "takes as
input the random coins and the code of the p.p.t. adversary A", and
`KSNDExtractor` takes the adversary value as its first argument. The proof of
Theorem 5.8 (§5.4, p. 40) has the simulator `Sim.I` invoke the extractor on the
issuer's proof `π_is`. `Sim.I` runs inside the anonymity game, where it holds
the issuer's message and the random-oracle table and nothing else, and
Definition 4.4 fixes `Sim` before the adversary, so there is no adversary for
`Sim.I` to hand to a `KSNDExtractor`. Sections 2.6 (p. 21) and 9 (p. 77) name
straight-line extraction as the notion credentials need, while Theorem 5.8
prints the §3.3 advantage `Adv^ksnd`.

A `TraceExtractor` is what `Sim.I` can call. It is a function of the crs, the
statement, the proof and the random-oracle table, the partial map from queried
points to their answers. It never reruns the adversary. The map `toKSND` makes a
trace extractor a `KSNDExtractor` that ignores the adversary, so the printed
`Adv^ksnd` is defined for it and the bound of Theorem 5.8 keeps its printed
form. The lemma `KnowledgeSound.of_trace` states that knowledge soundness with a
trace extractor implies the §3.3 notion. Extractors carry no running-time bound,
so the converse holds as well (`TraceKnowledgeSound.of_knowledgeSound`). The
trace extractor `TraceExtractor.choose` returns a witness of the statement
whenever one exists, and its advantage is at most that of any white-box
extractor (`ksndAdv_choose_le`). So the two notions hold for the same proof
systems, as long as `OracleComp` carries no cost model, which issue #148 lists
as out of scope.

The converse is about existence, and it gives less than its form suggests in
two ways. First, knowledge soundness is a property of one extractor. The
extractor that returns `none` loses whenever the verifier accepts, also for a
proof system that has an extractor with advantage `0`. A theorem that runs a
trace extractor, as Theorem 5.8 does, therefore asks `KnowledgeSoundWith` of
the extractor that it runs, and the existence of another extractor does not
give it. Second, `TraceExtractor.choose` selects the witness with
`Classical.choice`, which gives no algorithm. For `R_cmz.is` (Eq. 10) at a
crs `H ≠ 0` its result holds the discrete logarithm of `X₀` to the base `H`.
If the extractor must be efficient, the trace form implies the §3.3 form and
the converse above does not apply: it makes no efficient trace extractor from
an efficient white-box one.
The §9 extractor never rewinds. It also reads the algebraic representations of
Equation 41 (p. 78), which the table does not hold, so the instantiation of
issue #3 must carry them in the proof or in the table.
-/

namespace KVAC.Core

open OracleComp OracleSpec ENNReal

/-! ## Trace extractors -/

/-- An extractor from the crs, the statement, the proof and the random-oracle
table as of the end of the adversary's run. Unlike
`KSNDExtractor` it does not receive the adversary, so the simulator of Theorem
5.8 can call it. See the module docstring. -/
abbrev TraceExtractor (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H))) : Type :=
  {secParam : Nat} → (crs : zkp.Crs secParam) → zkp.Stmt crs → zkp.Proof crs → H.Cache →
    ProbComp (Option (zkp.Witness crs))

/-- A trace extractor as a `KSNDExtractor` that ignores the adversary, so that the
printed `Adv^ksnd` applies to it. -/
def TraceExtractor.toKSND {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (e : TraceExtractor H zkp) : KSNDExtractor H zkp :=
  fun _ => e

/-- Knowledge soundness of O24 §3.3 (p. 26) with a given extractor. For every
adversary the efficiency predicate admits, the advantage is negligible in the
security parameter. -/
def KnowledgeSoundWith (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (dec : zkp.DecidableRelation) (isPPT : KSNDAdversary H zkp → Prop)
    (ext : KSNDExtractor H zkp) : Prop :=
  ∀ A : KSNDAdversary H zkp, isPPT A → negligible fun secParam => KSNDAdv H zkp ext A dec secParam

/-- Knowledge soundness of O24 §3.3 (p. 26), "there exists an extractor Ext". -/
def KnowledgeSound (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (dec : zkp.DecidableRelation) (isPPT : KSNDAdversary H zkp → Prop) : Prop :=
  ∃ ext : KSNDExtractor H zkp, KnowledgeSoundWith H zkp dec isPPT ext

/-- Knowledge soundness with a trace extractor, the hypothesis that the
anonymity simulator of §5.4 needs. -/
def TraceKnowledgeSound (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (dec : zkp.DecidableRelation) (isPPT : KSNDAdversary H zkp → Prop) : Prop :=
  ∃ e : TraceExtractor H zkp, KnowledgeSoundWith H zkp dec isPPT e.toKSND

/-- A trace extractor is a §3.3 extractor, so knowledge soundness with a trace
extractor implies the §3.3 notion. -/
theorem KnowledgeSound.of_trace {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    {dec : zkp.DecidableRelation} {isPPT : KSNDAdversary H zkp → Prop}
    (h : TraceKnowledgeSound H zkp dec isPPT) : KnowledgeSound H zkp dec isPPT :=
  let ⟨e, he⟩ := h
  ⟨e.toKSND, he⟩

/-- The trace extractor that returns a witness of the statement whenever the statement
has one. It reads neither the proof nor the random-oracle table. `Classical.choice`
selects the witness without providing an algorithm. -/
noncomputable def TraceExtractor.choose (H : HashSpec)
    (zkp : NIZKPSyntax (OracleComp (ZKRO H))) : TraceExtractor H zkp :=
  fun {_} crs x _ _ =>
    haveI := Classical.propDecidable (∃ w, zkp.relation crs x w)
    pure (if h : ∃ w, zkp.relation crs x w then some h.choose else none)

/-- If some extraction result is a valid witness of `x`, then the result of
`TraceExtractor.choose` at `x` is one. -/
private theorem witnessValid_choose {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (dec : zkp.DecidableRelation) {secParam : ℕ} (crs : zkp.Crs secParam) (x : zkp.Stmt crs)
    (w? : Option (zkp.Witness crs)) (h : witnessValid H zkp dec crs x w? = true) :
    witnessValid H zkp dec crs x
      (haveI := Classical.propDecidable (∃ w, zkp.relation crs x w)
       if h : ∃ w, zkp.relation crs x w then some h.choose else none) = true := by
  cases w? with
  | none => exact absurd h (by simp [witnessValid])
  | some w =>
    have hw : zkp.relation crs x w := by
      simpa [witnessValid] using h
    have hex : ∃ w, zkp.relation crs x w := ⟨w, hw⟩
    rw [dif_pos hex]
    simpa [witnessValid] using hex.choose_spec

/-- The end of the knowledge-soundness game after the adversary's run: the extractor `e`
returns `w?`, the verifier run `V` returns `v`, and the game is won when `v` holds and `w?`
is not a valid witness. Let `b` hold whenever some result of `e` is a valid witness. Then
the game that tests `b` in place of the validity of `w?` is won at most as often. -/
private theorem probOutput_ksnd_tail_mono {H : HashSpec}
    {zkp : NIZKPSyntax (OracleComp (ZKRO H))} {secParam : ℕ} (crs : zkp.Crs secParam)
    (x : zkp.Stmt crs) (dec : zkp.DecidableRelation)
    (e : ProbComp (Option (zkp.Witness crs))) (V : ProbComp (Bool × H.Cache)) (b : Bool)
    (hb : ∀ w? ∈ support e, witnessValid H zkp dec crs x w? = true → b = true) :
    Pr[= true | do let (v, _) ← V; pure (v && !b)] ≤
      Pr[= true | do
        let w? ← e
        let (v, _) ← V
        pure (v && !(witnessValid H zkp dec crs x w?))] := by
  have hconst : Pr[= true | do let (v, _) ← V; pure (v && !b)] =
      Pr[= true | do let _ ← e; let (v, _) ← V; pure (v && !b)] := by
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
  rw [hconst]
  refine probOutput_bind_mono fun w? hw => ?_
  refine probOutput_bind_mono fun r _ => ?_
  rcases r with ⟨v, c⟩
  have himp := hb w? hw
  cases v
  · simp only [Bool.false_and]
    exact le_rfl
  · cases hv : witnessValid H zkp dec crs x w?
    · simp only [Bool.true_and, Bool.not_false, probOutput_pure_self]
      exact probOutput_le_one
    · rw [himp hv]

/-- The advantage of an adversary against `TraceExtractor.choose` is at most its advantage
against any §3.3 extractor `ext`. With `TraceExtractor.choose` the game is won only when
the verifier accepts a statement that has no witness, and then it is won with `ext` too. -/
theorem ksndAdv_choose_le {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (dec : zkp.DecidableRelation) (ext : KSNDExtractor H zkp) (A : KSNDAdversary H zkp)
    (secParam : ℕ) :
    KSNDAdv H zkp (TraceExtractor.toKSND (TraceExtractor.choose H zkp)) A dec secParam ≤
      KSNDAdv H zkp ext A dec secParam := by
  unfold KSNDAdv ksndGame
  refine probOutput_bind_mono fun p _ => ?_
  rcases p with ⟨crs, c0⟩
  refine probOutput_bind_mono fun q _ => ?_
  rcases q with ⟨⟨x, π⟩, c1⟩
  simp only [TraceExtractor.toKSND, TraceExtractor.choose, pure_bind]
  exact probOutput_ksnd_tail_mono crs x dec (ext A crs x π c1) _ _
    fun w? _ h => witnessValid_choose dec crs x w? h

/-- The converse of `KnowledgeSound.of_trace`: the §3.3 notion gives knowledge soundness
with a trace extractor, namely `TraceExtractor.choose`. This is a statement about
existence. The proof gives no algorithm for `TraceExtractor.choose`. The extractor the §3.3
notion provides need not be a trace extractor (module docstring, *Trace extractors*). -/
theorem TraceKnowledgeSound.of_knowledgeSound {H : HashSpec}
    {zkp : NIZKPSyntax (OracleComp (ZKRO H))} {dec : zkp.DecidableRelation}
    {isPPT : KSNDAdversary H zkp → Prop} (h : KnowledgeSound H zkp dec isPPT) :
    TraceKnowledgeSound H zkp dec isPPT :=
  let ⟨ext, hext⟩ := h
  ⟨TraceExtractor.choose H zkp, fun A hA =>
    negligible_of_le (fun secParam => ksndAdv_choose_le dec ext A secParam) (hext A hA)⟩

/-! ## The simulation oracle -/

/-- A simulation oracle for proof systems other than `zkp`, over the shared
random-oracle cache, so that it may reprogram the table as a `ZKSimulator`
does. The queries are statements of the other relations and the answers their
simulated proofs. It is indexed by the crs of `zkp`, which the proof systems of
Figure 9 share. -/
structure SimulationOracle (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H))) where
  /-- The query type. -/
  Query : {secParam : Nat} → zkp.Crs secParam → Type
  /-- The oracle signature. -/
  spec : {secParam : Nat} → (crs : zkp.Crs secParam) → OracleSpec (Query crs)
  /-- The simulators of the other proof systems. -/
  impl : {secParam : Nat} → (crs : zkp.Crs secParam) →
    QueryImpl (spec crs) (StateT H.Cache ProbComp)

/-- The simulation oracle together with `ZKRO`. -/
abbrev KSNDSimSpec (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (simOracle : SimulationOracle H zkp) {secParam : Nat} (crs : zkp.Crs secParam) :
    OracleSpec (simOracle.Query crs ⊕ (ℕ ⊕ H.Dom)) :=
  simOracle.spec crs + ZKRO H

/-- The adversary of `ksndSimGame`. It outputs a statement and a proof for `zkp`
with access to the simulation oracle and the random oracle. -/
structure KSNDSimAdversary (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (simOracle : SimulationOracle H zkp) where
  run : {secParam : Nat} → (crs : zkp.Crs secParam) →
    OracleComp (KSNDSimSpec H zkp simOracle crs) (zkp.Stmt crs × zkp.Proof crs)

/-- `ksndGame` with the simulation oracle added to the adversary's
interface, the property hybrid H3 of Theorem 5.8 uses. The extractor and
`verify` receive the cache as of the end of the adversary's run, including the
points the simulators of the other systems programmed. -/
def ksndSimGame (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (simOracle : SimulationOracle H zkp) (e : TraceExtractor H zkp)
    (A : KSNDSimAdversary H zkp simOracle) (dec : zkp.DecidableRelation) (secParam : Nat) :
    ProbComp Bool := do
  let (crs, c0) ← (simulateQ (zkROImpl H) (zkp.setup secParam)).run ∅
  let ((x, π), c1) ← (simulateQ (simOracle.impl crs + zkROImpl H) (A.run crs)).run c0
  let w? ← e crs x π c1
  let (v, _) ← (simulateQ (zkROImpl H) (zkp.verify crs x π)).run c1
  pure (v && !(witnessValid H zkp dec crs x w?))

/-- The probability that `ksndSimGame` returns `true`. -/
noncomputable abbrev KSNDSimAdv (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (simOracle : SimulationOracle H zkp) (e : TraceExtractor H zkp)
    (A : KSNDSimAdversary H zkp simOracle) (dec : zkp.DecidableRelation) (secParam : Nat) :
    ℝ≥0∞ :=
  Pr[= true | ksndSimGame H zkp simOracle e A dec secParam]

/-! ## Domain separation, the condition of Remark 5.9 -/

/-- A region of the random-oracle domain. -/
abbrev Region (H : HashSpec) : Type := H.Dom → Bool

namespace Region

variable {H : HashSpec}

/-- The cache restricted to the region. Points outside it read `none`. -/
def restrict (P : Region H) (c : H.Cache) : H.Cache :=
  fun t => if P t then c t else none

/-- The cache that reads `c₁` inside the region and `c₂` outside it. -/
def merge (P : Region H) (c₁ c₂ : H.Cache) : H.Cache :=
  fun t => if P t then c₁ t else c₂ t

/-- Two regions share no point. -/
def Disjoint (P Q : Region H) : Prop :=
  ∀ t, P t = true → Q t = false

/-- A computation is confined to the region when its run from a cache `c` equals its run
from the restriction of `c` to the region, with the part of `c` outside the region merged
back into the final cache. Its result and its final cache inside the region then depend on
the restriction only, and every final cache agrees with `c` outside the region. This is an
equation on the result and the final cache, not a record of each access: a read outside the
region that affects neither, or a write outside it that the computation undoes before it
returns, is not excluded. -/
def Confined (P : Region H) {α : Type} (m : StateT H.Cache ProbComp α) : Prop :=
  ∀ c, m.run c = (m.run (P.restrict c) >>= fun ac => pure (ac.1, P.merge ac.2 c))

/-- Inside the region a merged cache reads its first argument. -/
theorem restrict_merge (P : Region H) (a b : H.Cache) :
    P.restrict (P.merge a b) = P.restrict a := by
  funext t
  simp only [merge, restrict]
  split_ifs <;> rfl

/-- A merge reads its first argument inside the region only. -/
theorem merge_merge_left (P : Region H) (a b c : H.Cache) :
    P.merge (P.merge a b) c = P.merge a c := by
  funext t
  simp only [merge]
  split_ifs <;> rfl

/-- A merge reads its second argument outside the region only. -/
theorem merge_merge_right (P : Region H) (a b c : H.Cache) :
    P.merge a (P.merge b c) = P.merge a c := by
  funext t
  simp only [merge]
  split_ifs <;> rfl

/-- A region disjoint from `P` reads the second argument of a merge at `P`. -/
theorem restrict_merge_of_disjoint {P Q : Region H} (h : P.Disjoint Q) (a b : H.Cache) :
    Q.restrict (P.merge a b) = Q.restrict b := by
  funext t
  by_cases hP : P t = true
  · simp [restrict, h t hP]
  · simp [merge, restrict, hP]

/-- Merges at two disjoint regions commute. -/
theorem merge_comm_of_disjoint {P Q : Region H} (h : P.Disjoint Q) (a b c : H.Cache) :
    Q.merge a (P.merge b c) = P.merge b (Q.merge a c) := by
  funext t
  by_cases hP : P t = true
  · simp [merge, hP, h t hP]
  · simp [merge, hP]

/-- A computation confined to `P`, on the table that is `loc` inside `P` and `glob` outside. -/
theorem Confined.run_merge {P : Region H} {α : Type} {m : StateT H.Cache ProbComp α}
    (hm : P.Confined m) (loc glob : H.Cache) :
    m.run (P.merge loc glob) = (fun r => (r.1, P.merge r.2 glob)) <$> m.run loc := by
  rw [hm (P.merge loc glob), hm loc, restrict_merge, map_bind]
  simp only [merge_merge_right, merge_merge_left, map_pure]

/-- A computation confined to `Q`, which is disjoint from `P`, does not see `loc`. -/
theorem Confined.run_merge_of_disjoint {P Q : Region H} (h : P.Disjoint Q) {α : Type}
    {m : StateT H.Cache ProbComp α} (hm : Q.Confined m) (loc glob : H.Cache) :
    m.run (P.merge loc glob) = (fun r => (r.1, P.merge loc r.2)) <$> m.run glob := by
  rw [hm (P.merge loc glob), hm glob, restrict_merge_of_disjoint h, map_bind]
  simp only [merge_comm_of_disjoint h, map_pure]

end Region

/-- A trace extractor confined to the region: on every table it is the same computation as
on the restriction of that table to the region. -/
def TraceExtractor.ConfinedTo {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (e : TraceExtractor H zkp) (P : Region H) : Prop :=
  ∀ {secParam : Nat} (crs : zkp.Crs secParam) (x : zkp.Stmt crs) (π : zkp.Proof crs)
    (c : H.Cache), e crs x π c = e crs x π (P.restrict c)

/-- `TraceExtractor.choose` does not read the table, so it is confined to every region. -/
theorem TraceExtractor.choose_confinedTo {H : HashSpec}
    {zkp : NIZKPSyntax (OracleComp (ZKRO H))} (P : Region H) :
    TraceExtractor.ConfinedTo (TraceExtractor.choose H zkp) P :=
  fun _ _ _ _ => rfl

/-- A proof system whose setup, prover and verifier are confined to a region,
the "different random oracles" of Remark 5.9 within one oracle. For a
Fiat–Shamir Σ-protocol the region is the transcript hashes of its statement
shape. -/
structure ConfinedSystem (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (P : Region H) : Prop where
  /-- Setup is confined. -/
  setup_confined : ∀ secParam : Nat, P.Confined (simulateQ (zkROImpl H) (zkp.setup secParam))
  /-- The prover is confined. -/
  prove_confined : ∀ {secParam : Nat} (crs : zkp.Crs secParam) (x : zkp.Stmt crs)
    (w : zkp.Witness crs), P.Confined (simulateQ (zkROImpl H) (zkp.prove crs x w))
  /-- The verifier is confined. -/
  verify_confined : ∀ {secParam : Nat} (crs : zkp.Crs secParam) (x : zkp.Stmt crs)
    (π : zkp.Proof crs), P.Confined (simulateQ (zkROImpl H) (zkp.verify crs x π))

/-- A zero-knowledge simulator confined to a region. -/
def ZKSimulatorConfinedTo {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (sim : ZKSimulator H zkp) (P : Region H) : Prop :=
  ∀ {secParam : Nat} (crs : zkp.Crs secParam) (x : zkp.Stmt crs), P.Confined (sim crs x)

/-- The "different random oracles" of Remark 5.9 within one oracle, the mechanism the
Remark names and not its requirement. The simulators of the other systems are confined to one
region, and setup, the verifier and the extractor of `zkp` to a disjoint one.
The Remark's "vector sizes mismatch" is the disjointness. -/
structure DomainSeparated (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (simOracle : SimulationOracle H zkp) (e : TraceExtractor H zkp) where
  /-- The region of the simulators of the other systems. -/
  simRegion : Region H
  /-- The region of `zkp`. -/
  region : Region H
  /-- The regions share no point. -/
  disjoint : simRegion.Disjoint region
  /-- The simulators of the other systems are confined to their region. -/
  sim_confined : ∀ {secParam : Nat} (crs : zkp.Crs secParam) (q : simOracle.Query crs),
    simRegion.Confined (simOracle.impl crs q)
  /-- Setup is confined to the region of `zkp`. -/
  setup_confined : ∀ secParam : Nat,
    region.Confined (simulateQ (zkROImpl H) (zkp.setup secParam))
  /-- The verifier is confined to the region of `zkp`. -/
  verify_confined : ∀ {secParam : Nat} (crs : zkp.Crs secParam) (x : zkp.Stmt crs)
    (π : zkp.Proof crs), region.Confined (simulateQ (zkROImpl H) (zkp.verify crs x π))
  /-- The extractor is confined to the region of `zkp` (`TraceExtractor.ConfinedTo`). -/
  ext_confined : e.ConfinedTo region

/-! ## The oracle split -/

/-- The split for any merge function. -/
theorem simulateQ_split_eq_gen {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    {σ τ ρ : Type} (merge : σ → τ → ρ)
    (shared : QueryImpl spec (StateT ρ ProbComp))
    (split : QueryImpl spec (StateT σ (OracleComp spec')))
    (outer : QueryImpl spec' (StateT τ ProbComp))
    (hstep : ∀ (q : ι) (loc : σ) (glob : τ),
      (shared q).run (merge loc glob) =
        (fun r => (r.1.1, merge r.1.2 r.2)) <$>
          (simulateQ outer ((split q).run loc)).run glob)
    {α : Type} (oa : OracleComp spec α) (loc : σ) (glob : τ) :
    (simulateQ shared oa).run (merge loc glob) =
      (fun r => (r.1.1, merge r.1.2 r.2)) <$>
        (simulateQ outer ((simulateQ split oa).run loc)).run glob := by
  rw [simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]
  exact (map_run_simulateQ_eq_of_query_map_eq
    ((outer.mapStateTBase split).flattenStateT) shared (fun p => merge p.1 p.2)
    (fun t s => by
      rw [hstep t s.1 s.2]
      simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, Functor.map_map])
    oa (loc, glob)).symm

/-- One shared table versus a private table for the region `P` with every other
query forwarded to the outer table. If each single query agrees, the whole run
agrees: the shared table is the merge of the private and the outer one. -/
theorem simulateQ_split_eq {H : HashSpec} (P : Region H) {ι ι' : Type}
    {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (shared : QueryImpl spec (StateT H.Cache ProbComp))
    (split : QueryImpl spec (StateT H.Cache (OracleComp spec')))
    (outer : QueryImpl spec' (StateT H.Cache ProbComp))
    (hstep : ∀ (q : ι) (loc glob : H.Cache),
      (shared q).run (P.merge loc glob) =
        (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
          (simulateQ outer ((split q).run loc)).run glob)
    {α : Type} (oa : OracleComp spec α) (loc glob : H.Cache) :
    (simulateQ shared oa).run (P.merge loc glob) =
      (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ outer ((simulateQ split oa).run loc)).run glob :=
  simulateQ_split_eq_gen P.merge shared split outer hstep oa loc glob

/-! ## The reduction of Remark 5.9 -/

/-- The reduction's random oracle. Queries inside the region go to a
lazy random oracle on the local table, every other query to the game's oracle. -/
def regionROImpl (H : HashSpec) (P : Region H) :
    QueryImpl (ZKRO H) (StateT H.Cache (OracleComp (ZKRO H)))
  | .inl i => StateT.lift (query (spec := ZKRO H) (.inl i))
  | .inr t => if P t then StateT.mk fun loc => liftM ((H.roImpl t).run loc)
      else StateT.lift (query (spec := ZKRO H) (.inr t))

/-- The reduction's simulation oracle. The simulators of the other
systems run on the local table. -/
def simulationOracleImpl {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (simOracle : SimulationOracle H zkp) {secParam : Nat} (crs : zkp.Crs secParam) :
    QueryImpl (simOracle.spec crs) (StateT H.Cache (OracleComp (ZKRO H))) :=
  fun q => StateT.mk fun loc => liftM ((simOracle.impl crs q).run loc)

/-- The reduction from `ksndSimGame` to `ksndGame`. It runs the adversary with
the simulation oracle, serving the simulation region from a local table that
starts empty. Applied to the adversary of hybrid H3 of Theorem 5.8, it is the
`A″` of p. 41. -/
def KSNDSimAdversary.toKSND {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    {simOracle : SimulationOracle H zkp} {e : TraceExtractor H zkp}
    (A : KSNDSimAdversary H zkp simOracle) (ds : DomainSeparated H zkp simOracle e) :
    KSNDAdversary H zkp where
  run crs :=
    (simulateQ (simulationOracleImpl simOracle crs + regionROImpl H ds.simRegion)
      (A.run crs)).run' ∅

/-- The reduction `KSNDSimAdversary.toKSND` with the simulation region `P` given directly,
for confinement that is asked only at the crs that setup can return
(`ksndSimGame_eq_ksndGame_of_confined`). `A.toKSND ds` is `A.toKSNDIn ds.simRegion`
(`KSNDSimAdversary.toKSND_eq_toKSNDIn`). -/
def KSNDSimAdversary.toKSNDIn {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    {simOracle : SimulationOracle H zkp} (A : KSNDSimAdversary H zkp simOracle)
    (P : Region H) : KSNDAdversary H zkp where
  run crs :=
    (simulateQ (simulationOracleImpl simOracle crs + regionROImpl H P) (A.run crs)).run' ∅

/-- `A.toKSND ds` is the reduction `A.toKSNDIn` at the simulation region of `ds`. -/
theorem KSNDSimAdversary.toKSND_eq_toKSNDIn {H : HashSpec}
    {zkp : NIZKPSyntax (OracleComp (ZKRO H))} {simOracle : SimulationOracle H zkp}
    {e : TraceExtractor H zkp} (A : KSNDSimAdversary H zkp simOracle)
    (ds : DomainSeparated H zkp simOracle e) : A.toKSND ds = A.toKSNDIn ds.simRegion :=
  rfl

section MergedTable

variable {H : HashSpec}

/-- A lifted computation leaves the outer table as it is: run from `glob` and merged at `P`,
it is `p` with its table merged with `glob`. -/
theorem map_merge_run_simulateQ_liftM (P : Region H) {α : Type} (p : ProbComp (α × H.Cache))
    (glob : H.Cache) :
    (fun r => (r.1.1, P.merge r.1.2 r.2)) <$> (simulateQ (zkROImpl H) (liftM p)).run glob =
      (fun r => (r.1, P.merge r.2 glob)) <$> p := by
  have h := runRO_liftM H glob p
  rw [runRO] at h
  rw [h, Functor.map_map]

/-- A simulation-oracle query confined to `P` gives the same result on the table
`P.merge loc glob` as `simulationOracleImpl`, which runs it on the local table `loc` and
leaves the outer table `glob` as it is. -/
theorem simulationOracleImpl_run_merge {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (simOracle : SimulationOracle H zkp)
    {secParam : Nat} (crs : zkp.Crs secParam) (P : Region H) (q : simOracle.Query crs)
    (hq : P.Confined (simOracle.impl crs q)) (loc glob : H.Cache) :
    (simOracle.impl crs q).run (P.merge loc glob) =
      (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ (zkROImpl H) ((simulationOracleImpl simOracle crs q).run loc)).run glob := by
  rw [simulationOracleImpl, StateT.run_mk, map_merge_run_simulateQ_liftM, hq.run_merge loc glob]

/-- The merge at the complement of `P` is the merge at `P` with its two tables swapped. -/
theorem Region.merge_not (P : Region H) (a b : H.Cache) :
    Region.merge (fun t => !P t) b a = P.merge a b := by
  funext t
  cases h : P t <;> simp [Region.merge, h]

/-- A query inside the region reads and writes the local table. -/
theorem roImpl_run_merge_of_mem (P : Region H) {t : H.Dom} (ht : P t = true)
    (loc glob : H.Cache) :
    (H.roImpl t).run (P.merge loc glob) =
      (fun r => (r.1, P.merge r.2 glob)) <$> (H.roImpl t).run loc := by
  have hr : (P.merge loc glob) t = loc t := by simp [Region.merge, ht]
  cases hl : loc t with
  | some u =>
    rw [HashSpec.roImpl, QueryImpl.withCaching_run_some _ (hr.trans hl),
      QueryImpl.withCaching_run_some _ hl, map_pure]
  | none =>
    rw [HashSpec.roImpl, QueryImpl.withCaching_run_none _ (hr.trans hl),
      QueryImpl.withCaching_run_none _ hl, Functor.map_map]
    congr 1
    funext u
    congr 1
    funext t'
    by_cases h : t' = t
    · subst h
      simp [Region.merge, ht]
    · simp [Region.merge, h]

/-- A query outside the region reads and writes the outer table. -/
theorem roImpl_run_merge_of_not_mem (P : Region H) {t : H.Dom} (ht : P t = false)
    (loc glob : H.Cache) :
    (H.roImpl t).run (P.merge loc glob) =
      (fun r => (r.1, P.merge loc r.2)) <$> (H.roImpl t).run glob := by
  simpa only [Region.merge_not] using
    roImpl_run_merge_of_mem (fun t => !P t) (t := t) (by simp [ht]) glob loc

/-- A forwarded query leaves the local table as it is: merged at `P`, its result is the
query answered from the outer table `glob`, with `loc` inside `P`. -/
theorem map_merge_run_simulateQ_lift_query (P : Region H) (t : ℕ ⊕ H.Dom) (loc glob : H.Cache) :
    (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ (zkROImpl H)
          ((StateT.lift (query (spec := ZKRO H) t) :
            StateT H.Cache (OracleComp (ZKRO H)) _).run loc)).run glob =
      (fun r => (r.1, P.merge loc r.2)) <$> (zkROImpl H t).run glob := by
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure,
    HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- One query of `ZKRO H` on the table `P.merge loc glob` gives what `regionROImpl H P`
gives: a point of `P` is answered from the local table `loc`, every other query from the
outer table `glob`. It holds for every region `P`. -/
theorem regionROImpl_run_merge (P : Region H) (t : ℕ ⊕ H.Dom) (loc glob : H.Cache) :
    (zkROImpl H t).run (P.merge loc glob) =
      (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ (zkROImpl H) ((regionROImpl H P t).run loc)).run glob := by
  rcases t with i | t
  · simp only [regionROImpl]
    rw [map_merge_run_simulateQ_lift_query]
    rfl
  · by_cases ht : P t = true
    · simp only [regionROImpl, if_pos ht, StateT.run_mk]
      rw [map_merge_run_simulateQ_liftM]
      exact roImpl_run_merge_of_mem P ht loc glob
    · simp only [regionROImpl, if_neg ht]
      rw [map_merge_run_simulateQ_lift_query]
      exact roImpl_run_merge_of_not_mem P (by simpa using ht) loc glob

end MergedTable

/-- A computation confined to `Q`, run from the empty table, leaves a region `P` disjoint
from `Q` empty: its result does not change when the empty table is merged into its final
table at `P`. -/
theorem Region.Confined.run_empty_of_disjoint {H : HashSpec} {P Q : Region H}
    (h : P.Disjoint Q) {α : Type} {m : StateT H.Cache ProbComp α} (hm : Q.Confined m) :
    m.run ∅ = (fun r => (r.1, P.merge ∅ r.2)) <$> m.run ∅ := by
  have h0 : P.merge ∅ ∅ = (∅ : H.Cache) := by
    funext t
    simp only [Region.merge, ite_self]
  have hr := Region.Confined.run_merge_of_disjoint h hm ∅ ∅
  rw [h0] at hr
  exact hr

/-- A trace extractor confined to `Q` does not see the local table of a region `P`
disjoint from `Q`: on the table `P.merge loc glob` it is the extractor on `glob`. -/
private theorem TraceExtractor.ConfinedTo.apply_merge_of_disjoint {H : HashSpec}
    {zkp : NIZKPSyntax (OracleComp (ZKRO H))} {e : TraceExtractor H zkp} {P Q : Region H}
    (h : P.Disjoint Q) {secParam : Nat} (crs : zkp.Crs secParam)
    (he : ∀ (x : zkp.Stmt crs) (π : zkp.Proof crs) (c : H.Cache),
      e crs x π c = e crs x π (Q.restrict c))
    (x : zkp.Stmt crs) (π : zkp.Proof crs) (loc glob : H.Cache) :
    e crs x π (P.merge loc glob) = e crs x π glob := by
  rw [he x π (P.merge loc glob), Region.restrict_merge_of_disjoint h loc glob]
  exact (he x π glob).symm

/-- Suppose that every query of the simulation oracle at `crs` is confined to `P`. Then a
computation with the simulation oracle and `ZKRO H`, run on the shared table
`P.merge loc glob` under the handlers of `ksndSimGame`, gives the same result as its run
under the two handlers of `KSNDSimAdversary.toKSND` from the local table `loc`, simulated by
`zkROImpl H` from the outer table `glob`. -/
private theorem simulateQ_ksndSimSpec_run_merge {H : HashSpec}
    {zkp : NIZKPSyntax (OracleComp (ZKRO H))} (simOracle : SimulationOracle H zkp)
    {secParam : Nat} (crs : zkp.Crs secParam) (P : Region H)
    (hsim : ∀ q, P.Confined (simOracle.impl crs q)) {α : Type}
    (oa : OracleComp (KSNDSimSpec H zkp simOracle crs) α) (loc glob : H.Cache) :
    (simulateQ (simOracle.impl crs + zkROImpl H) oa).run (P.merge loc glob) =
      (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ (zkROImpl H)
          ((simulateQ (simulationOracleImpl simOracle crs + regionROImpl H P) oa).run
            loc)).run glob := by
  refine simulateQ_split_eq P _ _ _ ?_ oa loc glob
  rintro (q | t) loc glob
  · exact simulationOracleImpl_run_merge simOracle crs P q (hsim q) loc glob
  · exact regionROImpl_run_merge P t loc glob

/-- **Domain separation at the crs that setup returns.** Let `P` and `Q` be disjoint regions.
Suppose that setup at `secParam` is confined to `Q` (`hsetup`), and that at every crs that
setup can return, the simulation oracle is confined to `P` (`hsim`), the verifier to `Q`
(`hverify`) and the extractor to `Q` (`hext`). Then `ksndSimGame` is the same
program as `ksndGame` played by the reduction `A.toKSNDIn P` with the extractor
`e.toKSND`. The hypotheses are asked at the crs of the game only: a system that leaves its
region at a crs that setup never returns meets them. `DomainSeparated` asks them at every
crs (`ksndSimGame_eq_ksndGame_of_domainSeparated`). -/
theorem ksndSimGame_eq_ksndGame_of_confined (H : HashSpec)
    (zkp : NIZKPSyntax (OracleComp (ZKRO H))) (simOracle : SimulationOracle H zkp)
    (e : TraceExtractor H zkp) (A : KSNDSimAdversary H zkp simOracle)
    (dec : zkp.DecidableRelation) (secParam : Nat) {P Q : Region H} (hPQ : P.Disjoint Q)
    (hsetup : Q.Confined (simulateQ (zkROImpl H) (zkp.setup secParam)))
    (hsim : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ q : simOracle.Query crs, P.Confined (simOracle.impl crs q))
    (hverify : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ (x : zkp.Stmt crs) (π : zkp.Proof crs),
        Q.Confined (simulateQ (zkROImpl H) (zkp.verify crs x π)))
    (hext : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ (x : zkp.Stmt crs) (π : zkp.Proof crs) (c : H.Cache),
        e crs x π c = e crs x π (Q.restrict c)) :
    ksndSimGame H zkp simOracle e A dec secParam =
      ksndGame H zkp e.toKSND (A.toKSNDIn P) dec secParam := by
  have hsetup' := Region.Confined.run_empty_of_disjoint hPQ hsetup
  rw [ksndSimGame, ksndGame]
  conv_lhs => rw [hsetup']
  rw [bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun p hp => ?_
  rcases p with ⟨crs, c0⟩
  have hcrs : crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨_, hp, rfl⟩
  dsimp only
  have hrun : (A.toKSNDIn P).run crs =
      (simulateQ (simulationOracleImpl simOracle crs + regionROImpl H P)
        (A.run crs)).run' ∅ := rfl
  rw [simulateQ_ksndSimSpec_run_merge simOracle crs P (hsim crs hcrs) (A.run crs) ∅ c0,
    bind_map_left, hrun, StateT.run'_eq, simulateQ_map, StateT.run_map, bind_map_left]
  refine bind_congr fun r => ?_
  rcases r with ⟨⟨⟨x, π⟩, cl⟩, cg⟩
  dsimp only [TraceExtractor.toKSND]
  rw [TraceExtractor.ConfinedTo.apply_merge_of_disjoint hPQ crs (hext crs hcrs) x π cl cg,
    Region.Confined.run_merge_of_disjoint hPQ (hverify crs hcrs x π) cl cg]
  refine bind_congr fun w => ?_
  rw [bind_map_left]

/-- Under domain separation, `ksndSimGame` is the same program as `ksndGame`, the
knowledge-soundness game, played by the reduction `A.toKSND ds` with the extractor
`e.toKSND`. -/
theorem ksndSimGame_eq_ksndGame_of_domainSeparated (H : HashSpec)
    (zkp : NIZKPSyntax (OracleComp (ZKRO H))) (simOracle : SimulationOracle H zkp)
    (e : TraceExtractor H zkp) (ds : DomainSeparated H zkp simOracle e)
    (A : KSNDSimAdversary H zkp simOracle) (dec : zkp.DecidableRelation) (secParam : Nat) :
    ksndSimGame H zkp simOracle e A dec secParam =
      ksndGame H zkp e.toKSND (A.toKSND ds) dec secParam :=
  ksndSimGame_eq_ksndGame_of_confined H zkp simOracle e A dec secParam ds.disjoint
    (ds.setup_confined secParam) (fun crs _ q => ds.sim_confined crs q)
    (fun crs _ x π => ds.verify_confined crs x π) (fun crs _ x π c => ds.ext_confined crs x π c)

/-- **Remark 5.9, at the crs that setup returns.** Under the hypotheses of
`ksndSimGame_eq_ksndGame_of_confined`, the advantage in `ksndSimGame` is bounded by the
printed `Adv^ksnd` of the reduction `A.toKSNDIn P`. -/
theorem ksndSimAdv_le_ksndAdv_of_confined (H : HashSpec)
    (zkp : NIZKPSyntax (OracleComp (ZKRO H))) (simOracle : SimulationOracle H zkp)
    (e : TraceExtractor H zkp) (A : KSNDSimAdversary H zkp simOracle)
    (dec : zkp.DecidableRelation) (secParam : Nat) {P Q : Region H} (hPQ : P.Disjoint Q)
    (hsetup : Q.Confined (simulateQ (zkROImpl H) (zkp.setup secParam)))
    (hsim : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ q : simOracle.Query crs, P.Confined (simOracle.impl crs q))
    (hverify : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ (x : zkp.Stmt crs) (π : zkp.Proof crs),
        Q.Confined (simulateQ (zkROImpl H) (zkp.verify crs x π)))
    (hext : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ (x : zkp.Stmt crs) (π : zkp.Proof crs) (c : H.Cache),
        e crs x π c = e crs x π (Q.restrict c)) :
    KSNDSimAdv H zkp simOracle e A dec secParam ≤
      KSNDAdv H zkp e.toKSND (A.toKSNDIn P) dec secParam :=
  le_of_eq (congrArg (fun g => Pr[= true | g])
    (ksndSimGame_eq_ksndGame_of_confined H zkp simOracle e A dec secParam hPQ hsetup hsim
      hverify hext))

/-- **Remark 5.9.** Under domain separation, knowledge soundness suffices.
The advantage in `ksndSimGame` is bounded by the printed `Adv^ksnd` of the
reduction `A.toKSND ds`.

**Proof outline.** Couple the two runs. Throughout, the shared cache of
`ksndSimGame` equals the reduction's local table on the simulation region and
the cache of `ksndGame` outside it. Each step preserves this, since the
simulators are confined to the simulation region and both tables sample
fresh points uniformly. The tables agree on the disjoint region of `zkp`.
By confinement, the verifier and the extractor depend on the table only
through this restriction, so the two win events agree. -/
theorem ksndSimAdv_le_ksndAdv_of_domainSeparated (H : HashSpec)
    (zkp : NIZKPSyntax (OracleComp (ZKRO H))) (simOracle : SimulationOracle H zkp)
    (e : TraceExtractor H zkp) (ds : DomainSeparated H zkp simOracle e)
    (A : KSNDSimAdversary H zkp simOracle) (dec : zkp.DecidableRelation) (secParam : Nat) :
    KSNDSimAdv H zkp simOracle e A dec secParam ≤
      KSNDAdv H zkp e.toKSND (A.toKSND ds) dec secParam := by
  exact le_of_eq (congrArg (fun g => Pr[= true | g])
    (ksndSimGame_eq_ksndGame_of_domainSeparated H zkp simOracle e ds A dec secParam))

/-! ## Zero knowledge with a simulation oracle -/

variable {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}

/-- The `Prove` oracle of `zkp` and the simulation oracle together with `ZKRO`. -/
abbrev ZKSimSpec (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (simOracle : SimulationOracle H zkp) {secParam : Nat} (crs : zkp.Crs secParam) :=
  ZKProveSpec H zkp crs + (simOracle.spec crs + ZKRO H)

/-- The adversary of `zkSimRun`. It outputs a guess bit with access to the
`Prove` oracle of `zkp`, the simulation oracle and the random oracle. -/
structure ZKSimAdversary (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (simOracle : SimulationOracle H zkp) where
  /-- The adversary's program, from the crs. -/
  run : {secParam : Nat} → (crs : zkp.Crs secParam) →
    OracleComp (ZKSimSpec H zkp simOracle crs) Bool

/-- `zkRun` with the simulation oracle added to the adversary's interface. The
`Prove` implementation, the simulators of the other systems and the random
oracle run on one shared cache, which starts as the cache that `setup` leaves. -/
def zkSimRun (simOracle : SimulationOracle H zkp) (A : ZKSimAdversary H zkp simOracle)
    (proveImpl : {secParam : Nat} → (crs : zkp.Crs secParam) →
      QueryImpl (ZKProveSpec H zkp crs) (StateT H.Cache ProbComp))
    (secParam : Nat) : ProbComp Bool := do
  let (crs, cache) ← (simulateQ (zkROImpl H) (zkp.setup secParam)).run ∅
  (simulateQ (proveImpl crs + (simOracle.impl crs + zkROImpl H)) (A.run crs)).run' cache

/-- The zero-knowledge advantage with a simulation oracle, the property hybrid
H2 of Theorem 5.8 uses. It is the distinguishing advantage between `zkSimRun`
with the real prover `zkProveReal` and `zkSimRun` with the simulator
`zkProveSim`. -/
noncomputable abbrev ZKSimAdv (simOracle : SimulationOracle H zkp)
    (decR : zkp.DecidableRelation) (A : ZKSimAdversary H zkp simOracle)
    (sim : ZKSimulator H zkp) (secParam : Nat) : ℝ :=
  ProbComp.boolDistAdvantage
    (zkSimRun simOracle A (fun crs => zkProveReal H zkp decR crs) secParam)
    (zkSimRun simOracle A (fun crs => zkProveSim H zkp decR sim crs) secParam)

/-- `DomainSeparated` for the zero-knowledge game with a simulation oracle. The
simulators of the other systems are confined to one region, and setup, the
prover and the simulator of `zkp` to a disjoint one. The two `Prove`
implementations of `ZKSimAdv` run the prover or the simulator of `zkp` and never
its verifier, so `prove_confined` and `zksim_confined` stand where
`DomainSeparated` has `verify_confined` and `ext_confined`. -/
structure ZKDomainSeparated (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (simOracle : SimulationOracle H zkp) (sim : ZKSimulator H zkp) where
  /-- The region of the simulators of the other systems. -/
  simRegion : Region H
  /-- The region of `zkp`. -/
  region : Region H
  /-- The regions share no point. -/
  disjoint : simRegion.Disjoint region
  /-- The simulators of the other systems are confined to their region. -/
  sim_confined : ∀ {secParam : Nat} (crs : zkp.Crs secParam) (q : simOracle.Query crs),
    simRegion.Confined (simOracle.impl crs q)
  /-- Setup is confined to the region of `zkp`. -/
  setup_confined : ∀ secParam : Nat,
    region.Confined (simulateQ (zkROImpl H) (zkp.setup secParam))
  /-- The prover is confined to the region of `zkp`. -/
  prove_confined : ∀ {secParam : Nat} (crs : zkp.Crs secParam) (x : zkp.Stmt crs)
    (w : zkp.Witness crs), region.Confined (simulateQ (zkROImpl H) (zkp.prove crs x w))
  /-- The simulator of `zkp` is confined to the region of `zkp`. -/
  zksim_confined : ZKSimulatorConfinedTo sim region

/-- The reduction's `Prove` oracle. Every query goes to the `Prove` oracle of
the zero-knowledge game, and the local table is left as it is. -/
def zkFwdProveImpl (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    {secParam : Nat} (crs : zkp.Crs secParam) :
    QueryImpl (ZKProveSpec H zkp crs) (StateT H.Cache (OracleComp (ZKAdvSpec H zkp crs))) :=
  fun q => StateT.lift (query (spec := ZKAdvSpec H zkp crs) (.inl q))

/-- The reduction's simulation oracle, `simulationOracleImpl` at the interface
of the zero-knowledge game. The simulators of the other systems run on the
local table. -/
def zkSimulationOracleImpl (simOracle : SimulationOracle H zkp) {secParam : Nat}
    (crs : zkp.Crs secParam) :
    QueryImpl (simOracle.spec crs) (StateT H.Cache (OracleComp (ZKAdvSpec H zkp crs))) :=
  fun q => StateT.mk fun loc => liftM ((simOracle.impl crs q).run loc)

/-- The reduction's random oracle, `regionROImpl` at the interface of the
zero-knowledge game. Queries inside the region go to a lazy random oracle on
the local table, every other query to the game's oracle. -/
def zkRegionROImpl (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H))) (P : Region H)
    {secParam : Nat} (crs : zkp.Crs secParam) :
    QueryImpl (ZKRO H) (StateT H.Cache (OracleComp (ZKAdvSpec H zkp crs))) :=
  fun t => StateT.mk fun loc => liftM ((regionROImpl H P t).run loc)

/-- The reduction from `zkSimRun` to `zkRun`. It runs the adversary with the
simulation oracle. A `Prove` query is forwarded to the game. A
simulation-oracle query runs on a local table that starts empty. A hash query
inside the simulation region is answered from the local table, and every other
query is forwarded. Applied to the adversary of hybrid H2 of Theorem 5.8, it
corresponds to the `D′` of the corrected proof (#274), with every random-oracle
query outside the simulation region forwarded. -/
def ZKSimAdversary.toZK {simOracle : SimulationOracle H zkp} {sim : ZKSimulator H zkp}
    (A : ZKSimAdversary H zkp simOracle) (ds : ZKDomainSeparated H zkp simOracle sim) :
    ZKAdversary H zkp where
  run crs :=
    (simulateQ (zkFwdProveImpl H zkp crs +
      (zkSimulationOracleImpl simOracle crs + zkRegionROImpl H zkp ds.simRegion crs))
      (A.run crs)).run' ∅

/-- The reduction `ZKSimAdversary.toZK` with the simulation region `P` given directly, for
confinement that is asked only at the crs that setup can return
(`zkSimRun_eq_zkRun_of_confined`). `A.toZK ds` is `A.toZKIn ds.simRegion`
(`ZKSimAdversary.toZK_eq_toZKIn`). -/
def ZKSimAdversary.toZKIn {simOracle : SimulationOracle H zkp}
    (A : ZKSimAdversary H zkp simOracle) (P : Region H) : ZKAdversary H zkp where
  run crs :=
    (simulateQ (zkFwdProveImpl H zkp crs +
      (zkSimulationOracleImpl simOracle crs + zkRegionROImpl H zkp P crs))
      (A.run crs)).run' ∅

/-- `A.toZK ds` is the reduction `A.toZKIn` at the simulation region of `ds`. -/
theorem ZKSimAdversary.toZK_eq_toZKIn {simOracle : SimulationOracle H zkp}
    {sim : ZKSimulator H zkp} (A : ZKSimAdversary H zkp simOracle)
    (ds : ZKDomainSeparated H zkp simOracle sim) : A.toZK ds = A.toZKIn ds.simRegion :=
  rfl

/-- `pure a` is confined to every region: it returns `a` and leaves the table as it is. -/
theorem Region.confined_pure (P : Region H) {α : Type} (a : α) :
    P.Confined (pure a : StateT H.Cache ProbComp α) := by
  intro c
  have hc : P.merge (P.restrict c) c = c := by
    funext t
    simp only [Region.merge, Region.restrict]
    split_ifs <;> rfl
  simp only [StateT.run_pure, pure_bind, hc]

/-- The map of a computation confined to `P` is confined to `P`. -/
theorem Region.Confined.map {P : Region H} {α β : Type} {m : StateT H.Cache ProbComp α}
    (hm : P.Confined m) (f : α → β) : P.Confined (f <$> m) := by
  intro c
  simp only [StateT.run_map]
  rw [hm c]
  simp only [map_bind, map_pure, bind_map_left]

/-- If the prover of `zkp` at `crs` is confined to `Q` on every statement and witness, then
every answer of `zkProveReal`, the `Prove` oracle of the real world, is confined to `Q`. -/
theorem zkProveReal_confined {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (decR : zkp.DecidableRelation) {Q : Region H} {secParam : Nat} (crs : zkp.Crs secParam)
    (hprove : ∀ x w, Q.Confined (simulateQ (zkROImpl H) (zkp.prove crs x w)))
    (q : ZKQuery H zkp crs) : Q.Confined (zkProveReal H zkp decR crs q) := by
  rcases q with ⟨x, w⟩
  simp only [zkProveReal]
  split_ifs
  · exact (hprove x w).map some
  · exact Region.confined_pure Q none

/-- If the simulator `sim` at `crs` is confined to `Q` on every statement, then every answer
of `zkProveSim`, the `Prove` oracle of the simulated world, is confined to `Q`. -/
theorem zkProveSim_confined {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (decR : zkp.DecidableRelation) (sim : ZKSimulator H zkp) {Q : Region H} {secParam : Nat}
    (crs : zkp.Crs secParam) (hsim : ∀ x, Q.Confined (sim crs x))
    (q : ZKQuery H zkp crs) : Q.Confined (zkProveSim H zkp decR sim crs q) := by
  rcases q with ⟨x, w⟩
  simp only [zkProveSim]
  split_ifs
  · exact (hsim x).map some
  · exact Region.confined_pure Q none

/-- Suppose that every answer of `proveImpl` is confined to `Q`, a region disjoint from `P`.
Then a `Prove` query gives the same result on the table `P.merge loc glob` as
`zkFwdProveImpl`, which forwards it to the `Prove` oracle of the game on the outer table
`glob` and leaves the local table `loc` as it is. The two worlds use it with `zkProveReal`
and with `zkProveSim` as `proveImpl`. -/
theorem hstep_prove {zkp : NIZKPSyntax (OracleComp (ZKRO H))} {P Q : Region H}
    (hPQ : P.Disjoint Q) {secParam : Nat} (crs : zkp.Crs secParam)
    (proveImpl : QueryImpl (ZKProveSpec H zkp crs) (StateT H.Cache ProbComp))
    (hconf : ∀ q, Q.Confined (proveImpl q)) (q : ZKQuery H zkp crs) (loc glob : H.Cache) :
    (proveImpl q).run (P.merge loc glob) =
      (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ (proveImpl + zkROImpl H) ((zkFwdProveImpl H zkp crs q).run loc)).run glob := by
  have hsq : simulateQ (α := (ZKProveSpec H zkp crs).Range q) (proveImpl + zkROImpl H)
      (query (spec := ZKAdvSpec H zkp crs) (.inl q) :
        OracleComp (ZKAdvSpec H zkp crs) ((ZKProveSpec H zkp crs).Range q)) = proveImpl q :=
    simulateQ_spec_query (proveImpl + zkROImpl H) (Sum.inl q)
  rw [Region.Confined.run_merge_of_disjoint hPQ (hconf q) loc glob]
  simp only [zkFwdProveImpl, StateT.run_lift, simulateQ_bind, hsq, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- A simulation-oracle query confined to `P` gives the same result on the table
`P.merge loc glob` as `zkSimulationOracleImpl` under the handlers `proveImpl + zkROImpl H` of
the zero-knowledge game: the query runs on the local table `loc`, and the outer table `glob`
stays as it is. It holds for every `proveImpl`. -/
theorem zkSimulationOracleImpl_run_merge {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    (simOracle : SimulationOracle H zkp) {secParam : Nat} (crs : zkp.Crs secParam)
    (proveImpl : QueryImpl (ZKProveSpec H zkp crs) (StateT H.Cache ProbComp))
    (P : Region H) (q : simOracle.Query crs)
    (hq : P.Confined (simOracle.impl crs q)) (loc glob : H.Cache) :
    (simOracle.impl crs q).run (P.merge loc glob) =
      (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ (proveImpl + zkROImpl H)
          ((zkSimulationOracleImpl simOracle crs q).run loc)).run glob := by
  rw [zkSimulationOracleImpl, StateT.run_mk,
    QueryImpl.simulateQ_liftM_eq_of_query (proveImpl + zkROImpl H) (unifFwdImpl H.spec)
      (fun _ => by rfl),
    unifFwdImpl.simulateQ_run, Functor.map_map, hq.run_merge loc glob]

/-- One query of `ZKRO H` on the table `P.merge loc glob` gives what
`zkRegionROImpl H zkp P crs` gives under the handlers `proveImpl + zkROImpl H` of the
zero-knowledge game: a point of `P` is answered from the local table `loc`, every other query
from the outer table `glob`. It holds for every region `P` and every `proveImpl`. -/
theorem zkRegionROImpl_run_merge {zkp : NIZKPSyntax (OracleComp (ZKRO H))}
    {secParam : Nat} (crs : zkp.Crs secParam)
    (proveImpl : QueryImpl (ZKProveSpec H zkp crs) (StateT H.Cache ProbComp))
    (P : Region H) (t : ℕ ⊕ H.Dom) (loc glob : H.Cache) :
    (zkROImpl H t).run (P.merge loc glob) =
      (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ (proveImpl + zkROImpl H) ((zkRegionROImpl H zkp P crs t).run loc)).run glob := by
  rw [zkRegionROImpl, StateT.run_mk,
    show simulateQ (proveImpl + zkROImpl H)
        (liftM ((regionROImpl H P t).run loc) : OracleComp (ZKAdvSpec H zkp crs) _) =
      simulateQ (zkROImpl H) ((regionROImpl H P t).run loc) from
      QueryImpl.simulateQ_add_liftComp_right proveImpl (zkROImpl H) _]
  exact regionROImpl_run_merge P t loc glob

/-- **Domain separation at the crs that setup returns.** Let `P` and `Q` be disjoint regions.
Suppose that setup at `secParam` is confined to `Q` (`hsetup`), and that at every crs that
setup can return, the simulation oracle is confined to `P` (`hsim`) and every answer of the
`Prove` oracle `proveImpl` to `Q` (`hconf`). Then `zkSimRun` with `proveImpl` is the same
program as `zkRun` with `proveImpl`, played by the reduction `A.toZKIn P`. The hypotheses
are asked at the crs of the game only; `ZKDomainSeparated` asks them at every crs
(`zkSimRun_eq_zkRun_of_domainSeparated`). -/
theorem zkSimRun_eq_zkRun_of_confined (simOracle : SimulationOracle H zkp)
    (A : ZKSimAdversary H zkp simOracle)
    (proveImpl : {secParam : Nat} → (crs : zkp.Crs secParam) →
      QueryImpl (ZKProveSpec H zkp crs) (StateT H.Cache ProbComp))
    (secParam : Nat) {P Q : Region H} (hPQ : P.Disjoint Q)
    (hsetup : Q.Confined (simulateQ (zkROImpl H) (zkp.setup secParam)))
    (hsim : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ q : simOracle.Query crs, P.Confined (simOracle.impl crs q))
    (hconf : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ q : ZKQuery H zkp crs, Q.Confined (proveImpl crs q)) :
    zkSimRun simOracle A proveImpl secParam = zkRun H zkp (A.toZKIn P) proveImpl secParam := by
  have hsetup' := Region.Confined.run_empty_of_disjoint hPQ hsetup
  rw [zkSimRun, zkRun]
  conv_lhs => rw [hsetup']
  rw [bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun p hp => ?_
  rcases p with ⟨crs, c0⟩
  have hcrs : crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨_, hp, rfl⟩
  dsimp only
  have hsplit : (simulateQ (proveImpl crs + (simOracle.impl crs + zkROImpl H)) (A.run crs)).run
        (P.merge ∅ c0) =
      (fun r => (r.1.1, P.merge r.1.2 r.2)) <$>
        (simulateQ (proveImpl crs + zkROImpl H)
          ((simulateQ (zkFwdProveImpl H zkp crs +
              (zkSimulationOracleImpl simOracle crs + zkRegionROImpl H zkp P crs))
            (A.run crs)).run ∅)).run c0 := by
    refine simulateQ_split_eq P _ _ _ ?_ (A.run crs) ∅ c0
    rintro (q | q | t) loc glob
    · exact hstep_prove hPQ crs (proveImpl crs) (hconf crs hcrs) q loc glob
    · exact zkSimulationOracleImpl_run_merge simOracle crs (proveImpl crs) P q
        (hsim crs hcrs q) loc glob
    · exact zkRegionROImpl_run_merge crs (proveImpl crs) P t loc glob
  have hrun : (A.toZKIn P).run crs =
      (simulateQ (zkFwdProveImpl H zkp crs +
        (zkSimulationOracleImpl simOracle crs + zkRegionROImpl H zkp P crs))
        (A.run crs)).run' ∅ := rfl
  rw [StateT.run'_eq, hsplit, hrun, StateT.run'_eq, StateT.run'_eq, simulateQ_map,
    StateT.run_map, Functor.map_map, Functor.map_map]

/-- Under domain separation, suppose that every answer of the `Prove` oracle `proveImpl`, at
every crs of the security parameter `secParam`, is confined to the region of `zkp`. Then
`zkSimRun` with `proveImpl` is the same program as `zkRun` with `proveImpl`, played by the
reduction `A.toZK ds`. The real and the simulated world use it with `zkProveReal` and with
`zkProveSim` as `proveImpl`. -/
theorem zkSimRun_eq_zkRun_of_domainSeparated (simOracle : SimulationOracle H zkp)
    (sim : ZKSimulator H zkp) (ds : ZKDomainSeparated H zkp simOracle sim)
    (A : ZKSimAdversary H zkp simOracle)
    (proveImpl : {secParam : Nat} → (crs : zkp.Crs secParam) →
      QueryImpl (ZKProveSpec H zkp crs) (StateT H.Cache ProbComp))
    (secParam : Nat)
    (hconf : ∀ (crs : zkp.Crs secParam) (q : ZKQuery H zkp crs),
      ds.region.Confined (proveImpl crs q)) :
    zkSimRun simOracle A proveImpl secParam = zkRun H zkp (A.toZK ds) proveImpl secParam :=
  zkSimRun_eq_zkRun_of_confined simOracle A proveImpl secParam ds.disjoint
    (ds.setup_confined secParam) (fun crs _ q => ds.sim_confined crs q)
    (fun crs _ q => hconf crs q)

/-- **Zero knowledge with a simulation oracle, at the crs that setup returns.** Under the
hypotheses of `zkSimRun_eq_zkRun_of_confined` on setup and the simulation oracle, suppose
that at every crs that setup can return, the prover of `zkp` (`hprove`) and the simulator
`sim` (`hzksim`) are confined to `Q`. Then `ZKSimAdv` equals the zero-knowledge advantage
`ZKAdv` of the reduction `A.toZKIn P`. -/
theorem zkSimAdv_eq_zkAdv_of_confined (simOracle : SimulationOracle H zkp)
    (sim : ZKSimulator H zkp) (A : ZKSimAdversary H zkp simOracle)
    (decR : zkp.DecidableRelation) (secParam : Nat) {P Q : Region H} (hPQ : P.Disjoint Q)
    (hsetup : Q.Confined (simulateQ (zkROImpl H) (zkp.setup secParam)))
    (hsim : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ q : simOracle.Query crs, P.Confined (simOracle.impl crs q))
    (hprove : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ (x : zkp.Stmt crs) (w : zkp.Witness crs),
        Q.Confined (simulateQ (zkROImpl H) (zkp.prove crs x w)))
    (hzksim : ∀ crs ∈ support ((simulateQ (zkROImpl H) (zkp.setup secParam)).run' ∅),
      ∀ x : zkp.Stmt crs, Q.Confined (sim crs x)) :
    ZKSimAdv simOracle decR A sim secParam = ZKAdv H zkp decR (A.toZKIn P) sim secParam := by
  rw [ZKSimAdv, ZKAdv, zkGameReal, zkGameSim,
    zkSimRun_eq_zkRun_of_confined simOracle A _ secParam hPQ hsetup hsim
      (fun crs hcrs q => zkProveReal_confined decR crs (hprove crs hcrs) q),
    zkSimRun_eq_zkRun_of_confined simOracle A _ secParam hPQ hsetup hsim
      (fun crs hcrs q => zkProveSim_confined decR sim crs (hzksim crs hcrs) q)]

/-- **Zero knowledge with a simulation oracle.** Under domain separation, the
zero-knowledge advantage with a simulation oracle, `ZKSimAdv`, equals the
zero-knowledge advantage `ZKAdv` of the reduction `A.toZK ds`.

**Proof outline.** Compare the run of `zkSimRun` with the run of `zkRun` on the
reduction, with the real prover and with the simulator of `zkp` alike. Couple the
two runs. Throughout, the shared cache of `zkSimRun` equals the reduction's local table
on the simulation region and the cache of `zkRun` outside it. This holds after
setup, which is confined to the region of `zkp` and so leaves the simulation
region empty, as the local table is at its start. Each query preserves it. The
simulators of the other systems are confined to the simulation region. The
`Prove` oracle in either world is confined to the disjoint region of `zkp`. A hash
query is answered from the table that holds its point, and both tables sample
fresh points uniformly. Both games discard the caches at the end, so the
adversary's bit has the same distribution in the two games, in each world, and
the two advantages are equal. -/
theorem zkSimAdv_eq_zkAdv_of_domainSeparated (simOracle : SimulationOracle H zkp)
    (sim : ZKSimulator H zkp) (ds : ZKDomainSeparated H zkp simOracle sim)
    (A : ZKSimAdversary H zkp simOracle) (decR : zkp.DecidableRelation) (secParam : Nat) :
    ZKSimAdv simOracle decR A sim secParam = ZKAdv H zkp decR (A.toZK ds) sim secParam := by
  rw [ZKSimAdv, ZKAdv, zkGameReal, zkGameSim,
    zkSimRun_eq_zkRun_of_domainSeparated simOracle sim ds A _ secParam
      (fun crs q => zkProveReal_confined decR crs (ds.prove_confined crs) q),
    zkSimRun_eq_zkRun_of_domainSeparated simOracle sim ds A _ secParam
      (fun crs q => zkProveSim_confined decR sim crs (ds.zksim_confined crs) q)]

end KVAC.Core
