/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Cost
import VCVio.OracleComp.QueryTracking.SubSpec

/-!
# Query budgets of the reductions of Theorem 5.8

The proof of Theorem 5.8 (§5.4, p. 41) bounds the anonymity advantage by the
advantages of three reductions: `A′` (`anonIuRed`) in the zero-knowledge game of
`ZKP_cmz.iu`, `D′` (`anonPRedSim` through `ZKSimAdversary.toZKIn`) in the
zero-knowledge game of `ZKP_cmz.p`, and `A″` (`anonIsRedSim` through
`KSNDSimAdversary.toKSNDIn`) in the knowledge-soundness game of `ZKP_cmz.is`, each at the
region `Piu` of the simulator of `ZKP_cmz.iu`. The budgets hold for every region and ask no
confinement. The theorems for an adversary with its instance name each reduction by its map of
`Cost.lean` (`anonIuRedAt`, `anonPRedAt`, `anonIsRedAt`), as the efficiency classes and the
statements over the security parameter do.
Each theorem below bounds the queries that one reduction makes on every run and every
sequence of answers. The bound is derived from the budgets of the anonymity adversary
(`AnonAt.Budgeted`: `q₁`, `q₂` and `qD` are the hash budgets of `prepare`, `respond` and
`D`, and `qP` is the `Present` budget of `D`) and, where the reduction runs them, from the
hash budgets `kp` of one run of `πp.prove` and `kv` of one run of `πis.verify`.
- `A′` makes at most one `Prove` query and at most `q₁ + q₂ + kv + qD + qP * kp` hash
  queries.
- `D′` makes at most `qP` `Prove` queries and at most `q₁ + q₂ + kv + qD` hash queries.
- `A″` makes at most `q₁ + q₂` hash queries. Its game has no `Prove` oracle.

Each theorem has a version `…_of_reachBudgeted` that asks the budgets of the adversary on
the runs of the interaction only (`AnonAt.ReachBudgeted`), and the theorem follows from it.
A reduction runs `respond` on the private state that its run of `prepare` returns and `D` on
the state that its run of `respond` returns, so the budgets at the states that no run reaches
are not used. The request is any request: in `A′` its proof is the answer to a `Prove` query.
The hash budgets `kp` and `kv` are asked at every crs, statement and witness or proof. The
reductions use them at the crs of the instance, `kv` on the proof of the response of the
issuer, in a statement that holds its `U'` and `V'`. The bound of Theorem 5.8 at one
security parameter, `μCMZ_anonymity`, and its hybrids read no budget.

A budget is a VCVio `IsQueryBoundP` bound with the query kinds of `Cost.lean`. Coin
queries are not counted. `toZKIn` and `toKSNDIn` run the simulator of `ZKP_cmz.iu` on a
local table, where it makes no hash query, and answer a hash query inside the simulation
region from that table without forwarding it, so a reduction through `toZKIn` or `toKSNDIn`
may make fewer hash queries than its bound.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

section HashSim

/-- The hash queries in a signature of the shape of `ZKSimSpec`: the `Prove` oracle, then a
simulation oracle, then `ZKRO`. A query is a hash query when it lies in the hash summand of
`ZKRO`. -/
private abbrev isHashSim {Q S ι D : Type} : Q ⊕ (S ⊕ (ι ⊕ D)) → Prop :=
  fun q => q.elim (fun _ => false) (fun r => r.elim (fun _ => false) Sum.isRight) = true

end HashSim

section Transfer

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {α : Type}

/-- A computation `oa` that makes at most `k` queries of a kind `p`, run under a handler `impl`
with no state, makes at most `k` queries of a kind `q` when the answer of `impl` to a query
`t` makes at most one query of kind `q` if `t` is of kind `p`, and none otherwise. This is
VCVio's `IsQueryBoundP.simulateQ_run_StateT_of_step` at the state `PUnit`. VCVio's stateless
`IsQueryBoundP.simulateQ_of_step` asks `IsUniformSpec` of the target signature; this lemma
asks nothing of it. A step that makes more than one query, as a presentation does, needs a
weighted bound, VCVio's `IsQueryBound.simulateQ_run_of_step`, as in
`anonIuRed_dist_isQueryBoundP`. -/
private theorem isQueryBoundP_simulateQ_stateless {impl : QueryImpl spec (OracleComp spec')}
    {oa : OracleComp spec α} {p : ι → Prop} [DecidablePred p] {q : ι' → Prop}
    [DecidablePred q] {k : ℕ} (h : IsQueryBoundP oa p k)
    (hstep : ∀ t, IsQueryBoundP (impl t) q (if p t then 1 else 0)) :
    IsQueryBoundP (simulateQ impl oa) q k := by
  have h' := IsQueryBoundP.simulateQ_run_StateT_of_step (q := q) h
    (impl := QueryImpl.liftTarget (StateT PUnit (OracleComp spec')) impl)
    (fun t _ => by
      rw [QueryImpl.liftTarget_apply, OracleComp.liftM_run_StateT, bind_pure_comp,
        isQueryBoundP_map_iff]
      exact hstep t) PUnit.unit
  rwa [simulateQ_liftTarget, OracleComp.liftM_run_StateT, bind_pure_comp,
    isQueryBoundP_map_iff] at h'

end Transfer

section Lifts

variable {H : HashSpec} {Q : Type} {spec₁ : OracleSpec Q} {α : Type}
variable {S : Type} {spec₂ : OracleSpec S}

/-- A coin computation lifted to `ZKRO H` makes no hash query. -/
private theorem isQueryBoundP_liftM_probComp_zkro (p : ProbComp α) :
    IsQueryBoundP (liftM p : OracleComp (ZKRO H) α) isHash 0 := by
  rw [← liftComp_eq_liftM]
  exact IsQueryBoundP.liftComp_subSpec (fun _ => ⟨False.elim, fun h => nomatch h⟩)
    (isQueryBoundP_false p 0)

/-- A computation over `ZKRO H` lifted to `spec₁ + ZKRO H` makes at most `k` queries of a kind
`q` when it makes at most `k` queries whose image under the right injection is of kind `q`. -/
private theorem isQueryBoundP_liftM_zkro_add (oa : OracleComp (ZKRO H) α)
    {q : Q ⊕ (ℕ ⊕ H.Dom) → Prop} [DecidablePred q] {k : ℕ}
    (h : IsQueryBoundP oa (fun t => q (.inr t)) k) :
    IsQueryBoundP (liftM oa : OracleComp (spec₁ + ZKRO H) α) q k := by
  rw [← liftComp_eq_liftM]
  exact IsQueryBoundP.liftComp_subSpec (fun _ => Iff.rfl) h

/-- A coin computation lifted to `spec₁ + ZKRO H` makes no query of a kind `q` that holds on no
coin query. -/
private theorem isQueryBoundP_liftM_probComp_add (p : ProbComp α)
    {q : Q ⊕ (ℕ ⊕ H.Dom) → Prop} [DecidablePred q] (hq : ∀ i, ¬ q (.inr (.inl i))) :
    IsQueryBoundP (liftM p : OracleComp (spec₁ + ZKRO H) α) q 0 := by
  change IsQueryBoundP (liftComp (liftComp p (spec₁ + unifSpec)) (spec₁ + ZKRO H)) q 0
  exact IsQueryBoundP.liftComp_subSpec (p := fun t => q (Sum.map id Sum.inl t))
    (fun t => by cases t <;> exact Iff.rfl)
    (IsQueryBoundP.liftComp_subSpec (fun t => ⟨False.elim, hq t⟩) (isQueryBoundP_false p 0))

/-- A computation over `ZKRO H` lifted to `spec₁ + (spec₂ + ZKRO H)` makes at most `k` queries
of a kind `q` when it makes at most `k` queries whose image under the two right injections is
of kind `q`. -/
private theorem isQueryBoundP_liftM_zkro_add_add (oa : OracleComp (ZKRO H) α)
    {q : Q ⊕ (S ⊕ (ℕ ⊕ H.Dom)) → Prop} [DecidablePred q] {k : ℕ}
    (h : IsQueryBoundP oa (fun t => q (.inr (.inr t))) k) :
    IsQueryBoundP (liftM oa : OracleComp (spec₁ + (spec₂ + ZKRO H)) α) q k := by
  change IsQueryBoundP (liftComp (liftM oa : OracleComp (spec₁ + ZKRO H) α)
    (spec₁ + (spec₂ + ZKRO H))) q k
  exact IsQueryBoundP.liftComp_subSpec (p := fun t => q (Sum.map id Sum.inr t))
    (fun t => by cases t <;> exact Iff.rfl)
    (isQueryBoundP_liftM_zkro_add (q := fun t => q (Sum.map id Sum.inr t)) oa h)

/-- A value that a computation over `ZKRO H` lifted to `spec₁ + ZKRO H` can return, the
computation can return. -/
private theorem mem_support_of_mem_support_liftM_add (oa : OracleComp (ZKRO H) α) {x : α}
    (hx : x ∈ support (liftM oa : OracleComp (spec₁ + ZKRO H) α)) : x ∈ support oa := by
  rwa [← liftComp_eq_liftM, support_liftComp] at hx

/-- The same for a computation over `ZKRO H` lifted to `spec₁ + (spec₂ + ZKRO H)`. -/
private theorem mem_support_of_mem_support_liftM_add_add (oa : OracleComp (ZKRO H) α) {x : α}
    (hx : x ∈ support (liftM oa : OracleComp (spec₁ + (spec₂ + ZKRO H)) α)) :
    x ∈ support oa := by
  change x ∈ support (liftComp (liftM oa : OracleComp (spec₁ + ZKRO H) α)
    (spec₁ + (spec₂ + ZKRO H))) at hx
  rwa [support_liftComp, ← liftComp_eq_liftM, support_liftComp] at hx

/-- A coin computation lifted to `spec₁ + (spec₂ + ZKRO H)` makes no query of a kind `q` that
holds on no coin query. -/
private theorem isQueryBoundP_liftM_probComp_add_add (p : ProbComp α)
    {q : Q ⊕ (S ⊕ (ℕ ⊕ H.Dom)) → Prop} [DecidablePred q]
    (hq : ∀ i, ¬ q (.inr (.inr (.inl i)))) :
    IsQueryBoundP (liftM p : OracleComp (spec₁ + (spec₂ + ZKRO H)) α) q 0 := by
  change IsQueryBoundP (liftComp (liftComp (liftComp p (spec₁ + unifSpec))
    (spec₁ + (spec₂ + unifSpec))) (spec₁ + (spec₂ + ZKRO H))) q 0
  exact IsQueryBoundP.liftComp_subSpec (p := fun t => q (Sum.map id (Sum.map id Sum.inl) t))
    (fun t => by rcases t with _ | _ | _ <;> exact Iff.rfl) (IsQueryBoundP.liftComp_subSpec
      (p := fun t => q (Sum.map id (fun i => Sum.inr (Sum.inl i)) t))
      (fun t => by cases t <;> exact Iff.rfl)
      (IsQueryBoundP.liftComp_subSpec (fun t => ⟨False.elim, hq t⟩) (isQueryBoundP_false p 0)))

end Lifts

section Wrappers

variable {H : HashSpec} {zkp : NIZKPSyntax (OracleComp (ZKRO H))}

/-- One query `t` to `regionROImpl H P` on the local table `loc` makes at most one hash query
when `t` is a hash query and none when `t` is a coin query. -/
private theorem regionROImpl_run_isQueryBoundP (P : Region H) (t : ℕ ⊕ H.Dom) (loc : H.Cache) :
    IsQueryBoundP ((regionROImpl H P t).run loc) isHash (if isHash t then 1 else 0) := by
  rcases t with i | d
  · exact (isQueryBoundP_query_iff _ _ _).2 (fun h => nomatch h)
  · refine IsQueryBoundP.mono (n := 1) ?_ (by rw [if_pos (show isHash (Sum.inr d) from rfl)])
    by_cases hP : P d = true
    · simp only [regionROImpl, if_pos hP, StateT.run_mk]
      exact (isQueryBoundP_liftM_probComp_zkro _).mono (Nat.zero_le _)
    · simp only [regionROImpl, hP]
      simp only [Bool.false_eq_true, if_false, StateT.run_lift]
      exact isQueryBoundP_bind (n := 1) (m := 0)
        ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
        (fun _ _ => isQueryBoundP_pure _ _ _)

/-- The reduction `A.toKSNDIn P` makes at most as many hash queries as the adversary `A`: the
simulation oracle runs on the local table and makes no hash query, and `regionROImpl` makes at
most one hash query for each hash query of `A`. -/
private theorem isQueryBoundP_toKSND_hash {simOracle : SimulationOracle H zkp}
    (A : KSNDSimAdversary H zkp simOracle) (P : Region H) {secParam : ℕ}
    (crs : zkp.Crs secParam) {q : ℕ} (hA : IsQueryBoundP (A.run crs) isHashIn q) :
    IsQueryBoundP ((A.toKSNDIn P).run crs) isHash q := by
  change IsQueryBoundP ((simulateQ (simulationOracleImpl simOracle crs +
    regionROImpl H P) (A.run crs)).run' ∅) isHash q
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step hA ?_ ∅
  rintro (t | t) s
  · exact (isQueryBoundP_liftM_probComp_zkro _).mono (Nat.zero_le _)
  · exact regionROImpl_run_isQueryBoundP P t s

/-- The reduction `A.toZKIn P` makes at most `q` `Prove` queries when the adversary `A` makes at
most `q`: `zkFwdProveImpl` forwards each `Prove` query of `A` as one `Prove` query, and the
simulation oracle and `zkRegionROImpl` make no `Prove` query. -/
private theorem isQueryBoundP_toZK_own {simOracle : SimulationOracle H zkp}
    (A : ZKSimAdversary H zkp simOracle) (P : Region H) {secParam : ℕ}
    (crs : zkp.Crs secParam) {q : ℕ} (hA : IsQueryBoundP (A.run crs) isOwn q) :
    IsQueryBoundP ((A.toZKIn P).run crs) isOwn q := by
  change IsQueryBoundP ((simulateQ (zkFwdProveImpl H zkp crs +
    (zkSimulationOracleImpl simOracle crs + zkRegionROImpl H zkp P crs))
    (A.run crs)).run' ∅) isOwn q
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step hA ?_ ∅
  rintro (t | t | t) s
  · refine IsQueryBoundP.mono (n := 1) ?_ (le_of_eq (if_pos rfl).symm)
    change IsQueryBoundP ((zkFwdProveImpl H zkp crs t).run s) isOwn 1
    simp only [zkFwdProveImpl, StateT.run_lift]
    exact isQueryBoundP_bind (n := 1) (m := 0)
      ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
      (fun _ _ => isQueryBoundP_pure _ _ _)
  · exact (isQueryBoundP_liftM_probComp_add _ (fun _ h => nomatch h)).mono (Nat.zero_le _)
  · exact (isQueryBoundP_liftM_zkro_add (q := isOwn) _
      ((isQueryBoundP_false _ 0).of_imp (fun _ h => nomatch h))).mono (Nat.zero_le _)

/-- The reduction `A.toZKIn P` makes at most `q` hash queries when the adversary `A` makes at
most `q` hash queries (`isHashSim`): `zkFwdProveImpl` and the simulation oracle make no hash
query, and `zkRegionROImpl` makes at most one hash query for each hash query of `A`. -/
private theorem isQueryBoundP_toZK_hash {simOracle : SimulationOracle H zkp}
    (A : ZKSimAdversary H zkp simOracle) (P : Region H) {secParam : ℕ}
    (crs : zkp.Crs secParam) {q : ℕ} (hA : IsQueryBoundP (A.run crs) isHashSim q) :
    IsQueryBoundP ((A.toZKIn P).run crs) isHashIn q := by
  change IsQueryBoundP ((simulateQ (zkFwdProveImpl H zkp crs +
    (zkSimulationOracleImpl simOracle crs + zkRegionROImpl H zkp P crs))
    (A.run crs)).run' ∅) isHashIn q
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_StateT_of_step hA ?_ ∅
  rintro (t | t | t) s
  · refine IsQueryBoundP.mono (n := 0) ?_ (Nat.zero_le _)
    change IsQueryBoundP ((zkFwdProveImpl H zkp crs t).run s) isHashIn 0
    simp only [zkFwdProveImpl, StateT.run_lift]
    exact isQueryBoundP_bind (n := 0) (m := 0)
      ((isQueryBoundP_query_iff _ _ _).2 fun h => nomatch h)
      (fun _ _ => isQueryBoundP_pure _ _ _)
  · exact (isQueryBoundP_liftM_probComp_add _ (fun _ h => nomatch h)).mono (Nat.zero_le _)
  · exact isQueryBoundP_liftM_zkro_add (q := isHashIn) _
      (regionROImpl_run_isQueryBoundP P t s)

end Wrappers

section OneParam

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-- The run of `anonIsRedSim` at a crs makes at most `q₁ + q₂` hash queries when `prepare` makes
at most `q₁` and `respond` at most `q₂` at every private state that `prepare` can return. Its
coins and its query to the simulation oracle are not hash queries. -/
private theorem anonIsRedSim_run_isQueryBoundP (simIu : ∀ n, RiuSimulator HS (πiu n)) {n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    {secParam : ℕ} (crs : (risNIZKP HS gen H πis).Crs secParam) {q₁ q₂ : ℕ}
    (h₁ : IsQueryBoundP (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m) isHash q₁)
    (h₂ : ∀ pre ∈ support (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m), ∀ μ,
      IsQueryBoundP (issuer.respond (secParam := secParam) (n := n) H pre μ) isHash q₂) :
    IsQueryBoundP ((anonIsRedSim HS gen πiu πis πp simIu H sk pp m φ issuer).run crs)
      isHashIn (q₁ + q₂) := by
  refine IsQueryBoundP.mono (n := q₁ + (0 + (0 + (q₂ + 0)))) ?_ (by omega)
  simp only [anonIsRedSim]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_zkro_add (q := isHashIn) _ h₁)
    fun pre hpre => ?_
  refine isQueryBoundP_bind
    (isQueryBoundP_liftM_probComp_add _ (fun _ h => nomatch h)) fun s _ => ?_
  refine isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 fun h => nomatch h)
    fun π _ => ?_
  refine isQueryBoundP_bind (isQueryBoundP_liftM_zkro_add (q := isHashIn) _
    (h₂ _ (mem_support_of_mem_support_liftM_add _ hpre) _)) ?_
  rintro ⟨_ | ⟨U', V', π'⟩, stA⟩ _ <;> exact isQueryBoundP_pure _ _ _

/-- The second move of the user in issuance, `credIssueUsr₂`, makes at most `kv` hash queries
when every run of `πis.verify` makes at most `kv`: it runs the verifier at most once, and its
coins are not hash queries. -/
private theorem credIssueUsr₂_isQueryBoundP {n : ℕ} (H : G) (st : F × G × Params G n)
    (resp : G × G × πis.Proof) {kv : ℕ}
    (hkv : ∀ H x π, IsQueryBoundP (πis.verify H x π) isHash kv) :
    IsQueryBoundP (credIssueUsr₂ HS H πis st resp) isHash kv := by
  obtain ⟨s, C', pp⟩ := st
  obtain ⟨U', V', π'⟩ := resp
  simp only [credIssueUsr₂]
  split
  · exact isQueryBoundP_pure _ _ _
  · refine isQueryBoundP_bind (m := 0) (hkv _ _ _) fun b _ => ?_
    split
    · exact isQueryBoundP_bind (n := 0) (m := 0) (isQueryBoundP_liftM_probComp_zkro _)
        (fun _ _ => isQueryBoundP_pure _ _ _)
    · exact isQueryBoundP_pure _ _ _

/-- The presentation of the user, `credPresentUsr`, makes at most `kp` hash queries when every
run of `πpn.prove` makes at most `kp`: it runs the prover once, and its coins are not hash
queries. -/
private theorem credPresentUsr_isQueryBoundP {n : ℕ} (H : G) (πpn : RpProofSystem HS G F n)
    (pp : Params G n) (m : Fin n → F) (σ : Code G) (φ' : Policy F n) {kp : ℕ}
    (hkp : ∀ H x w, IsQueryBoundP (πpn.prove H x w) isHash kp) :
    IsQueryBoundP (credPresentUsr HS gen H πpn pp m σ φ') isHash kp := by
  refine IsQueryBoundP.mono (n := 0 + (kp + 0)) ?_ (by omega)
  simp only [credPresentUsr]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_probComp_zkro _) fun c _ => ?_
  exact isQueryBoundP_bind (hkp _ _ _) (fun _ _ => isQueryBoundP_pure _ _ _)

/-- The answer of `anonIuRedPresentImpl`, the `Present` oracle of `A′` at the stored credential
`s?`, to one query `t` makes no `Prove` query. It makes at most `kp` hash queries when every
run of `(πp n).prove` makes at most `kp`: it runs `credPresentUsr` at most once. -/
private theorem anonIuRedPresentImpl_isQueryBoundP {n : ℕ} (H : G) {secParam : ℕ}
    (crs : (riuNIZKP HS gen H (πiu n)).Crs secParam) (pp : Params G n) (m : Fin n → F)
    (s? : Option (Code G))
    (t : AnonQuery (μCMZCredentialSyntax F HS gen πiu πis πp) (secParam := secParam)
      (n := n) H)
    {kp : ℕ} (hkp : ∀ H x w, IsQueryBoundP ((πp n).prove H x w) isHash kp) :
    IsQueryBoundP (anonIuRedPresentImpl HS gen πiu πis πp H crs pp m s? t) isOwn 0 ∧
      IsQueryBoundP (anonIuRedPresentImpl HS gen πiu πis πp H crs pp m s? t) isHashIn kp := by
  obtain ⟨φ'⟩ := t
  rcases s? with _ | σ
  · exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  · by_cases hφ : φ' m
    · simp only [anonIuRedPresentImpl, if_pos hφ]
      rw [isQueryBoundP_map_iff, isQueryBoundP_map_iff]
      exact ⟨isQueryBoundP_liftM_zkro_add (q := isOwn) _
          ((isQueryBoundP_false _ 0).of_imp (fun _ h => nomatch h)),
        isQueryBoundP_liftM_zkro_add (q := isHashIn) _
          (credPresentUsr_isQueryBoundP HS gen H (πp n) pp m σ φ' hkp)⟩
    · simp [anonIuRedPresentImpl, hφ]

/-- The handler of the oracles of `D` in `anonIuRed` at the stored credential `s?`: the
`Present` oracle `anonIuRedPresentImpl`, and the random oracle forwarded to the
zero-knowledge game of `ZKP_cmz.iu`. It is written with `HAdd.hAdd`: with the notation `+`,
elaboration of this definition does not finish. -/
private noncomputable abbrev anonIuRedDistImpl {n : ℕ} (H : G) {secParam : ℕ}
    (crs : (riuNIZKP HS gen H (πiu n)).Crs secParam) (pp : Params G n) (m : Fin n → F)
    (s? : Option (Code G)) :
    QueryImpl (AnonDistSpec HS (μCMZCredentialSyntax F HS gen πiu πis πp) (secParam := secParam)
        (n := n) H)
      (OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) crs)) :=
  HAdd.hAdd (anonIuRedPresentImpl HS gen πiu πis πp H crs pp m s?)
    (QueryImpl.ofLift (ZKRO HS) (OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) crs)))

/-- A computation `oa` with the oracles of `D`, run under the `Present` oracle
`anonIuRedPresentImpl` of `A′` at the stored credential `s?` and with its random-oracle queries
forwarded (`anonIuRedDistImpl`), makes no `Prove` query. Suppose that `oa` makes at most `qD`
hash queries and at most `qP` `Present` queries, and that every run of `(πp n).prove` makes at
most `kp` hash queries. Then the run makes at most `qD + qP * kp` hash queries: those of `oa`,
and those of at most one presentation for each `Present` query. -/
private theorem anonIuRed_dist_isQueryBoundP {n : ℕ} (H : G) {secParam : ℕ}
    (crs : (riuNIZKP HS gen H (πiu n)).Crs secParam) (pp : Params G n) (m : Fin n → F)
    (s? : Option (Code G)) {α : Type}
    (oa : OracleComp (AnonDistSpec HS (μCMZCredentialSyntax F HS gen πiu πis πp)
      (secParam := secParam) (n := n) H) α)
    {qD qP kp : ℕ} (hD : IsQueryBoundP oa isHashIn qD) (hP : IsQueryBoundP oa isOwn qP)
    (hkp : ∀ H x w, IsQueryBoundP ((πp n).prove H x w) isHash kp) :
    IsQueryBoundP (simulateQ (anonIuRedDistImpl HS gen πiu πis πp H crs pp m s?) oa) isOwn 0 ∧
      IsQueryBoundP (simulateQ (anonIuRedDistImpl HS gen πiu πis πp H crs pp m s?) oa) isHashIn
        (qD + qP * kp) := by
  constructor
  · refine isQueryBoundP_simulateQ_stateless (isQueryBoundP_false oa 0) ?_
    rintro (t | t)
    · exact (anonIuRedPresentImpl_isQueryBoundP HS gen πiu πis πp H crs pp m s? t hkp).1
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun h => nomatch h)
  · have h := IsQueryBound.simulateQ_run_of_step
      (canQuery' := fun (t : _ ⊕ (ℕ ⊕ HS.Dom)) (qb : ℕ) => ¬ isHashIn t ∨ 0 < qb)
      (cost' := fun t qb => if isHashIn t then qb - 1 else qb)
      (combine := fun b₁ b₂ : ℕ => b₁ + b₂) (mapBudget := fun b : ℕ × ℕ => b.1 + b.2 * kp)
      (stepBudget := fun t _ => if isHashIn t then 1 else if isOwn t then kp else 0)
      (impl := QueryImpl.liftTarget
        (StateT PUnit (OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) crs)))
        (anonIuRedDistImpl HS gen πiu πis πp H crs pp m s?))
      (IsQueryBoundP.and_isQueryBound_pair hD hP)
      (fun h₁ h₂ => isQueryBoundP_bind h₁ (fun x _ => h₂ x)) ?_ ?_ PUnit.unit
    · have h' : IsQueryBoundP _ isHashIn (qD + qP * kp) := h
      rwa [simulateQ_liftTarget, OracleComp.liftM_run_StateT, bind_pure_comp,
        isQueryBoundP_map_iff] at h'
    · intro t b s _
      change IsQueryBoundP _ isHashIn _
      rw [QueryImpl.liftTarget_apply, OracleComp.liftM_run_StateT, bind_pure_comp,
        isQueryBoundP_map_iff]
      rcases t with t | i | d
      · exact (anonIuRedPresentImpl_isQueryBoundP HS gen πiu πis πp H crs pp m s? t hkp).2
      · exact (isQueryBoundP_query_iff _ _ _).2 (fun h => nomatch h)
      · exact (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)
    · rintro (t | i | d) ⟨b₁, b₂⟩ ⟨h₁, h₂⟩
      · have hb : 0 < b₂ := h₂.resolve_left (not_not.mpr rfl)
        change kp + (b₁ + (b₂ - 1) * kp) = b₁ + b₂ * kp
        rw [Nat.add_comm kp, Nat.add_assoc, ← Nat.succ_mul,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hb]
      · exact Nat.zero_add _
      · have hb : 0 < b₁ := h₁.resolve_left (not_not.mpr rfl)
        change 1 + (b₁ - 1 + b₂ * kp) = b₁ + b₂ * kp
        omega

/-- The run of `anonIuRed` at a crs makes at most one `Prove` query and at most
`q₁ + q₂ + kv + qD + qP * kp` hash queries when `prepare` makes at most `q₁` hash queries,
`respond` at most `q₂` at every private state that `prepare` can return, `D` at most `qD` hash
queries and at most `qP` `Present` queries at every state that such a run of `respond` can
return, and every run of `(πp n).prove` and of `πis.verify` makes at most `kp` and `kv` hash
queries. Its coins are not hash queries. -/
private theorem anonIuRed_run_isQueryBoundP {n : ℕ} (H : G) (sk : Key F n) (pp : Params G n)
    (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    {secParam : ℕ} (crs : (riuNIZKP HS gen H (πiu n)).Crs secParam) {q₁ q₂ qD qP kp kv : ℕ}
    (h₁ : IsQueryBoundP (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m) isHash q₁)
    (h₂ : ∀ pre ∈ support (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m), ∀ μ,
      IsQueryBoundP (issuer.respond (secParam := secParam) (n := n) H pre μ) isHash q₂)
    (hD : ∀ pre ∈ support (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m), ∀ μ,
      ∀ r ∈ support (issuer.respond (secParam := secParam) (n := n) H pre μ),
        IsQueryBoundP (D.run (secParam := secParam) (n := n) H r.2) isHashIn qD)
    (hP : ∀ pre ∈ support (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m), ∀ μ,
      ∀ r ∈ support (issuer.respond (secParam := secParam) (n := n) H pre μ),
        IsQueryBoundP (D.run (secParam := secParam) (n := n) H r.2) isOwn qP)
    (hkp : ∀ H x w, IsQueryBoundP ((πp n).prove H x w) isHash kp)
    (hkv : ∀ H x π, IsQueryBoundP (πis.verify H x π) isHash kv) :
    IsQueryBoundP ((anonIuRed HS gen πiu πis πp H sk pp m φ issuer D).run crs) isOwn 1 ∧
      IsQueryBoundP ((anonIuRed HS gen πiu πis πp H sk pp m φ issuer D).run crs) isHashIn
        (q₁ + q₂ + kv + qD + qP * kp) := by
  have own0 : ∀ {β : Type} (ob : OracleComp (ZKRO HS) β),
      IsQueryBoundP (liftM ob : OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) crs) β)
        isOwn 0 := fun ob =>
    isQueryBoundP_liftM_zkro_add (q := isOwn) ob
      ((isQueryBoundP_false ob 0).of_imp (fun _ h => nomatch h))
  constructor
  · refine IsQueryBoundP.mono (n := 0 + (0 + (1 + (0 + (0 + 0))))) ?_ (by omega)
    simp only [anonIuRed]
    refine isQueryBoundP_bind (own0 _) fun pre hpre => ?_
    have hpre' := mem_support_of_mem_support_liftM_add _ hpre
    refine isQueryBoundP_bind
      (isQueryBoundP_liftM_probComp_add _ (fun _ h => nomatch h)) fun s _ => ?_
    refine isQueryBoundP_bind ((isQueryBoundP_query_iff isOwn _ _).2 fun _ => Nat.one_pos)
      fun r _ => ?_
    rcases r with _ | π
    · exact isQueryBoundP_pure _ _ _
    · refine isQueryBoundP_bind (own0 _) fun r hr => ?_
      obtain ⟨σ'?, stA⟩ := r
      have hr' := mem_support_of_mem_support_liftM_add _ hr
      rcases σ'? with _ | σ'
      all_goals
        refine isQueryBoundP_bind (n := 0) ?_ fun s? _ =>
          (anonIuRed_dist_isQueryBoundP HS gen πiu πis πp H crs pp m s? _
            (hD _ hpre' _ _ hr') (hP _ hpre' _ _ hr') hkp).1
      · exact isQueryBoundP_pure _ _ _
      · exact own0 _
  · refine IsQueryBoundP.mono (n := q₁ + (0 + (0 + (q₂ + (kv + (qD + qP * kp)))))) ?_
      (by omega)
    simp only [anonIuRed]
    refine isQueryBoundP_bind (isQueryBoundP_liftM_zkro_add (q := isHashIn) _ h₁)
      fun pre hpre => ?_
    have hpre' := mem_support_of_mem_support_liftM_add _ hpre
    refine isQueryBoundP_bind
      (isQueryBoundP_liftM_probComp_add _ (fun _ h => nomatch h)) fun s _ => ?_
    refine isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ _).2 fun h => nomatch h)
      fun r _ => ?_
    rcases r with _ | π
    · exact isQueryBoundP_pure _ _ _
    · refine isQueryBoundP_bind (isQueryBoundP_liftM_zkro_add (q := isHashIn) _ (h₂ _ hpre' _))
        fun r hr => ?_
      obtain ⟨σ'?, stA⟩ := r
      have hr' := mem_support_of_mem_support_liftM_add _ hr
      rcases σ'? with _ | σ'
      all_goals
        refine isQueryBoundP_bind (n := kv) ?_ fun s? _ =>
          (anonIuRed_dist_isQueryBoundP HS gen πiu πis πp H crs pp m s? _
            (hD _ hpre' _ _ hr') (hP _ hpre' _ _ hr') hkp).2
      · exact isQueryBoundP_pure _ _ _
      · exact isQueryBoundP_liftM_zkro_add (q := isHashIn) _
          (credIssueUsr₂_isQueryBoundP HS πis H _ σ' hkv)

/-- The answer of `anonPRedSimPresentImpl`, the `Present` oracle of `anonPRedSim` at the stored
credential `s?`, to one query `t` makes at most one `Prove` query and no hash query
(`isHashSim`): it makes the `Prove` query of at most one presentation, and its coins are not
hash queries. -/
private theorem anonPRedSimPresentImpl_isQueryBoundP (simIu : ∀ n, RiuSimulator HS (πiu n))
    {n : ℕ} (H : G) {secParam : ℕ} (crs : (rpNIZKP HS gen H (πp n)).Crs secParam)
    (pp : Params G n) (m : Fin n → F) (s? : Option (Code G))
    (t : AnonQuery (μCMZCredentialSyntax F HS gen πiu πis πp) (secParam := secParam)
      (n := n) H) :
    IsQueryBoundP (anonPRedSimPresentImpl HS gen πiu πis πp simIu H crs pp m s? t) isOwn 1 ∧
      IsQueryBoundP (anonPRedSimPresentImpl HS gen πiu πis πp simIu H crs pp m s? t)
        isHashSim 0 := by
  obtain ⟨φ'⟩ := t
  rcases s? with _ | σ
  · exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  · by_cases hφ : φ' m
    · simp only [anonPRedSimPresentImpl, if_pos hφ]
      constructor
      · refine isQueryBoundP_bind (n := 0) (m := 1)
          (isQueryBoundP_liftM_probComp_add_add _ (fun _ h => nomatch h)) fun c _ => ?_
        refine isQueryBoundP_bind (n := 1) (m := 0)
          ((isQueryBoundP_query_iff isOwn _ _).2 fun _ => Nat.one_pos) fun r _ => ?_
        rcases r with _ | π <;> exact isQueryBoundP_pure _ _ _
      · refine isQueryBoundP_bind (n := 0) (m := 0)
          (isQueryBoundP_liftM_probComp_add_add _ (fun _ h => nomatch h)) fun c _ => ?_
        refine isQueryBoundP_bind (n := 0) (m := 0)
          ((isQueryBoundP_query_iff isHashSim _ _).2 fun h => nomatch h) fun r _ => ?_
        rcases r with _ | π <;> exact isQueryBoundP_pure _ _ _
    · simp [anonPRedSimPresentImpl, hφ]

/-- The signature of `anonPRedSim` at the crs `crs`: the `Prove` oracle of `ZKP_cmz.p`, the
simulation oracle `riuSimulationOracleP` and `ZKRO`. -/
private abbrev anonPRedSimSpec (simIu : ∀ n, RiuSimulator HS (πiu n)) {n : ℕ} (H : G)
    {secParam : ℕ} (crs : (rpNIZKP HS gen H (πp n)).Crs secParam) :=
  ZKSimSpec HS (rpNIZKP HS gen H (πp n))
    (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n))) crs

/-- The handler of the oracles of `D` in `anonPRedSim` at the stored credential `s?`: the
`Present` oracle `anonPRedSimPresentImpl`, and the random oracle forwarded to the
zero-knowledge game of `ZKP_cmz.p`, written with `HAdd.hAdd` as `anonIuRedDistImpl` is. -/
private noncomputable abbrev anonPRedSimDistImpl (simIu : ∀ n, RiuSimulator HS (πiu n))
    {n : ℕ} (H : G) {secParam : ℕ} (crs : (rpNIZKP HS gen H (πp n)).Crs secParam) (pp : Params G n)
    (m : Fin n → F) (s? : Option (Code G)) :
    QueryImpl (AnonDistSpec HS (μCMZCredentialSyntax F HS gen πiu πis πp) (secParam := secParam)
        (n := n) H)
      (OracleComp (anonPRedSimSpec HS gen πiu πp simIu H crs)) :=
  HAdd.hAdd (anonPRedSimPresentImpl HS gen πiu πis πp simIu H crs pp m s?)
    (QueryImpl.ofLift (ZKRO HS) (OracleComp (anonPRedSimSpec HS gen πiu πp simIu H crs)))

/-- Suppose that a computation `oa` with the oracles of `D` makes at most `qD` hash queries and
at most `qP` `Present` queries. Then `oa`, run under the `Present` oracle
`anonPRedSimPresentImpl` of `anonPRedSim` at the stored credential `s?` and with its
random-oracle queries forwarded (`anonPRedSimDistImpl`), makes at most `qP` `Prove` queries,
at most one for each `Present` query, and at most `qD` hash queries (`isHashSim`), those of
`oa`. Both bounds are about the same run. -/
private theorem anonPRedSim_dist_isQueryBoundP (simIu : ∀ n, RiuSimulator HS (πiu n)) {n : ℕ}
    (H : G) {secParam : ℕ} (crs : (rpNIZKP HS gen H (πp n)).Crs secParam) (pp : Params G n)
    (m : Fin n → F) (s? : Option (Code G)) {α : Type}
    (oa : OracleComp (AnonDistSpec HS (μCMZCredentialSyntax F HS gen πiu πis πp)
      (secParam := secParam) (n := n) H) α)
    {qD qP : ℕ} (hD : IsQueryBoundP oa isHashIn qD) (hP : IsQueryBoundP oa isOwn qP) :
    IsQueryBoundP (simulateQ (anonPRedSimDistImpl HS gen πiu πis πp simIu H crs pp m s?) oa)
        isOwn qP ∧
      IsQueryBoundP (simulateQ (anonPRedSimDistImpl HS gen πiu πis πp simIu H crs pp m s?) oa)
        isHashSim qD := by
  constructor
  · refine isQueryBoundP_simulateQ_stateless hP ?_
    rintro (t | t)
    · exact (anonPRedSimPresentImpl_isQueryBoundP HS gen πiu πis πp simIu H crs pp m s? t).1
    · exact (isQueryBoundP_query_iff isOwn _ _).2 (fun h => nomatch h)
  · refine isQueryBoundP_simulateQ_stateless hD ?_
    rintro (t | i | d)
    · exact (anonPRedSimPresentImpl_isQueryBoundP HS gen πiu πis πp simIu H crs pp m s? t).2
    · exact (isQueryBoundP_query_iff isHashSim _ _).2 (fun h => nomatch h)
    · exact (isQueryBoundP_query_iff isHashSim _ _).2 (fun _ => Nat.one_pos)

/-- Suppose that `prepare` makes at most `q₁` hash queries, `respond` at most `q₂` at every
private state that `prepare` can return and every request, `D` at most `qD` hash queries and
at most `qP` `Present` queries at every state that such a run of `respond` can return, and
every run of `πis.verify` at most `kv` hash queries. Then the run of `anonPRedSim` at a crs
makes at most `qP` `Prove` queries and at most `q₁ + q₂ + kv + qD` hash queries
(`isHashSim`). Its coins and its query to the simulation oracle are neither. -/
private theorem anonPRedSim_run_isQueryBoundP (simIu : ∀ n, RiuSimulator HS (πiu n)) {n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    {secParam : ℕ} (crs : (rpNIZKP HS gen H (πp n)).Crs secParam) {q₁ q₂ qD qP kv : ℕ}
    (h₁ : IsQueryBoundP (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m) isHash q₁)
    (h₂ : ∀ pre ∈ support (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m), ∀ μ,
      IsQueryBoundP (issuer.respond (secParam := secParam) (n := n) H pre μ) isHash q₂)
    (hD : ∀ pre ∈ support (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m), ∀ μ,
      ∀ r ∈ support (issuer.respond (secParam := secParam) (n := n) H pre μ),
        IsQueryBoundP (D.run (secParam := secParam) (n := n) H r.2) isHashIn qD)
    (hP : ∀ pre ∈ support (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m), ∀ μ,
      ∀ r ∈ support (issuer.respond (secParam := secParam) (n := n) H pre μ),
        IsQueryBoundP (D.run (secParam := secParam) (n := n) H r.2) isOwn qP)
    (hkv : ∀ H x π, IsQueryBoundP (πis.verify H x π) isHash kv) :
    IsQueryBoundP ((anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D).run crs)
        isOwn qP ∧
      IsQueryBoundP ((anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D).run crs)
        isHashSim (q₁ + q₂ + kv + qD) := by
  have own0 : ∀ {β : Type} (ob : OracleComp (ZKRO HS) β),
      IsQueryBoundP (liftM ob : OracleComp (anonPRedSimSpec HS gen πiu πp simIu H crs) β)
        isOwn 0 := fun ob =>
    isQueryBoundP_liftM_zkro_add_add (q := isOwn) ob
      ((isQueryBoundP_false ob 0).of_imp (fun _ h => nomatch h))
  constructor
  · refine IsQueryBoundP.mono (n := 0 + (0 + (0 + (0 + (0 + qP))))) ?_ (by omega)
    simp only [anonPRedSim]
    refine isQueryBoundP_bind (own0 _) fun pre hpre => ?_
    have hpre' := mem_support_of_mem_support_liftM_add_add _ hpre
    refine isQueryBoundP_bind
      (isQueryBoundP_liftM_probComp_add_add _ (fun _ h => nomatch h)) fun s _ => ?_
    refine isQueryBoundP_bind ((isQueryBoundP_query_iff isOwn _ _).2 fun h => nomatch h)
      fun π _ => ?_
    refine isQueryBoundP_bind (own0 _) fun r hr => ?_
    obtain ⟨σ'?, stA⟩ := r
    have hr' := mem_support_of_mem_support_liftM_add_add _ hr
    rcases σ'? with _ | σ'
    all_goals
      refine isQueryBoundP_bind (n := 0) ?_ fun s? _ =>
        (anonPRedSim_dist_isQueryBoundP HS gen πiu πis πp simIu H crs pp m s? _
          (hD _ hpre' _ _ hr') (hP _ hpre' _ _ hr')).1
    · exact isQueryBoundP_pure _ _ _
    · exact own0 _
  · refine IsQueryBoundP.mono (n := q₁ + (0 + (0 + (q₂ + (kv + qD))))) ?_ (by omega)
    simp only [anonPRedSim]
    refine isQueryBoundP_bind (isQueryBoundP_liftM_zkro_add_add (q := isHashSim) _ h₁)
      fun pre hpre => ?_
    have hpre' := mem_support_of_mem_support_liftM_add_add _ hpre
    refine isQueryBoundP_bind
      (isQueryBoundP_liftM_probComp_add_add _ (fun _ h => nomatch h)) fun s _ => ?_
    refine isQueryBoundP_bind ((isQueryBoundP_query_iff isHashSim _ _).2 fun h => nomatch h)
      fun π _ => ?_
    refine isQueryBoundP_bind (isQueryBoundP_liftM_zkro_add_add (q := isHashSim) _
      (h₂ _ hpre' _)) fun r hr => ?_
    obtain ⟨σ'?, stA⟩ := r
    have hr' := mem_support_of_mem_support_liftM_add_add _ hr
    rcases σ'? with _ | σ'
    all_goals
      refine isQueryBoundP_bind (n := kv) ?_ fun s? _ =>
        (anonPRedSim_dist_isQueryBoundP HS gen πiu πis πp simIu H crs pp m s? _
          (hD _ hpre' _ _ hr') (hP _ hpre' _ _ hr')).2
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_liftM_zkro_add_add (q := isHashSim) _
        (credIssueUsr₂_isQueryBoundP HS πis H _ σ' hkv)

end OneParam

/-! ## Query budgets of the reductions -/

variable {F G : ℕ → Type}
variable [∀ lam, Field (F lam)] [∀ lam, Fintype (F lam)] [∀ lam, DecidableEq (F lam)]
  [∀ lam, SampleableType (F lam)] [∀ lam, DecidableEq (G lam)]
  [∀ lam, SampleableGroup (F lam) (G lam)]
variable (HS : ℕ → HashSpec) (gen : ∀ lam, G lam) (n : ℕ → ℕ)
variable (πiu : ∀ lam k, RiuProofSystem (HS lam) (G lam) (F lam) k)
  (πis : ∀ lam, RisProofSystem (HS lam) (G lam) (F lam))
  (πp : ∀ lam k, RpProofSystem (HS lam) (G lam) (F lam) k)

/-- The query budgets of `A′` (`anonIuRed`) from the budgets of the adversary on the runs of
the interaction (`AnonAt.ReachBudgeted`), as in `anonIuRed_isQueryBoundP`. `A′` runs `respond`
on the private state that its run of `prepare` returns, and `D` on the state that its run of
`respond` returns, so the budgets at the states that no run reaches are not used. -/
theorem anonIuRed_isQueryBoundP_of_reachBudgeted {lam : ℕ} (a : AnonAt HS gen n πiu πis πp lam)
    (c : AnonCost) (ha : a.ReachBudgeted c) (kp kv : ℕ)
    (hkp : ∀ H x w, IsQueryBoundP ((πp lam (n lam)).prove H x w) isHash kp)
    (hkv : ∀ H x π, IsQueryBoundP ((πis lam).verify H x π) isHash kv) :
    IsQueryBoundP ((anonIuRedAt a).A.run (secParam := lam) a.inst.H) isOwn 1 ∧
      IsQueryBoundP ((anonIuRedAt a).A.run (secParam := lam) a.inst.H) isHashIn
        (c.q₁ + c.q₂ + kv + c.qD + c.qP * kp) :=
  anonIuRed_run_isQueryBoundP (HS lam) (gen lam) (πiu lam) (πis lam) (πp lam) a.inst.H
    a.inst.sk a.inst.pp a.inst.m a.inst.φ a.adv.issuer a.adv.D a.inst.H ha.1 ha.2.1 ha.2.2.1
    ha.2.2.2 hkp hkv

/-- The query budgets of `A′` (`anonIuRed`), the reduction of the step from H0 to H1 of
Theorem 5.8 (§5.4, p. 41). Suppose that the adversary of `a` keeps the budgets of `c`
(`AnonAt.Budgeted`), that one run of `πp.prove` makes at most `kp` hash queries and one run
of `πis.verify` at most `kv`, at every input. Then `A′`, run at the crs `H` of the
instance of `a`, makes at most one `Prove` query and at most
`c.q₁ + c.q₂ + kv + c.qD + c.qP * kp` hash queries: those of `prepare` and `respond`, of the
verification of `π_is` in the unblinding, of `D`, and of one run of `πp.prove` for each
`Present` query of `D` that `A′` answers with a presentation. Coin queries are not
counted. -/
theorem anonIuRed_isQueryBoundP {lam : ℕ} (a : AnonAt HS gen n πiu πis πp lam) (c : AnonCost)
    (ha : a.Budgeted c) (kp kv : ℕ)
    (hkp : ∀ H x w, IsQueryBoundP ((πp lam (n lam)).prove H x w) isHash kp)
    (hkv : ∀ H x π, IsQueryBoundP ((πis lam).verify H x π) isHash kv) :
    IsQueryBoundP ((anonIuRedAt a).A.run (secParam := lam) a.inst.H) isOwn 1 ∧
      IsQueryBoundP ((anonIuRedAt a).A.run (secParam := lam) a.inst.H) isHashIn
        (c.q₁ + c.q₂ + kv + c.qD + c.qP * kp) :=
  anonIuRed_isQueryBoundP_of_reachBudgeted HS gen n πiu πis πp a c ha.reachBudgeted kp kv
    hkp hkv

/-- The query budgets of `D′` from the budgets of the adversary on the runs of the
interaction (`AnonAt.ReachBudgeted`), as in `anonPRedSim_toZK_isQueryBoundP`. -/
theorem anonPRedSim_toZK_isQueryBoundP_of_reachBudgeted
    (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k)) {lam : ℕ}
    (a : AnonAt HS gen n πiu πis πp lam) (c : AnonCost) (ha : a.ReachBudgeted c) (kv : ℕ)
    (hkv : ∀ H x π, IsQueryBoundP ((πis lam).verify H x π) isHash kv)
    (Piu : Region (HS lam)) :
    IsQueryBoundP ((anonPRedAt (simIu lam) Piu a).A.run (secParam := lam) a.inst.H) isOwn c.qP ∧
      IsQueryBoundP ((anonPRedAt (simIu lam) Piu a).A.run (secParam := lam) a.inst.H) isHashIn
        (c.q₁ + c.q₂ + kv + c.qD) := by
  have hrun := anonPRedSim_run_isQueryBoundP (HS lam) (gen lam) (πiu lam) (πis lam) (πp lam)
    (simIu lam) a.inst.H a.inst.sk a.inst.pp a.inst.m a.inst.φ a.adv.issuer a.adv.D a.inst.H
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2 hkv
  exact ⟨isQueryBoundP_toZK_own _ Piu _ hrun.1, isQueryBoundP_toZK_hash _ Piu _ hrun.2⟩

/-- The query budgets of `D′`, the reduction `ZKSimAdversary.toZKIn` of `anonPRedSim` at a
region `Piu`, of the step from H1 to H2 of Theorem 5.8 (§5.4, p. 41). Suppose that the
adversary of `a` keeps the budgets of `c` (`AnonAt.Budgeted`) and that one run of
`πis.verify` makes at most `kv` hash queries, at every input. Then `D′`, run at the crs `H`
of the instance of `a`, makes at most `c.qP` `Prove` queries, at most one for each `Present`
query of `D`, and at most `c.q₁ + c.q₂ + kv + c.qD` hash queries: those of `prepare` and
`respond`, of the verification of `π_is` in the unblinding, and of `D`. The simulator of
`ZKP_cmz.iu` runs on the local table of `toZKIn` and makes no hash query. Coin queries are not
counted. The bound holds for every region `Piu` and asks no confinement. -/
theorem anonPRedSim_toZK_isQueryBoundP (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k))
    {lam : ℕ}
    (a : AnonAt HS gen n πiu πis πp lam) (c : AnonCost) (ha : a.Budgeted c) (kv : ℕ)
    (hkv : ∀ H x π, IsQueryBoundP ((πis lam).verify H x π) isHash kv)
    (Piu : Region (HS lam)) :
    IsQueryBoundP ((anonPRedAt (simIu lam) Piu a).A.run (secParam := lam) a.inst.H) isOwn c.qP ∧
      IsQueryBoundP ((anonPRedAt (simIu lam) Piu a).A.run (secParam := lam) a.inst.H) isHashIn
        (c.q₁ + c.q₂ + kv + c.qD) :=
  anonPRedSim_toZK_isQueryBoundP_of_reachBudgeted HS gen n πiu πis πp simIu a c
    ha.reachBudgeted kv hkv Piu

/-- The query budget of `A″` from the budgets of the adversary on the runs of the interaction
(`AnonAt.ReachBudgeted`), as in `anonIsRedSim_toKSND_isQueryBoundP`. -/
theorem anonIsRedSim_toKSND_isQueryBoundP_of_reachBudgeted
    (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k)) {lam : ℕ}
    (a : AnonAt HS gen n πiu πis πp lam) (c : AnonCost) (ha : a.ReachBudgeted c)
    (Piu : Region (HS lam)) :
    IsQueryBoundP ((anonIsRedAt (simIu lam) Piu a).A.run (secParam := lam) a.inst.H) isHash
      (c.q₁ + c.q₂) :=
  isQueryBoundP_toKSND_hash _ Piu _
    (anonIsRedSim_run_isQueryBoundP (HS lam) (gen lam) (πiu lam) (πis lam) (πp lam) (simIu lam)
      a.inst.H a.inst.sk a.inst.pp a.inst.m a.inst.φ a.adv.issuer a.inst.H ha.1 ha.2.1)

/-- The query budget of `A″`, the reduction `KSNDSimAdversary.toKSNDIn` of `anonIsRedSim` at
a region `Piu`, of the step from H2 to H3 of Theorem 5.8 (§5.4, p. 41). Suppose that
the adversary of `a` keeps the budgets of `c` (`AnonAt.Budgeted`). Then `A″`, run at the crs
`H` of the instance of `a`, makes at most `c.q₁ + c.q₂` hash queries, those of `prepare` and
`respond`. It runs neither `D` nor a verifier, and the simulator of `ZKP_cmz.iu` runs on the
local table of `toKSNDIn` and makes no hash query. Coin queries are not counted. The bound
holds for every region `Piu` and asks no confinement. -/
theorem anonIsRedSim_toKSND_isQueryBoundP (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k))
    {lam : ℕ}
    (a : AnonAt HS gen n πiu πis πp lam) (c : AnonCost) (ha : a.Budgeted c)
    (Piu : Region (HS lam)) :
    IsQueryBoundP ((anonIsRedAt (simIu lam) Piu a).A.run (secParam := lam) a.inst.H) isHash
      (c.q₁ + c.q₂) :=
  anonIsRedSim_toKSND_isQueryBoundP_of_reachBudgeted HS gen n πiu πis πp simIu a c
    ha.reachBudgeted Piu

end KVAC.Schemes.MicroCMZ
