/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.HybridIu
import KVAC.Schemes.MicroCMZ.Anonymity.Algebra
import KVAC.Schemes.MicroCMZ.OneMoreUnforgeability.TwoDLReduction

/-!
# One presentation in the proof of Theorem 5.8, by the user and by the simulator

The proof of Theorem 5.8 (O24 §5.4, p. 41) ends with the hybrids H4 and H5. They replace the
commitment `C'` and the presentation elements by uniform ones, with equal output
distributions. This file holds the presentation part of that step for μCMZ. After
issuance the distinguisher queries the `Present` oracle. In hybrid H3 the oracle answers
with the presentation `h2Pres` on the stored credential `(U, V)`. In the simulated game it
answers with the presentation `simP` of `μCMZAnonSimulator` on the stored state
`(pp, C', x₀)`. The file compares the two when `(U, V)` is a valid MAC code with `U ≠ 0` and
`x₀` is the key's: first on one presentation, then on every run of the distinguisher.

- `anonDistImpl`. The handler of the distinguisher's two oracles in `anonGameRun`: the
  `Present` oracle `anonPresentImpl` and the random oracle `anonROImpl`.
- `present_evalDist_congr`. Let two presentation procedures have the same distribution over
  (presentation, next table) at two stored states, from every table and at every policy that
  `m` satisfies. Then every distinguisher has the same output distribution under the two
  handlers, run from these two stored states and one table.
- `present_evalDist_congr_none`. When no state is stored on either side, every distinguisher
  has the same output distribution under the two handlers, for all presentation procedures.
- `present_dist_eq`. Let `(U, V)` be a valid MAC code on `m` under the key `sk`, with
  `U ≠ 0`, and let `x₀` be the first component of `sk`. From every table, `h2Pres` at `(U, V)`
  and `simP` at `(pp, C', x₀)` have the same distribution over (presentation, next table).
- `present_lift_eq`. `present_evalDist_congr` applied to `present_dist_eq`.

The first three hold for every KVAC syntax. The last two are for μCMZ and take the
hypotheses `gen ≠ 0`, `H ≠ 0` and `(sk, pp)` in the support of `keygen H gen`.

## The two presentations

`h2Pres` samples `r ≠ 0`, `r'` and `r⃗`. It sets `U' = r • U`, `C_V = r • V + r' • H`,
`Cᵢ = mᵢ • U' + rᵢ • gen` and `Z = Σᵢ rᵢ • Xᵢ - r' • H`. The simulator samples `u' ≠ 0`, `C_V`
and `γ`. It sets `U' = u' • gen`, `Cᵢ = γᵢ • gen` and
`Z = x₀ • U' + u' • Xᵣ + Σᵢ γᵢ • Xᵢ - C_V`. Both then run the simulator of `ZKP_cmz.p` on the
statement `(U', X, C, Z, φ')` from the same table, and return `(U', C_V, C, π_p)`.

Write `U = u • gen` with `u ≠ 0` (`smul_bijective_of_ne_zero`). Three changes of variables,
one sample at a time, send the coins of `h2Pres` to those of the simulator:

- `u' = r * u`, a bijection of the nonzero scalars;
- `C_V = r • V + r' • H`, a bijection from `F` to `G` in `r'`, since `H ≠ 0`;
- `γᵢ = mᵢ * u' + rᵢ`, a shift.

Under them `U'`, `C_V` and `C` are the same on the two sides by construction. The two values
of `Z` are equal by the MAC equation `V = (x₀ + xᵣ + Σᵢ xᵢ * mᵢ) • U` and the key equations
`Xᵣ = xᵣ • gen` and `Xᵢ = xᵢ • gen`. The hypothesis `U ≠ 0` cannot be dropped. At `U = 0`
every `U'` of `h2Pres` is `0`, while the simulator's `U' = u' • gen` is nonzero, since
`u' ≠ 0` and `gen ≠ 0`.

## The lift

A query to `anonDistImpl` leaves the stored state as it was (`handler_snd_invariant`). So a
run of the distinguisher from `(c, s?)` is a run under a handler whose only state is the
table. On one query from one table, the two handlers so obtained have the same distribution
over (answer, next table). For a `Present` query this is the hypothesis on the two
presentations, or both answer `none`. For a random-oracle query both call `zkROImpl`. VCVio's
`evalDist_simulateQ_run_eq_of_impl_evalDist_eq` then gives the equality for the whole run.
The hypothesis on the two presentations is an equality of distributions, not of programs.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework ENNReal

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-- The handler of the distinguisher's two oracles in `anonGameRun`, for every KVAC syntax.
It is the sum of the `Present` oracle `anonPresentImpl`, with the presentation procedure
`pres`, and the random oracle `anonROImpl`. Its state is the pair of the random-oracle table
and the stored state, of type `Option S`. -/
abbrev anonDistImpl (kvac : KVACSyntax (OracleComp (ZKRO HS))) {secParam n : ℕ}
    (crs : kvac.Crs secParam n) (m : kvac.MsgVec crs) {S : Type}
    (pres : S → kvac.Pred crs → StateT HS.Cache ProbComp (kvac.PresentMsg crs)) :
    QueryImpl (AnonDistSpec HS kvac crs) (AnonComp HS S) :=
  HAdd.hAdd (anonPresentImpl HS kvac crs m pres) (anonROImpl HS S)

/-- `anonGameRun` runs the distinguisher under `anonDistImpl`, from the table and the stored
state that issuance leaves. -/
example (kvac : KVACSyntax (OracleComp (ZKRO HS))) (issuer : AnonIssuer HS kvac)
    (D : AnonDistinguisher HS kvac issuer.StA) {secParam n : ℕ} (crs : kvac.Crs secParam n)
    (sk : kvac.Sk crs) (pp : kvac.Pp crs) (m : kvac.MsgVec crs) (φ : kvac.Pred crs)
    {U S : Type} (usr₁ : StateT HS.Cache ProbComp (U × kvac.IssueMsg crs))
    (usr₂ : U → kvac.BlindCred crs → StateT HS.Cache ProbComp (Option S))
    (pres : S → kvac.Pred crs → StateT HS.Cache ProbComp (kvac.PresentMsg crs))
    (c₀ : HS.Cache) :
    anonGameRun HS kvac issuer D crs sk pp m φ usr₁ usr₂ pres c₀ = (do
      let (stA, s?, cache) ← anonIssuance HS kvac issuer crs sk pp m φ usr₁ usr₂ c₀
      (simulateQ (anonDistImpl HS kvac crs m pres) (D.run crs stA)).run' (cache, s?)) :=
  rfl

/-- The lift of one presentation to every distinguisher, for every KVAC syntax. Suppose that
`pres₁` at the stored state `s₁` and `pres₂` at the stored state `s₂` have the same
distribution over (presentation, next table), from every table and at every policy `φ'`
that `m` satisfies. Then every `D`, run under the handler `anonDistImpl` from `(c, some s₁)`
with `pres₁` and from `(c, some s₂)` with `pres₂`, has the same output distribution, for
every table `c`. The two stored states may have different types. -/
theorem present_evalDist_congr (kvac : KVACSyntax (OracleComp (ZKRO HS))) {secParam n : ℕ}
    (crs : kvac.Crs secParam n) (m : kvac.MsgVec crs) {S₁ S₂ : Type}
    (pres₁ : S₁ → kvac.Pred crs → StateT HS.Cache ProbComp (kvac.PresentMsg crs))
    (pres₂ : S₂ → kvac.Pred crs → StateT HS.Cache ProbComp (kvac.PresentMsg crs))
    (s₁ : S₁) (s₂ : S₂)
    (hstep : ∀ (φ' : kvac.Pred crs) (c : HS.Cache), kvac.holds crs φ' m = true →
      𝒟[(pres₁ s₁ φ').run c] = 𝒟[(pres₂ s₂ φ').run c])
    {α : Type} (D : OracleComp (AnonDistSpec HS kvac crs) α) (c : HS.Cache) :
    𝒟[(simulateQ (anonDistImpl HS kvac crs m pres₁) D).run' (c, some s₁)] =
      𝒟[(simulateQ (anonDistImpl HS kvac crs m pres₂) D).run' (c, some s₂)] := by
  rw [simulateQ_run'_eq_of_snd_invariant _ (some s₁)
      (fun t c' => handler_snd_invariant HS kvac crs m pres₁ t c' (some s₁)),
    simulateQ_run'_eq_of_snd_invariant _ (some s₂)
      (fun t c' => handler_snd_invariant HS kvac crs m pres₂ t c' (some s₂)),
    StateT.run'_eq, StateT.run'_eq, evalDist_map, evalDist_map]
  congr 1
  refine evalDist_simulateQ_run_eq_of_impl_evalDist_eq _ _ (fun t c' => ?_) D c
  rcases t with q | q
  · cases q with
    | present φ' =>
      change 𝒟[Prod.map id Prod.fst <$>
          (anonPresentImpl HS kvac crs m pres₁ (.present φ')).run (c', some s₁)] =
        𝒟[Prod.map id Prod.fst <$>
          (anonPresentImpl HS kvac crs m pres₂ (.present φ')).run (c', some s₂)]
      simp only [anonPresentImpl, StateT.run_mk]
      by_cases hφ : kvac.holds crs φ' m = true
      · simp only [if_pos hφ, map_bind, map_pure]
        rw [evalDist_bind, evalDist_bind, hstep φ' c' hφ]
        rfl
      · simp only [if_neg hφ, map_pure]
        rfl
  · change 𝒟[Prod.map id Prod.fst <$>
        ((zkROImpl HS q).run c' >>= fun p => pure (p.1, p.2, some s₁))] =
      𝒟[Prod.map id Prod.fst <$>
        ((zkROImpl HS q).run c' >>= fun p => pure (p.1, p.2, some s₂))]
    simp only [map_bind, map_pure]
    rfl

/-- The lift when no state is stored, for every KVAC syntax. At the stored state `none` the
`Present` oracle answers `none` and runs no presentation procedure. So for all presentation
procedures `pres₁` and `pres₂`, every `D`, run under the handler `anonDistImpl` from
`(c, none)` with `pres₁` and from `(c, none)` with `pres₂`, has the same output
distribution, for every table `c`. The stored states of the two sides may have different
types. -/
theorem present_evalDist_congr_none (kvac : KVACSyntax (OracleComp (ZKRO HS)))
    {secParam n : ℕ} (crs : kvac.Crs secParam n) (m : kvac.MsgVec crs) {S₁ S₂ : Type}
    (pres₁ : S₁ → kvac.Pred crs → StateT HS.Cache ProbComp (kvac.PresentMsg crs))
    (pres₂ : S₂ → kvac.Pred crs → StateT HS.Cache ProbComp (kvac.PresentMsg crs))
    {α : Type} (D : OracleComp (AnonDistSpec HS kvac crs) α) (c : HS.Cache) :
    𝒟[(simulateQ (anonDistImpl HS kvac crs m pres₁) D).run' (c, none)] =
      𝒟[(simulateQ (anonDistImpl HS kvac crs m pres₂) D).run' (c, none)] := by
  rw [simulateQ_run'_eq_of_snd_invariant _ (none : Option S₁)
      (fun t c' => handler_snd_invariant HS kvac crs m pres₁ t c' none),
    simulateQ_run'_eq_of_snd_invariant _ (none : Option S₂)
      (fun t c' => handler_snd_invariant HS kvac crs m pres₂ t c' none),
    StateT.run'_eq, StateT.run'_eq, evalDist_map, evalDist_map]
  congr 1
  refine evalDist_simulateQ_run_eq_of_impl_evalDist_eq _ _ (fun t c' => ?_) D c
  rcases t with q | q
  · cases q with
    | present φ' =>
      change 𝒟[Prod.map id Prod.fst <$>
          (anonPresentImpl HS kvac crs m pres₁ (.present φ')).run (c', none)] =
        𝒟[Prod.map id Prod.fst <$>
          (anonPresentImpl HS kvac crs m pres₂ (.present φ')).run (c', none)]
      simp only [anonPresentImpl, StateT.run_mk, map_pure]
      rfl
  · change 𝒟[Prod.map id Prod.fst <$>
        ((zkROImpl HS q).run c' >>= fun p => pure (p.1, p.2, (none : Option S₁)))] =
      𝒟[Prod.map id Prod.fst <$>
        ((zkROImpl HS q).run c' >>= fun p => pure (p.1, p.2, (none : Option S₂)))]
    simp only [map_bind, map_pure]
    rfl

/-- **One presentation, by the user and by the simulator** (O24 §5.4,
H4 → H5, p. 41). Let `gen ≠ 0` and `H ≠ 0`. Let `(sk, pp)` be in the support of `keygen H gen`, with
`sk = (x₀, xᵣ, x)`. Let `(U, V)` be a credential with `U ≠ 0` and
`V = (x₀ + xᵣ + Σᵢ xᵢmᵢ)•U`, that is, a valid MAC code on `m`. Then, from every table `c`, at
every policy `φ'` and for every `C'`, the presentation `h2Pres` at `(U, V)` and the
presentation `simP` of `μCMZAnonSimulator` at the state `(pp, C', x₀)` have the same
distribution over (presentation, next table). The policy `φ'` need not hold of `m`. -/
theorem present_dist_eq (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (hgen : gen ≠ 0) (hH : H ≠ 0)
    (hkeys : (sk, pp) ∈ support (keygen H gen)) (U V : G) (hU : U ≠ 0)
    (hV : V = (sk.1 + sk.2.1 + ∑ i, sk.2.2 i * m i) • U) (C' : G) (φ' : Policy F n)
    (c : HS.Cache) :
    𝒟[(h2Pres HS gen πp simP H pp m (U, V) φ').run c] =
      𝒟[((μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs).simP (secParam := secParam)
        (n := n) H (pp, C', sk.1) φ').run c] := by
  rcases sk with ⟨x₀, xᵣ, x⟩
  change V = (x₀ + xᵣ + ∑ i, x i * m i) • U at hV
  rw [mem_support_keygen] at hkeys
  subst hkeys
  obtain ⟨u, rfl⟩ := (smul_bijective_of_ne_zero (F := F) gen hgen).2 U
  have hu : u ≠ 0 := by
    rintro rfl
    exact hU (zero_smul F gen)
  set K : G × G × (Fin n → G) × G →
      ProbComp ((G × G × (Fin n → G) × (πp n).Proof) × HS.Cache) := fun t =>
    (do
      let π ← simP n H (t.1, fun i => x i • gen, t.2.2.1, t.2.2.2, φ')
      pure (t.1, t.2.1, t.2.2.1, π) :
      StateT HS.Cache ProbComp (G × G × (Fin n → G) × (πp n).Proof)).run c
  have hL : (h2Pres HS gen πp simP H (x₀ • H, xᵣ • gen, fun i => x i • gen) m (u • gen, V)
      φ').run c = credPresentCoins n >>= fun p => K (credPresentElems gen H
        (x₀ • H, xᵣ • gen, fun i => x i • gen) m (u • gen, V) p.1 p.2.1 p.2.2) := by
    rw [h2Pres, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc]
    refine bind_congr fun p => ?_
    rcases p with ⟨r, r', rs⟩
    rw [pure_bind]
  have hR : ((μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs).simP
      (secParam := secParam) (n := n) H ((x₀ • H, xᵣ • gen, fun i => x i • gen), C', x₀)
      φ').run c = uniformUnits F >>= fun u' => ($ᵗ G : ProbComp G) >>= fun CV =>
        ($ᵗ (Fin n → F) : ProbComp (Fin n → F)) >>= fun γ =>
          K (u' • gen, CV, fun i => γ i • gen,
            x₀ • (u' • gen) + u' • (xᵣ • gen) + (∑ i, γ i • (x i • gen)) - CV) := by
    simp only [μCMZAnonSimulator, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_assoc, pure_bind]
    rfl
  refine (congrArg evalDist hL).trans (Eq.trans ?_ (congrArg evalDist hR).symm)
  change 𝒟[_] = (𝒟[_] : SPMF ((G × G × (Fin n → G) × (πp n).Proof) × HS.Cache))
  unfold credPresentCoins
  simp only [bind_assoc, pure_bind]
  symm
  have h1 : 𝒟[(fun r : F => r * u) <$> uniformUnits F] = 𝒟[uniformUnits F] := by
    unfold uniformUnits
    letI : AddCommGroup F := @Ring.toAddCommGroup F (@CommRing.toRing F Field.toCommRing)
    letI : Nontrivial F := DivisionRing.toNontrivial
    exact evalDist_map_uniformNonzero (fun r : F => r * u) (mulRight_bijective₀ u hu)
      (zero_mul u)
  conv_lhs => rw [evalDist_bind, ← h1, ← evalDist_bind, bind_map_left]
  refine evalDist_bind_congr' _ fun r => ?_
  beta_reduce
  have hbij : Function.Bijective (fun r' : F => r • V + r' • H) :=
    (AddGroup.addLeft_bijective (r • V)).comp (smul_bijective_of_ne_zero (F := F) H hH)
  have h2 := evalDist_bind_uniform_bijective (α := F) (β := G) (fun r' : F => r • V + r' • H)
    hbij (fun CV : G => ($ᵗ (Fin n → F) : ProbComp (Fin n → F)) >>= fun γ =>
      K ((r * u) • gen, CV, fun i => γ i • gen,
        x₀ • ((r * u) • gen) + (r * u) • (xᵣ • gen) + (∑ i, γ i • (x i • gen)) - CV))
  refine Eq.trans h2.symm ?_
  refine evalDist_bind_congr' _ fun r' => ?_
  beta_reduce
  have h3 := probOutput_bind_add_left_uniform (α := Fin n → F) (fun i => m i * (r * u))
    (fun γ : Fin n → F => K ((r * u) • gen, r • V + r' • H, fun i => γ i • gen,
      x₀ • ((r * u) • gen) + (r * u) • (xᵣ • gen) + (∑ i, γ i • (x i • gen)) -
        (r • V + r' • H)))
  refine Eq.trans (evalDist_ext fun z => (h3 z).symm) ?_
  congr 1
  refine bind_congr fun rs => ?_
  congr 1
  unfold credPresentElems
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact (smul_smul r u gen).symm
  · funext i
    change ((fun i => m i * (r * u)) + rs) i • gen = m i • (r • (u • gen)) + rs i • gen
    rw [Pi.add_apply]
    module
  · change x₀ • ((r * u) • gen) + (r * u) • (xᵣ • gen) +
        (∑ i, ((fun i => m i * (r * u)) + rs) i • (x i • gen)) - (r • V + r' • H) =
      (∑ i, rs i • (x i • gen)) - r' • H
    have hsum : ∀ a : Fin n → F, ∑ i, a i • (x i • gen) = (∑ i, a i * x i) • gen :=
      fun a => by simp only [smul_smul, Finset.sum_smul]
    have hscal : ∑ i, ((fun i => m i * (r * u)) + rs) i * x i =
        r * u * ∑ i, x i * m i + ∑ i, rs i * x i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
    rw [hsum, hsum, hscal, hV]
    module

/-- `present_evalDist_congr` applied to `present_dist_eq`. Under the hypotheses of
`present_dist_eq`, every `D` has the same output distribution in two runs from the table
`c`, both under the handler `anonDistImpl`. The first run has the presentation `h2Pres` and
the stored credential `(U, V)`, as in `hybridH3`. The second has the presentation `simP` of
`μCMZAnonSimulator` and the stored state `(pp, C', x₀)`, as in `anonGameSim` with that
simulator. -/
theorem present_lift_eq (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (hgen : gen ≠ 0) (hH : H ≠ 0)
    (hkeys : (sk, pp) ∈ support (keygen H gen)) (U V : G) (hU : U ≠ 0)
    (hV : V = (sk.1 + sk.2.1 + ∑ i, sk.2.2 i * m i) • U) (C' : G) {α : Type}
    (D : OracleComp (AnonDistSpec HS (μCMZCredentialSyntax F HS gen πiu πis πp)
      (secParam := secParam) (n := n) H) α) (c : HS.Cache) :
    𝒟[(simulateQ (anonDistImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
          (secParam := secParam) (n := n) H m (h2Pres HS gen πp simP H pp m)) D).run'
        (c, some (U, V))] =
      𝒟[(simulateQ (anonDistImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
          (secParam := secParam) (n := n) H m
          ((μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs).simP (secParam := secParam)
            (n := n) H)) D).run' (c, some (pp, C', sk.1))] := by
  exact present_evalDist_congr HS (μCMZCredentialSyntax F HS gen πiu πis πp)
    (secParam := secParam) (n := n) H m (h2Pres HS gen πp simP H pp m)
    ((μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs).simP (secParam := secParam)
      (n := n) H) (U, V) (pp, C', sk.1)
    (fun φ' c' _ => present_dist_eq HS gen πiu πis πp simIu simP extIs (secParam := secParam)
      H sk pp m hgen hH hkeys U V hU hV C' φ' c')
    D c

/-- The scalar of `hV` is `macScalar`, the scalar of the MAC's `mac` and `verify`. -/
example {n : ℕ} (sk : Key F n) (m : Fin n → F) :
    macScalar sk m = sk.1 + sk.2.1 + ∑ i, sk.2.2 i * m i :=
  rfl

/-- For μCMZ, the guard `kvac.holds crs φ' m = true` of `present_evalDist_congr` is
`φ' m = true`. -/
example {secParam n : ℕ} (H : G) (φ' : Policy F n) (m : Fin n → F) :
    (μCMZCredentialSyntax F HS gen πiu πis πp).holds (secParam := secParam) (n := n) H φ' m =
      φ' m :=
  rfl

end KVAC.Schemes.MicroCMZ
