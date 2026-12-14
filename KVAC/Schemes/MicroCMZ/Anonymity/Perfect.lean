/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Present

/-!
# Hybrid H3 of Theorem 5.8 against the simulated world

The proof of Theorem 5.8 (O24 §5.4, pp. 41 to 42) ends with the hybrids H4 and H5, and then
says that the last hybrid is the simulated interaction. H4 and H5 replace the commitment `C'`
and the presentation elements by uniform ones, with equal output distributions. This file
holds these last steps for μCMZ as one equality of distributions, between hybrid H3 and the
simulated world of the anonymity game with `μCMZAnonSimulator`. It defines no program for H4
or for H5: it compares H3 with the simulated world directly.

- `hybridH3_eq_anonGameSim`. Let `gen ≠ 0` and `H ≠ 0`, and let `(sk, pp)` be in the support
  of `keygen H gen`. Then `hybridH3` and `anonGameSim` with `μCMZAnonSimulator`, both from the
  empty random-oracle table, have the same output distribution, for every issuer and every
  distinguisher.

The other declarations of the file are private: three definitions and the lemmas of the
proof. The sections below describe them.

## The common issuance

In H3 the user samples `s` and sends the commitment `C' = Σᵢ mᵢ • Xᵢ + s • gen`
(`credIssueCommit`). The simulator samples a uniform `C'` in `G` and sends it. Once `C'` is
fixed, the two worlds run the same issuance, `pfx`. It starts from the table that the
issuer's preparation leaves. The simulator of `ZKP_cmz.iu` makes `π_iu` for `(C', X, φ)`, and
the issuer responds. On an answer `(U', V', π_is)` the user side makes three checks, the same
in `h3Usr₂` and in `simI₂` of the simulator: `U' ≠ 0`, the verifier accepts `π_is` on
`(X₀, C' + Xᵣ, U', V')`, and the extractor returns a witness `w` of `R_cmz.is` for that
statement. `pfx` returns the issuer's state, the table and, when the issuer answers and the
three checks pass, `(U', V', w)`.

Hybrid H3 is the issuer's preparation, the draw of `s`, `pfx` at the commitment of `s`, and
then the continuation `kH3` (`evalDist_hybridH3_pfx`). The simulated world is the
preparation, the draw of `C'`, `pfx` at `C'`, and then the continuation `kSim`
(`evalDist_anonGameSim_pfx`). In both continuations the distinguisher runs under the handler
`anonDistImpl`, from the table of the result. They differ in the presentation procedure and
in the stored state.

## The two continuations

Fix `s` and a result of `pfx` at the commitment of `s`. When the result holds no
`(U', V', w)`, neither continuation stores a state, and `present_evalDist_congr_none`
applies. When it holds `(U', V', w)`, `kH3` samples `r` with `uniformUnits` and stores the
credential `(r • U', r • (V' - s • U'))`, and `kSim` stores `(pp, C', x₀')`, where `x₀'` is
the first component of `w`. Every such result of `pfx` has `U' ≠ 0`, and `w` is a witness of
`R_cmz.is` (`ne_zero_and_risRel_of_mem_support_pfx`). So `x₀'` is the key's `x₀` by
`smul_left_injective`, and `V' - s • U' = (x₀ + xᵣ + Σᵢ xᵢ * mᵢ) • U'` by
`extract_unblind_eq`. For every `r ≠ 0` the stored credential is then a valid MAC code on `m`
with `r • U' ≠ 0`, and `present_lift_eq` gives the two runs of the distinguisher the same
output distribution (`evalDist_kH3_eq_kSim`).

`present_lift_eq` takes the hypothesis `U ≠ 0`. So the two continuations are compared only
at the results that `pfx` can return, with `evalDist_bind_congr_of_support`, and only at the
scalars that `uniformUnits` can return, with `evalDist_uniformUnits_bind_eq`. At a value
outside these two supports the hypothesis may fail.

## The change of variables

After these two steps `s` occurs only in its commitment. By `pedersen_bij` the map
`s ↦ Σᵢ mᵢ • Xᵢ + s • gen` is a bijection from `F` to `G`, since `gen ≠ 0`. By
`evalDist_bind_uniform_bijective`, the draw of `s` followed by a continuation at the
commitment of `s` has the distribution of the draw of `C'` followed by that continuation at
`C'`. The result is the simulated world.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework ENNReal

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

/-- A draw whose value is not used changes nothing. For all `ProbComp` programs `mx` and
`my`, the program `mx >>= fun _ => my` has the distribution of `my`. -/
private theorem evalDist_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    𝒟[mx >>= fun _ => my] = 𝒟[my] := by
  rw [evalDist_ext_iff]
  intro y
  rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

/-- Bind congruence for distributions, on the support of the first program. Let `k₁ x` and
`k₂ x` have the same distribution at every `x` in the support of `mx`. Then `mx >>= k₁` and
`mx >>= k₂` have the same distribution. Nothing is asked at a value outside the support. -/
private theorem evalDist_bind_congr_of_support {α β : Type} (mx : ProbComp α)
    (k₁ k₂ : α → ProbComp β) (h : ∀ x ∈ support mx, 𝒟[k₁ x] = 𝒟[k₂ x]) :
    𝒟[mx >>= k₁] = 𝒟[mx >>= k₂] := by
  rw [evalDist_ext_iff]
  intro y
  exact probOutput_bind_congr fun x hx => by simp only [probOutput_def, h x hx]

/-- Let `k x` have the distribution of `my` at every `x` in the support of `mx`. Then
`mx >>= k` has the distribution of `my`. -/
private theorem evalDist_bind_eq_of_support {α β : Type} (mx : ProbComp α)
    (k : α → ProbComp β) (my : ProbComp β) (h : ∀ x ∈ support mx, 𝒟[k x] = 𝒟[my]) :
    𝒟[mx >>= k] = 𝒟[my] :=
  (evalDist_bind_congr_of_support mx k (fun _ => my) h).trans (evalDist_bind_const mx my)

/-- The draw of a nonzero scalar. Let `k r` have the distribution of `my` at every `r ≠ 0`.
Then `uniformUnits F >>= k` has the distribution of `my`. Nothing is asked at `r = 0`, which
`uniformUnits F` does not return (`mem_support_uniformUnits`). -/
private theorem evalDist_uniformUnits_bind_eq {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {β : Type} (k : F → ProbComp β) (my : ProbComp β)
    (h : ∀ r : F, r ≠ 0 → 𝒟[k r] = 𝒟[my]) : 𝒟[uniformUnits F >>= k] = 𝒟[my] :=
  evalDist_bind_eq_of_support _ k my fun r hr => h r ((mem_support_uniformUnits F r).1 hr)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-- The issuance that hybrid H3 and the simulated world share once the commitment `C'` is
fixed (§5.4, p. 41). It starts from the table `c₁` and the state `pre` that the issuer's
preparation leaves. The simulator `simIu n` makes `π_iu` for `(C', X, φ)` at the crs `H`. The
issuer responds to the request `(C', π_iu)`; let `c₃` be the table after its answer. Then
come the user's checks, those of `h3Usr₂` and of `simI₂` of `μCMZAnonSimulator`. When the
issuer gives no answer, or its answer `(U', V', π_is)` has `U' = 0`, the result holds `c₃`
and `none`. Otherwise the verifier runs on `π_is` and `(X₀, C' + Xᵣ, U', V')` from `c₃` and
leaves the table `c₄`, and on acceptance `extIs` runs on `c₃`. The result holds `c₄` and
`some (U', V', w)` when the verifier accepts and `extIs` returns a witness `w` of `R_cmz.is`
(Eq. 10, `risRel`), and `c₄` and `none` otherwise. The first component of every result is
the issuer's state `st_A`. -/
private noncomputable def pfx (simIu : ∀ n, RiuSimulator HS (πiu n))
    (extIs : RisExtractor HS πis) {secParam n : ℕ} (H : G) (pp : Params G n) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) (c₁ : HS.Cache)
    (pre : issuer.Pre (secParam := secParam) (n := n) H) (C' : G) :
    ProbComp (issuer.StA (secParam := secParam) (n := n) H × HS.Cache ×
      Option (G × G × RisWitness F)) := do
  let (π, c₂) ← (simIu n H (C', pp.2.2, φ)).run c₁
  let ((σ'?, stA), c₃) ←
    runRO HS c₂ (issuer.respond (secParam := secParam) (n := n) H pre (C', π))
  match σ'? with
  | none => pure (stA, c₃, none)
  | some (U', V', π') =>
    if U' = 0 then
      pure (stA, c₃, none)
    else
      let stmt : RisStmt G := (pp.1, C' + pp.2.1, U', V')
      let (v, c₄) ← (simulateQ (zkROImpl HS) (πis.verify H stmt π')).run c₃
      if v then
        let w? ← extIs H stmt π' c₃
        match w? with
        | some w =>
          if risRel gen H stmt w then pure (stA, c₄, some (U', V', w))
          else pure (stA, c₄, none)
        | none => pure (stA, c₄, none)
      else
        pure (stA, c₄, none)

/-- The rest of the simulated world after `pfx` at the commitment `C'`. The distinguisher
`D` runs under the handler `anonDistImpl` with the presentation `simP` of
`μCMZAnonSimulator`, from the table of the result. When the result holds `(U', V', w)` with
`w = (x₀, u)`, the stored state is `(pp, C', x₀)`, the state that `simI₂` keeps. Otherwise no
state is stored. -/
private noncomputable def kSim (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ} (H : G)
    (pp : Params G n) (m : Fin n → F)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) (C' : G) :
    issuer.StA (secParam := secParam) (n := n) H × HS.Cache × Option (G × G × RisWitness F) →
      ProbComp Bool
  | (stA, c, acc) =>
    (simulateQ (anonDistImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
          (secParam := secParam) (n := n) H m
          ((μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs).simP (secParam := secParam)
            (n := n) H))
      (D.run (secParam := secParam) (n := n) H stA)).run'
        (c, match acc with
          | none => none
          | some (_, _, w) => some (pp, C', w.1))

/-- The rest of hybrid H3 of the proof of Theorem 5.8 (§5.4, p. 41), where the user also runs
the extractor on `π_is`, after `pfx` at the commitment of `s`. When the result holds
`(U', V', w)`, the user samples `r` with `uniformUnits` and stores the credential
`(r • U', r • (V' - s • U'))`, as `h3Usr₂` does; the witness `w` is not used. Otherwise no
credential is stored. Then the distinguisher `D` runs under the handler `anonDistImpl` with
the presentation `h2Pres`, from the table of the result. -/
private noncomputable def kH3 (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ} (H : G)
    (pp : Params G n) (m : Fin n → F)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) (s : F) :
    issuer.StA (secParam := secParam) (n := n) H × HS.Cache × Option (G × G × RisWitness F) →
      ProbComp Bool
  | (stA, c, none) =>
    (simulateQ (anonDistImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
          (secParam := secParam) (n := n) H m (h2Pres HS gen πp simP H pp m))
      (D.run (secParam := secParam) (n := n) H stA)).run' (c, none)
  | (stA, c, some (U', V', _)) => do
    let r ← uniformUnits F
    (simulateQ (anonDistImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
          (secParam := secParam) (n := n) H m (h2Pres HS gen πp simP H pp m))
      (D.run (secParam := secParam) (n := n) H stA)).run' (c, some (r • U', r • (V' - s • U')))

/-- Hybrid H3 of the proof of Theorem 5.8 (§5.4, p. 41), where the user also runs the
extractor on `π_is`, over the common issuance. `hybridH3` has the distribution of this program: the
issuer's preparation, the draw of `s`, then `pfx` at the commitment
`credIssueCommit gen pp m s`, and then `kH3`. -/
private theorem evalDist_hybridH3_pfx (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    𝒟[hybridH3 HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp m φ issuer
        D] =
      𝒟[do
        let (pre, c₁) ←
          runRO HS ∅ (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m)
        let s ← ($ᵗ F : ProbComp F)
        let x ← pfx HS gen πiu πis πp simIu extIs (secParam := secParam) H pp φ issuer c₁ pre
          (credIssueCommit gen pp m s)
        kH3 HS gen πiu πis πp simP (secParam := secParam) H pp m issuer D s x] := by
  simp only [hybridH3, anonGameRun, anonIssuance, pfx, bind_assoc]
  refine evalDist_bind_congr' _ fun p => ?_
  rcases p with ⟨pre, c₁⟩
  dsimp only [μCMZCredentialSyntax]
  simp only [h1Usr₁, credIssueCoins, StateT.run_bind, StateT.run_monadLift, monadLift_self,
    bind_assoc, pure_bind, StateT.run_pure]
  refine evalDist_bind_congr' _ fun s => ?_
  refine evalDist_bind_congr' _ fun q => ?_
  rcases q with ⟨π, c₂⟩
  dsimp only
  refine evalDist_bind_congr' _ fun r => ?_
  rcases r with ⟨⟨_ | ⟨U', V', π'⟩, stA⟩, c₃⟩
  · simp only [pure_bind, kH3]
    rfl
  · by_cases hU : U' = 0
    · simp only [h3Usr₂, if_pos hU, StateT.run_pure, pure_bind, kH3]
      rfl
    · simp only [h3Usr₂, if_neg hU, StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      refine evalDist_bind_congr' _ fun vc => ?_
      rcases vc with ⟨_ | _, c₄⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, kH3]
        rfl
      · simp only [↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          bind_assoc, pure_bind]
        refine evalDist_bind_congr' _ fun w? => ?_
        rcases w? with _ | w
        · simp only [StateT.run_pure, pure_bind, kH3]
          rfl
        · by_cases hr : risRel gen H (pp.1, credIssueCommit gen pp m s + pp.2.1, U', V') w = true
          · simp only [if_pos hr, StateT.run_bind, StateT.run_monadLift, monadLift_self,
              bind_assoc, pure_bind, StateT.run_pure, kH3]
            rfl
          · simp only [if_neg hr, StateT.run_pure, pure_bind, kH3]
            rfl

/-- The simulated world over the common issuance. `anonGameSim` with `μCMZAnonSimulator`,
from the empty table, has the distribution of this program: the issuer's preparation, the
draw of a uniform `C'`, then `pfx` at `C'`, and then `kSim`. -/
private theorem evalDist_anonGameSim_pfx (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    𝒟[anonGameSim HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D
        (μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs) (secParam := secParam) (n := n)
        H sk pp m φ ∅] =
      𝒟[do
        let (pre, c₁) ←
          runRO HS ∅ (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m)
        let C' ← ($ᵗ G : ProbComp G)
        let x ← pfx HS gen πiu πis πp simIu extIs (secParam := secParam) H pp φ issuer c₁ pre
          C'
        kSim HS gen πiu πis πp simIu simP extIs (secParam := secParam) H pp m issuer D C' x] := by
  simp only [anonGameSim, anonGameRun, anonIssuance, pfx, bind_assoc]
  refine evalDist_bind_congr' _ fun p => ?_
  rcases p with ⟨pre, c₁⟩
  dsimp only [μCMZCredentialSyntax, μCMZAnonSimulator]
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
    StateT.run_pure]
  refine evalDist_bind_congr' _ fun C' => ?_
  refine evalDist_bind_congr' _ fun q => ?_
  rcases q with ⟨π, c₂⟩
  dsimp only
  refine evalDist_bind_congr' _ fun r => ?_
  rcases r with ⟨⟨_ | ⟨U', V', π'⟩, stA⟩, c₃⟩
  · simp only [pure_bind, kSim]
    rfl
  · by_cases hU : U' = 0
    · simp only [if_pos hU, StateT.run_pure, pure_bind, kSim]
      rfl
    · simp only [if_neg hU, StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      refine evalDist_bind_congr' _ fun vc => ?_
      rcases vc with ⟨_ | _, c₄⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, kSim]
        rfl
      · simp only [↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          bind_assoc, pure_bind]
        refine evalDist_bind_congr' _ fun w? => ?_
        rcases w? with _ | w
        · simp only [StateT.run_pure, pure_bind, kSim]
          rfl
        · by_cases hr : risRel gen H (pp.1, C' + pp.2.1, U', V') w = true
          · simp only [if_pos hr, StateT.run_pure, pure_bind, kSim]
            rfl
          · simp only [if_neg hr, StateT.run_pure, pure_bind, kSim]
            rfl

/-- Every result of `pfx` at the commitment `C'` that holds `(U', V', w)` has `U' ≠ 0`, and
`w` is a witness of `R_cmz.is` (Eq. 10, `risRel`) for the statement
`(X₀, C' + Xᵣ, U', V')` at the crs `H`. -/
private theorem ne_zero_and_risRel_of_mem_support_pfx (simIu : ∀ n, RiuSimulator HS (πiu n))
    (extIs : RisExtractor HS πis) {secParam n : ℕ} (H : G) (pp : Params G n) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) (c₁ : HS.Cache)
    (pre : issuer.Pre (secParam := secParam) (n := n) H) (C' : G)
    (stA : issuer.StA (secParam := secParam) (n := n) H) (c : HS.Cache) (U' V' : G)
    (w : RisWitness F)
    (hx : (stA, c, some (U', V', w)) ∈ support (pfx HS gen πiu πis πp simIu extIs
      (secParam := secParam) H pp φ issuer c₁ pre C')) :
    U' ≠ 0 ∧ risRel gen H (pp.1, C' + pp.2.1, U', V') w = true := by
  have hnone : ∀ (a : issuer.StA (secParam := secParam) (n := n) H) (b : HS.Cache),
      (stA, c, some (U', V', w)) ∉ support (pure (a, b, none) : ProbComp
        (issuer.StA (secParam := secParam) (n := n) H × HS.Cache ×
          Option (G × G × RisWitness F))) :=
    fun a b h => Option.some_ne_none (U', V', w)
      (congrArg (fun x => x.2.2) ((mem_support_pure_iff _ _).1 h))
  unfold pfx at hx
  obtain ⟨⟨π, c₂⟩, -, hx⟩ := (mem_support_bind_iff _ _ _).1 hx
  simp only at hx
  obtain ⟨⟨⟨_ | ⟨U'', V'', π'⟩, stA'⟩, c₃⟩, -, hx⟩ := (mem_support_bind_iff _ _ _).1 hx
  · simp only at hx
    exact absurd hx (hnone _ _)
  · by_cases hU : U'' = 0
    · simp only [if_pos hU] at hx
      exact absurd hx (hnone _ _)
    · simp only [if_neg hU] at hx
      obtain ⟨⟨_ | _, c₄⟩, -, hx⟩ := (mem_support_bind_iff _ _ _).1 hx
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx
        exact absurd hx (hnone _ _)
      · simp only [↓reduceIte] at hx
        obtain ⟨_ | w', -, hx⟩ := (mem_support_bind_iff _ _ _).1 hx
        · simp only at hx
          exact absurd hx (hnone _ _)
        · by_cases hr : risRel gen H (pp.1, C' + pp.2.1, U'', V'') w' = true
          · simp only [if_pos hr] at hx
            have h := (mem_support_pure_iff _ _).1 hx
            simp only [Prod.mk.injEq, Option.some.injEq] at h
            obtain ⟨-, -, rfl, rfl, rfl⟩ := h
            exact ⟨hU, hr⟩
          · simp only [if_neg hr] at hx
            exact absurd hx (hnone _ _)

/-- The two continuations after the common issuance. Let `gen ≠ 0` and `H ≠ 0`, and let
`(sk, pp)` be in the support of `keygen H gen`. Then, at every result that `pfx` can return
at the commitment of `s`, the continuations `kH3` and `kSim` have the same distribution. -/
private theorem evalDist_kH3_eq_kSim (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    (hgen : gen ≠ 0) (hH : H ≠ 0) (hkeys : (sk, pp) ∈ support (keygen H gen))
    (c₁ : HS.Cache) (pre : issuer.Pre (secParam := secParam) (n := n) H) (s : F) :
    ∀ x ∈ support (pfx HS gen πiu πis πp simIu extIs (secParam := secParam) H pp φ issuer c₁
        pre (credIssueCommit gen pp m s)),
      𝒟[kH3 HS gen πiu πis πp simP (secParam := secParam) H pp m issuer D s x] =
        𝒟[kSim HS gen πiu πis πp simIu simP extIs (secParam := secParam) H pp m issuer D
          (credIssueCommit gen pp m s) x] := by
  rintro ⟨stA, c, _ | ⟨U', V', w⟩⟩ hx
  · exact present_evalDist_congr_none HS (μCMZCredentialSyntax F HS gen πiu πis πp)
      (secParam := secParam) (n := n) H m (h2Pres HS gen πp simP H pp m)
      ((μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs).simP (secParam := secParam)
        (n := n) H) (D.run (secParam := secParam) (n := n) H stA) c
  · obtain ⟨hU, hrel⟩ := ne_zero_and_risRel_of_mem_support_pfx HS gen πiu πis πp simIu extIs
      (secParam := secParam) H pp φ issuer c₁ pre (credIssueCommit gen pp m s) stA c U' V' w hx
    have hpp := (mem_support_keygen H gen sk.1 sk.2.1 sk.2.2 pp).mp hkeys
    have hw : w.1 = sk.1 :=
      (smul_left_injective F hH
        ((congrArg Prod.fst hpp).symm.trans (of_decide_eq_true hrel).2.1)).symm
    have hV : ∀ r : F, r • (V' - s • U') = (sk.1 + sk.2.1 + ∑ i, sk.2.2 i * m i) • (r • U') :=
      fun r => by
        rw [extract_unblind_eq gen H hH sk pp hpp m s U' V' w hrel]
        exact smul_comm r _ U'
    simp only [kH3, kSim]
    refine evalDist_uniformUnits_bind_eq _ _ fun r hr => ?_
    rw [hw]
    exact present_lift_eq HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp m
      hgen hH hkeys (r • U') (r • (V' - s • U')) (smul_ne_zero hr hU) (hV r)
      (credIssueCommit gen pp m s) (D.run (secParam := secParam) (n := n) H stA) c

/-- **Hybrid H3 and the simulated world have the same distribution** (O24 §5.4, pp. 41 to
42: the hybrids H4 and H5, and the last hybrid as the simulated interaction). Let `gen ≠ 0`
and `H ≠ 0`, and let `(sk, pp)` be in the support of `keygen H gen`. Then, for every attribute
vector `m`, every policy `φ`, every issuer and every distinguisher, the hybrid `hybridH3` and
the simulated world `anonGameSim` of the anonymity game with `μCMZAnonSimulator`, both from
the empty random-oracle table, have the same output distribution. The policy `φ` need not
hold of `m`. The theorem takes no hypothesis on the regions of the random oracle. -/
theorem hybridH3_eq_anonGameSim (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    (hgen : gen ≠ 0) (hH : H ≠ 0) (hkeys : (sk, pp) ∈ support (keygen H gen)) :
    𝒟[hybridH3 HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp m φ issuer
        D] =
      𝒟[anonGameSim HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D
        (μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs) (secParam := secParam) (n := n)
        H sk pp m φ ∅] := by
  rw [evalDist_hybridH3_pfx HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp m
      φ issuer D,
    evalDist_anonGameSim_pfx HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp
      m φ issuer D]
  refine evalDist_bind_congr' _ fun p => ?_
  rcases p with ⟨pre, c₁⟩
  dsimp only
  refine (evalDist_bind_congr' ($ᵗ F : ProbComp F) fun s =>
    evalDist_bind_congr_of_support _ _ _
      (evalDist_kH3_eq_kSim HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp
        m φ issuer D hgen hH hkeys c₁ pre s)).trans ?_
  exact evalDist_bind_uniform_bijective (α := F) (β := G)
    (fun s => credIssueCommit gen pp m s) (pedersen_bij gen hgen pp.2.2 m)
    (fun C' => pfx HS gen πiu πis πp simIu extIs (secParam := secParam) H pp φ issuer c₁ pre
      C' >>= kSim HS gen πiu πis πp simIu simP extIs (secParam := secParam) H pp m issuer D C')

/-- The commitment `credIssueCommit gen pp m s` is `Σᵢ mᵢ • Xᵢ + s • gen`, the map of
`pedersen_bij` at the bases `X` of `pp` and the commitment in the hypothesis of
`extract_unblind_eq`, by definition. -/
example {n : ℕ} (pp : Params G n) (m : Fin n → F) (s : F) :
    credIssueCommit gen pp m s = (∑ i, m i • pp.2.2 i) + s • gen :=
  rfl

end KVAC.Schemes.MicroCMZ
