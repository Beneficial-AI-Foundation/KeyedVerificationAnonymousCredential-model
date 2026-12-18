/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Hybrids
import KVAC.Schemes.MicroCMZ.OneMoreUnforgeability.TwoDLReduction

/-!
# The step from H2 to H3 of Theorem 5.8

The proof of Theorem 5.8 (O24 §5.4, p. 41) passes from hybrid H2 to hybrid H3. In H3 the
user runs the extractor of `ZKP_cmz.is` on an accepted `π_is` and keeps the credential only
when the result is a witness of `R_cmz.is`. Up to the verification of `π_is` the two hybrids
run the same issuance. This file writes each hybrid as one prefix, which the two share,
followed by a continuation of its own. The two continuations have the same distribution
outside an event `bad` of the prefix: the verifier accepted and the extractor returned no
witness. The file bounds the probability of `bad` by the probability that the reduction
`anonIsRedSim` wins `ksndSimGame`, the knowledge-soundness game of `ZKP_cmz.is` with the
simulation oracle of `ZKP_cmz.iu`.

Suppose that, at the credential crs `H`, the simulator of `ZKP_cmz.iu` is confined to one
region of the random oracle, and that the verifier of `ZKP_cmz.is` and the extractor `extIs`
are confined to a disjoint region, the part of the condition of Remark 5.9 that H3 uses.
Then the probability of a win is at most the knowledge-soundness advantage of `A″`, the
reduction that `toKSNDIn` builds from `anonIsRedSim` at the region of the simulator of
`ZKP_cmz.iu`. So the distinguishing advantage between H2 and H3 is at most this advantage, the
third term of the bound of `μCMZ_anonymity`.

- `mx`. The shared prefix: `pre3`, then `mtail`. `pre3` runs the issuance of `hybridH2` and
  `hybridH3` up to the issuer's answer. `mtail` makes the user's checks of `h3Usr₂`: the
  issuer answers `(U', V', π_is)`, `U' ≠ 0`, and the verifier accepts `π_is` on
  `(X₀, C' + Xᵣ, U', V')`. On acceptance it also runs the extractor `extIs` on the table from
  before the verifier. The result holds the issuer's state, the table that the distinguisher
  starts from and, on acceptance, `s`, the statement of `π_is` and the extractor's result.
- `k₂` and `k₃`. The rest of H2 and of H3 after `mx`. Both run the distinguisher with the
  presentation `h2Pres`. `k₂` stores the credential `unblind s stmt` whenever the verifier
  accepted. `k₃` stores it only when the extractor's result is a witness of `R_cmz.is`
  (`risRel`).
- `bad`. The verifier accepted, and the extractor returned `none` or a pair that is not a
  witness of `R_cmz.is`. By their definitions, `k₂` and `k₃` store different states exactly
  at the results of `mx` where `bad` holds.
- `evalDist_hybridH3` and `evalDist_hybridH2`. `hybridH3` has the distribution of
  `mx >>= k₃`, where `mx` runs the extractor of `hybridH3`. `hybridH2` has the distribution
  of `mx >>= k₂` for every extractor that `mx` runs.
- `evalDist_k₂_eq_k₃_of_not_bad`. Where `bad` does not hold, `k₂` and `k₃` have the same
  distribution.
- `gtail`. The part of `ksndSimGame` after the run of `anonIsRedSim`, as a continuation of
  `pre3`. From the result of `pre3` it forms the statement and the proof that `anonIsRedSim`
  outputs after the same issuance steps. It runs the extractor and then the verifier, both
  from the table of the issuer's answer, and returns `true` when the verifier accepts and
  the extractor's result is not a witness.
- `evalDist_ksndSimGame_anonIsRedSim`. `ksndSimGame`, played by `anonIsRedSim` against the
  extractor `extIs`, has the distribution of `pre3 >>= gtail`.
- `probEvent_bad_le_probOutput_gtail` and `probEvent_bad_le_ksndSimAdv`. The event `bad`
  after `mx` is at most as likely as `true` after `pre3 >>= gtail`. Hence the probability of
  `bad` after `mx` is at most `KSNDSimAdv` of `anonIsRedSim` against the extractor `extIs`.
- `abs_probOutput_bind_sub_le_probEvent` and `abs_probOutput_sub_le_of_bad`. Let two `Bool`
  games run one prefix and then two continuations that have the same distribution outside an
  event of the prefix. Then the probabilities that the two games output `true` differ by at
  most the probability of the event. The second lemma takes two games with the distributions
  of these two and a finite `adv` at least the probability of the event; their probabilities
  of `true` then differ by at most `adv.toReal`.
- `advantage_H2_H3`. Under the confinement hypotheses above, the distinguishing advantage
  between `hybridH2` and `hybridH3` is at most `KSNDAdv` of `A″` against the extractor
  `extIs`.

All declarations of the file except `advantage_H2_H3` are private.

The equalities for H2 and H3 unfold the hybrid into `anonGameRun` and `anonIssuance` and
follow the issuance one step at a time: the issuer's preparation, the user's first move
`h1Usr₁`, the issuer's answer, the verifier and, in H3, the extractor. At each step both
sides make the same draw, and the rest is compared at each value of the draw. For H3 the two
sides are then the same program on every path. For H2 one draw differs: on acceptance `mx`
runs the extractor, which `k₂` does not use and H2 does not run. A draw whose value is not
used leaves the distribution as it was (VCVio's `evalDist_bind_const_of_no_failure`), so the
equality for H2 holds in distribution only. In H2 the unblinding scalar `r` is drawn inside
the random-oracle handler of `realUsr₂`; this draw makes no random-oracle query and leaves
the table as it was.

The game `ksndSimGame` sets up the crs `H` from the empty table. Then `anonIsRedSim` runs
the issuer's preparation, samples the user's coins `s`, asks the simulation oracle for `π_iu`
on the statement `(C', X, φ)` and gets the issuer's answer, with all random-oracle queries on
the table of the game. These are the steps of `pre3`, where `h1Usr₁` runs the simulator of
`ZKP_cmz.iu` on the same statement, so the game has the distribution of `pre3 >>= gtail`.
The bound on `bad` compares `mtail` and `gtail` at each result of `pre3`. When the issuer
gives no answer, or `U' = 0`, `bad` does not hold; the game may still be won there, which
only makes the bound larger. Otherwise both run the verifier from the table of the answer,
and `gtail` runs the extractor on that table first. Moving this draw after the verifier
keeps the probability of each result (VCVio's `probOutput_bind_bind_swap`). After
acceptance, `bad` holds exactly when the game is won: `witnessValid` at `risDecRel` is
`false` on `none` and `risRel gen H stmt w` on `some w`.

The proof of `advantage_H2_H3` combines these facts. `evalDist_hybridH2`, `evalDist_hybridH3`
and `evalDist_k₂_eq_k₃_of_not_bad` are the hypotheses of `abs_probOutput_sub_le_of_bad` for
the prefix `mx` and the event `bad`, and `probEvent_bad_le_ksndSimAdv` bounds the probability
of `bad` by `KSNDSimAdv`. Remark 5.9, `ksndSimAdv_le_ksndAdv_of_confined` with the
hypotheses at the crs `H` that setup returns, bounds `KSNDSimAdv` by `KSNDAdv`. `KSNDAdv` is
a probability, so it is finite, and `abs_probOutput_sub_le_of_bad` carries the bound over to
real numbers with `ENNReal.toReal_mono`.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework ENNReal

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-- The result type of `mx`: the issuer's state `st_A`, the random-oracle table that the
distinguisher starts from, and, when the verifier ran and accepted, the user's `s`, the
statement of `π_is` and the extractor's result. -/
private abbrev MxOut (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    {secParam n : ℕ} (H : G) : Type :=
  issuer.StA (secParam := secParam) (n := n) H × HS.Cache ×
    Option (F × RisStmt G × Option (RisWitness F))

/-- The issuance of hybrids H2 and H3 of the proof of Theorem 5.8 (§5.4, p. 41) up to the
issuer's answer, from the empty random-oracle table. In both, the simulators make `π_iu` and
`π_p`; H3 also runs the extractor on `π_is`. These are the first three steps of
`anonIssuance` with the user's first move `h1Usr₁`: the issuer prepares, the user sends
`(C', π_iu)`, and the issuer answers. The result is the user state `(s, C', pp)`, the answer,
the issuer's state `st_A` and the table. -/
private noncomputable def pre3 (simIu : ∀ n, RiuSimulator HS (πiu n)) {secParam n : ℕ} (H : G)
    (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) :
    ProbComp ((F × G × Params G n) × Option (G × G × πis.Proof) ×
      issuer.StA (secParam := secParam) (n := n) H × HS.Cache) := do
  let (pre, c₁) ← runRO HS ∅ (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m)
  let ((stU, μ), c₂) ← (h1Usr₁ HS gen πiu simIu H pp m φ).run c₁
  let ((σ'?, stA), c₃) ← runRO HS c₂ (issuer.respond (secParam := secParam) (n := n) H pre μ)
  pure (stU, σ'?, stA, c₃)

/-- The user's checks of `h3Usr₂` after `pre3`, without the test of the extractor's result
and without unblinding. When the issuer gives no answer, or `U' = 0`, the result is the table
`c₃` of the answer and no acceptance. Otherwise the verifier runs on `π_is` and
`(X₀, C' + Xᵣ, U', V')` from `c₃` and leaves the table `c₄`. On acceptance `extIs` runs on
`c₃`, and the result holds `s`, the statement and the extractor's result. Both results after
the verifier carry `c₄`. -/
private noncomputable def mtail (extIs : RisExtractor HS πis) {secParam n : ℕ} (H : G)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) :
    (F × G × Params G n) × Option (G × G × πis.Proof) ×
        issuer.StA (secParam := secParam) (n := n) H × HS.Cache →
      ProbComp (MxOut HS gen πiu πis πp issuer (secParam := secParam) (n := n) H)
  | (stU, σ'?, stA, c₃) =>
    match σ'? with
    | none => pure (stA, c₃, none)
    | some (U', V', π') =>
      if U' = 0 then
        pure (stA, c₃, none)
      else do
        let (s, C', pp') := stU
        let stmt : RisStmt G := (pp'.1, C' + pp'.2.1, U', V')
        let (v, c₄) ← (simulateQ (zkROImpl HS) (πis.verify H stmt π')).run c₃
        if v then
          let w? ← extIs H stmt π' c₃
          pure (stA, c₄, some (s, stmt, w?))
        else
          pure (stA, c₄, none)

/-- The prefix that hybrids H2 and H3 of the proof of Theorem 5.8 (§5.4, p. 41) share:
`pre3`, then `mtail`. It runs the extractor whenever the verifier accepts; H3 uses the result
to decide whether the user keeps the credential, and H2 does not use it. The draw of the
unblinding scalar `r` is not in it. -/
private noncomputable def mx (simIu : ∀ n, RiuSimulator HS (πiu n)) (extIs : RisExtractor HS πis)
    {secParam n : ℕ} (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F)
    (φ : Policy F n) (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) :
    ProbComp (MxOut HS gen πiu πis πp issuer (secParam := secParam) (n := n) H) :=
  pre3 HS gen πiu πis πp simIu (secParam := secParam) H sk pp m φ issuer >>=
    mtail HS gen πiu πis πp extIs (secParam := secParam) H issuer

/-- The credential that `credIssueUsr₂` computes from an accepted answer. With `U'` the
component `stmt.2.2.1` and `V'` the component `stmt.2.2.2` of the statement of `π_is`, it
samples `r` with `uniformUnits` and returns `(r•U', r•(V' − s•U'))`. -/
private noncomputable def unblind (s : F) (stmt : RisStmt G) : ProbComp (Option (Code G)) := do
  let r ← uniformUnits F
  pure (some (r • stmt.2.2.1, r • (stmt.2.2.2 - s • stmt.2.2.1)))

/-- The rest of hybrid H2 of the proof of Theorem 5.8 (§5.4, p. 41), in which the simulators
make `π_iu` and `π_p`, after `mx`. The user keeps the credential `unblind s stmt` whenever the
verifier accepted. Then the distinguisher `D` runs with the `Present` oracle of `h2Pres` and
the random oracle, from the table and the stored credential. -/
private noncomputable def k₂ (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ} (H : G)
    (pp : Params G n) (m : Fin n → F)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    MxOut HS gen πiu πis πp issuer (secParam := secParam) (n := n) H → ProbComp Bool
  | (stA, c, acc) => do
    let s? ← match acc with
      | none => pure none
      | some (s, stmt, _) => unblind s stmt
    (simulateQ (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
          (secParam := secParam) (n := n) H m (h2Pres HS gen πp simP H pp m) +
        anonROImpl HS (Code G))
      (D.run (secParam := secParam) (n := n) H stA)).run' (c, s?)

/-- The rest of hybrid H3 of the proof of Theorem 5.8 (§5.4, p. 41) after `mx`. H3 is H2 with
the extractor run on `π_is`: the user keeps the credential `unblind s stmt` only when the
extractor returned a witness of `R_cmz.is`. Then `D` runs as in `k₂`. -/
private noncomputable def k₃ (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ} (H : G)
    (pp : Params G n) (m : Fin n → F)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    MxOut HS gen πiu πis πp issuer (secParam := secParam) (n := n) H → ProbComp Bool
  | (stA, c, acc) => do
    let s? ← match acc with
      | some (s, stmt, some w) => if risRel gen H stmt w then unblind s stmt else pure none
      | _ => pure none
    (simulateQ (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
          (secParam := secParam) (n := n) H m (h2Pres HS gen πp simP H pp m) +
        anonROImpl HS (Code G))
      (D.run (secParam := secParam) (n := n) H stA)).run' (c, s?)

/-- The event on which hybrids H2 and H3 of the proof of Theorem 5.8 (§5.4, p. 41) differ:
the verifier accepted `π_is`, and the extractor returned `none` or a pair that is not a
witness of `R_cmz.is` at the crs `H`. -/
private def bad (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    {secParam n : ℕ} (H : G) :
    MxOut HS gen πiu πis πp issuer (secParam := secParam) (n := n) H → Prop
  | (_, _, some (_, stmt, some w)) => risRel gen H stmt w = false
  | (_, _, some (_, _, none)) => True
  | (_, _, none) => False

/-- Hybrid H3 of the proof of Theorem 5.8 (§5.4, p. 41), where the user also runs the
extractor on `π_is`, is the prefix `mx` followed by `k₃`, in distribution. -/
private theorem evalDist_hybridH3 (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    𝒟[hybridH3 HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp m φ issuer
        D] =
      𝒟[mx HS gen πiu πis πp simIu extIs (secParam := secParam) H sk pp m φ issuer >>=
        k₃ HS gen πiu πis πp simP (secParam := secParam) H pp m issuer D] := by
  simp only [hybridH3, anonGameRun, anonIssuance, mx, pre3, bind_assoc]
  refine evalDist_bind_congr' _ fun p => ?_
  rcases p with ⟨pre, c₁⟩
  dsimp only
  refine evalDist_bind_congr' _ fun q => ?_
  rcases q with ⟨⟨⟨s, C', pp'⟩, μ⟩, c₂⟩
  dsimp only
  refine evalDist_bind_congr' _ fun r => ?_
  rcases r with ⟨⟨_ | ⟨U', V', π'⟩, stA⟩, c₃⟩
  · simp only [pure_bind, mtail, k₃]
  · by_cases hU : U' = 0
    · simp only [h3Usr₂, if_pos hU, StateT.run_pure, pure_bind, mtail, k₃]
    · simp only [h3Usr₂, if_neg hU, StateT.run_bind, StateT.run_get, pure_bind, mtail,
        bind_assoc]
      refine evalDist_bind_congr' _ fun vc => ?_
      rcases vc with ⟨_ | _, c₄⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, k₃]
      · simp only [↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          bind_assoc, pure_bind]
        refine evalDist_bind_congr' _ fun w? => ?_
        rcases w? with _ | w
        · simp only [StateT.run_pure, pure_bind, k₃]
        · by_cases hr : risRel gen H (pp'.1, C' + pp'.2.1, U', V') w = true
          · simp only [if_pos hr, StateT.run_bind, StateT.run_monadLift, monadLift_self,
              bind_assoc, pure_bind, StateT.run_pure, k₃, unblind]
          · simp only [if_neg hr, StateT.run_pure, pure_bind, k₃]

/-- Hybrid H2 of the proof of Theorem 5.8 (§5.4, p. 41), where the simulators make `π_iu`
and `π_p`, is the prefix `mx` followed by `k₂`, in distribution, for every extractor
`extIs`. The equality holds in distribution only: on acceptance `mx` draws the extractor's
result, which `k₂` does not use and H2 does not draw. -/
private theorem evalDist_hybridH2 (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    𝒟[hybridH2 HS gen πiu πis πp simIu simP (secParam := secParam) H sk pp m φ issuer D] =
      𝒟[mx HS gen πiu πis πp simIu extIs (secParam := secParam) H sk pp m φ issuer >>=
        k₂ HS gen πiu πis πp simP (secParam := secParam) H pp m issuer D] := by
  simp only [hybridH2, anonGameRun, anonIssuance, mx, pre3, bind_assoc]
  refine evalDist_bind_congr' _ fun p => ?_
  rcases p with ⟨pre, c₁⟩
  dsimp only
  refine evalDist_bind_congr' _ fun q => ?_
  rcases q with ⟨⟨⟨s, C', pp'⟩, μ⟩, c₂⟩
  dsimp only
  refine evalDist_bind_congr' _ fun r => ?_
  rcases r with ⟨⟨_ | ⟨U', V', π'⟩, stA⟩, c₃⟩
  · simp only [pure_bind, mtail, k₂]
  · by_cases hU : U' = 0
    · simp only [realUsr₂, credIssueUsr₂, if_pos hU, simulateQ_pure, StateT.run_pure,
        pure_bind, mtail, k₂]
    · simp only [realUsr₂, credIssueUsr₂, if_neg hU, simulateQ_bind, StateT.run_bind,
        pure_bind, mtail, bind_assoc]
      refine evalDist_bind_congr' _ fun vc => ?_
      rcases vc with ⟨_ | _, c₄⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind,
          k₂]
      · simp only [↓reduceIte, simulateQ_bind,
          QueryImpl.simulateQ_liftM_eq_of_query (zkROImpl HS) (unifFwdImpl HS.spec)
            (fun _ => by rfl),
          StateT.run_bind, unifFwdImpl.simulateQ_run, bind_map_left, simulateQ_pure,
          StateT.run_pure, pure_bind, bind_assoc, k₂]
        rw [ProgramLogic.Relational.evalDist_bind_const_of_no_failure]
        simp only [unblind, bind_assoc, pure_bind]

/-- At every `x` where the event `bad` does not hold, `k₂ x` and `k₃ x`, the continuations of
hybrids H2 and H3 of the proof of Theorem 5.8 (§5.4, p. 41), have the same distribution. -/
private theorem evalDist_k₂_eq_k₃_of_not_bad (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ}
    (H : G) (pp : Params G n) (m : Fin n → F)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    ∀ x, ¬ bad HS gen πiu πis πp issuer (secParam := secParam) (n := n) H x →
      𝒟[k₂ HS gen πiu πis πp simP (secParam := secParam) H pp m issuer D x] =
        𝒟[k₃ HS gen πiu πis πp simP (secParam := secParam) H pp m issuer D x] := by
  rintro ⟨stA, c, _ | ⟨s, stmt, _ | w⟩⟩ hbad
  · rfl
  · exact (hbad trivial).elim
  · by_cases hw : risRel gen H stmt w = true
    · simp only [k₂, k₃, if_pos hw]
    · exact (hbad (Bool.eq_false_iff.mpr hw)).elim

/-- The rest of `ksndSimGame` for `anonIsRedSim` after the issuer's answer, from the table `c₃`
of the answer. The statement and proof are those that `anonIsRedSim` outputs:
`((X₀, C' + Xᵣ, U', V'), π_is)` on an answer, with `C'`, `X₀` and `Xᵣ` read from the user
state, and `((0, 0, 0, 0), defaultRisProof)` when the issuer gives no answer. It runs `extIs`
on `c₃`, then the verifier from `c₃`, and returns `true` iff the verifier accepts and the
extractor's result is not a witness (`witnessValid`). -/
private noncomputable def gtail (extIs : RisExtractor HS πis) {secParam n : ℕ} (H : G)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) :
    (F × G × Params G n) × Option (G × G × πis.Proof) ×
        issuer.StA (secParam := secParam) (n := n) H × HS.Cache → ProbComp Bool
  | (stU, σ'?, _, c₃) => do
    let (_, C', pp') := stU
    let (x, π) : RisStmt G × πis.Proof := match σ'? with
      | none => ((0, 0, 0, 0), defaultRisProof HS πis H)
      | some (U', V', π') => ((pp'.1, C' + pp'.2.1, U', V'), π')
    let w? ← extIs H x π c₃
    let (v, _) ← (simulateQ (zkROImpl HS) (πis.verify H x π)).run c₃
    pure (v && !(witnessValid HS (risNIZKP HS gen H πis) (risDecRel HS gen H πis)
      (secParam := secParam) H x w?))

/-- `ksndSimGame`, the knowledge-soundness game of `ZKP_cmz.is` with the simulation oracle of
`ZKP_cmz.iu`, played by `anonIsRedSim` against the extractor `extIs`, is `pre3` followed by
`gtail`, in distribution. -/
private theorem evalDist_ksndSimGame_anonIsRedSim (simIu : ∀ n, RiuSimulator HS (πiu n))
    (extIs : RisExtractor HS πis) {secParam n : ℕ} (H : G) (sk : Key F n) (pp : Params G n)
    (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) :
    𝒟[ksndSimGame HS (risNIZKP HS gen H πis)
        (riuSimulationOracle HS gen πiu πis n H (riuSimToZK HS gen H (πiu n) (simIu n)))
        (risExtToTrace HS gen H πis extIs)
        (anonIsRedSim HS gen πiu πis πp simIu H sk pp m φ issuer) (risDecRel HS gen H πis)
        secParam] =
      𝒟[pre3 HS gen πiu πis πp simIu (secParam := secParam) H sk pp m φ issuer >>=
        gtail HS gen πiu πis πp extIs (secParam := secParam) H issuer] := by
  congr 1
  have hsetup : (simulateQ (zkROImpl HS) ((risNIZKP HS gen H πis).setup secParam)).run ∅ =
      (pure (H, ∅) : ProbComp ((risNIZKP HS gen H πis).Crs secParam × HS.spec.QueryCache)) :=
    rfl
  have hlift : ∀ {α : Type} (oa : OracleComp (ZKRO HS) α),
      simulateQ ((riuSimulationOracle HS gen πiu πis n H
          (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
          zkROImpl HS)
        (liftM oa : OracleComp (KSNDSimSpec HS (risNIZKP HS gen H πis)
          (riuSimulationOracle HS gen πiu πis n H (riuSimToZK HS gen H (πiu n) (simIu n)))
          (secParam := secParam) H) α) = simulateQ (zkROImpl HS) oa :=
    fun oa => QueryImpl.simulateQ_add_liftComp_right _ _ oa
  rw [ksndSimGame, hsetup, pure_bind]
  simp only [anonIsRedSim, pre3, simulateQ_bind, StateT.run_bind, hlift, bind_assoc]
  refine bind_congr fun p => ?_
  rcases p with ⟨pre, c₁⟩
  simp only [h1Usr₁, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
    pure_bind, StateT.run_pure, QueryImpl.simulateQ_liftM_eq_of_query
      ((riuSimulationOracle HS gen πiu πis n H
        (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H + zkROImpl HS)
      (unifFwdImpl HS.spec) (fun _ => by rfl),
    unifFwdImpl.simulateQ_run, bind_map_left]
  refine bind_congr fun s => ?_
  erw [simulateQ_spec_query]
  refine bind_congr fun q => ?_
  refine bind_congr fun t => ?_
  rcases t with ⟨⟨_ | ⟨U', V', π'⟩, stA⟩, c₃⟩
  · simp only [simulateQ_pure, StateT.run_pure, pure_bind, gtail]
    rfl
  · simp only [simulateQ_pure, StateT.run_pure, pure_bind, gtail]
    rfl

/-- The event `bad` after `mx` is at most as likely as `true` after `pre3 >>= gtail`. -/
private theorem probEvent_bad_le_probOutput_gtail (simIu : ∀ n, RiuSimulator HS (πiu n))
    (extIs : RisExtractor HS πis) {secParam n : ℕ} (H : G) (sk : Key F n) (pp : Params G n)
    (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) :
    Pr[bad HS gen πiu πis πp issuer (secParam := secParam) (n := n) H |
        mx HS gen πiu πis πp simIu extIs (secParam := secParam) H sk pp m φ issuer] ≤
      Pr[= true | pre3 HS gen πiu πis πp simIu (secParam := secParam) H sk pp m φ issuer >>=
        gtail HS gen πiu πis πp extIs (secParam := secParam) H issuer] := by
  have hzero : ∀ (z : MxOut HS gen πiu πis πp issuer (secParam := secParam) (n := n) H)
      (q : ℝ≥0∞), ¬ bad HS gen πiu πis πp issuer (secParam := secParam) (n := n) H z →
      Pr[bad HS gen πiu πis πp issuer (secParam := secParam) (n := n) H |
        (pure z : ProbComp _)] ≤ q := fun z q hz =>
    (probEvent_eq_zero fun x hx => by
      rw [support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hz).trans_le zero_le
  rw [mx, probEvent_bind_eq_tsum, probOutput_bind_eq_tsum]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
  rcases y with ⟨⟨s, C', pp'⟩, _ | ⟨U', V', π'⟩, stA, c₃⟩
  · exact hzero (stA, c₃, none) _ id
  · by_cases hU : U' = 0
    · simp only [mtail, if_pos hU]
      exact hzero (stA, c₃, none) _ id
    · simp only [mtail, gtail, if_neg hU]
      rw [probOutput_bind_bind_swap, probEvent_bind_eq_tsum, probOutput_bind_eq_tsum]
      refine ENNReal.tsum_le_tsum fun vc => mul_le_mul' le_rfl ?_
      rcases vc with ⟨_ | _, c₄⟩
      · exact hzero (stA, c₄, none) _ id
      · dsimp only
        rw [if_pos rfl, probEvent_bind_eq_tsum, probOutput_bind_eq_tsum]
        refine ENNReal.tsum_le_tsum fun w? => mul_le_mul' le_rfl ?_
        rcases w? with _ | w
        · exact probEvent_le_one.trans_eq (probOutput_pure_self true).symm
        · have hwv : witnessValid HS (risNIZKP HS gen H πis) (risDecRel HS gen H πis)
              (secParam := secParam) H (pp'.1, C' + pp'.2.1, U', V')
              (some w : Option (RisWitness F)) =
              risRel gen H (pp'.1, C' + pp'.2.1, U', V') w := Bool.decide_eq_true
          rw [hwv]
          cases hr : risRel gen H (pp'.1, C' + pp'.2.1, U', V') w
          · exact probEvent_le_one.trans_eq (probOutput_pure_self true).symm
          · exact hzero _ _ fun h => Bool.noConfusion (hr.symm.trans h)

/-- The event `bad` after `mx` is at most as likely as a win of `anonIsRedSim` in `ksndSimGame`,
the knowledge-soundness game of `ZKP_cmz.is` with the simulation oracle of `ZKP_cmz.iu`,
against the extractor `extIs`. -/
private theorem probEvent_bad_le_ksndSimAdv (simIu : ∀ n, RiuSimulator HS (πiu n))
    (extIs : RisExtractor HS πis) {secParam n : ℕ} (H : G) (sk : Key F n) (pp : Params G n)
    (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) :
    Pr[bad HS gen πiu πis πp issuer (secParam := secParam) (n := n) H |
        mx HS gen πiu πis πp simIu extIs (secParam := secParam) H sk pp m φ issuer] ≤
      KSNDSimAdv HS (risNIZKP HS gen H πis)
        (riuSimulationOracle HS gen πiu πis n H (riuSimToZK HS gen H (πiu n) (simIu n)))
        (risExtToTrace HS gen H πis extIs)
        (anonIsRedSim HS gen πiu πis πp simIu H sk pp m φ issuer) (risDecRel HS gen H πis)
        secParam := by
  refine (probEvent_bad_le_probOutput_gtail HS gen πiu πis πp simIu extIs
    (secParam := secParam) H sk pp m φ issuer).trans (le_of_eq ?_)
  simp only [KSNDSimAdv, probOutput_def, evalDist_ksndSimGame_anonIsRedSim]

/-- Let `k₂ x` and `k₃ x` have the same distribution at every `x` outside the event `bad`. Then
the games `mx >>= k₂` and `mx >>= k₃` output `true` with probabilities at most `Pr[bad | mx]`
apart, as real numbers. -/
private theorem abs_probOutput_bind_sub_le_probEvent {α : Type} (mx : ProbComp α)
    (k₂ k₃ : α → ProbComp Bool) (bad : α → Prop)
    (h : ∀ x, ¬ bad x → 𝒟[k₂ x] = 𝒟[k₃ x]) :
    |Pr[= true | mx >>= k₂].toReal - Pr[= true | mx >>= k₃].toReal| ≤ Pr[bad | mx].toReal :=
  le_trans (abs_probOutput_toReal_sub_le_tvDist _ _) (tvDist_bind_left_event_le mx k₂ k₃ bad h)

/-- Let the `Bool` games `g₂` and `g₃` have the distributions of `mx >>= k₂` and `mx >>= k₃`,
let `k₂ x` and `k₃ x` have the same distribution at every `x` outside the event `bad`, and let
`Pr[bad | mx]` be at most a finite `adv`. Then `g₂` and `g₃` output `true` with probabilities at
most `adv.toReal` apart. -/
private theorem abs_probOutput_sub_le_of_bad {α : Type} (g₂ g₃ : ProbComp Bool) (mx : ProbComp α)
    (k₂ k₃ : α → ProbComp Bool) (bad : α → Prop) (adv : ℝ≥0∞)
    (h₂ : 𝒟[g₂] = 𝒟[mx >>= k₂]) (h₃ : 𝒟[g₃] = 𝒟[mx >>= k₃])
    (h : ∀ x, ¬ bad x → 𝒟[k₂ x] = 𝒟[k₃ x]) (hbad : Pr[ bad | mx] ≤ adv) (hadv : adv ≠ ⊤) :
    |Pr[= true | g₂].toReal - Pr[= true | g₃].toReal| ≤ adv.toReal := by
  have e₂ : Pr[= true | g₂] = Pr[= true | mx >>= k₂] := by
    simp only [probOutput_def, h₂]
  have e₃ : Pr[= true | g₃] = Pr[= true | mx >>= k₃] := by
    simp only [probOutput_def, h₃]
  rw [e₂, e₃]
  exact le_trans (abs_probOutput_bind_sub_le_probEvent mx k₂ k₃ bad h)
    (ENNReal.toReal_mono hadv hbad)

/-- **The step from H2 to H3 of Theorem 5.8** (O24 §5.4, p. 41). Fix a credential crs `H`, keys
`sk` and `pp`, an attribute vector `m`, a predicate `φ`, the simulators `simIu` of
`ZKP_cmz.iu` and `simP` of `ZKP_cmz.p`, an extractor `extIs` of `ZKP_cmz.is`, an issuer and a
distinguisher `D`. Suppose that, at the crs `H`, the simulator `simIu n` is confined to the
region `Piu` of the random oracle (`hiuSim`), that the verifier of `ZKP_cmz.is`
(`hisVerify`) and the extractor `extIs` (`hext`) are confined to the region `Pis`, and that
`Piu` and `Pis` are disjoint (`hiu_is`), the part of the condition of Remark 5.9 that H3 uses.
Nothing is asked at a crs other than `H`: the setup of `ZKP_cmz.is` returns `H` only. Then the
distinguishing advantage between `hybridH2` and `hybridH3` is at most the knowledge-soundness
advantage `KSNDAdv` of `A″` against `ZKP_cmz.is` with the extractor `extIs`. Here `A″` is the
reduction `anonIsRedSim`, made a knowledge-soundness adversary by `toKSNDIn Piu`. The
distinguishing
advantage is the absolute difference of the probabilities that the two hybrids output `true`,
and `KSNDAdv` is the probability that the knowledge-soundness game outputs `true`, as a real
number. This is the third term of the bound of `μCMZ_anonymity`. The statement takes no
hypothesis on the generator `gen`, the crs `H`, the keys or the predicate `φ`. -/
theorem advantage_H2_H3 (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    (Piu Pis : Region HS)
    (hiuSim : ∀ x : RiuStmt G F n, Piu.Confined (simIu n H x))
    (hisVerify : ∀ (x : RisStmt G) (π : πis.Proof),
      Pis.Confined (simulateQ (zkROImpl HS) (πis.verify H x π)))
    (hext : ∀ (x : RisStmt G) (π : πis.Proof) (c : HS.Cache),
      extIs H x π c = extIs H x π (Pis.restrict c))
    (hiu_is : Piu.Disjoint Pis) :
    ProbComp.boolDistAdvantage
        (hybridH2 HS gen πiu πis πp simIu simP (secParam := secParam) H sk pp m φ issuer D)
        (hybridH3 HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp m φ issuer
          D) ≤
      (KSNDAdv HS (risNIZKP HS gen H πis)
          (TraceExtractor.toKSND (risExtToTrace HS gen H πis extIs))
          ((anonIsRedSim HS gen πiu πis πp simIu H sk pp m φ issuer).toKSNDIn Piu)
          (risDecRel HS gen H πis) secParam).toReal := by
  -- the setup of `ZKP_cmz.is` returns the crs `H` only
  have hcrs : ∀ crs ∈ support ((simulateQ (zkROImpl HS)
      ((risNIZKP HS gen H πis).setup secParam)).run' ∅), crs = H := by
    intro crs h
    simpa [risNIZKP, ProofSystemFor.toNIZKPSyntax] using h
  exact abs_probOutput_sub_le_of_bad _ _ _ _ _ _ _
    (evalDist_hybridH2 HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp m φ
      issuer D)
    (evalDist_hybridH3 HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp m φ
      issuer D)
    (evalDist_k₂_eq_k₃_of_not_bad HS gen πiu πis πp simP (secParam := secParam) H pp m issuer
      D)
    ((probEvent_bad_le_ksndSimAdv HS gen πiu πis πp simIu extIs (secParam := secParam) H sk pp
      m φ issuer).trans
      (ksndSimAdv_le_ksndAdv_of_confined HS (risNIZKP HS gen H πis)
        (riuSimulationOracle HS gen πiu πis n H (riuSimToZK HS gen H (πiu n) (simIu n)))
        (risExtToTrace HS gen H πis extIs)
        (anonIsRedSim HS gen πiu πis πp simIu H sk pp m φ issuer) (risDecRel HS gen H πis)
        secParam hiu_is (by simpa using Region.confined_pure Pis H)
        (fun crs h q => by have e := (hcrs crs h).symm; subst e; exact hiuSim q)
        (fun crs h x π => by have e := (hcrs crs h).symm; subst e; exact hisVerify x π)
        (fun crs h x π c => by have e := (hcrs crs h).symm; subst e; exact hext x π c)))
    probOutput_ne_top

end KVAC.Schemes.MicroCMZ
