/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Reductions

/-!
# The hybrids of Theorem 5.8

The proof of Theorem 5.8 (O24 §5.4, pp. 40 to 41) is a sequence of hybrids H0
to H5, from the real anonymity game H0 to the simulated one H5. This file
defines H1, H2 and H3 for μCMZ, at the crs `H` of the statement and from the
empty random-oracle table. Each is one run of `anonGameRun`, the common run of
the two worlds of the game, and differs from the game before it in one
argument.

- H0 is `anonGameReal`. It is `anonGameRun` with the honest first move
  `credIssueUsr₁`, the second move `realUsr₂` and the presentation `realPres`.
- `hybridH1` has the first move `h1Usr₁`, in which the simulator of
  `ZKP_cmz.iu` makes `π_iu`.
- `hybridH2` has, in addition, the presentation `h2Pres`, in which the
  simulator of `ZKP_cmz.p` makes `π_p`.
- `hybridH3` has, in addition, the second move `h3Usr₂`. It runs the extractor
  of `ZKP_cmz.is` on an accepted `π_is` and keeps the credential only when the
  result is a witness of `R_cmz.is`.

The `Prove` oracle of a zero-knowledge game answers `none` on a statement and
a witness outside the relation. Two lemmas show that the pairs which the
reductions of `Anonymity/Reductions.lean` send to it are in the relation. By
`riuRel_issue`, the pair that `anonIuRed` sends at issuance satisfies
`R_cmz.iu` when `φ m = true`. By `rpRel_present`, the pair that
`anonPRedSimPresentImpl` sends at a presentation satisfies `R_cmz.p`, for
every credential and every `φ'` with `φ' m = true`.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework ENNReal

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-- The user's presentation statement and witness satisfy `R_cmz.p` (O24 Eq. 11, `rpRel`)
at every credential `σ`. For coins `(r, r', r⃗)` and a predicate `φ'` with `φ' m = true`,
take `U' = r•σ.1`, `Cᵢ = mᵢ•U' + rᵢ•G` and `Z = Σᵢ rᵢ•Xᵢ − r'•H`, as `credPresentElems`
does. Then `rpRel` holds on the statement `(U', X, C, Z, φ')` and the witness `(r', r⃗, m)`.
The credential `σ` need not be a valid MAC code. -/
theorem rpRel_present {n : ℕ} (gen H : G) (pp : Params G n) (m : Fin n → F) (σ : Code G)
    (φ' : Policy F n) (hφ : φ' m = true) (r r' : F) (rs : Fin n → F) :
    rpRel gen H (r • σ.1, pp.2.2, (fun i => m i • (r • σ.1) + rs i • gen),
      (∑ i, rs i • pp.2.2 i) - r' • H, φ') (r', rs, m) = true := by
  unfold rpRel
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true ⟨fun _ => rfl, rfl⟩, hφ⟩

/-- The statement and the witness of the user's first move satisfy `R_cmz.iu` (`riuRel`).
For `C' = Σᵢ mᵢ•Xᵢ + s•G`, as `credIssueCommit` forms it, `riuRel` holds on the statement
`(C', X, φ)` and the witness `(m, s)` whenever `φ m = true`. -/
theorem riuRel_issue {n : ℕ} (gen : G) (pp : Params G n) (m : Fin n → F)
    (φ : Policy F n) (hφ : φ m = true) (s : F) :
    riuRel gen ((∑ i, m i • pp.2.2 i) + s • gen, pp.2.2, φ) (m, s) = true := by
  unfold riuRel
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true rfl, hφ⟩

/-- The user's first move in hybrid H1 of Theorem 5.8 (O24 §5.4, p. 41). It is
`credIssueUsr₁` with the proof `π_iu` made by the simulator `simIu n` of `ZKP_cmz.iu` on the
statement `(C', X, φ)` at the crs `H`, in place of the prover. It samples `s` with
`credIssueCoins`, forms `C'` with `credIssueCommit`, and keeps `(s, C', pp)` as state. It
runs in the random-oracle state monad, as the simulator does. -/
noncomputable def h1Usr₁ (simIu : ∀ n, RiuSimulator HS (πiu n)) {n : ℕ} (H : G)
    (pp : Params G n) (m : Fin n → F) (φ : Policy F n) :
    StateT HS.Cache ProbComp ((F × G × Params G n) × (G × (πiu n).Proof)) := do
  let s ← liftM (credIssueCoins (F := F))
  let C' := credIssueCommit gen pp m s
  let π ← simIu n H (C', pp.2.2, φ)
  pure ((s, C', pp), (C', π))

/-- The user's second move of the real game: `credIssueUsr₂` at the crs `H`, run against the
random oracle with `zkROImpl`. It is the second move that `anonGameReal` passes to
`anonGameRun`. -/
noncomputable def realUsr₂ {n : ℕ} (H : G) (stU : F × G × Params G n)
    (σ' : G × G × πis.Proof) : StateT HS.Cache ProbComp (Option (Code G)) :=
  simulateQ (zkROImpl HS) (credIssueUsr₂ HS H πis stU σ')

/-- The honest presentation: `credPresentUsr` at the crs `H`, run against the random oracle
with `zkROImpl`. It is the presentation that `anonGameReal` passes to `anonGameRun`. -/
noncomputable def realPres {n : ℕ} (H : G) (pp : Params G n) (m : Fin n → F) (σ : Code G)
    (φ' : Policy F n) : StateT HS.Cache ProbComp (G × G × (Fin n → G) × (πp n).Proof) :=
  simulateQ (zkROImpl HS) (credPresentUsr HS gen H (πp n) pp m σ φ')

/-- The presentation in hybrid H2 of Theorem 5.8 (O24 §5.4, p. 41). It is `credPresentUsr`
with the proof `π_p` made by the simulator `simP n` of `ZKP_cmz.p` on the statement
`(U', X, C, Z, φ')` at the crs `H`, in place of the prover. It samples `(r, r', r⃗)` with
`credPresentCoins` and forms `(U', C_V, C, Z)` with `credPresentElems`, as `credPresentUsr`
does. -/
noncomputable def h2Pres (simP : ∀ n, RpSimulator HS (πp n)) {n : ℕ} (H : G)
    (pp : Params G n) (m : Fin n → F) (σ : Code G) (φ' : Policy F n) :
    StateT HS.Cache ProbComp (G × G × (Fin n → G) × (πp n).Proof) := do
  let (r, r', rs) ← liftM (credPresentCoins (F := F) n)
  let (U', CV, C, Z) := credPresentElems gen H pp m σ r r' rs
  let π ← simP n H (U', pp.2.2, C, Z, φ')
  pure (U', CV, C, π)

/-- Hybrid H1 of Theorem 5.8 (O24 §5.4, p. 41), from the empty random-oracle table. It is
the real game `anonGameReal` of μCMZ at the crs `H` with the user's first move `h1Usr₁`,
which simulates `π_iu`, in place of the honest one. The second move is `realUsr₂` and the
presentation is `realPres`. -/
noncomputable def hybridH1 (simIu : ∀ n, RiuSimulator HS (πiu n)) {secParam n : ℕ} (H : G)
    (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    ProbComp Bool :=
  anonGameRun HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D (secParam := secParam)
    (n := n) H sk pp m φ (h1Usr₁ HS gen πiu simIu H pp m φ) (realUsr₂ HS πis H)
    (realPres HS gen πp H pp m) ∅

/-- Hybrid H2 of Theorem 5.8 (O24 §5.4, p. 41), from the empty random-oracle table. It is
`hybridH1` with the presentation `h2Pres`, which simulates `π_p`, in place of `realPres`. -/
noncomputable def hybridH2 (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ} (H : G) (sk : Key F n)
    (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    ProbComp Bool :=
  anonGameRun HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D (secParam := secParam)
    (n := n) H sk pp m φ (h1Usr₁ HS gen πiu simIu H pp m φ) (realUsr₂ HS πis H)
    (h2Pres HS gen πp simP H pp m) ∅

/-- The user's second move in hybrid H3 of Theorem 5.8 (O24 §5.4, p. 41), at the crs `H`. Let
`(s, C', pp)` be the user state and `(U', V', π_is)` the issuer's answer. The move returns
`none` when `U' = 0`. Otherwise it saves the random-oracle table and verifies `π_is` on the
statement `(X₀, C' + Xᵣ, U', V')`, and it returns `none` when the verifier rejects. On
acceptance it runs `extIs` on the saved table and returns `none` unless the result is a
witness of `R_cmz.is` (O24 Eq. 10, `risRel`). Then it unblinds as `credIssueUsr₂` does: it
samples `r` with `uniformUnits` and returns `(r•U', r•(V' − s•U'))`. The checks and the
extraction are those of `simI₂` of `μCMZAnonSimulator`. The game continues from the table that
the verifier leaves. -/
noncomputable def h3Usr₂ (extIs : RisExtractor HS πis) {n : ℕ} (H : G)
    (st : F × G × Params G n) (resp : G × G × πis.Proof) :
    StateT HS.Cache ProbComp (Option (Code G)) := do
  let (s, C', pp) := st
  let (U', V', π') := resp
  if U' = 0 then
    pure none
  else
    let stmt : RisStmt G := (pp.1, C' + pp.2.1, U', V')
    let cache ← get
    let v ← simulateQ (zkROImpl HS) (πis.verify H stmt π')
    if v then
      let w? ← liftM (extIs H stmt π' cache)
      match w? with
      | some w =>
        if risRel gen H stmt w then
          let r ← liftM (uniformUnits F)
          pure (some (r • U', r • (V' - s • U')))
        else pure none
      | none => pure none
    else
      pure none

/-- Hybrid H3 of Theorem 5.8 (O24 §5.4, p. 41), from the empty random-oracle table. It is
`hybridH2` with the user's second move `h3Usr₂`, which runs the extractor `extIs` of
`ZKP_cmz.is`, in place of `realUsr₂`. -/
noncomputable def hybridH3 (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    ProbComp Bool :=
  anonGameRun HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D (secParam := secParam)
    (n := n) H sk pp m φ (h1Usr₁ HS gen πiu simIu H pp m φ) (h3Usr₂ HS gen πis extIs H)
    (h2Pres HS gen πp simP H pp m) ∅

end KVAC.Schemes.MicroCMZ
