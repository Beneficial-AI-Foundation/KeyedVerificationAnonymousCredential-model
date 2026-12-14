/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Hybrids

/-!
# The step from H0 to H1 of Theorem 5.8

The proof of Theorem 5.8 (O24 §5.4, p. 41) passes from the real anonymity game
H0 to hybrid H1, in which the simulator of `ZKP_cmz.iu` makes `π_iu`. It bounds
the step by the zero-knowledge advantage of an adversary `A′` against
`ZKP_cmz.iu`. This file holds the step for μCMZ, with `anonIuRed` of
`Anonymity/Reductions.lean` as `A′`.

- `zkGameReal_anonIuRed`. The real world of the zero-knowledge game of
  `ZKP_cmz.iu`, played by `anonIuRed`, is `anonGameReal` from the empty
  random-oracle table.
- `zkGameSim_anonIuRed`. The simulated world of that game with the simulator
  `simIu n`, played by `anonIuRed`, is `hybridH1`.
- `advantage_H0_H1`. The distinguishing advantage between `anonGameReal` and
  `hybridH1` equals the zero-knowledge advantage `ZKAdv` of `anonIuRed`.

The first two are equalities of programs, and the third follows from them. All
three take the hypothesis `φ m = true`. By `riuRel_issue`, the pair that
`anonIuRed` sends to the `Prove` oracle is then in `R_cmz.iu`, and the oracle
answers with a proof. They take no hypothesis on the regions of the random
oracle: `anonIuRed` forwards every random-oracle query to the zero-knowledge
game, and each of the two games runs on one table.

O24 §5.4, p. 41 says that an adversary `A′` against `ZKP_cmz.iu` can be built
and does not write it out. `anonIuRed` differs from an `A′` that forwards only
the queries in the region of `ZKP_cmz.iu` (`Piu` in `μCMZ_anonymity`) and
answers the queries in the regions of `ZKP_cmz.is` and `ZKP_cmz.p` itself, by
lazy sampling: `anonIuRed` forwards every random-oracle query and keeps no
table of its own.

The setup of `ZKP_cmz.iu` returns `H` and makes no random-oracle query, so the
zero-knowledge game runs `anonIuRed` at the crs `H` from the empty table. The
two sides of each equality then run the same issuance steps in the same order.
After issuance the distinguisher runs. On the side of the zero-knowledge game
it runs under two handler layers: the `Present` oracle `anonIuRedPresentImpl`
with the forwarded random oracle, and below them the handlers of that game. On
the other side it runs under the handlers of `anonGameRun`.
`anonIuRedPresentImpl_run` compares the two on one `Present` query, and
`simulateQ_anonIuRedPresentImpl_run'` on a whole run of the distinguisher. The
second uses `handler_snd_invariant`: a query to the handlers of `anonGameRun`
leaves the stored state as it was.

`anonGameReal_eq_anonGameRun` writes H0 as one run of `anonGameRun`, with the
second move `realUsr₂` and the presentation `realPres` of
`Anonymity/Hybrids.lean`.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework ENNReal

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-- A `Present` query leaves the stored state as it was. Every result of `anonPresentImpl` on
`.present φ'` from the state `(c, s?)` has `s?` as its stored state. This holds for every
KVAC syntax, every presentation procedure `pres` and every stored state `s?`, also `none`. -/
theorem anonPresentImpl_snd_invariant (kvac : KVACSyntax (OracleComp (ZKRO HS)))
    {secParam n : ℕ} (crs : kvac.Crs secParam n) (m : kvac.MsgVec crs) {S : Type}
    (pres : S → kvac.Pred crs → StateT HS.Cache ProbComp (kvac.PresentMsg crs))
    (φ' : kvac.Pred crs) (c : HS.Cache) (s? : Option S) :
    ∀ x ∈ support ((anonPresentImpl HS kvac crs m pres (.present φ')).run (c, s?)),
      x.2.2 = s? := by
  intro x hx
  rcases s? with _ | s
  · simp only [anonPresentImpl, StateT.run_mk, support_pure, Set.mem_singleton_iff] at hx
    rw [hx]
  · simp only [anonPresentImpl, StateT.run_mk] at hx
    split at hx
    · rw [mem_support_bind_iff] at hx
      obtain ⟨⟨ρ, c'⟩, -, hy⟩ := hx
      simp only [support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
    · simp only [support_pure, Set.mem_singleton_iff] at hx
      rw [hx]

/-- The handler of `anonGameRun` is the sum of the `Present` oracle `anonPresentImpl` and the
random oracle `anonROImpl`. For every KVAC syntax, a query to it leaves the stored state as it
was: every result of a query from `(c, s?)` has the stored state `s?`. This holds for every
stored state `s?`, also `none`. -/
theorem handler_snd_invariant (kvac : KVACSyntax (OracleComp (ZKRO HS))) {secParam n : ℕ}
    (crs : kvac.Crs secParam n) (m : kvac.MsgVec crs) {S : Type}
    (pres : S → kvac.Pred crs → StateT HS.Cache ProbComp (kvac.PresentMsg crs))
    (t : (AnonDistSpec HS kvac crs).Domain) (c : HS.Cache) (s? : Option S) :
    ∀ x ∈ support (((HAdd.hAdd (anonPresentImpl HS kvac crs m pres) (anonROImpl HS S) :
        QueryImpl (AnonDistSpec HS kvac crs) (AnonComp HS S)) t).run (c, s?)),
      x.2.2 = s? := by
  intro x hx
  rcases t with q | q
  · cases q with
    | present φ' => exact anonPresentImpl_snd_invariant HS kvac crs m pres φ' c s? x hx
  · change x ∈ support ((zkROImpl HS q).run c >>= fun p => pure (p.1, p.2, s?)) at hx
    obtain ⟨p, -, hp⟩ := (mem_support_bind_iff _ _ x).1 hx
    rw [(mem_support_pure_iff x _).1 hp]

/-- One `Present` query of `A′`, the reduction of the proof of Theorem 5.8 (§5.4, p. 41)
against zero knowledge of `ZKP_cmz.iu`. Run `anonIuRedPresentImpl` on `.present φ'` from the
table `c`, under the handlers `proveImpl + zkROImpl HS` of the zero-knowledge game of `ZKP_cmz.iu`
at the crs `H`. The result is the `Present` oracle `anonPresentImpl` of the anonymity game
with the honest presentation `realPres`, run from the state `(c, s?)`, with the stored state
removed from its result. The two sides are the same program, for every `Prove` handler
`proveImpl`, every stored state `s?`, also `none`, and every `φ'`. -/
theorem anonIuRedPresentImpl_run {secParam n : ℕ} (H : G)
    (proveImpl : QueryImpl (ZKProveSpec HS (riuNIZKP HS gen H (πiu n)) (secParam := secParam) H)
      (StateT HS.Cache ProbComp))
    (pp : Params G n) (m : Fin n → F) (s? : Option (Code G)) (φ' : Policy F n)
    (c : HS.Cache) :
    (simulateQ (proveImpl + zkROImpl HS)
        (anonIuRedPresentImpl HS gen πiu πis πp H (secParam := secParam) H pp m s?
          (.present φ'))).run c =
      (fun x => (x.1, x.2.1)) <$>
        (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp) (secParam := secParam)
          (n := n) H m (realPres HS gen πp H pp m) (.present φ')).run (c, s?) := by
  rcases s? with _ | σ
  · simp only [anonIuRedPresentImpl, anonPresentImpl, StateT.run_mk, simulateQ_pure,
      StateT.run_pure, map_pure]
  have hholds : (μCMZCredentialSyntax F HS gen πiu πis πp).holds (secParam := secParam)
      (n := n) H φ' m = φ' m := rfl
  simp only [anonIuRedPresentImpl, anonPresentImpl, StateT.run_mk, hholds]
  by_cases hφ : φ' m = true
  · simp only [if_pos hφ]
    change _ = (fun x => (x.1, x.2.1)) <$>
      ((realPres HS gen πp H pp m σ φ').run c >>= fun d => pure (some d.1, d.2, some σ))
    have hlift : ∀ {α : Type} (oa : OracleComp (ZKRO HS) α),
        simulateQ (proveImpl + zkROImpl HS)
          (liftM oa : OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n))
            (secParam := secParam) H) α) = simulateQ (zkROImpl HS) oa :=
      fun oa => QueryImpl.simulateQ_add_liftComp_right _ _ oa
    rw [simulateQ_map, hlift, StateT.run_map, realPres, map_bind]
    simp only [map_pure]
    rfl
  · simp only [if_neg hφ, simulateQ_pure, StateT.run_pure, map_pure]

/-- Every distinguisher under the handler of `A′`, the reduction of the proof of Theorem 5.8
(§5.4, p. 41) against zero knowledge of `ZKP_cmz.iu`. Run `oa` under the `Present` oracle
`anonIuRedPresentImpl` at the stored state `s?` and the forwarded random oracle, and that
under `proveImpl + zkROImpl HS`, from the table `c`. The result is `oa` run under the
handlers of `anonGameRun` with `realPres`, from the state `(c, s?)`. The two sides are the
same program, for every `Prove` handler `proveImpl` and every stored state `s?`, also
`none`. -/
theorem simulateQ_anonIuRedPresentImpl_run' {secParam n : ℕ} (H : G)
    (proveImpl : QueryImpl (ZKProveSpec HS (riuNIZKP HS gen H (πiu n)) (secParam := secParam) H)
      (StateT HS.Cache ProbComp))
    (pp : Params G n) (m : Fin n → F) (s? : Option (Code G)) {α : Type}
    (oa : OracleComp (AnonDistSpec HS (μCMZCredentialSyntax F HS gen πiu πis πp)
      (secParam := secParam) (n := n) H) α) (c : HS.Cache) :
    (simulateQ (proveImpl + zkROImpl HS)
        (simulateQ (anonIuRedPresentImpl HS gen πiu πis πp H (secParam := secParam) H pp m s? +
            QueryImpl.ofLift (ZKRO HS)
              (OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) (secParam := secParam) H)))
          oa)).run' c =
      (simulateQ (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
            (secParam := secParam) (n := n) H m (realPres HS gen πp H pp m) +
          anonROImpl HS (Code G)) oa).run' (c, s?) := by
  rw [← QueryImpl.simulateQ_compose,
    OracleComp.simulateQ_run'_eq_of_snd_invariant _ s?
      (fun t c' => handler_snd_invariant HS (μCMZCredentialSyntax F HS gen πiu πis πp)
        (secParam := secParam) (n := n) H m (realPres HS gen πp H pp m) t c' s?)]
  congr 2
  funext t
  refine StateT.ext fun c' => ?_
  rcases t with q | q
  · cases q with
    | present φ' => exact anonIuRedPresentImpl_run HS gen πiu πis πp H proveImpl pp m s? φ' c'
  · have hq : simulateQ (proveImpl + zkROImpl HS)
          (QueryImpl.ofLift (ZKRO HS)
            (OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) (secParam := secParam) H))
            q) = zkROImpl HS q :=
      (QueryImpl.simulateQ_add_liftComp_right proveImpl (zkROImpl HS) _).trans
        (simulateQ_spec_query (zkROImpl HS) q)
    change (simulateQ (proveImpl + zkROImpl HS)
        (QueryImpl.ofLift (ZKRO HS)
          (OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) (secParam := secParam) H))
          q)).run c' =
      Prod.map id Prod.fst <$> ((zkROImpl HS q).run c' >>= fun p => pure (p.1, p.2, s?))
    rw [hq, map_bind]
    simp only [map_pure]
    exact (bind_pure _).symm

/-- Hybrid H0 of the proof of Theorem 5.8 (§5.4, p. 40), the real anonymity game, as one run
of `anonGameRun`. At the crs `H` and from the empty table, the real
anonymity game `anonGameReal` of μCMZ is `anonGameRun` with the first move `credIssueUsr₁`,
run against the random oracle with `zkROImpl`, the second move `realUsr₂` and the presentation
`realPres`. The two sides are the same program by definition. -/
theorem anonGameReal_eq_anonGameRun {secParam n : ℕ} (H : G) (sk : Key F n) (pp : Params G n)
    (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    anonGameReal HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D (secParam := secParam)
        (n := n) H sk pp m φ ∅ =
      anonGameRun HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D
        (secParam := secParam) (n := n) H sk pp m φ
        (simulateQ (zkROImpl HS) (credIssueUsr₁ HS gen H (πiu n) pp m φ)) (realUsr₂ HS πis H)
        (realPres HS gen πp H pp m) ∅ :=
  rfl

/-- **The real world of `A′` is H0** (O24 §5.4, p. 41). At the crs `H`, for every issuer,
every distinguisher and every attribute vector `m` with `φ m = true`, the real world
`zkGameReal` of the zero-knowledge game of `ZKP_cmz.iu`, played by `A′ = anonIuRed`, is the
real anonymity game `anonGameReal` of μCMZ from the empty table. The two sides are the same
program. -/
theorem zkGameReal_anonIuRed {secParam n : ℕ} (H : G) (sk : Key F n) (pp : Params G n)
    (m : Fin n → F) (φ : Policy F n) (hφ : φ m = true)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    zkGameReal HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (anonIuRed HS gen πiu πis πp H sk pp m φ issuer D) secParam =
      anonGameReal HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D
        (secParam := secParam) (n := n) H sk pp m φ ∅ := by
  have hsetup : (simulateQ (zkROImpl HS) ((riuNIZKP HS gen H (πiu n)).setup secParam)).run ∅ =
      (pure (H, ∅) : ProbComp ((riuNIZKP HS gen H (πiu n)).Crs secParam × HS.Cache)) :=
    rfl
  have hlift : ∀ {α : Type} (oa : OracleComp (ZKRO HS) α),
      simulateQ (zkProveReal HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
          (secParam := secParam) H + zkROImpl HS)
        (liftM oa : OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n))
          (secParam := secParam) H) α) = simulateQ (zkROImpl HS) oa :=
    fun oa => QueryImpl.simulateQ_add_liftComp_right _ _ oa
  rw [anonGameReal_eq_anonGameRun HS gen πiu πis πp H sk pp m φ issuer D, zkGameReal, zkRun,
    hsetup, pure_bind]
  simp only [anonIuRed, anonGameRun, anonIssuance, runRO, StateT.run'_eq, simulateQ_bind,
    StateT.run_bind, hlift, map_bind, bind_assoc]
  refine bind_congr fun p => ?_
  rcases p with ⟨pre, c₁⟩
  dsimp only [μCMZCredentialSyntax]
  simp only [credIssueUsr₁, simulateQ_bind, StateT.run_bind, bind_assoc,
    QueryImpl.simulateQ_liftM_eq_of_query
      (zkProveReal HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (secParam := secParam) H + zkROImpl HS) (unifFwdImpl HS.spec) (fun _ => by rfl),
    QueryImpl.simulateQ_liftM_eq_of_query (zkROImpl HS) (unifFwdImpl HS.spec)
      (fun _ => by rfl),
    unifFwdImpl.simulateQ_run, bind_map_left]
  refine bind_congr fun s => ?_
  have hrel : (riuNIZKP HS gen H (πiu n)).relation (secParam := secParam) H
      (credIssueCommit gen pp m s, pp.2.2, φ) (m, s) := riuRel_issue gen pp m φ hφ s
  erw [simulateQ_spec_query]
  simp only [QueryImpl.add_apply_inl, zkProveReal, if_pos hrel]
  erw [StateT.run_map, bind_map_left]
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  refine bind_congr fun q => ?_
  rcases q with ⟨π, c₂⟩
  simp only [simulateQ_bind, StateT.run_bind, hlift, map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨⟨_ | σ', stA⟩, c₃⟩
  · simp only [pure_bind]
    have h := simulateQ_anonIuRedPresentImpl_run' HS gen πiu πis πp H
      (zkProveReal HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (secParam := secParam) H) pp m none (D.run H stA) c₃
    rw [StateT.run'_eq, StateT.run'_eq] at h
    exact h
  · simp only [realUsr₂, simulateQ_bind, StateT.run_bind, hlift, map_bind, bind_assoc,
      pure_bind]
    refine bind_congr fun y => ?_
    have h := simulateQ_anonIuRedPresentImpl_run' HS gen πiu πis πp H
      (zkProveReal HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (secParam := secParam) H) pp m y.1 (D.run H stA) y.2
    rw [StateT.run'_eq, StateT.run'_eq] at h
    exact h

/-- **The simulated world of `A′` is H1** (O24 §5.4, p. 41). At the crs `H`, for every
simulator `simIu`, every issuer, every distinguisher and every attribute vector `m` with
`φ m = true`, the simulated world `zkGameSim` of the zero-knowledge game of `ZKP_cmz.iu` with
the simulator `simIu n`, played by `A′ = anonIuRed`, is the hybrid `hybridH1`. The two sides
are the same program. -/
theorem zkGameSim_anonIuRed (simIu : ∀ n, RiuSimulator HS (πiu n)) {secParam n : ℕ} (H : G)
    (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n) (hφ : φ m = true)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    zkGameSim HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (anonIuRed HS gen πiu πis πp H sk pp m φ issuer D)
        (riuSimToZK HS gen H (πiu n) (simIu n)) secParam =
      hybridH1 HS gen πiu πis πp simIu (secParam := secParam) H sk pp m φ issuer D := by
  have hsetup : (simulateQ (zkROImpl HS) ((riuNIZKP HS gen H (πiu n)).setup secParam)).run ∅ =
      (pure (H, ∅) : ProbComp ((riuNIZKP HS gen H (πiu n)).Crs secParam × HS.Cache)) :=
    rfl
  have hlift : ∀ {α : Type} (oa : OracleComp (ZKRO HS) α),
      simulateQ (zkProveSim HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
          (riuSimToZK HS gen H (πiu n) (simIu n)) (secParam := secParam) H + zkROImpl HS)
        (liftM oa : OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n))
          (secParam := secParam) H) α) = simulateQ (zkROImpl HS) oa :=
    fun oa => QueryImpl.simulateQ_add_liftComp_right _ _ oa
  rw [zkGameSim, zkRun, hsetup, pure_bind, hybridH1]
  simp only [anonIuRed, anonGameRun, anonIssuance, runRO, StateT.run'_eq, simulateQ_bind,
    StateT.run_bind, hlift, map_bind, bind_assoc]
  refine bind_congr fun p => ?_
  rcases p with ⟨pre, c₁⟩
  dsimp only [μCMZCredentialSyntax]
  simp only [h1Usr₁, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
    pure_bind,
    QueryImpl.simulateQ_liftM_eq_of_query
      (zkProveSim HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (riuSimToZK HS gen H (πiu n) (simIu n)) (secParam := secParam) H + zkROImpl HS)
      (unifFwdImpl HS.spec) (fun _ => by rfl),
    unifFwdImpl.simulateQ_run, bind_map_left]
  refine bind_congr fun s => ?_
  have hrel : (riuNIZKP HS gen H (πiu n)).relation (secParam := secParam) H
      (credIssueCommit gen pp m s, pp.2.2, φ) (m, s) := riuRel_issue gen pp m φ hφ s
  erw [simulateQ_spec_query]
  simp only [QueryImpl.add_apply_inl, zkProveSim, if_pos hrel]
  erw [StateT.run_map, bind_map_left]
  simp only [riuSimToZK, StateT.run_pure, pure_bind]
  refine bind_congr fun q => ?_
  rcases q with ⟨π, c₂⟩
  simp only [simulateQ_bind, StateT.run_bind, hlift, map_bind]
  refine bind_congr fun r => ?_
  rcases r with ⟨⟨_ | σ', stA⟩, c₃⟩
  · simp only [pure_bind]
    have h := simulateQ_anonIuRedPresentImpl_run' HS gen πiu πis πp H
      (zkProveSim HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (riuSimToZK HS gen H (πiu n) (simIu n)) (secParam := secParam) H) pp m none
      (D.run H stA) c₃
    rw [StateT.run'_eq, StateT.run'_eq] at h
    exact h
  · simp only [realUsr₂, simulateQ_bind, StateT.run_bind, hlift, map_bind, bind_assoc,
      pure_bind]
    refine bind_congr fun y => ?_
    have h := simulateQ_anonIuRedPresentImpl_run' HS gen πiu πis πp H
      (zkProveSim HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (riuSimToZK HS gen H (πiu n) (simIu n)) (secParam := secParam) H) pp m y.1
      (D.run H stA) y.2
    rw [StateT.run'_eq, StateT.run'_eq] at h
    exact h

/-- **The step from H0 to H1 of Theorem 5.8** (O24 §5.4, p. 41). At the crs `H`, for every
simulator `simIu`, every issuer, every distinguisher and every attribute vector `m` with
`φ m = true`, the distinguishing advantage between the real anonymity game `anonGameReal` of
μCMZ from the empty table, which is H0, and the hybrid `hybridH1` equals the zero-knowledge
advantage `ZKAdv` of `A′ = anonIuRed` against `ZKP_cmz.iu` with the simulator `simIu n`. Each
of the two advantages is the absolute difference of the probabilities that its two games
output `true`. -/
theorem advantage_H0_H1 (simIu : ∀ n, RiuSimulator HS (πiu n)) {secParam n : ℕ} (H : G)
    (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n) (hφ : φ m = true)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    ProbComp.boolDistAdvantage
        (anonGameReal HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D
          (secParam := secParam) (n := n) H sk pp m φ ∅)
        (hybridH1 HS gen πiu πis πp simIu (secParam := secParam) H sk pp m φ issuer D) =
      ZKAdv HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
        (anonIuRed HS gen πiu πis πp H sk pp m φ issuer D)
        (riuSimToZK HS gen H (πiu n) (simIu n)) secParam := by
  rw [ZKAdv, zkGameReal_anonIuRed HS gen πiu πis πp H sk pp m φ hφ issuer D,
    zkGameSim_anonIuRed HS gen πiu πis πp simIu H sk pp m φ hφ issuer D]

/-- The setup of `ZKP_cmz.iu`, run against the random oracle from the empty table, returns
the crs `H` and the empty table. So `zkRun` plays `A′`, the reduction of the proof of
Theorem 5.8 (§5.4, p. 41) against zero knowledge of `ZKP_cmz.iu`, at the crs `H` of the
anonymity game. -/
example {secParam n : ℕ} (H : G) :
    (simulateQ (zkROImpl HS) ((riuNIZKP HS gen H (πiu n)).setup secParam)).run ∅ =
      (pure (H, ∅) : ProbComp ((riuNIZKP HS gen H (πiu n)).Crs secParam × HS.Cache)) :=
  rfl

/-- The guard of the `Prove` oracle of `ZKP_cmz.iu` is `riuRel`, the relation of
`riuRel_issue`. -/
example {secParam n : ℕ} (H : G) (x : RiuStmt G F n) (w : RiuWitness F n) :
    (riuNIZKP HS gen H (πiu n)).relation (secParam := secParam) H x w = (riuRel gen x w = true) :=
  rfl

/-- In the simulated world, the `Prove` oracle of `ZKP_cmz.iu` answers a statement `x` with
`simIu n H x`, the call that `h1Usr₁` makes. -/
example (simIu : ∀ n, RiuSimulator HS (πiu n)) {secParam n : ℕ} (H : G) (x : RiuStmt G F n) :
    riuSimToZK HS gen H (πiu n) (simIu n) (secParam := secParam) H x = simIu n H x :=
  rfl

end KVAC.Schemes.MicroCMZ
