/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.HybridIu

/-!
# The step from H1 to H2 of Theorem 5.8

The proof of Theorem 5.8 (O24 §5.4, p. 41) passes from hybrid H1 to hybrid H2,
in which the simulator of `ZKP_cmz.p` makes `π_p`. It bounds the step by the
zero-knowledge advantage of an adversary `D′` against `ZKP_cmz.p`. This file
holds the step for μCMZ. `D′` is `ZKSimAdversary.toZKIn` applied to `anonPRedSim`
of `Anonymity/Reductions.lean` at the region `Piu` of the simulator of `ZKP_cmz.iu`.

- `zkSimRun_real_anonPRedSim`. The real world of the zero-knowledge game of
  `ZKP_cmz.p` with the simulation oracle `riuSimulationOracleP`, played by
  `anonPRedSim`, is `hybridH1`.
- `zkSimRun_sim_anonPRedSim`. The simulated world of that game with the
  simulator `simP n`, played by `anonPRedSim`, is `hybridH2`.
- `advantage_H1_H2`. The distinguishing advantage between `hybridH1` and
  `hybridH2` equals the zero-knowledge advantage `ZKAdv` of `D′`.

The first two are equalities of programs, and they take no hypothesis. At
issuance `anonPRedSim` asks the simulation oracle for `π_iu`, and the oracle
answers with the simulator of `ZKP_cmz.iu`, with no guard, as `h1Usr₁` does. At
a presentation it asks the `Prove` oracle for `π_p`, and by `rpRel_present`
the pair it sends is in `R_cmz.p` whenever `φ' m = true`, so the oracle answers
with a proof. The third follows from them and from `zkSimAdv_eq_zkAdv_of_confined`,
whose hypotheses are asked at the crs that setup returns, here `H` only. The
hypotheses on the regions of the random oracle enter there only.

O24 §5.4, p. 41 says that an adversary `D′` against zero knowledge can be built
and does not write it out. `D′` runs the simulator of `ZKP_cmz.iu` itself, on
a table of its own for the region `Piu`, and forwards every other
random-oracle query and every `Prove` query to the zero-knowledge game. The
printed bound of H2 names `ZKP_cmz.iu`; item A2.7 of
`docs/findings/FINDINGS_AND_LESSONS.md` records it.

The setup of `ZKP_cmz.p` returns `H` and makes no random-oracle query, so the
game runs `anonPRedSim` at the crs `H` from the empty table, on one table that
`Prove`, the simulation oracle and the random oracle share. The two sides of
each equality then run the same issuance steps in the same order. After
issuance the distinguisher runs. In the game it runs under two handler layers:
the `Present` oracle `anonPRedSimPresentImpl` with the forwarded random oracle,
and below them the handlers of the game. In the hybrid it runs under the
handlers of `anonGameRun`. `anonPRedSimPresentImpl_run_real` and
`anonPRedSimPresentImpl_run_sim` compare the two on one `Present` query, one
for each world, and `simulateQ_anonPRedSimPresentImpl_run'` carries such a
comparison to a whole run of the distinguisher. It uses
`handler_snd_invariant` of `Anonymity/HybridIu.lean`: a query to the handlers
of `anonGameRun` leaves the stored state as it was.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework ENNReal

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-- One `Present` query of `anonPRedSim` in the real world of the zero-knowledge game of
`ZKP_cmz.p`. Run `anonPRedSimPresentImpl` on `.present φ'` from the table `c` under the
handlers of `zkSimRun` at the crs `H`, with the real prover `zkProveReal`. The result is the
`Present` oracle `anonPresentImpl` of the anonymity game with the honest presentation
`realPres`, run from the state `(c, s?)`, with the stored state removed from its result. The
two sides are the same program, for every stored state `s?`, also `none`, and every `φ'`. -/
theorem anonPRedSimPresentImpl_run_real (simIu : ∀ n, RiuSimulator HS (πiu n))
    {secParam n : ℕ} (H : G) (pp : Params G n) (m : Fin n → F) (s? : Option (Code G))
    (φ' : Policy F n) (c : HS.Cache) :
    (simulateQ (zkProveReal HS (rpNIZKP HS gen H (πp n)) (rpDecRel HS gen H (πp n))
          (secParam := secParam) H +
        ((riuSimulationOracleP HS gen πiu πp n H
          (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
          zkROImpl HS))
        (anonPRedSimPresentImpl HS gen πiu πis πp simIu H (secParam := secParam) H pp m s?
          (.present φ'))).run c =
      (fun x => (x.1, x.2.1)) <$>
        (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp) (secParam := secParam)
          (n := n) H m (realPres HS gen πp H pp m) (.present φ')).run (c, s?) := by
  rcases s? with _ | σ
  · simp only [anonPRedSimPresentImpl, anonPresentImpl, StateT.run_mk, simulateQ_pure,
      StateT.run_pure, map_pure]
  have hholds : (μCMZCredentialSyntax F HS gen πiu πis πp).holds (secParam := secParam)
      (n := n) H φ' m = φ' m := rfl
  simp only [anonPRedSimPresentImpl, anonPresentImpl, StateT.run_mk, hholds]
  by_cases hφ : φ' m = true
  · simp only [if_pos hφ]
    change _ = (fun x => (x.1, x.2.1)) <$>
      ((realPres HS gen πp H pp m σ φ').run c >>= fun d => pure (some d.1, d.2, some σ))
    rw [simulateQ_bind, QueryImpl.simulateQ_liftM_eq_of_query
        (zkProveReal HS (rpNIZKP HS gen H (πp n)) (rpDecRel HS gen H (πp n))
            (secParam := secParam) H +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
        (unifFwdImpl HS.spec) (fun _ => by rfl),
      StateT.run_bind, unifFwdImpl.simulateQ_run, bind_map_left]
    rw [realPres, credPresentUsr, simulateQ_bind,
      QueryImpl.simulateQ_liftM_eq_of_query (zkROImpl HS) (unifFwdImpl HS.spec)
        (fun _ => by rfl),
      StateT.run_bind, unifFwdImpl.simulateQ_run, bind_map_left, bind_assoc, map_bind]
    refine bind_congr fun x => ?_
    rcases x with ⟨r, r', rs⟩
    dsimp only [credPresentElems]
    have hrel : (rpNIZKP HS gen H (πp n)).relation (secParam := secParam) H
        (r • σ.1, pp.2.2, (fun i => m i • (r • σ.1) + rs i • gen),
          (∑ i, rs i • pp.2.2 i) - r' • H, φ') (r', rs, m) :=
      rpRel_present gen H pp m σ φ' hφ r r' rs
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc,
      pure_bind, map_bind, map_pure]
    erw [simulateQ_spec_query]
    simp only [QueryImpl.add_apply_inl, zkProveReal, if_pos hrel]
    erw [StateT.run_map, bind_map_left]
    simp only [simulateQ_pure, StateT.run_pure]
    rfl
  · simp only [if_neg hφ, simulateQ_pure, StateT.run_pure, map_pure]

/-- One `Present` query of `anonPRedSim` in the simulated world of the zero-knowledge game of
`ZKP_cmz.p`. Run `anonPRedSimPresentImpl` on `.present φ'` from the table `c` under the
handlers of `zkSimRun` at the crs `H`, with `zkProveSim` and the simulator `simP n` of
`ZKP_cmz.p`. The result is the `Present` oracle `anonPresentImpl` of the anonymity game with
the presentation `h2Pres`, run from the state `(c, s?)`, with the stored state removed from
its result. The two sides are the same program, for every stored state `s?`, also `none`,
and every `φ'`. -/
theorem anonPRedSimPresentImpl_run_sim (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ} (H : G) (pp : Params G n)
    (m : Fin n → F) (s? : Option (Code G)) (φ' : Policy F n) (c : HS.Cache) :
    (simulateQ (zkProveSim HS (rpNIZKP HS gen H (πp n)) (rpDecRel HS gen H (πp n))
          (rpSimToZK HS gen H (πp n) (simP n)) (secParam := secParam) H +
        ((riuSimulationOracleP HS gen πiu πp n H
          (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
          zkROImpl HS))
        (anonPRedSimPresentImpl HS gen πiu πis πp simIu H (secParam := secParam) H pp m s?
          (.present φ'))).run c =
      (fun x => (x.1, x.2.1)) <$>
        (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp) (secParam := secParam)
          (n := n) H m (h2Pres HS gen πp simP H pp m) (.present φ')).run (c, s?) := by
  rcases s? with _ | σ
  · simp only [anonPRedSimPresentImpl, anonPresentImpl, StateT.run_mk, simulateQ_pure,
      StateT.run_pure, map_pure]
  have hholds : (μCMZCredentialSyntax F HS gen πiu πis πp).holds (secParam := secParam)
      (n := n) H φ' m = φ' m := rfl
  simp only [anonPRedSimPresentImpl, anonPresentImpl, StateT.run_mk, hholds]
  by_cases hφ : φ' m = true
  · simp only [if_pos hφ]
    change _ = (fun x => (x.1, x.2.1)) <$>
      ((h2Pres HS gen πp simP H pp m σ φ').run c >>= fun d => pure (some d.1, d.2, some σ))
    rw [simulateQ_bind, QueryImpl.simulateQ_liftM_eq_of_query
        (zkProveSim HS (rpNIZKP HS gen H (πp n)) (rpDecRel HS gen H (πp n))
            (rpSimToZK HS gen H (πp n) (simP n)) (secParam := secParam) H +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
        (unifFwdImpl HS.spec) (fun _ => by rfl),
      StateT.run_bind, unifFwdImpl.simulateQ_run, bind_map_left]
    rw [h2Pres, StateT.run_bind, StateT.run_monadLift, monadLift_self]
    simp only [bind_assoc, pure_bind, map_bind]
    refine bind_congr fun x => ?_
    rcases x with ⟨r, r', rs⟩
    dsimp only [credPresentElems]
    have hrel : (rpNIZKP HS gen H (πp n)).relation (secParam := secParam) H
        (r • σ.1, pp.2.2, (fun i => m i • (r • σ.1) + rs i • gen),
          (∑ i, rs i • pp.2.2 i) - r' • H, φ') (r', rs, m) :=
      rpRel_present gen H pp m σ φ' hφ r r' rs
    simp only [simulateQ_bind, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
      map_pure]
    erw [simulateQ_spec_query]
    simp only [QueryImpl.add_apply_inl, zkProveSim, if_pos hrel]
    erw [StateT.run_map, bind_map_left]
    simp only [simulateQ_pure, StateT.run_pure]
    rfl
  · simp only [if_neg hφ, simulateQ_pure, StateT.run_pure, map_pure]

/-- Every distinguisher under the handler of `anonPRedSim`. Fix a `Prove` handler
`proveImpl` of the zero-knowledge game of `ZKP_cmz.p` at the crs `H`, a presentation
procedure `pres` and a stored state `s?`, also `none`. Suppose that, for every `φ'` and every
table `c`, one `Present` query on `.present φ'` to `anonPRedSimPresentImpl` at `s?`, run under
`proveImpl`, the simulation oracle `riuSimulationOracleP` and the random oracle from `c`, is
the `Present` oracle `anonPresentImpl` with `pres` run from `(c, s?)`, with the stored state
removed from its result. Then every distinguisher `oa`, run under `anonPRedSimPresentImpl` at
`s?` and the forwarded random oracle, and that under the same handlers from the table `c`, is
`oa` run under the handlers of `anonGameRun` with `pres` from the state `(c, s?)`. The two
sides are the same program. -/
theorem simulateQ_anonPRedSimPresentImpl_run' (simIu : ∀ n, RiuSimulator HS (πiu n))
    {secParam n : ℕ} (H : G)
    (proveImpl : QueryImpl (ZKProveSpec HS (rpNIZKP HS gen H (πp n)) (secParam := secParam) H)
      (StateT HS.Cache ProbComp))
    (pres : Code G → Policy F n → StateT HS.Cache ProbComp (G × G × (Fin n → G) × (πp n).Proof))
    (pp : Params G n) (m : Fin n → F) (s? : Option (Code G))
    (hpres : ∀ (φ' : Policy F n) (c : HS.Cache),
      (simulateQ (proveImpl +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
          (anonPRedSimPresentImpl HS gen πiu πis πp simIu H (secParam := secParam) H pp m s?
            (.present φ'))).run c =
        (fun x => (x.1, x.2.1)) <$>
          (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
            (secParam := secParam) (n := n) H m pres (.present φ')).run (c, s?))
    {α : Type}
    (oa : OracleComp (AnonDistSpec HS (μCMZCredentialSyntax F HS gen πiu πis πp)
      (secParam := secParam) (n := n) H) α) (c : HS.Cache) :
    (simulateQ (proveImpl +
        ((riuSimulationOracleP HS gen πiu πp n H
          (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
          zkROImpl HS))
        (simulateQ (anonPRedSimPresentImpl HS gen πiu πis πp simIu H (secParam := secParam) H
            pp m s? +
          QueryImpl.ofLift (ZKRO HS) (OracleComp (ZKSimSpec HS (rpNIZKP HS gen H (πp n))
            (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
            (secParam := secParam) H)))
          oa)).run' c =
      (simulateQ (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
            (secParam := secParam) (n := n) H m pres +
          anonROImpl HS (Code G)) oa).run' (c, s?) := by
  have hq : ∀ q : (ZKRO HS).Domain,
      simulateQ (proveImpl +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
        (QueryImpl.ofLift (ZKRO HS) (OracleComp (ZKSimSpec HS (rpNIZKP HS gen H (πp n))
          (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
          (secParam := secParam) H)) q) = zkROImpl HS q := fun q => by
    rw [QueryImpl.ofLift_apply]
    erw [simulateQ_spec_query]
    rfl
  rw [← QueryImpl.simulateQ_compose,
    OracleComp.simulateQ_run'_eq_of_snd_invariant _ s?
      (fun t c' => handler_snd_invariant HS (μCMZCredentialSyntax F HS gen πiu πis πp)
        (secParam := secParam) (n := n) H m pres t c' s?)]
  congr 2
  funext t
  refine StateT.ext fun c' => ?_
  rcases t with q | q
  · cases q with
    | present φ' => exact hpres φ' c'
  · change (simulateQ (proveImpl +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
        (QueryImpl.ofLift (ZKRO HS) (OracleComp (ZKSimSpec HS (rpNIZKP HS gen H (πp n))
          (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
          (secParam := secParam) H)) q)).run c' =
      Prod.map id Prod.fst <$> ((zkROImpl HS q).run c' >>= fun p => pure (p.1, p.2, s?))
    rw [hq q, map_bind]
    simp only [map_pure]
    exact (bind_pure _).symm

/-- The game of `anonPRedSim` with any `Prove` handler. Run `zkSimRun` with the simulation
oracle `riuSimulationOracleP`, the adversary `anonPRedSim` and a `Prove` handler `proveImpl`.
Suppose that, at every stored state, one `Present` query to `anonPRedSimPresentImpl` under
`proveImpl` at the crs `H`, the simulation oracle and the random oracle is the `Present` oracle
`anonPresentImpl` with the presentation `pres`, with the stored state removed. Then the game
is `anonGameRun` from the empty table with the first move `h1Usr₁`, the second move
`realUsr₂` and the presentation `pres`. The two sides are the same program. -/
private theorem zkSimRun_anonPRedSim (simIu : ∀ n, RiuSimulator HS (πiu n)) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    (proveImpl : {secParam : ℕ} → (crs : (rpNIZKP HS gen H (πp n)).Crs secParam) →
      QueryImpl (ZKProveSpec HS (rpNIZKP HS gen H (πp n)) crs) (StateT HS.Cache ProbComp))
    (pres : Code G → Policy F n → StateT HS.Cache ProbComp (G × G × (Fin n → G) × (πp n).Proof))
    (hpres : ∀ (s? : Option (Code G)) (φ' : Policy F n) (c : HS.Cache),
      (simulateQ (proveImpl (secParam := secParam) H +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
          (anonPRedSimPresentImpl HS gen πiu πis πp simIu H (secParam := secParam) H pp m s?
            (.present φ'))).run c =
        (fun x => (x.1, x.2.1)) <$>
          (anonPresentImpl HS (μCMZCredentialSyntax F HS gen πiu πis πp)
            (secParam := secParam) (n := n) H m pres (.present φ')).run (c, s?)) :
    zkSimRun (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
        (anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D) proveImpl secParam =
      anonGameRun HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D (secParam := secParam)
        (n := n) H sk pp m φ (h1Usr₁ HS gen πiu simIu H pp m φ) (realUsr₂ HS πis H) pres ∅ := by
  have hsetup : (simulateQ (zkROImpl HS) ((rpNIZKP HS gen H (πp n)).setup secParam)).run ∅ =
      (pure (H, ∅) : ProbComp ((rpNIZKP HS gen H (πp n)).Crs secParam × HS.Cache)) :=
    rfl
  have hq : ∀ t : (ZKRO HS).Domain,
      simulateQ (proveImpl (secParam := secParam) H +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
        (liftM (liftM ((ZKRO HS).query t) : OracleComp (ZKRO HS) ((ZKRO HS).Range t)) :
          OracleComp (ZKSimSpec HS (rpNIZKP HS gen H (πp n))
            (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
            (secParam := secParam) H) ((ZKRO HS).Range t)) = zkROImpl HS t := fun t => by
    erw [simulateQ_spec_query]
    rfl
  have hlift : ∀ {α : Type} (oa : OracleComp (ZKRO HS) α),
      simulateQ (proveImpl (secParam := secParam) H +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
        (liftM oa : OracleComp (ZKSimSpec HS (rpNIZKP HS gen H (πp n))
            (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
            (secParam := secParam) H) α) = simulateQ (zkROImpl HS) oa :=
    fun oa => QueryImpl.simulateQ_liftM_eq_of_query _ _ hq oa
  rw [zkSimRun, hsetup, pure_bind]
  simp only [anonPRedSim, anonGameRun, anonIssuance, runRO, StateT.run'_eq, simulateQ_bind,
    StateT.run_bind, hlift, map_bind, bind_assoc]
  refine bind_congr fun p => ?_
  rcases p with ⟨pre, c₁⟩
  dsimp only [μCMZCredentialSyntax]
  simp only [h1Usr₁, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
    pure_bind,
    QueryImpl.simulateQ_liftM_eq_of_query
      (proveImpl (secParam := secParam) H +
          ((riuSimulationOracleP HS gen πiu πp n H
            (riuSimToZK HS gen H (πiu n) (simIu n))).impl (secParam := secParam) H +
            zkROImpl HS))
      (unifFwdImpl HS.spec) (fun _ => by rfl),
    unifFwdImpl.simulateQ_run, bind_map_left]
  refine bind_congr fun s => ?_
  erw [simulateQ_spec_query]
  simp only [StateT.run_pure, pure_bind]
  refine bind_congr fun q => ?_
  rcases q with ⟨π, c₂⟩
  refine bind_congr fun r => ?_
  rcases r with ⟨⟨_ | σ', stA⟩, c₃⟩
  · simp only [pure_bind]
    have h := simulateQ_anonPRedSimPresentImpl_run' HS gen πiu πis πp simIu H
      (proveImpl (secParam := secParam) H) pres pp m none (hpres none) (D.run H stA) c₃
    rw [StateT.run'_eq, StateT.run'_eq] at h
    exact h
  · simp only [realUsr₂, simulateQ_bind, StateT.run_bind, hlift, map_bind, bind_assoc,
      pure_bind]
    refine bind_congr fun y => ?_
    have h := simulateQ_anonPRedSimPresentImpl_run' HS gen πiu πis πp simIu H
      (proveImpl (secParam := secParam) H) pres pp m y.1 (hpres y.1) (D.run H stA) y.2
    rw [StateT.run'_eq, StateT.run'_eq] at h
    exact h

/-- **The real world of `anonPRedSim` is H1** (O24 §5.4, p. 41). At the crs `H`, for every
simulator `simIu`, every issuer, every distinguisher, every attribute vector `m` and every
predicate `φ`, the real world of the zero-knowledge game of `ZKP_cmz.p` with the simulation
oracle `riuSimulationOracleP`, which is `zkSimRun` with the real prover `zkProveReal`, played
by `anonPRedSim`, is the hybrid `hybridH1`. The two sides are the same program. -/
theorem zkSimRun_real_anonPRedSim (simIu : ∀ n, RiuSimulator HS (πiu n)) {secParam n : ℕ}
    (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    zkSimRun (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
        (anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D)
        (fun crs => zkProveReal HS (rpNIZKP HS gen H (πp n)) (rpDecRel HS gen H (πp n)) crs)
        secParam =
      hybridH1 HS gen πiu πis πp simIu (secParam := secParam) H sk pp m φ issuer D :=
  zkSimRun_anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D _ _
    (fun s? φ' c => anonPRedSimPresentImpl_run_real HS gen πiu πis πp simIu H pp m s? φ' c)

/-- **The simulated world of `anonPRedSim` is H2** (O24 §5.4, p. 41). At the crs `H`, for
every pair of simulators `simIu` and `simP`, every issuer, every distinguisher, every attribute
vector `m` and every predicate `φ`, the simulated world of the zero-knowledge game of
`ZKP_cmz.p` with the simulation oracle `riuSimulationOracleP`, which is `zkSimRun` with
`zkProveSim` and the simulator `simP n`, played by `anonPRedSim`, is the hybrid `hybridH2`.
The two sides are the same program. -/
theorem zkSimRun_sim_anonPRedSim (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ} (H : G) (sk : Key F n)
    (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    zkSimRun (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
        (anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D)
        (fun crs => zkProveSim HS (rpNIZKP HS gen H (πp n)) (rpDecRel HS gen H (πp n))
          (rpSimToZK HS gen H (πp n) (simP n)) crs)
        secParam =
      hybridH2 HS gen πiu πis πp simIu simP (secParam := secParam) H sk pp m φ issuer D :=
  zkSimRun_anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D _ _
    (fun s? φ' c => anonPRedSimPresentImpl_run_sim HS gen πiu πis πp simIu simP H pp m s? φ' c)

/-- **The step from H1 to H2 of Theorem 5.8** (O24 §5.4, p. 41). Fix the credential crs `H`,
a pair of simulators `simIu` and `simP`, an issuer, a distinguisher, an attribute vector `m`,
a predicate `φ`, and regions `Piu` and `Pp` such that, at the crs `H`, the simulator `simIu n`
of `ZKP_cmz.iu` is confined to `Piu` (`hiuSim`), the prover of `ZKP_cmz.p` (`hpProve`) and its
simulator `simP n` (`hpSim`) are confined to `Pp`, and the two regions are disjoint (`hiu_p`).
Then the distinguishing advantage between the hybrids `hybridH1` and `hybridH2` equals the
zero-knowledge advantage `ZKAdv` of `D′ = (anonPRedSim …).toZKIn Piu` against `ZKP_cmz.p`
with the simulator `simP n`. Each of the two advantages is the absolute difference of the
probabilities that its two games output `true`. Nothing is asked at a crs other than `H`:
the setup of `ZKP_cmz.p` returns `H` only. -/
theorem advantage_H1_H2 (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ} (H : G) (sk : Key F n)
    (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    (Piu Pp : Region HS)
    (hiuSim : ∀ x : RiuStmt G F n, Piu.Confined (simIu n H x))
    (hpProve : ∀ (x : RpStmt G F n) (w : RpWitness F n),
      Pp.Confined (simulateQ (zkROImpl HS) ((πp n).prove H x w)))
    (hpSim : ∀ x : RpStmt G F n, Pp.Confined (simP n H x))
    (hiu_p : Piu.Disjoint Pp) :
    ProbComp.boolDistAdvantage
        (hybridH1 HS gen πiu πis πp simIu (secParam := secParam) H sk pp m φ issuer D)
        (hybridH2 HS gen πiu πis πp simIu simP (secParam := secParam) H sk pp m φ issuer D) =
      ZKAdv HS (rpNIZKP HS gen H (πp n)) (rpDecRel HS gen H (πp n))
          ((anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D).toZKIn Piu)
          (rpSimToZK HS gen H (πp n) (simP n)) secParam := by
  -- the setup of `ZKP_cmz.p` returns the crs `H` only
  have hcrs : ∀ crs ∈ support ((simulateQ (zkROImpl HS)
      ((rpNIZKP HS gen H (πp n)).setup secParam)).run' ∅), crs = H := by
    intro crs h
    simpa [rpNIZKP, ProofSystemFor.toNIZKPSyntax] using h
  rw [← zkSimAdv_eq_zkAdv_of_confined _ _ _ _ secParam hiu_p
      (by simpa using Region.confined_pure Pp H)
      (fun crs h q => by have e := (hcrs crs h).symm; subst e; exact hiuSim q)
      (fun crs h x w => by have e := (hcrs crs h).symm; subst e; exact hpProve x w)
      (fun crs h x => by have e := (hcrs crs h).symm; subst e; exact hpSim x),
    ZKSimAdv,
    zkSimRun_real_anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D,
    zkSimRun_sim_anonPRedSim HS gen πiu πis πp simIu simP H sk pp m φ issuer D]

/-- The setup of `ZKP_cmz.p`, run against the random oracle from the empty table, returns the
crs `H` and the empty table. So `zkSimRun` plays `anonPRedSim` at the crs `H` of the anonymity
game. -/
example {secParam n : ℕ} (H : G) :
    (simulateQ (zkROImpl HS) ((rpNIZKP HS gen H (πp n)).setup secParam)).run ∅ =
      (pure (H, ∅) : ProbComp ((rpNIZKP HS gen H (πp n)).Crs secParam × HS.Cache)) :=
  rfl

/-- At the crs `H`, the simulation oracle `riuSimulationOracleP` that `anonPRedSim` queries
answers a statement `x` with `simIu n H x`, the call that `h1Usr₁` makes. -/
example (simIu : ∀ n, RiuSimulator HS (πiu n)) {secParam n : ℕ} (H : G)
    (x : RiuStmt G F n) :
    (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n))).impl
      (secParam := secParam) H x = simIu n H x :=
  rfl

/-- The guard of the `Prove` oracle of `ZKP_cmz.p` is `rpRel`, the relation of
`rpRel_present`. -/
example {secParam n : ℕ} (H : G) (x : RpStmt G F n) (w : RpWitness F n) :
    (rpNIZKP HS gen H (πp n)).relation (secParam := secParam) H x w = (rpRel gen H x w = true) :=
  rfl

/-- In the simulated world, the `Prove` oracle of `ZKP_cmz.p` answers a statement `x` with
`simP n H x`, the call that `h2Pres` makes. -/
example (simP : ∀ n, RpSimulator HS (πp n)) {secParam n : ℕ} (H : G) (x : RpStmt G F n) :
    rpSimToZK HS gen H (πp n) (simP n) (secParam := secParam) H x = simP n H x :=
  rfl

end KVAC.Schemes.MicroCMZ
