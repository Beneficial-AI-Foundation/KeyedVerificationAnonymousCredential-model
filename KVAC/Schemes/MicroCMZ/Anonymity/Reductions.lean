/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity

/-!
# The reductions of Theorem 5.8

The proof of Theorem 5.8 (O24 §5.4, p. 41) bounds the step between two
consecutive hybrids by the advantage of an adversary against one proof system.
`A′` tells real from simulated `π_iu` (H0 to H1), `D′` real from simulated `π_p`
(H1 to H2), and `A″` outputs the issuer's `π_is` in the knowledge-soundness game
of `ZKP_cmz.is` (H2 to H3). This file defines the three for μCMZ.

`anonIuRed` is `A′`. Hybrid H2 runs the simulator of `ZKP_cmz.iu` inside the
zero-knowledge game of `ZKP_cmz.p`, and hybrid H3 extracts from a `π_is` that
the issuer produced while holding it. `anonPRedSim` and `anonIsRedSim` play
those two games with that simulator as a simulation oracle, and the reductions
`ZKSimAdversary.toZKIn` and `KSNDSimAdversary.toKSNDIn` of
`Core/NIZKP/Composition`, at the region `Piu` of the simulator, make them `D′`
and `A″`. `riuSimulationOracleP` is the simulator as the simulation oracle with
respect to `ZKP_cmz.p`, the counterpart of `riuSimulationOracle` of
`Anonymity.lean`, which is the one with respect to `ZKP_cmz.is`.

`dsP` and `dsIs` assemble confinement at every crs into the domain-separation
records `ZKDomainSeparated` and `DomainSeparated` of `Core/NIZKP/Composition`.
`μCMZ_anonymity` does not use them: it asks confinement at the crs `H` only, and
`toZK` with a record is `toZKIn` at its simulation region
(`ZKSimAdversary.toZK_eq_toZKIn`, `KSNDSimAdversary.toKSND_eq_toKSNDIn`).

The game of a reduction hands it a crs, which is the `H` of the statement in
every run, since the setup of each of the three proof systems returns `H`. The
reductions run the issuer, the user's algorithms and the distinguisher at `H`,
forward their random-oracle queries to the game, and use the crs only as the
index of the oracles of the game. The `Present` oracle that `anonIuRed` and
`anonPRedSim` give the distinguisher is a definition of its own,
`anonIuRedPresentImpl` and `anonPRedSimPresentImpl`.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework ENNReal

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-- The simulator of `ZKP_cmz.iu` as the simulation oracle with respect to
`ZKP_cmz.p`, the oracle that `anonPRedSim`, the adversary of hybrid H2 (O24
§5.4, p. 41), queries inside the zero-knowledge game of `ZKP_cmz.p`. A query is a statement
`(C', X, φ)` of `R_cmz.iu` and its answer a simulated `π_iu`. The simulator is
the §3.3 object of `riuNIZKP` at the crs `H`, the one that the field `iu_sim` of
`μCMZProofSystems.SeparatedAt` confines at the crs `H` in `μCMZ_anonymity`. -/
def riuSimulationOracleP (n : ℕ) (H : G)
    (simIu : ZKSimulator HS (riuNIZKP HS gen H (πiu n))) :
    SimulationOracle HS (rpNIZKP HS gen H (πp n)) where
  Query := fun _ => RiuStmt G F n
  spec := fun _ _ => (πiu n).Proof
  impl := fun {secParam} H' x => simIu (secParam := secParam) H' x

/-- The domain separation of hybrid H3 (O24 §5.4, p. 41) for the simulation
oracle `riuSimulationOracle`, with confinement at every crs. The simulator of
`ZKP_cmz.iu` is confined to `Piu` (`hiuSim`), the setup and the verifier of
`ZKP_cmz.is` to `Pis` (the fields `setup_confined` and `verify_confined` of
`his`), the extractor of `ZKP_cmz.is` is confined to `Pis` (`hext`), and `Piu` is
disjoint from `Pis` (`hiu_is`). It is the record that `KSNDSimAdversary.toKSND`
and `ksndSimAdv_le_ksndAdv_of_domainSeparated` take. `μCMZ_anonymity` does not
use it: it asks the confinement at the crs `H` only, through
`ksndSimAdv_le_ksndAdv_of_confined`, and `A.toKSND (dsIs …)` is `A.toKSNDIn Piu`
(`KSNDSimAdversary.toKSND_eq_toKSNDIn`). -/
def dsIs (simIu : ∀ n, RiuSimulator HS (πiu n)) (extIs : RisExtractor HS πis) {n : ℕ} (H : G)
    (Piu Pis : Region HS)
    (hiuSim : ZKSimulatorConfinedTo (riuSimToZK HS gen H (πiu n) (simIu n)) Piu)
    (his : ConfinedSystem HS (risNIZKP HS gen H πis) Pis)
    (hext : TraceExtractor.ConfinedTo (risExtToTrace HS gen H πis extIs) Pis)
    (hiu_is : Piu.Disjoint Pis) :
    DomainSeparated HS (risNIZKP HS gen H πis)
      (riuSimulationOracle HS gen πiu πis n H (riuSimToZK HS gen H (πiu n) (simIu n)))
      (risExtToTrace HS gen H πis extIs) where
  simRegion := Piu
  region := Pis
  disjoint := hiu_is
  sim_confined := fun {secParam} crs q => hiuSim (secParam := secParam) crs q
  setup_confined := his.setup_confined
  verify_confined := his.verify_confined
  ext_confined := hext

/-- The domain separation of hybrid H2 (O24 §5.4, p. 41) for the simulation
oracle `riuSimulationOracleP`, with confinement at every crs. The simulator of
`ZKP_cmz.iu` is confined to `Piu` (`hiuSim`), the setup and the prover of
`ZKP_cmz.p` to `Pp` (the fields `setup_confined` and `prove_confined` of `hp`),
the simulator of `ZKP_cmz.p` to `Pp` as well (`hpSim`), and `Piu` is disjoint
from `Pp` (`hiu_p`). It is the record that `ZKSimAdversary.toZK` and
`zkSimAdv_eq_zkAdv_of_domainSeparated` take. `μCMZ_anonymity` does not use it:
it asks the confinement at the crs `H` only, through
`zkSimAdv_eq_zkAdv_of_confined`, and `A.toZK (dsP …)` is `A.toZKIn Piu`
(`ZKSimAdversary.toZK_eq_toZKIn`). -/
def dsP (simIu : ∀ n, RiuSimulator HS (πiu n)) (simP : ∀ n, RpSimulator HS (πp n)) {n : ℕ}
    (H : G) (Piu Pp : Region HS)
    (hiuSim : ZKSimulatorConfinedTo (riuSimToZK HS gen H (πiu n) (simIu n)) Piu)
    (hp : ConfinedSystem HS (rpNIZKP HS gen H (πp n)) Pp)
    (hpSim : ZKSimulatorConfinedTo (rpSimToZK HS gen H (πp n) (simP n)) Pp)
    (hiu_p : Piu.Disjoint Pp) :
    ZKDomainSeparated HS (rpNIZKP HS gen H (πp n))
      (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n)))
      (rpSimToZK HS gen H (πp n) (simP n)) where
  simRegion := Piu
  region := Pp
  disjoint := hiu_p
  sim_confined := fun {secParam} crs q => hiuSim (secParam := secParam) crs q
  setup_confined := hp.setup_confined
  prove_confined := hp.prove_confined
  zksim_confined := hpSim

/-- A fixed proof of `ZKP_cmz.is` at the crs `H`, the output of its prover on the
statement `(0, 0, 0, 0)` and the witness `(0, 0)` when every oracle query returns
a default value (`OracleComp.defaultResult`). A proof system has no designated
element of its proof type, so `anonIsRedSim` outputs this one when the issuer
gives no answer. On no reply this output can only add wins relative to halting, so
`Adv^ksnd` of `A″` cannot decrease and the H₂–H₃ bound still holds. -/
noncomputable def defaultRisProof (H : G) : πis.Proof :=
  letI : Inhabited HS.Rng := ⟨(SampleableType.selectElem (β := HS.Rng)).defaultResult⟩
  (πis.prove H (0, 0, 0, 0) (0, 0)).defaultResult

/-- The `Present` oracle of `anonIuRed`, at the stored credential `s?`. It answers
as `anonPresentImpl` does with the honest presentation `credPresentUsr` at `H`:
`none`, with no query, when `s?` is `none` or `φ' m = false`, and otherwise the
presentation, with its random-oracle queries forwarded to the zero-knowledge game
of `ZKP_cmz.iu`. The crs `crs` of that game indexes its oracles only. -/
noncomputable def anonIuRedPresentImpl {n : ℕ} (H : G) {secParam : ℕ}
    (crs : (riuNIZKP HS gen H (πiu n)).Crs secParam) (pp : Params G n) (m : Fin n → F)
    (s? : Option (Code G)) :
    QueryImpl (AnonPresentSpec (μCMZCredentialSyntax F HS gen πiu πis πp)
        (secParam := secParam) (n := n) H)
      (OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) crs))
  | .present φ' =>
    match s? with
    | none => pure none
    | some σ =>
      if φ' m then some <$> liftM (credPresentUsr HS gen H (πp n) pp m σ φ') else pure none

/-- The adversary `A′` of hybrid H1 of Theorem 5.8 (O24 §5.4, p. 41), in the
zero-knowledge game of `ZKP_cmz.iu`. It runs the issuance of the anonymity game
with `issuer` in the issuer's place. The issuer prepares. The user samples `s`
with `credIssueCoins`, forms `C' = Σᵢ mᵢ•Xᵢ + s•G`, asks the `Prove` oracle for
`π_iu` on the statement `(C', X, φ)` with the witness `(m, s)`, and sends
`(C', π_iu)`. On an answer `σ'` of the issuer it runs `credIssueUsr₂`. Then it
runs `D` on the issuer's state, with the `Present` oracle `anonIuRedPresentImpl`
and the random oracle forwarded, and returns the bit of `D`. It returns `false`
when `Prove` answers `none`, which cannot happen under `hφ`: the queried pair is
in `R_cmz.iu`. The issuer, the user's algorithms and `D` run at `H`, with their
random-oracle queries forwarded to the game, and the crs `crs` of the game
indexes the `Prove` query only. -/
noncomputable def anonIuRed {n : ℕ} (H : G) (sk : Key F n) (pp : Params G n) (m : Fin n → F)
    (φ : Policy F n) (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    ZKAdversary HS (riuNIZKP HS gen H (πiu n)) where
  run {secParam} crs := do
    let pre ← liftM (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m)
    let s ← liftM (credIssueCoins (F := F))
    let C' := credIssueCommit gen pp m s
    match ← query (spec := ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) crs)
        (.inl (.prove (C', pp.2.2, φ) (m, s))) with
    | none => pure false
    | some π =>
      let (σ'?, stA) ← liftM (issuer.respond (secParam := secParam) (n := n) H pre (C', π))
      let s? ← match σ'? with
        | none => pure none
        | some σ' => liftM (credIssueUsr₂ HS H πis (s, C', pp) σ')
      simulateQ (anonIuRedPresentImpl HS gen πiu πis πp H (secParam := secParam) crs pp m s? +
          QueryImpl.ofLift (ZKRO HS) (OracleComp (ZKAdvSpec HS (riuNIZKP HS gen H (πiu n)) crs)))
        (D.run (secParam := secParam) (n := n) H stA)

/-- The `Present` oracle of `anonPRedSim`, at the stored credential `s?`. It
answers `none`, with no query, when `s?` is `none` or `φ' m = false`. Otherwise
it samples `(r, r', r⃗)` with `credPresentCoins`, forms `U'`, `C_V`, `C⃗` and `Z`
at `H` with `credPresentElems`, as `credPresentUsr` does, asks the `Prove`
oracle of the zero-knowledge game of `ZKP_cmz.p` for `π_p` on the statement
`(U', X, C⃗, Z, φ')` with the witness `(r', r⃗, m)`, and answers
`(U', C_V, C⃗, π_p)`, or `none` when `Prove` answers `none`, which cannot happen:
the handler tests `φ' m` first and `credPresentElems` gives the two equations of
`R_cmz.p`, so the pair is in the relation. The crs `crs` of that game indexes its
oracles only. -/
noncomputable def anonPRedSimPresentImpl (simIu : ∀ n, RiuSimulator HS (πiu n)) {n : ℕ}
    (H : G) {secParam : ℕ} (crs : (rpNIZKP HS gen H (πp n)).Crs secParam) (pp : Params G n)
    (m : Fin n → F) (s? : Option (Code G)) :
    QueryImpl (AnonPresentSpec (μCMZCredentialSyntax F HS gen πiu πis πp)
        (secParam := secParam) (n := n) H)
      (OracleComp (ZKSimSpec HS (rpNIZKP HS gen H (πp n))
        (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n))) crs))
  | .present φ' =>
    match s? with
    | none => pure none
    | some σ =>
      if φ' m then do
        let (r, r', rs) ← liftM (credPresentCoins (F := F) n)
        let (U', CV, C, Z) := credPresentElems gen H pp m σ r r' rs
        match ← query (spec := ZKSimSpec HS (rpNIZKP HS gen H (πp n))
            (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n))) crs)
            (.inl (.prove (U', pp.2.2, C, Z, φ') (r', rs, m))) with
        | none => pure none
        | some π => pure (some (U', CV, C, π))
      else pure none

/-- The adversary of hybrid H2 of Theorem 5.8 (O24 §5.4, p. 41), in the
zero-knowledge game of `ZKP_cmz.p` with the simulation oracle
`riuSimulationOracleP`. `ZKSimAdversary.toZKIn` at the region `Piu` of the
simulator makes it correspond to the `D′` of the corrected proof (#274), with
every random-oracle query outside the simulation region forwarded. It runs the
issuance of `anonIuRed`, with `π_iu` the answer of the simulation oracle on the
statement `(C', X, φ)` in place of the `Prove` query.
Then it runs `D` on the issuer's state, with the `Present` oracle
`anonPRedSimPresentImpl` and the random oracle forwarded, and returns the bit of
`D`. The issuer, the user's algorithms and `D` run at `H`, with their
random-oracle queries forwarded to the game, and the crs `crs` of the game
indexes the queries to the simulation oracle and to `Prove` only. -/
noncomputable def anonPRedSim (simIu : ∀ n, RiuSimulator HS (πiu n)) {n : ℕ} (H : G)
    (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    ZKSimAdversary HS (rpNIZKP HS gen H (πp n))
      (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n))) where
  run {secParam} crs := do
    let pre ← liftM (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m)
    let s ← liftM (credIssueCoins (F := F))
    let C' := credIssueCommit gen pp m s
    let π ← query (spec := ZKSimSpec HS (rpNIZKP HS gen H (πp n))
      (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n))) crs)
      (.inr (.inl (C', pp.2.2, φ)))
    let (σ'?, stA) ← liftM (issuer.respond (secParam := secParam) (n := n) H pre (C', π))
    let s? ← match σ'? with
      | none => pure none
      | some σ' => liftM (credIssueUsr₂ HS H πis (s, C', pp) σ')
    simulateQ (anonPRedSimPresentImpl HS gen πiu πis πp simIu H (secParam := secParam) crs pp m s? +
        QueryImpl.ofLift (ZKRO HS) (OracleComp (ZKSimSpec HS (rpNIZKP HS gen H (πp n))
          (riuSimulationOracleP HS gen πiu πp n H (riuSimToZK HS gen H (πiu n) (simIu n))) crs)))
      (D.run (secParam := secParam) (n := n) H stA)

/-- The adversary of hybrid H3 of Theorem 5.8 (O24 §5.4, p. 41), in the
knowledge-soundness game of `ZKP_cmz.is` with the simulation oracle
`riuSimulationOracle`. `KSNDSimAdversary.toKSNDIn` at the region `Piu` of the
simulator makes it correspond to the `A″` of the corrected proof (#274), with the
region of `ZKP_cmz.p` forwarded instead of sampled locally. It runs the issuance
of `anonPRedSim` up to the issuer's answer. On an answer `(U', V', π_is)` it
outputs the statement `(X₀, C' + Xᵣ, U', V')` and `π_is`, also when `U' = 0`.
When the issuer gives no answer it outputs the statement `(0, 0, 0, 0)` and
`defaultRisProof`. It takes no distinguisher and runs no verifier, since the game
verifies its output. The issuer and the user's algorithms run at `H`, with their
random-oracle queries forwarded to the game, and the crs `crs` of the game
indexes the query to the simulation oracle only. -/
noncomputable def anonIsRedSim (simIu : ∀ n, RiuSimulator HS (πiu n)) {n : ℕ} (H : G)
    (sk : Key F n) (pp : Params G n) (m : Fin n → F) (φ : Policy F n)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) :
    KSNDSimAdversary HS (risNIZKP HS gen H πis)
      (riuSimulationOracle HS gen πiu πis n H (riuSimToZK HS gen H (πiu n) (simIu n))) where
  run {secParam} crs := do
    let pre ← liftM (issuer.prepare (secParam := secParam) (n := n) H sk pp φ m)
    let s ← liftM (credIssueCoins (F := F))
    let C' := credIssueCommit gen pp m s
    let π ← query (spec := KSNDSimSpec HS (risNIZKP HS gen H πis)
      (riuSimulationOracle HS gen πiu πis n H (riuSimToZK HS gen H (πiu n) (simIu n))) crs)
      (.inl (C', pp.2.2, φ))
    let (σ'?, _) ← liftM (issuer.respond (secParam := secParam) (n := n) H pre (C', π))
    match σ'? with
    | none => pure ((0, 0, 0, 0), defaultRisProof HS πis H)
    | some (U', V', π') => pure ((pp.1, C' + pp.2.1, U', V'), π')

end KVAC.Schemes.MicroCMZ
