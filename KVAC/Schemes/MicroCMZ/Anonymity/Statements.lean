/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Christiano Braga
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Reductions
import KVAC.Schemes.MicroCMZ.Anonymity.HybridIu
import KVAC.Schemes.MicroCMZ.Anonymity.HybridP
import KVAC.Schemes.MicroCMZ.Anonymity.HybridIs
import KVAC.Schemes.MicroCMZ.Anonymity.Perfect

/-!
# Theorem 5.8 for μCMZ (O24 §5.4)

The file holds the statement of O24 Theorem 5.8, with the reductions of
`Anonymity/Reductions.lean` in its bound. The simulator, the proof systems and
the departures from the printed text are in `Anonymity.lean`.

- `μCMZProofSystems.SeparatedAt`. The confinement and disjointness hypotheses that
  the proof uses, at the credential crs `H`. The records of the proof systems and of
  the instance, and the advantages of the statement, are in `Anonymity.lean`.
- `μCMZ_anonymity`. The theorem.
- `μCMZRegionsAt` and `μCMZ_anonymity_of_regionsAt`. Hypothesis 3 of the
  corrected statement of Theorem 5.8 (issue #274, 14 Dec 2026) at the credential
  crs `H`, in the form of `Region.Confined`: a condition on what each algorithm
  returns and leaves in the table, not on which points it reads. The second is
  the theorem under it.
-/

namespace KVAC.Schemes.MicroCMZ

open KVAC.Core KVAC.Framework

set_option autoImplicit false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable {gen : G} (hgen : gen ≠ 0)

-- every theorem of this file takes `hgen`
include hgen

/-! ## The hypothesis of the statement

Theorem 5.8 speaks of three things, and each has a record: the proof systems with
their simulators and extractor (`μCMZProofSystems`) and the instance at which the
advantage is taken (`μCMZInstance`), both in `Anonymity.lean` with the advantages of
the statement, and the condition of Remark 5.9 (`μCMZProofSystems.SeparatedAt`). The
issuer adversary `A` and the distinguisher `D` stay separate arguments, as in
Definition 4.4. -/

/-- The part of the condition of Remark 5.9 that the proof of Theorem 5.8 uses, at
the credential crs `H` and for `n` attributes: each algorithm that hybrids H2 and
H3 run beside another proof system is confined to the region of its own system,
and `Piu` is disjoint from `Pis` and from `Pp`. Departure 4 of `Anonymity.lean`
says why each field is needed and why nothing else is asked. The fields have the
names that they have in `μCMZRegionsAt`, which asks more. -/
structure μCMZProofSystems.SeparatedAt {HS : HashSpec}
    (Z : μCMZProofSystems HS G F) (n : ℕ) (H : G) (Piu Pis Pp : Region HS) : Prop where
  /-- The regions of `ZKP_cmz.iu` and `ZKP_cmz.is` are disjoint. -/
  iu_is : Piu.Disjoint Pis
  /-- The regions of `ZKP_cmz.iu` and `ZKP_cmz.p` are disjoint. -/
  iu_p : Piu.Disjoint Pp
  /-- The simulator of `ZKP_cmz.iu` is confined to `Piu`. -/
  iu_sim : ∀ x : RiuStmt G F n, Piu.Confined (Z.simIu n H x)
  /-- The verifier of `ZKP_cmz.is` is confined to `Pis`. -/
  is_verify : ∀ (x : RisStmt G) (π : Z.is.Proof),
    Pis.Confined (simulateQ (zkROImpl HS) (Z.is.verify H x π))
  /-- The extractor of `ZKP_cmz.is` is the same computation on a table as on its restriction
  to `Pis`. -/
  is_ext : ∀ (x : RisStmt G) (π : Z.is.Proof) (c : HS.Cache),
    Z.extIs H x π c = Z.extIs H x π (Pis.restrict c)
  /-- The prover of `ZKP_cmz.p` is confined to `Pp`. -/
  p_prove : ∀ (x : RpStmt G F n) (w : RpWitness F n),
    Pp.Confined (simulateQ (zkROImpl HS) ((Z.p n).prove H x w))
  /-- The simulator of `ZKP_cmz.p` is confined to `Pp`. -/
  p_sim : ∀ x : RpStmt G F n, Pp.Confined (Z.simP n H x)

/-! ## Theorem 5.8

The bound is the printed one, with `Adv^ksnd` as printed. The hypotheses are
departures 4 to 7 of the module docstring of `Anonymity.lean`. Item A2.7 of
`docs/findings/FINDINGS_AND_LESSONS.md` records the subscript `ZKP_cmz.iu`
printed in the bound of H2, which simulates `π_p`. Item A4.1 records the
`Adv^simex` of Theorem 1 (§1, p. 4) against the `Adv^ksnd` of Theorem 5.8. -/

/-- **O24 Theorem 5.8.** For `gen ≠ 0` and an instance `I`, that is `H ≠ 0`,
`(sk, pp) ∈ [K(H)]` and `φ(m) = 1`, the anonymity advantage of μCMZ from the empty
random-oracle table with respect to `μCMZAnonSimulator` is at most the zero-knowledge advantages of
`ZKP_cmz.iu` and `ZKP_cmz.p` plus the knowledge-soundness advantage of
`ZKP_cmz.is`, for the reductions `anonIuRed`, `anonPRedSim` through
`ZKSimAdversary.toZKIn Piu`, and `anonIsRedSim` through
`KSNDSimAdversary.toKSNDIn Piu`. The last two answer the random-oracle queries in
the region `Piu` from a table of their own and forward every other query to their
game. With confinement asked at every crs these are `toZK` and `toKSND` with the
records `dsP` and `dsIs` (`ZKSimAdversary.toZK_eq_toZKIn`).

The hypothesis `hsep` is the part of hypothesis 3 of the corrected
statement (issue #274, 14 Dec 2026) that hybrids H2 and H3 use, each asked at the
credential crs `H` only: the simulator of `ZKP_cmz.iu` in `Piu`, the verifier of
`ZKP_cmz.is` and the extractor `extIs` in `Pis`, the prover and the simulator of
`ZKP_cmz.p` in `Pp`, and `Piu` disjoint from `Pis` and from `Pp`. The setup of
each proof system is `pure H`: it passes the credential crs `H` through, samples
no proof-system crs of its own and makes no oracle query (convention 4 of the
corrected statement); with `Γ` a parameter of this file, `H` is the only crs at
which the games of the bound run these algorithms.
`μCMZ_anonymity_of_regionsAt` states the theorem under hypothesis 3 of the
corrected statement in the form of `Region.Confined`: a condition on what each
algorithm returns and leaves in the table, not on which points it reads. The
printed theorem has no such hypothesis and is stated for any proof system for
`R ⊇ R_cmz`, while its proof needs a condition of the kind that Remark 5.9
describes, in the direction of H2 and H3. Remark 5.9 discusses the opposite
direction: extracting from `π_iu` after simulated `π_is`, as in the proof of
Theorem 5.10, and names two ways to rule out that a simulated proof of one
relation is reused as a proof of another: simulation extractability, or separate
setup strings or random oracles per proof type; hypothesis 3 of the corrected
statement is the second. The Remark asserts, without proof, that knowledge
soundness suffices for Schnorr proofs. Departure 4 of the module docstring of
`Anonymity.lean` says why the hypotheses are needed and why the statement asks
nothing of the system `ZKP_cmz.iu`, of the prover of `ZKP_cmz.is`, of the
verifier of `ZKP_cmz.p`, or of `Pis` against `Pp`. The three advantages are taken
at the crs `H` of the game, for `R_cmz.iu`, `R_cmz.p` and `R_cmz.is` exactly, and
the knowledge-soundness advantage is that of the extractor `extIs` that the
simulator runs (departures 5, 4 and 1). -/
theorem μCMZ_anonymity {HS : HashSpec} (Z : μCMZProofSystems HS G F)
    {secParam n : ℕ} (I : μCMZInstance F gen n) (issuer : AnonIssuer HS (Z.credential gen))
    (D : AnonDistinguisher HS (Z.credential gen) issuer.StA)
    {Piu Pis Pp : Region HS} (hsep : Z.SeparatedAt n I.H Piu Pis Pp) :
    Z.anonAdv I issuer D secParam ≤
      riuZKAdv (anonIuRed HS gen Z.iu Z.is Z.p I.H I.sk I.pp I.m I.φ issuer D)
          (Z.simIu n) secParam
      + rpZKAdv ((anonPRedSim HS gen Z.iu Z.is Z.p Z.simIu I.H I.sk I.pp I.m I.φ
          issuer D).toZKIn Piu) (Z.simP n) secParam
      + (risKSNDAdv ((anonIsRedSim HS gen Z.iu Z.is Z.p Z.simIu I.H I.sk I.pp I.m I.φ
          issuer).toKSNDIn Piu) Z.extIs secParam).toReal := by
  have h0 := advantage_H0_H1 HS gen Z.iu Z.is Z.p Z.simIu (secParam := secParam) I.H I.sk I.pp
    I.m I.φ I.hφ issuer D
  have h1 := advantage_H1_H2 HS gen Z.iu Z.is Z.p Z.simIu Z.simP (secParam := secParam) I.H I.sk
    I.pp I.m I.φ issuer D Piu Pp hsep.iu_sim hsep.p_prove hsep.p_sim hsep.iu_p
  have h2 := advantage_H2_H3 HS gen Z.iu Z.is Z.p Z.simIu Z.simP Z.extIs (secParam := secParam)
    I.H I.sk I.pp I.m I.φ issuer D Piu Pis hsep.iu_sim hsep.is_verify hsep.is_ext hsep.iu_is
  have h3 := hybridH3_eq_anonGameSim HS gen Z.iu Z.is Z.p Z.simIu Z.simP Z.extIs
    (secParam := secParam) I.H I.sk I.pp I.m I.φ issuer D hgen I.hH I.hkeys
  refine (ProbComp.boolDistAdvantage_triangle _ _ _).trans (add_le_add
    ((ProbComp.boolDistAdvantage_triangle _ _ _).trans (add_le_add h0.le h1.le))
    (le_of_eq_of_le ?_ h2))
  unfold ProbComp.boolDistAdvantage
  simp only [probOutput_def, h3]

/-! ## Hypothesis 3 of the corrected statement

The corrected statement of Theorem 5.8 posted on issue #274 (14 Dec 2026) fixes
the credential crs `(Γ, H)` and assumes, as its hypothesis 3, that the three proof
systems share one programmable random oracle with three pairwise disjoint regions
of its domain, one per proof system, and that the prover, the verifier, the
simulator and the extractor of each proof system query, program or read the oracle
only in its own region. `μCMZRegionsAt` states hypothesis 3 of the corrected
statement at the credential crs `H` in the form of `Region.Confined`: a condition
on what each algorithm returns and leaves in the table, not on which points it
reads. `μCMZ_anonymity_of_regionsAt` derives Theorem 5.8 from it.

Hypothesis 3 asks more than `μCMZ_anonymity`: the prover and the verifier of
`ZKP_cmz.iu`, the prover of `ZKP_cmz.is`, the verifier of `ZKP_cmz.p`, and the
disjointness of `Pis` and `Pp`, which the proof does not use (departure 4 of
`Anonymity.lean`). It asks nothing of setup, which makes no oracle query there
(convention 4 of the corrected statement). `Confined` covers "program" for the
writes whose effect survives the call: it is an equation on the result and the
final cache (`Region.Confined`), not a record of each access, so a write outside
the region that the computation undoes before it returns is not excluded. -/

/-- Hypothesis 3 of the corrected statement of Theorem 5.8 (issue #274, 14 Dec 2026) at the
credential crs `H`, in the form of `Region.Confined`: a condition on what each algorithm
returns and leaves in the table, not on which points it reads. The regions `Piu`, `Pis` and
`Pp` are pairwise disjoint, and the prover, the verifier and the simulator of each proof
system, and the extractor of `ZKP_cmz.is`, are confined to its own region. The record extends
`μCMZProofSystems.SeparatedAt`, the part that the proof uses, with the other five fields.
`ZKP_cmz.is` has
no simulator and `ZKP_cmz.iu` and `ZKP_cmz.p` have no extractor here: hypothesis 1 of the
corrected statement names `Sim_iu`, `Sim_p` and `Ext_is` only. -/
structure μCMZRegionsAt {HS : HashSpec}
    (Z : μCMZProofSystems HS G F) (n : ℕ) (H : G) (Piu Pis Pp : Region HS) :
    Prop extends Z.SeparatedAt n H Piu Pis Pp where
  /-- The regions of `ZKP_cmz.is` and `ZKP_cmz.p` are disjoint. -/
  is_p : Pis.Disjoint Pp
  /-- The prover of `ZKP_cmz.iu` is confined to `Piu`. -/
  iu_prove : ∀ (x : RiuStmt G F n) (w : RiuWitness F n),
    Piu.Confined (simulateQ (zkROImpl HS) ((Z.iu n).prove H x w))
  /-- The verifier of `ZKP_cmz.iu` is confined to `Piu`. -/
  iu_verify : ∀ (x : RiuStmt G F n) (π : (Z.iu n).Proof),
    Piu.Confined (simulateQ (zkROImpl HS) ((Z.iu n).verify H x π))
  /-- The prover of `ZKP_cmz.is` is confined to `Pis`. -/
  is_prove : ∀ (x : RisStmt G) (w : RisWitness F),
    Pis.Confined (simulateQ (zkROImpl HS) (Z.is.prove H x w))
  /-- The verifier of `ZKP_cmz.p` is confined to `Pp`. -/
  p_verify : ∀ (x : RpStmt G F n) (π : (Z.p n).Proof),
    Pp.Confined (simulateQ (zkROImpl HS) ((Z.p n).verify H x π))

/-- **Theorem 5.8 under a weaker form of hypothesis 3** (issue #274, 14 Dec 2026).
At the credential crs `H`, `μCMZRegionsAt` retains pairwise disjointness and expresses
confinement through `Region.Confined`, a condition on the result and the final table.
The bound follows from `μCMZ_anonymity`, which uses seven of the twelve fields of
`μCMZRegionsAt` (five confinement fields and two disjointness fields). -/
theorem μCMZ_anonymity_of_regionsAt {HS : HashSpec} (Z : μCMZProofSystems HS G F)
    {secParam n : ℕ} (I : μCMZInstance F gen n) (issuer : AnonIssuer HS (Z.credential gen))
    (D : AnonDistinguisher HS (Z.credential gen) issuer.StA)
    {Piu Pis Pp : Region HS} (h3 : μCMZRegionsAt Z n I.H Piu Pis Pp) :
    Z.anonAdv I issuer D secParam ≤
      riuZKAdv (anonIuRed HS gen Z.iu Z.is Z.p I.H I.sk I.pp I.m I.φ issuer D)
          (Z.simIu n) secParam
      + rpZKAdv ((anonPRedSim HS gen Z.iu Z.is Z.p Z.simIu I.H I.sk I.pp I.m I.φ
          issuer D).toZKIn Piu) (Z.simP n) secParam
      + (risKSNDAdv ((anonIsRedSim HS gen Z.iu Z.is Z.p Z.simIu I.H I.sk I.pp I.m I.φ
          issuer).toKSNDIn Piu) Z.extIs secParam).toReal :=
  μCMZ_anonymity hgen Z I issuer D h3.toSeparatedAt

end KVAC.Schemes.MicroCMZ
