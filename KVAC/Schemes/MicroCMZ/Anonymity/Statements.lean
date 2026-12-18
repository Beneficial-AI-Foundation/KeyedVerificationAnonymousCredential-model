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
-/

namespace KVAC.Schemes.MicroCMZ

open KVAC.Core KVAC.Framework

set_option autoImplicit false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-! ## Theorem 5.8

The bound is the printed one, with `Adv^ksnd` as printed. The hypotheses are
departures 4 to 7 of the module docstring of `Anonymity.lean`. Item A2.7 of
`docs/findings/FINDINGS_AND_LESSONS.md` records the subscript `ZKP_cmz.iu`
printed in the bound of H2, which simulates `π_p`. Item A4.1 of the same file
records the `Adv^simex` of Theorem 1 (§1, p. 4) against the `Adv^ksnd` of
Theorem 5.8. -/

/-- **O24 Theorem 5.8.** For `gen ≠ 0`, `H ≠ 0`, `(sk, pp) ∈ [K(H)]` and
`φ(m) = 1`, the anonymity advantage of μCMZ from the empty random-oracle table
with respect to `μCMZAnonSimulator` is at most the zero-knowledge advantages of
`ZKP_cmz.iu` and `ZKP_cmz.p` plus the knowledge-soundness advantage of
`ZKP_cmz.is`, for the reductions `anonIuRed`, `anonPRedSim` through
`ZKSimAdversary.toZK`, and `anonIsRedSim` through `KSNDSimAdversary.toKSND`.
The arguments `Piu` to `hiu_p` are the condition of Remark 5.9. The printed
theorem has no such hypothesis and is stated for any proof system for
`R ⊇ R_cmz`, while its proof relies on the Remark, which the paper verifies for
Schnorr proofs alone. The statement takes the condition as hypotheses because
the printed proof relies on Remark 5.9 in H₁→H₂ and H₂→H₃, while the printed
statement omits that condition, departure 4 of the module docstring of
`Anonymity.lean`. -/
theorem μCMZ_anonymity (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis)
    (hgen : gen ≠ 0) {secParam n : ℕ} (H : G) (hH : H ≠ 0) (sk : Key F n)
    (pp : Params G n) (hkeys : (sk, pp) ∈ support (keygen (F := F) (n := n) H gen))
    (m : Fin n → F) (φ : Policy F n) (hφ : φ m = true)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    (Piu Pis Pp : Region HS)
    (hiuSim : ZKSimulatorConfinedTo (riuSimToZK HS gen H (πiu n) (simIu n)) Piu)
    (his : ConfinedSystem HS (risNIZKP HS gen H πis) Pis)
    (hext : TraceExtractor.ConfinedTo (risExtToTrace HS gen H πis extIs) Pis)
    (hp : ConfinedSystem HS (rpNIZKP HS gen H (πp n)) Pp)
    (hpSim : ZKSimulatorConfinedTo (rpSimToZK HS gen H (πp n) (simP n)) Pp)
    (hiu_is : Piu.Disjoint Pis) (hiu_p : Piu.Disjoint Pp) :
    AnonAdv HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer D
        (μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs)
        (secParam := secParam) (n := n) H sk pp m φ ∅ ≤
      ZKAdv HS (riuNIZKP HS gen H (πiu n)) (riuDecRel HS gen H (πiu n))
          (anonIuRed HS gen πiu πis πp H sk pp m φ issuer D)
          (riuSimToZK HS gen H (πiu n) (simIu n)) secParam
      + ZKAdv HS (rpNIZKP HS gen H (πp n)) (rpDecRel HS gen H (πp n))
          ((anonPRedSim HS gen πiu πis πp simIu H sk pp m φ issuer D).toZK
            (dsP HS gen πiu πp simIu simP H Piu Pp hiuSim hp hpSim hiu_p))
          (rpSimToZK HS gen H (πp n) (simP n)) secParam
      + (KSNDAdv HS (risNIZKP HS gen H πis)
          (TraceExtractor.toKSND (risExtToTrace HS gen H πis extIs))
          ((anonIsRedSim HS gen πiu πis πp simIu H sk pp m φ issuer).toKSND
            (dsIs HS gen πiu πis simIu extIs H Piu Pis hiuSim his hext hiu_is))
          (risDecRel HS gen H πis) secParam).toReal := by
  have h0 := advantage_H0_H1 HS gen πiu πis πp simIu (secParam := secParam) H sk pp m φ hφ
    issuer D
  have h1 := advantage_H1_H2 HS gen πiu πis πp simIu simP (secParam := secParam) H sk pp m φ
    issuer D Piu Pp hiuSim hp hpSim hiu_p
  have h2 := advantage_H2_H3 HS gen πiu πis πp simIu simP extIs (secParam := secParam) H sk pp
    m φ issuer D Piu Pis hiuSim his hext hiu_is
  have h3 := hybridH3_eq_anonGameSim HS gen πiu πis πp simIu simP extIs (secParam := secParam)
    H sk pp m φ issuer D hgen hH hkeys
  rw [← h0, ← h1]
  refine (ProbComp.boolDistAdvantage_triangle _ _ _).trans
    (add_le_add (ProbComp.boolDistAdvantage_triangle _ _ _) (le_of_eq_of_le ?_ h2))
  unfold ProbComp.boolDistAdvantage
  simp only [probOutput_def, h3]

end KVAC.Schemes.MicroCMZ
