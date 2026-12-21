/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Asymptotic
import KVAC.Schemes.MicroCMZ.CredentialGames
import KVAC.Schemes.MicroCMZ.Anonymity.SetupSupport

/-!
# From the statements over the security parameter to `AnonymousPoly`

`AnonymousPoly` (Definition 4.4 with `n ≤ poly(λ)`) and the statements of Theorem 5.8 over the
security parameter (`μCMZ_anonymity_negligible`) use the same advantage `AnonAdv`, but their
types differ. `AnonymousPoly` has one hash specification and one credential syntax for all
security parameters, one issuer and one distinguisher whose methods take the security
parameter, a predicate `isPPT` on them, and instances `AnonInstance` that record the tables of
setup and key generation. The statements here have families of carriers, proof systems and
adversaries indexed by the security parameter, a supplied cost, and instances `InstAt` played
from the empty table. This file connects the two **for one fixed syntax**: the carriers `F`,
`G`, the hash specification `HS`, the generator and the proof systems do not depend on the
security parameter, and the families of the statements are the constant ones.

- `instAtOfAnon`: a framework instance of μCMZ is an `InstAt`. Setup and key generation of
  μCMZ are oracle-free (`liftM` of `ProbComp`), so they leave the table empty
  (`anonInstance_cache_eq_empty`), the crs is nonzero
  (`mem_support_μCMZBaseMACSyntax_setup`) and the keys are in the support of `keygen`.
- `anonInstance_adv_eq_anonGame`: the framework advantage at the instance is the advantage of
  `anonGame`, at the constant families, of the family that plays `(issuer, D)` at every
  security parameter (`diagAdv`) on the translated instances.
- `μCMZ_anonymous_slice`: from a conclusion of the form of `μCMZ_anonymity_negligible` for a
  class `P` of adversary families, and coverage (every `isPPT` pair gives a family of `P`),
  the inner part of `AnonymousPoly` at `n` with the simulator `μCMZAnonSimulator`.
- `μCMZ_anonymous_slice_of_negligible`: the slice from the hypotheses of
  `μCMZ_anonymity_negligible` at the constant families, with every family of instances, and
  coverage stated with the supplied cost of that theorem: every `isPPT` pair gives a family
  `diagAdv issuer D` whose cost is polynomially bounded and that keeps its budgets at every
  instance.
- `μCMZ_anonymousPoly_of_slices`: `AnonymousPoly` from such a slice at every polynomially
  bounded `n`, with `NonemptyMsg` proved.

**What is not proved.** Coverage, that every pair admitted by `isPPT` gives a family with a
polynomially bounded supplied cost that keeps its budgets, is a hypothesis: it is the source
coverage obligation of the efficiency classes, which needs a machine model (`Cost.lean`). The
slice takes `simIu`, `simP` and `extIs` without a security parameter, and translates only the
diagonal families, one issuer and one distinguisher played at every security parameter
(`diagAdv`). Both are choices of this bridge, not requirements of `AnonymousPoly`. The methods
and state types of a framework issuer, distinguisher or simulator take the security parameter,
so one record can play the `lam`-th member of a family at `lam`: for a simulator, set
`SimState := fun {lam n} crs => (s lam).SimState (secParam := lam) (n := n) crs` and each
method to that of `s lam`. Its framework advantage at `lam` is that of the `lam`-th record, by
`rfl`, so every family of pairs indexed by the security parameter, over one syntax, is one
pair of records. The hash specification is fixed across the security parameter, as in
`AnonymousPoly`, and so is the group, as in `μCMZCredentialSyntax` (issue #148); a family of
groups whose order grows with the security parameter is outside this bridge.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)
  (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n) (n : ℕ → ℕ)

/-- A framework instance of μCMZ at the attribute count `n secParam` as an `InstAt` of the
constant families. Setup and key generation of μCMZ are oracle-free, so the crs is a value of
`setup`, hence nonzero, and the keys are a value of `keygen` at it. -/
def instAtOfAnon {secParam : ℕ}
    (I : AnonInstance HS (μCMZCredentialSyntax F HS gen πiu πis πp) secParam (n secParam)) :
    InstAt (F := fun _ => F) (fun _ => gen) n secParam where
  H := I.crs
  hH := (mem_support_μCMZBaseMACSyntax_setup (F := F) gen I.crs).1
    ((mem_support_runRO_liftM_iff HS ∅ _ _ _).1 I.crs_mem).1
  sk := I.sk
  pp := I.pp
  hkeys := ((mem_support_runRO_liftM_iff HS _ _ _ _).1 I.keys_mem).1
  m := I.m
  φ := I.φ
  hφ := I.holds_φ

/-- The table of a framework instance of μCMZ is empty: setup and key generation make no
query. -/
theorem anonInstance_cache_eq_empty {secParam : ℕ}
    (I : AnonInstance HS (μCMZCredentialSyntax F HS gen πiu πis πp) secParam (n secParam)) :
    I.cache = ∅ :=
  ((mem_support_runRO_liftM_iff HS _ _ _ _).1 I.keys_mem).2.trans
    ((mem_support_runRO_liftM_iff HS ∅ _ _ _).1 I.crs_mem).2

/-- The adversary family that plays `(issuer, D)` at every security parameter, for the
constant families. -/
def diagAdv (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA) :
    ∀ lam, AdvAt (fun _ => HS) (fun _ => gen) (fun _ => πiu) (fun _ => πis) (fun _ => πp) lam :=
  fun _ => ⟨issuer, D⟩

/-- **The advantage at a framework instance.** At every security parameter, the framework
advantage of `(issuer, D)` at the instance `inst secParam` with `μCMZAnonSimulator` is the
advantage of `anonGame` of the constant families, for `diagAdv issuer D` on the translated
instances. -/
theorem anonInstance_adv_eq_anonGame
    (simIu : ∀ k, RiuSimulator HS (πiu k)) (simP : ∀ k, RpSimulator HS (πp k))
    (extIs : RisExtractor HS πis)
    (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
    (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA)
    (inst : ∀ secParam,
      AnonInstance HS (μCMZCredentialSyntax F HS gen πiu πis πp) secParam (n secParam))
    (secParam : ℕ) :
    (inst secParam).adv issuer D (μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs) =
      (anonGame (fun _ => HS) (fun _ => gen) n (fun _ => πiu) (fun _ => πis) (fun _ => πp)
        (fun _ => simIu) (fun _ => simP) (fun _ => extIs)).advantage
        (fun lam => ⟨instAtOfAnon HS gen πiu πis πp n (inst lam),
          diagAdv HS gen πiu πis πp issuer D lam⟩) secParam := by
  change ENNReal.ofReal (AnonAdv HS _ issuer D _ (inst secParam).crs (inst secParam).sk
      (inst secParam).pp (inst secParam).m (inst secParam).φ (inst secParam).cache) =
    ENNReal.ofReal (AnonAdv HS _ issuer D _ (inst secParam).crs (inst secParam).sk
      (inst secParam).pp (inst secParam).m (inst secParam).φ ∅)
  rw [anonInstance_cache_eq_empty HS gen πiu πis πp n (inst secParam)]

/-- **One slice of `AnonymousPoly` for μCMZ.** Fix the attribute count `n`, the simulators
`simIu`, `simP` and the extractor `extIs`, none depending on the security parameter. Let `P`
be a class of adversary families of the constant families. Suppose:
- (`hfam`) for every family `B` of `P` and every family of instances `inst`, the advantage of
  `anonGame` at `fun lam => ⟨inst lam, B lam⟩` is negligible, the conclusion of
  `μCMZ_anonymity_negligible` with the class of all families of instances, where `P B` is its
  hypotheses on `B`;
- (`hcov`) every pair `(issuer, D)` that `isPPT` admits gives the family `diagAdv issuer D` of
  `P`: coverage, assumed.

Then for every pair that `isPPT` admits and every family of framework instances at
`n secParam`, the advantage with `μCMZAnonSimulator` is negligible, the inner part of
`AnonymousPoly` at `n`. -/
theorem μCMZ_anonymous_slice
    (simIu : ∀ k, RiuSimulator HS (πiu k)) (simP : ∀ k, RpSimulator HS (πp k))
    (extIs : RisExtractor HS πis)
    (P : (∀ lam, AdvAt (fun _ => HS) (fun _ => gen) (fun _ => πiu) (fun _ => πis)
      (fun _ => πp) lam) → Prop)
    (hfam : ∀ B, P B → ∀ inst : ∀ lam, InstAt (F := fun _ => F) (fun _ => gen) n lam,
      negligible ((anonGame (fun _ => HS) (fun _ => gen) n (fun _ => πiu) (fun _ => πis)
        (fun _ => πp) (fun _ => simIu) (fun _ => simP) (fun _ => extIs)).advantage
          fun lam => ⟨inst lam, B lam⟩))
    (isPPT : (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) →
      AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA → Prop)
    (hcov : ∀ issuer D, isPPT issuer D → P (diagAdv HS gen πiu πis πp issuer D)) :
    ∀ (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
      (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA),
      isPPT issuer D →
      ∀ inst : (secParam : ℕ) →
        AnonInstance HS (μCMZCredentialSyntax F HS gen πiu πis πp) secParam (n secParam),
        negligible fun secParam =>
          (inst secParam).adv issuer D (μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs) := by
  intro issuer D hD inst
  have h := hfam _ (hcov issuer D hD) fun lam => instAtOfAnon HS gen πiu πis πp n (inst lam)
  refine negligible_of_le (fun secParam => le_of_eq ?_) h
  exact anonInstance_adv_eq_anonGame HS gen πiu πis πp n simIu simP extIs issuer D inst secParam

/-- **`AnonymousPoly` slice from Theorem 5.8 over the security parameter.** At the constant
families of one μCMZ syntax, the hypotheses of `μCMZ_anonymity_negligible` (except the class
of instances, which here is every family of instances) and coverage (`hcov`: every pair that
`isPPT` admits gives a family `diagAdv issuer D` whose supplied cost is polynomially bounded
and that keeps the budgets of its cost at every instance) give the inner part of
`AnonymousPoly` at `n` with the simulator `μCMZAnonSimulator`. Coverage is assumed: no
machine model relates `isPPT` to the supplied cost (`Cost.lean`). -/
theorem μCMZ_anonymous_slice_of_negligible
    (simIu : ∀ k, RiuSimulator HS (πiu k)) (simP : ∀ k, RpSimulator HS (πp k))
    (extIs : RisExtractor HS πis) (hgen : gen ≠ 0) (Piu Pis Pp : ℕ → Region HS)
    (hiuSim : ∀ lam (H : G), H ≠ 0 → ∀ x : RiuStmt G F (n lam),
      (Piu lam).Confined (simIu (n lam) H x))
    (hisVerify : ∀ lam (H : G), H ≠ 0 → ∀ (x : RisStmt G) (π : πis.Proof),
      (Pis lam).Confined (simulateQ (zkROImpl HS) (πis.verify H x π)))
    (hext : ∀ lam (H : G), H ≠ 0 → ∀ (x : RisStmt G) (π : πis.Proof) (c : HS.Cache),
      extIs H x π c = extIs H x π ((Pis lam).restrict c))
    (hpProve : ∀ lam (H : G), H ≠ 0 → ∀ (x : RpStmt G F (n lam)) (w : RpWitness F (n lam)),
      (Pp lam).Confined (simulateQ (zkROImpl HS) ((πp (n lam)).prove H x w)))
    (hpSim : ∀ lam (H : G), H ≠ 0 → ∀ x : RpStmt G F (n lam),
      (Pp lam).Confined (simP (n lam) H x))
    (hiu_is : ∀ lam, (Piu lam).Disjoint (Pis lam)) (hiu_p : ∀ lam, (Piu lam).Disjoint (Pp lam))
    (kp kv : ℕ → ℕ)
    (hkp_prove : ∀ lam H x w, IsQueryBoundP ((πp (n lam)).prove H x w) isHash (kp lam))
    (hkv_verify : ∀ lam H x π, IsQueryBoundP (πis.verify H x π) isHash (kv lam))
    (tProveP tVerifyIs tSimIu tProveIs tPred tRegion : ℕ → ℕ)
    (hn : PolyBounded n) (hkp : PolyBounded kp) (hkv : PolyBounded kv)
    (hProveP : PolyBounded tProveP) (hVerifyIs : PolyBounded tVerifyIs)
    (hSimIu : PolyBounded tSimIu) (hProveIs : PolyBounded tProveIs) (hPred : PolyBounded tPred)
    (hRegion : PolyBounded tRegion)
    (cost : (∀ lam, AdvAt (fun _ => HS) (fun _ => gen) (fun _ => πiu) (fun _ => πis)
      (fun _ => πp) lam) → ℕ → AnonCost)
    (timeIu : (∀ lam, IuAt (fun _ => HS) (fun _ => gen) n (fun _ => πiu) lam) → ℕ → ℕ)
    (timeP : (∀ lam, PAt (fun _ => HS) (fun _ => gen) n (fun _ => πp) lam) → ℕ → ℕ)
    (timeIs : (∀ lam, IsAt (fun _ => HS) (fun _ => gen) (fun _ => πis) lam) → ℕ → ℕ)
    (htIu : ∀ A, EffAnon (fun _ => HS) (fun _ => gen) n (fun _ => πiu) (fun _ => πis)
        (fun _ => πp) cost A → ∀ lam,
      timeIu (anonIuRedFam A) lam ≤
        anonIuRedTime n tVerifyIs tProveP tPred lam (cost (fun l => (A l).adv) lam))
    (htP : ∀ A, EffAnon (fun _ => HS) (fun _ => gen) n (fun _ => πiu) (fun _ => πis)
        (fun _ => πp) cost A → ∀ lam,
      timeP (anonPRedFam (fun _ => simIu) Piu A) lam ≤
        anonPRedTime n kv tVerifyIs tSimIu tPred tRegion lam (cost (fun l => (A l).adv) lam))
    (htIs : ∀ A, EffAnon (fun _ => HS) (fun _ => gen) n (fun _ => πiu) (fun _ => πis)
        (fun _ => πp) cost A → ∀ lam,
      timeIs (anonIsRedFam (fun _ => simIu) Piu A) lam ≤
        anonIsRedTime n tSimIu tProveIs tRegion lam (cost (fun l => (A l).adv) lam))
    (hzkIu : (zkIuGame (fun _ => HS) (fun _ => gen) n (fun _ => πiu) (fun _ => simIu)).secureAgainst
      (EffIu (fun _ => HS) (fun _ => gen) n (fun _ => πiu) timeIu))
    (hzkP : (zkPGame (fun _ => HS) (fun _ => gen) n (fun _ => πp) (fun _ => simP)).secureAgainst
      (EffP (fun _ => HS) (fun _ => gen) n (fun _ => πp) timeP))
    (hksndIs : (ksndIsGame (fun _ => HS) (fun _ => gen) (fun _ => πis)
      (fun _ => extIs)).secureAgainst
      (EffIs (fun _ => HS) (fun _ => gen) (fun _ => πis) timeIs))
    (isPPT : (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) →
      AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA → Prop)
    (hcov : ∀ issuer D, isPPT issuer D →
      SecurityGame.EfficientFor cost PolyBoundedCost (diagAdv HS gen πiu πis πp issuer D) ∧
        ∀ (inst : ∀ lam, InstAt (F := fun _ => F) (fun _ => gen) n lam) lam,
          (AnonAt.mk (inst lam) (diagAdv HS gen πiu πis πp issuer D lam)).ReachBudgeted
            (cost (diagAdv HS gen πiu πis πp issuer D) lam)) :
    ∀ (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
      (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA),
      isPPT issuer D →
      ∀ inst : (secParam : ℕ) →
        AnonInstance HS (μCMZCredentialSyntax F HS gen πiu πis πp) secParam (n secParam),
        negligible fun secParam =>
          (inst secParam).adv issuer D (μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs) :=
  μCMZ_anonymous_slice HS gen πiu πis πp n simIu simP extIs
    (fun B => SecurityGame.EfficientFor cost PolyBoundedCost B ∧
      ∀ (inst : ∀ lam, InstAt (F := fun _ => F) (fun _ => gen) n lam) lam,
        (AnonAt.mk (inst lam) (B lam)).ReachBudgeted (cost B lam))
    (fun B hB inst => μCMZ_anonymity_negligible (fun _ => HS) (fun _ => gen) n (fun _ => πiu)
      (fun _ => πis) (fun _ => πp) (fun _ => simIu) (fun _ => simP) (fun _ => extIs)
      (fun _ => hgen) Piu Pis Pp hiuSim hisVerify hext hpProve hpSim hiu_is hiu_p kp kv hkp_prove
      hkv_verify tProveP tVerifyIs tSimIu tProveIs tPred tRegion hn hkp hkv hProveP hVerifyIs
      hSimIu hProveIs hPred hRegion cost timeIu timeP timeIs (fun _ => True)
      (fun A hA _ => htIu A hA) (fun A hA _ => htP A hA) (fun A hA _ => htIs A hA) hzkIu hzkP
      hksndIs B hB.1 (fun inst _ => hB.2 inst) inst trivial)
    isPPT hcov

/-- **`AnonymousPoly` for μCMZ from its slices.** Suppose that for every polynomially bounded
attribute count `n` there are simulators and an extractor, none depending on the security
parameter, such that the advantage of every pair admitted by `isPPT`, at every family of
framework instances at `n`, is negligible with `μCMZAnonSimulator` (the conclusion of
`μCMZ_anonymous_slice`). Then μCMZ is `AnonymousPoly` for `isPPT`; `NonemptyMsg` holds by
`nonemptyMsg_μCMZCredentialSyntax`. -/
theorem μCMZ_anonymousPoly_of_slices
    (isPPT : (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp)) →
      AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA → Prop)
    (hslice : ∀ n : ℕ → ℕ, PolyBounded n →
      ∃ (simIu : ∀ k, RiuSimulator HS (πiu k)) (simP : ∀ k, RpSimulator HS (πp k))
        (extIs : RisExtractor HS πis),
        ∀ (issuer : AnonIssuer HS (μCMZCredentialSyntax F HS gen πiu πis πp))
          (D : AnonDistinguisher HS (μCMZCredentialSyntax F HS gen πiu πis πp) issuer.StA),
          isPPT issuer D →
          ∀ inst : (secParam : ℕ) →
            AnonInstance HS (μCMZCredentialSyntax F HS gen πiu πis πp) secParam (n secParam),
            negligible fun secParam => (inst secParam).adv issuer D
              (μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs)) :
    AnonymousPoly HS (μCMZCredentialSyntax F HS gen πiu πis πp) isPPT := by
  refine ⟨nonemptyMsg_μCMZCredentialSyntax HS gen πiu πis πp, fun n hn => ?_⟩
  obtain ⟨simIu, simP, extIs, h⟩ := hslice n hn
  exact ⟨μCMZAnonSimulator HS gen πiu πis πp simIu simP extIs, h⟩

end KVAC.Schemes.MicroCMZ
