/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Cost

/-!
# Cost classes of the reductions of Theorem 5.8

The proof of Theorem 5.8 (§5.4, p. 41) turns an anonymity adversary into the adversaries
`A′`, `D′` and `A″` against the three proof systems. Over the security parameter, the theorem
needs their families to be efficient when the family of anonymity adversaries is efficient.
This file holds the running-time part. If `n` and every supplied number that a transform reads
are polynomially bounded, then the transform of each reduction is a VCVio `CostClassMap` from
`PolyBoundedCost` to `PolyBounded`. Each reduction is a `ReductionWithCost` over the efficient
families (`EffAnon`: a polynomially bounded cost, whose budgets they keep) whose instances are
in a supplied class `Inst` of families of instances. Its cost bound is a hypothesis: an
assumed inequality between supplied numbers, which nothing checks against the code.

What is proved here is closure: each transform is monotone and keeps polynomial bounds, so
VCVio's `ReductionWithCost.efficientFor_image` bounds the supplied running time of a reduced
family when the cost of its source family is polynomially bounded. No semantics connects a
supplied number to the execution of a program, so the cost bound says nothing about the work of
a reduction. It holds when the supplied running times of the reduced families are zero. It
also holds when the running time of a reduced family is defined as the least transform over
the source families with that image, a definition from the transform alone. The cost bound is
asked of every efficient family of the class `Inst`, the families at which
`μCMZ_anonymity_secureAgainst` uses it. The class is
any property of families of instances: the cost does not read the instance, so a bound that
depends on the instances, for example on the size of their predicates, is asked of a class
that bounds it (`Cost.lean`, *Steps, carriers and predicates*). The tables are kept
because they confine what is assumed to three inequalities, whose right sides can be compared
with the code of the reductions term by term. `μCMZ_anonymity_negligible_of_reductions` in
`Asymptotic.lean` states Theorem 5.8 over the security parameter with no cost.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

variable {F G : ℕ → Type}
variable [∀ lam, Field (F lam)] [∀ lam, Fintype (F lam)] [∀ lam, DecidableEq (F lam)]
  [∀ lam, SampleableType (F lam)] [∀ lam, DecidableEq (G lam)]
  [∀ lam, SampleableGroup (F lam) (G lam)]
variable (HS : ℕ → HashSpec) (gen : ∀ lam, G lam) (n : ℕ → ℕ)
variable (πiu : ∀ lam k, RiuProofSystem (HS lam) (G lam) (F lam) k)
  (πis : ∀ lam, RisProofSystem (HS lam) (G lam) (F lam))
  (πp : ∀ lam k, RpProofSystem (HS lam) (G lam) (F lam) k)

/-- At every `lam`, the transform `anonIuRedTime` is monotone in the cost. -/
theorem anonIuRedTime_mono (tVerifyIs tProveP tPred : ℕ → ℕ) (lam : ℕ) :
    Monotone (anonIuRedTime n tVerifyIs tProveP tPred lam) := by
  rintro c c' ⟨h0, -, -, -, h4⟩
  unfold anonIuRedTime
  gcongr

/-- At every `lam`, the transform `anonPRedTime` is monotone in the cost. -/
theorem anonPRedTime_mono (kv tVerifyIs tSimIu tPred tRegion : ℕ → ℕ) (lam : ℕ) :
    Monotone (anonPRedTime n kv tVerifyIs tSimIu tPred tRegion lam) := by
  rintro c c' ⟨h0, h1, h2, h3, h4⟩
  unfold anonPRedTime
  gcongr

/-- At every `lam`, the transform `anonIsRedTime` is monotone in the cost. -/
theorem anonIsRedTime_mono (tSimIu tProveIs tRegion : ℕ → ℕ) (lam : ℕ) :
    Monotone (anonIsRedTime n tSimIu tProveIs tRegion lam) := by
  rintro c c' ⟨h0, h1, h2, -, -⟩
  unfold anonIsRedTime
  gcongr

/-! ## The transforms keep polynomial bounds

Each proof unfolds the transform and its phases (`anonCommitTime`, `anonUnblindTime`,
`anonPresentTime`) and closes every summand and factor with `PolyBounded.add`,
`PolyBounded.mul`, `PolyBounded.const` and the hypotheses. The search has no depth to set,
where `apply_rules` needs more than its default depth for the table of `D′`. -/

/-- If `n` and the running times `tVerifyIs` of `πis.verify`, `tProveP` of `πp.prove` and
`tPred` of one predicate evaluation are polynomially bounded, then the transform
`anonIuRedTime` of `A′` is a VCVio `CostClassMap` from `PolyBoundedCost` to `PolyBounded`. -/
theorem anonIuRedTime_costClassMap (tVerifyIs tProveP tPred : ℕ → ℕ) (hn : PolyBounded n)
    (hVerifyIs : PolyBounded tVerifyIs) (hProveP : PolyBounded tProveP)
    (hPred : PolyBounded tPred) :
    SecurityGame.CostClassMap PolyBoundedCost PolyBounded
      (anonIuRedTime n tVerifyIs tProveP tPred) :=
  ⟨fun _ ⟨ht, _, _, _, hqP⟩ => by
    unfold anonIuRedTime anonCommitTime anonUnblindTime anonPresentTime
    repeat' first | assumption | exact PolyBounded.const _ | apply PolyBounded.add |
      apply PolyBounded.mul⟩

/-- If `n`, the hash budget `kv` of `πis.verify` and the running times `tVerifyIs` of
`πis.verify`, `tSimIu` of the simulator of `ZKP_cmz.iu`, `tPred` of one predicate evaluation
and `tRegion` of one region test are polynomially bounded, then the transform `anonPRedTime`
of `D′` is a VCVio `CostClassMap` from `PolyBoundedCost` to `PolyBounded`. -/
theorem anonPRedTime_costClassMap (kv tVerifyIs tSimIu tPred tRegion : ℕ → ℕ)
    (hn : PolyBounded n) (hkv : PolyBounded kv) (hVerifyIs : PolyBounded tVerifyIs)
    (hSimIu : PolyBounded tSimIu) (hPred : PolyBounded tPred) (hRegion : PolyBounded tRegion) :
    SecurityGame.CostClassMap PolyBoundedCost PolyBounded
      (anonPRedTime n kv tVerifyIs tSimIu tPred tRegion) :=
  ⟨fun _ ⟨ht, hq1, hq2, hqD, hqP⟩ => by
    unfold anonPRedTime anonCommitTime anonUnblindTime anonPresentTime
    repeat' first | assumption | exact PolyBounded.const _ | apply PolyBounded.add |
      apply PolyBounded.mul⟩

/-- If `n` and the running times `tSimIu` of the simulator of `ZKP_cmz.iu`, `tProveIs` of the
prover behind `defaultRisProof` and `tRegion` of one region test are polynomially bounded,
then the transform `anonIsRedTime` of `A″` is a VCVio `CostClassMap` from `PolyBoundedCost`
to `PolyBounded`. -/
theorem anonIsRedTime_costClassMap (tSimIu tProveIs tRegion : ℕ → ℕ) (hn : PolyBounded n)
    (hSimIu : PolyBounded tSimIu) (hProveIs : PolyBounded tProveIs)
    (hRegion : PolyBounded tRegion) :
    SecurityGame.CostClassMap PolyBoundedCost PolyBounded
      (anonIsRedTime n tSimIu tProveIs tRegion) :=
  ⟨fun _ ⟨ht, hq1, hq2, _, _⟩ => by
    unfold anonIsRedTime anonCommitTime
    repeat' first | assumption | exact PolyBounded.const _ | apply PolyBounded.add |
      apply PolyBounded.mul⟩

/-! ## The three reductions with their costs -/

/-- `A′` as a VCVio `ReductionWithCost` over the efficient families for `cost` (`EffAnon`:
polynomially bounded cost, budgets kept on the runs) whose instances are in the class `Inst`: a
family `A` goes to `anonIuRedFam A`, `anonIuRed` at the instance of each `A lam`, with the
transform `anonIuRedTime`. The cost bound is the hypothesis `htIu`, an assumed inequality
between supplied numbers that nothing checks against the code. -/
noncomputable def anonIuRedWithCost (tVerifyIs tProveP tPred : ℕ → ℕ)
    (cost : (∀ lam, AdvAt HS gen πiu πis πp lam) → ℕ → AnonCost)
    (timeIu : (∀ lam, IuAt HS gen n πiu lam) → ℕ → ℕ)
    (Inst : (∀ lam, InstAt (F := F) gen n lam) → Prop)
    (htIu : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeIu (anonIuRedFam A) lam ≤
        anonIuRedTime n tVerifyIs tProveP tPred lam (cost (fun l => (A l).adv) lam)) :
    SecurityGame.ReductionWithCost
      (fun A : {A // EffAnon HS gen n πiu πis πp cost A ∧ Inst (fun l => (A l).inst)} =>
        cost (fun l => (A.1 l).adv))
      timeIu where
  reduce A := anonIuRedFam A.1
  transform := anonIuRedTime n tVerifyIs tProveP tPred
  monotone_transform := anonIuRedTime_mono n tVerifyIs tProveP tPred
  cost_bound A lam := htIu A.1 A.2.1 A.2.2 lam

/-- `D′` as a VCVio `ReductionWithCost` over the efficient families for `cost` (`EffAnon`:
polynomially bounded cost, budgets kept on the runs) whose instances are in the class `Inst`: a
family `A` goes to `anonPRedFam simIu Piu A`, `anonPRedSim` through `toZKIn` at the region `Piu
lam` and at the instance of each `A lam`, with the transform `anonPRedTime`. The cost bound is
the hypothesis `htP`, an assumed inequality between supplied numbers that nothing checks
against the code. -/
noncomputable def anonPRedWithCost (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k))
    -- the region of the simulator of `ZKP_cmz.iu`, as in `μCMZ_anonymity_secureAgainst`
    (Piu : ∀ lam, Region (HS lam))
    (kv tVerifyIs tSimIu tPred tRegion : ℕ → ℕ)
    (cost : (∀ lam, AdvAt HS gen πiu πis πp lam) → ℕ → AnonCost)
    (timeP : (∀ lam, PAt HS gen n πp lam) → ℕ → ℕ)
    (Inst : (∀ lam, InstAt (F := F) gen n lam) → Prop)
    (htP : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeP (anonPRedFam simIu Piu A) lam ≤
        anonPRedTime n kv tVerifyIs tSimIu tPred tRegion lam (cost (fun l => (A l).adv) lam)) :
    SecurityGame.ReductionWithCost
      (fun A : {A // EffAnon HS gen n πiu πis πp cost A ∧ Inst (fun l => (A l).inst)} =>
        cost (fun l => (A.1 l).adv))
      timeP where
  reduce A := anonPRedFam simIu Piu A.1
  transform := anonPRedTime n kv tVerifyIs tSimIu tPred tRegion
  monotone_transform := anonPRedTime_mono n kv tVerifyIs tSimIu tPred tRegion
  cost_bound A lam := htP A.1 A.2.1 A.2.2 lam

/-- `A″` as a VCVio `ReductionWithCost` over the efficient families for `cost` (`EffAnon`:
polynomially bounded cost, budgets kept on the runs) whose instances are in the class `Inst`: a
family `A` goes to `anonIsRedFam simIu Piu A`, `anonIsRedSim` through `toKSNDIn` at the region
`Piu lam` and at the instance of each `A lam`, with the transform `anonIsRedTime`. The cost
bound is the hypothesis `htIs`, an assumed inequality between supplied numbers that nothing
checks against the code. -/
noncomputable def anonIsRedWithCost (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k))
    -- the region of the simulator of `ZKP_cmz.iu`, as in `μCMZ_anonymity_secureAgainst`
    (Piu : ∀ lam, Region (HS lam))
    (tSimIu tProveIs tRegion : ℕ → ℕ)
    (cost : (∀ lam, AdvAt HS gen πiu πis πp lam) → ℕ → AnonCost)
    (timeIs : (∀ lam, IsAt HS gen πis lam) → ℕ → ℕ)
    (Inst : (∀ lam, InstAt (F := F) gen n lam) → Prop)
    (htIs : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeIs (anonIsRedFam simIu Piu A) lam ≤
        anonIsRedTime n tSimIu tProveIs tRegion lam (cost (fun l => (A l).adv) lam)) :
    SecurityGame.ReductionWithCost
      (fun A : {A // EffAnon HS gen n πiu πis πp cost A ∧ Inst (fun l => (A l).inst)} =>
        cost (fun l => (A.1 l).adv))
      timeIs where
  reduce A := anonIsRedFam simIu Piu A.1
  transform := anonIsRedTime n tSimIu tProveIs tRegion
  monotone_transform := anonIsRedTime_mono n tSimIu tProveIs tRegion
  cost_bound A lam := htIs A.1 A.2.1 A.2.2 lam

end KVAC.Schemes.MicroCMZ
