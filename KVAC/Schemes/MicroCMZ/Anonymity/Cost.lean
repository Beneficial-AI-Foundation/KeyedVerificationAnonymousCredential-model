/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Reductions
import VCVio.CryptoFoundations.Asymptotics.ReductionCost

/-!
# Efficiency classes for Theorem 5.8

Theorem 5.8 (§5.4, p. 40) states that μCMZ is anonymous for `n = poly(λ)`
attributes. This file defines what that statement adds to the bound at one security
parameter, `μCMZ_anonymity`. Every object is a family indexed by the security parameter
`lam`, and an adversary family has one adversary at each `lam`. The file holds the query
kinds that budgets count, the adversaries at one security parameter with their nonzero
crs, the three reductions `A′`, `D′` and `A″` (§5.4, p. 41) as maps between these
adversaries, the four games over their families as VCVio `SecurityGame`s, the efficiency
classes and the budgets, and the running-time transforms of the three reductions.

A *budget* bounds the number of queries of one kind on every run and every sequence of
answers (`IsQueryBoundP`). A cost is *supplied* when it is given from outside, as a
running time is, and nothing ties it to a definition. A table is *declared* when it is
read off a definition by hand; only its arithmetic is checked.

The efficiency classes are relative to the supplied costs, and nothing identifies them
with the probabilistic polynomial-time adversaries of the paper. A family is a function
of the security parameter, so nothing relates its adversaries at two security
parameters. An adversary is an `OracleComp` program: a tree of queries that branches by
arbitrary functions of the answers, so it records the queries of a run and no work
between two queries. The section *Efficiency classes* states what a class admits and
what a caller owes to use one.

The carriers `F`, `G` and `HS` are families of types without an encoding, and a predicate
is a Boolean function without a description, so neither has a size. The section *Steps,
carriers and predicates* states what the tables count as one step, where a predicate enters
a reduction, and what a concrete group, hash and predicate family owe. The section *The cost
of the simulator* lists the costs of `μCMZAnonSimulator`, whose running time no statement
bounds. The section *Checks on the attribute count* checks a reading of Definition 4.4 that
the statements over the security parameter make: the attribute count may be zero.
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

/-! ## Query kinds -/

/-- A hash query: the right summand of `ZKRO`. A coin query, the left summand, is not
one. -/
abbrev isHash {ι D : Type} : ι ⊕ D → Prop := fun q => q.isRight = true

/-- A query to the adversary's own oracle, the left summand of its signature: `Prove` in
a zero-knowledge game, `Present` in the anonymity game. -/
abbrev isOwn {Q R : Type} : Q ⊕ R → Prop := fun q => q.isLeft = true

/-- A hash query of an adversary whose signature is an oracle of its own plus `ZKRO`. -/
abbrev isHashIn {Q ι D : Type} : Q ⊕ (ι ⊕ D) → Prop :=
  fun q => q.elim (fun _ => false) Sum.isRight = true

variable {F G : ℕ → Type}
variable [∀ lam, Field (F lam)] [∀ lam, Fintype (F lam)] [∀ lam, DecidableEq (F lam)]
  [∀ lam, SampleableType (F lam)] [∀ lam, DecidableEq (G lam)]
  [∀ lam, SampleableGroup (F lam) (G lam)]
variable {HS : ℕ → HashSpec} (Z : ∀ lam, μCMZProofSystems (HS lam) (G lam) (F lam))
  (gen : ∀ lam, G lam) (n : ℕ → ℕ)

/-! ## Adversaries at one security parameter

`Z lam` is the record `μCMZProofSystems` at the security parameter `lam`: the three proof
systems of μCMZ with the two simulators and the extractor that `μCMZAnonSimulator` runs. -/

section Adversaries

variable (lam : ℕ)

/-- An anonymity adversary of Definition 4.4 at the security parameter `lam`, without an
instance: the issuer adversary `A` and the distinguisher `D`. -/
structure AdvAt where
  /-- The issuer adversary `A`. -/
  issuer : AnonIssuer (HS lam) ((Z lam).credential (gen lam))
  /-- The distinguisher `D`, on the state of `issuer`. -/
  D : AnonDistinguisher (HS lam) ((Z lam).credential (gen lam)) issuer.StA

/-- An instance of the quantifier prefix of Definition 4.4 at `lam`, `μCMZInstance` at the
group, the generator and the attribute count of `lam`: a crs `H ≠ 0`, which is what the setup
of μCMZ returns (`mem_support_setup`), keys in the support of key generation, an attribute
vector `m` and a predicate `φ` with `φ(m) = 1`. -/
abbrev InstAt : Type := μCMZInstance (F lam) (gen lam) (n lam)

/-- An anonymity adversary at `lam` with an instance. -/
structure AnonAt where
  /-- The instance. -/
  inst : InstAt (F := F) gen n lam
  /-- The adversary. -/
  adv : AdvAt Z gen lam

/-- A zero-knowledge adversary of `ZKP_cmz.iu` at `lam`, with the nonzero crs of its game. -/
structure IuAt where
  /-- The crs. -/
  H : G lam
  /-- The crs is nonzero. -/
  hH : H ≠ 0
  /-- The adversary, in the game of `riuNIZKP` at `H`. -/
  A : ZKAdversary (HS lam) (riuNIZKP (HS lam) (gen lam) H ((Z lam).iu (n lam)))

/-- A zero-knowledge adversary of `ZKP_cmz.p` at `lam`, with the nonzero crs of its game. -/
structure PAt where
  /-- The crs. -/
  H : G lam
  /-- The crs is nonzero. -/
  hH : H ≠ 0
  /-- The adversary, in the game of `rpNIZKP` at `H`. -/
  A : ZKAdversary (HS lam) (rpNIZKP (HS lam) (gen lam) H ((Z lam).p (n lam)))

/-- A knowledge-soundness adversary of `ZKP_cmz.is` at `lam`, with the nonzero crs of its
game. `IsAt` is a structure, an adversary with its crs, and not a predicate: `Is` names the
proof system `ZKP_cmz.is`, as `Iu` and `P` name `ZKP_cmz.iu` and `ZKP_cmz.p` in `IuAt` and
`PAt`. -/
structure IsAt where
  /-- The crs. -/
  H : G lam
  /-- The crs is nonzero. -/
  hH : H ≠ 0
  /-- The adversary, in the game of `risNIZKP` at `H`. -/
  A : KSNDAdversary (HS lam) (risNIZKP (HS lam) (gen lam) H (Z lam).is)

end Adversaries

/-! ## The three reductions

The reductions `A′`, `D′` and `A″` of the proof of Theorem 5.8 (§5.4, p. 41), as maps from an
anonymity adversary with its instance to an adversary of one proof system with its crs, at one
security parameter (`anonIuRedAt`, `anonPRedAt`, `anonIsRedAt`) and over families
(`anonIuRedFam`, `anonPRedFam`, `anonIsRedFam`). The crs of each image is the crs `H` of
the instance. The keys, the attribute vector and the predicate of the instance are constants of
the code of the image. The time hypotheses, the budgets and the security premises of the
statements over the security parameter name the reduced families through these maps, so each
reduction is built in one place. -/

section Reductions

variable {Z gen n} {lam : ℕ}

/-- `A′` at `lam`: `anonIuRed` at the instance of `a`, in the zero-knowledge game of
`ZKP_cmz.iu` at the crs `H` of the instance. -/
noncomputable def anonIuRedAt (a : AnonAt Z gen n lam) : IuAt Z gen n lam :=
  ⟨a.inst.H, a.inst.hH, anonIuRed (HS lam) (gen lam) (Z lam).iu (Z lam).is (Z lam).p a.inst.H
    a.inst.sk a.inst.pp a.inst.m a.inst.φ a.adv.issuer a.adv.D⟩

/-- `D′` at `lam`: `anonPRedSim` with the simulator of `ZKP_cmz.iu`, at the instance
of `a`, through `ZKSimAdversary.toZKIn` at the region `Piu` of that simulator, in the
zero-knowledge game of `ZKP_cmz.p` at the crs `H` of the instance. -/
noncomputable def anonPRedAt (Piu : Region (HS lam)) (a : AnonAt Z gen n lam) :
    PAt Z gen n lam :=
  ⟨a.inst.H, a.inst.hH, (anonPRedSim (HS lam) (gen lam) (Z lam).iu (Z lam).is (Z lam).p
    (Z lam).simIu a.inst.H a.inst.sk a.inst.pp a.inst.m a.inst.φ a.adv.issuer a.adv.D).toZKIn Piu⟩

/-- `A″` at `lam`: `anonIsRedSim` with the simulator of `ZKP_cmz.iu`, at the instance
of `a`, through `KSNDSimAdversary.toKSNDIn` at the region `Piu` of that simulator, in the
knowledge-soundness game of `ZKP_cmz.is` at the crs `H` of the instance. -/
noncomputable def anonIsRedAt (Piu : Region (HS lam)) (a : AnonAt Z gen n lam) :
    IsAt Z gen lam :=
  ⟨a.inst.H, a.inst.hH, (anonIsRedSim (HS lam) (gen lam) (Z lam).iu (Z lam).is (Z lam).p
    (Z lam).simIu a.inst.H a.inst.sk a.inst.pp a.inst.m a.inst.φ a.adv.issuer).toKSNDIn Piu⟩

/-- The family of `A′` of a family `A`: `anonIuRedAt` at every security parameter. -/
noncomputable def anonIuRedFam (A : ∀ lam, AnonAt Z gen n lam) : ∀ lam, IuAt Z gen n lam :=
  fun lam => anonIuRedAt (A lam)

/-- The family of `D′` of a family `A`: `anonPRedAt` at every security parameter, with the
simulator of `ZKP_cmz.iu` and the region `Piu lam`. -/
noncomputable def anonPRedFam (Piu : ∀ lam, Region (HS lam)) (A : ∀ lam, AnonAt Z gen n lam) :
    ∀ lam, PAt Z gen n lam :=
  fun lam => anonPRedAt (Piu lam) (A lam)

/-- The family of `A″` of a family `A`: `anonIsRedAt` at every security parameter, with the
simulator of `ZKP_cmz.iu` and the region `Piu lam`. -/
noncomputable def anonIsRedFam (Piu : ∀ lam, Region (HS lam)) (A : ∀ lam, AnonAt Z gen n lam) :
    ∀ lam, IsAt Z gen lam :=
  fun lam => anonIsRedAt (Piu lam) (A lam)

end Reductions

/-! ## The four games over families -/

/-- The anonymity game of Definition 4.4 for μCMZ with the simulator `μCMZAnonSimulator`.
At `lam` the advantage of a family `A` is `AnonAdv` at the instance of `A lam`, from the
empty random-oracle table. -/
noncomputable def anonGame : SecurityGame (∀ lam, AnonAt Z gen n lam) where
  advantage A lam := ENNReal.ofReal
    ((Z lam).anonAdv (A lam).inst (A lam).adv.issuer (A lam).adv.D lam)

/-- Zero knowledge of `ZKP_cmz.iu` with its simulator in `Z`. At `lam` the advantage of
a family `B` is `ZKAdv` at the crs of `B lam`. -/
noncomputable def zkIuGame : SecurityGame (∀ lam, IuAt Z gen n lam) where
  advantage B lam := ENNReal.ofReal
    (riuZKAdv (gen := gen lam) (B lam).A ((Z lam).simIu (n lam)) lam)

/-- Zero knowledge of `ZKP_cmz.p` with its simulator in `Z`. At `lam` the advantage of a
family `B` is `ZKAdv` at the crs of `B lam`. -/
noncomputable def zkPGame : SecurityGame (∀ lam, PAt Z gen n lam) where
  advantage B lam := ENNReal.ofReal
    (rpZKAdv (gen := gen lam) (B lam).A ((Z lam).simP (n lam)) lam)

/-- Knowledge soundness of `ZKP_cmz.is` with its trace extractor in `Z`. At `lam` the
advantage of a family `B` is `KSNDAdv` at the crs of `B lam`. -/
noncomputable def ksndIsGame : SecurityGame (∀ lam, IsAt Z gen lam) where
  advantage B lam := risKSNDAdv (gen := gen lam) (B lam).A (Z lam).extIs lam

/-! ## Efficiency classes

The source class `EffAnon` checks all five components of the supplied cost. The time and
the four query budgets must be polynomially bounded. The code must keep the four budgets
at its paired instances. The target classes `EffIu`, `EffP` and `EffIs` ask for polynomially
bounded time and the existence of polynomial query bounds that the code keeps.

**The running time is a label.** The caller supplies it for the whole family. A zero
time passes the time test regardless of the work between queries. No budget counts coins.
Given an instance family, let the issuer return a constant state and fail issuance without
making any queries. Then `D` can run any family of coin programs under the all-zero cost.
One hash query in `prepare` would already exceed `q₁ = 0`. Setting `q₁` to `2 ^ lam` empties
`EffAnon` even at zero time and even for programs that make no queries. Assigning time
`2 ^ lam` to every family of any one class also empties that class.

**The code must keep the budgets.** A budget bounds the counted queries on every run
and every sequence of answers. No running time relaxes it: a family whose counted queries
have no polynomial bound is in no class. The budgets of an anonymity adversary are asked on
the runs of the interaction (`AnonAt.ReachBudgeted`): at every answer of the oracles and every
request, and at the private states and states of `D` that such runs reach. A family is not
excluded by what it would do from a state that no run reaches. `AnonAt.Budgeted` asks the
budgets at every state, and implies the budgets on the runs.

A budget is a bound on every run, not on average. A family that makes `2 ^ lam` queries
with probability `2 ^ (-lam)` and none otherwise makes one query on average and keeps no
polynomial budget; capping its queries changes its runs with that probability, so a bound on
the average does not let a cap leave the advantage unchanged.

**What a caller owes.** Security against a class says something about an intended set of
adversary families through an inclusion, which this development does not prove.
- For a conclusion, coverage: every intended family, with its instances, is in
  `EffAnon cost`, and its instances are in the class `Inst` of the theorem. One family in
  the class does not show it, since the cost can exclude the family that breaks anonymity.
- For a premise: security against a set of adversary families gives security against
  `EffIu time`, `EffP time` or `EffIs time` when the class is included in that set.

The examples at the end of the file check, on the definitions, what a running time and
the budgets do. -/

section EfficiencyClasses

variable {Z gen n} {lam : ℕ}

/-- A family of runs of zero-knowledge adversaries keeps polynomially bounded `Prove` and
hash budgets: there are polynomially bounded `qP` and `qH` such that the run at `lam` makes at
most `qP lam` queries to its own oracle (`isOwn`, the `Prove` oracle of a zero-knowledge game)
and at most `qH lam` hash queries (`isHashIn`), on every run. `EffIu` and `EffP` ask it of the
runs of their families, each at the crs of its game. -/
def ZKPolyBudgets {Q D : ℕ → Type} {spec : ∀ lam, OracleSpec (Q lam ⊕ (ℕ ⊕ D lam))}
    (run : ∀ lam, OracleComp (spec lam) Bool) : Prop :=
  ∃ qP qH : ℕ → ℕ, PolyBounded qP ∧ PolyBounded qH ∧ ∀ lam,
    IsQueryBoundP (run lam) isOwn (qP lam) ∧ IsQueryBoundP (run lam) isHashIn (qH lam)

/-- The efficient families of zero-knowledge adversaries of `ZKP_cmz.iu`: the supplied
running time `time` is polynomially bounded, and the code keeps polynomially bounded
`Prove` and hash budgets at the crs of each `B lam` (`ZKPolyBudgets`). -/
def EffIu (time : (∀ lam, IuAt Z gen n lam) → ℕ → ℕ) (B : ∀ lam, IuAt Z gen n lam) :
    Prop :=
  SecurityGame.EfficientFor time PolyBounded B ∧
  ZKPolyBudgets fun lam => (B lam).A.run (secParam := lam) (B lam).H

/-- The efficient families of zero-knowledge adversaries of `ZKP_cmz.p`, as in `EffIu`. -/
def EffP (time : (∀ lam, PAt Z gen n lam) → ℕ → ℕ) (B : ∀ lam, PAt Z gen n lam) :
    Prop :=
  SecurityGame.EfficientFor time PolyBounded B ∧
  ZKPolyBudgets fun lam => (B lam).A.run (secParam := lam) (B lam).H

/-- The efficient families of knowledge-soundness adversaries of `ZKP_cmz.is`: the
supplied running time `time` is polynomially bounded, and the code keeps a polynomially
bounded hash budget. -/
def EffIs (time : (∀ lam, IsAt Z gen lam) → ℕ → ℕ) (B : ∀ lam, IsAt Z gen lam) :
    Prop :=
  SecurityGame.EfficientFor time PolyBounded B ∧
  ∃ qH : ℕ → ℕ, PolyBounded qH ∧ ∀ lam,
    IsQueryBoundP ((B lam).A.run (secParam := lam) (B lam).H) isHash (qH lam)

/-- The cost of an anonymity adversary `(A, D)` at one security parameter. `time` is the
supplied running time of the two moves of `A` and of one run of `D`, where a query costs
one step, whatever its argument. `q₁`, `q₂` and `qD` are the hash budgets of `prepare`,
`respond` and `D`, and `qP` is the `Present` budget of `D`. -/
structure AnonCost where
  /-- The supplied running time. -/
  time : ℕ
  /-- The hash budget of `prepare`. -/
  q₁ : ℕ
  /-- The hash budget of `respond`. -/
  q₂ : ℕ
  /-- The hash budget of `D`. -/
  qD : ℕ
  /-- The `Present` budget of `D`. -/
  qP : ℕ

/-- Costs are ordered componentwise (`AnonCost.le_def`). -/
instance AnonCost.instPreorder : Preorder AnonCost :=
  Preorder.lift fun c => (c.time, c.q₁, c.q₂, c.qD, c.qP)

/-- The componentwise order on costs: `c ≤ c'` exactly when each of the five components of
`c` is at most the same component of `c'`. -/
theorem AnonCost.le_def {c c' : AnonCost} :
    c ≤ c' ↔ c.time ≤ c'.time ∧ c.q₁ ≤ c'.q₁ ∧ c.q₂ ≤ c'.q₂ ∧ c.qD ≤ c'.qD ∧ c.qP ≤ c'.qP :=
  Iff.rfl

/-- The families of costs whose five components are polynomially bounded. -/
def PolyBoundedCost (b : ℕ → AnonCost) : Prop :=
  PolyBounded (fun lam => (b lam).time) ∧ PolyBounded (fun lam => (b lam).q₁) ∧
    PolyBounded (fun lam => (b lam).q₂) ∧ PolyBounded (fun lam => (b lam).qD) ∧
    PolyBounded (fun lam => (b lam).qP)

/-- `PolyBoundedCost` is closed downward: a family of costs below a family with five
polynomially bounded components has five polynomially bounded components. With
`SecurityGame.EfficientFor cost PolyBoundedCost B`, it bounds each component of `cost B`. -/
theorem PolyBoundedCost.mono {b b' : ℕ → AnonCost} (hb : PolyBoundedCost b')
    (h : ∀ lam, b lam ≤ b' lam) : PolyBoundedCost b := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hb
  refine ⟨h0.mono ?_, h1.mono ?_, h2.mono ?_, h3.mono ?_, h4.mono ?_⟩ <;> intro lam <;>
    obtain ⟨_, _, _, _, _⟩ := AnonCost.le_def.1 (h lam) <;> assumption

/-- The adversary of `a` keeps the budgets of `c` at the instance of `a`: `prepare` makes
at most `c.q₁` hash queries, `respond` at most `c.q₂` on every private state and request,
and `D` at most `c.qD` hash queries and `c.qP` `Present` queries on every state.

The bounds on `respond` and `D` are asked at every value of the types `Pre` and `StA`,
also at a private state that `prepare` never returns and at a state that `respond` never
returns. An issuer whose `prepare` returns `0` and whose `respond` makes as many hash
queries as its private state makes no hash query on any run, and it keeps no budget here
(*Checks on the budgets*). The classes ask the bounds on the runs only
(`AnonAt.ReachBudgeted`, `BudgetedFam`); this predicate is a sufficient condition for them
(`AnonAt.Budgeted.reachBudgeted`). -/
def AnonAt.Budgeted (a : AnonAt Z gen n lam) (c : AnonCost) : Prop :=
  IsQueryBoundP (a.adv.issuer.prepare (secParam := lam) (n := n lam) a.inst.H a.inst.sk
      a.inst.pp a.inst.φ a.inst.m) isHash c.q₁ ∧
    (∀ pre μ, IsQueryBoundP
      (a.adv.issuer.respond (secParam := lam) (n := n lam) a.inst.H pre μ) isHash c.q₂) ∧
    (∀ stA, IsQueryBoundP
      (a.adv.D.run (secParam := lam) (n := n lam) a.inst.H stA) isHashIn c.qD) ∧
    (∀ stA, IsQueryBoundP (a.adv.D.run (secParam := lam) (n := n lam) a.inst.H stA) isOwn c.qP)

/-- The adversary of `a` keeps the budgets of `c` at the instance of `a` on every run of
the interaction: `prepare` makes at most `c.q₁` hash queries; `respond` at most `c.q₂` at
every private state that `prepare` can return and at every request; `D` at most `c.qD` hash
queries and `c.qP` `Present` queries at every state that such a run of `respond` can return.

A run can return a value when some sequence of answers of the oracles, coins and hashes,
leads to it (`support`), whatever its probability. The request ranges over every request,
not only those of the user and of the simulator: in `A′` the proof in the request is the
answer to a `Prove` query, and a budget counts every answer. -/
def AnonAt.ReachBudgeted (a : AnonAt Z gen n lam) (c : AnonCost) :
    Prop :=
  IsQueryBoundP (a.adv.issuer.prepare (secParam := lam) (n := n lam) a.inst.H a.inst.sk
      a.inst.pp a.inst.φ a.inst.m) isHash c.q₁ ∧
    (∀ pre ∈ support (a.adv.issuer.prepare (secParam := lam) (n := n lam) a.inst.H a.inst.sk
      a.inst.pp a.inst.φ a.inst.m), ∀ μ, IsQueryBoundP
        (a.adv.issuer.respond (secParam := lam) (n := n lam) a.inst.H pre μ) isHash c.q₂) ∧
    (∀ pre ∈ support (a.adv.issuer.prepare (secParam := lam) (n := n lam) a.inst.H a.inst.sk
      a.inst.pp a.inst.φ a.inst.m), ∀ μ,
      ∀ r ∈ support (a.adv.issuer.respond (secParam := lam) (n := n lam) a.inst.H pre μ),
        IsQueryBoundP (a.adv.D.run (secParam := lam) (n := n lam) a.inst.H r.2) isHashIn c.qD) ∧
    (∀ pre ∈ support (a.adv.issuer.prepare (secParam := lam) (n := n lam) a.inst.H a.inst.sk
      a.inst.pp a.inst.φ a.inst.m), ∀ μ,
      ∀ r ∈ support (a.adv.issuer.respond (secParam := lam) (n := n lam) a.inst.H pre μ),
        IsQueryBoundP (a.adv.D.run (secParam := lam) (n := n lam) a.inst.H r.2) isOwn c.qP)

/-- The budgets at every state give the budgets on every run. -/
theorem AnonAt.Budgeted.reachBudgeted {a : AnonAt Z gen n lam}
    {c : AnonCost} (h : a.Budgeted c) : a.ReachBudgeted c :=
  ⟨h.1, fun pre _ μ => h.2.1 pre μ, fun _ _ _ r _ => h.2.2.1 r.2, fun _ _ _ r _ => h.2.2.2 r.2⟩

/-- The family `A` keeps, at every security parameter and at its own instance, the
budgets of the cost `cost` of its adversary family on the runs of the interaction
(`AnonAt.ReachBudgeted`). -/
def BudgetedFam (cost : (∀ lam, AdvAt Z gen lam) → ℕ → AnonCost)
    (A : ∀ lam, AnonAt Z gen n lam) : Prop :=
  ∀ lam, (A lam).ReachBudgeted (cost (fun l => (A l).adv) lam)

/-- The efficient families of anonymity adversaries with their instances: the supplied
cost `cost` of the adversary family is polynomially bounded, and the family keeps its
budgets at its instances. The cost reads the adversaries only, not the instances. -/
def EffAnon (cost : (∀ lam, AdvAt Z gen lam) → ℕ → AnonCost)
    (A : ∀ lam, AnonAt Z gen n lam) : Prop :=
  SecurityGame.EfficientFor cost PolyBoundedCost (fun lam => (A lam).adv) ∧
    BudgetedFam cost A

end EfficiencyClasses

/-! ## Running-time transforms

Each table computes a proposed bound from a source cost and the parameters of the
reduction. Lean checks monotonicity and preservation of polynomial bounds given polynomial
inputs (`CostClasses.lean`). The caller supplies the times and proves the inequalities
`htIu`, `htP` and `htIs` between those numbers and the tables, the fields of
`μCMZSuppliedTimes.ReductionsBounded`. Nothing checks a time against
the execution of a program. Lean derives the external query bounds from the code and the
source and primitive budgets (`Budgets.lean`).

Both costed theorems ask for these inequalities on pairs in `EffAnon` whose instance family
satisfies `Inst`. Keeping reachable budgets alone does not suffice. The source cost must
also be polynomially bounded. The three results differ as follows.
- `μCMZ_anonymity_secureAgainst` covers each such pair. It checks budgets along that pair's
  instance family.
- `μCMZ_anonymity_negligible` fixes one adversary family `B` of polynomial cost (`hB`).
  It requires reachable budgets for `B` at every family in `Inst` (`hBud`), then takes one
  such family. The slice in `Bridge.lean` uses all instance families and assumes coverage
  of the pairs designated by `isPPT`.
- `μCMZ_anonymity_negligible_of_reductions` uses neither costs nor classes. It takes
  negligible advantages for the three reductions of one given pair of families.

**What the tables charge for a query.** The tables assume that `c.time` already includes
one step per query by the issuer and `D`. All three reductions run the issuer. Only `A′`
and `D′` run `D`.
- Each reduction forwards coin queries unchanged. `A′` also forwards hash queries.
  The tables add nothing for forwarding.
- `D′` and `A″` route hash queries through `ZKSimAdversary.toZKIn` and
  `KSNDSimAdversary.toKSNDIn`, respectively. They test membership in the region of the
  simulator of `ZKP_cmz.iu`, forward queries outside it and answer those inside it from
  the local table. Each routed query adds `tRegion lam + 1`. The original query step
  covers forwarding or answering, leaving one step of slack.
- `A′` and `D′` answer `D`'s `Present` queries. Their tables charge the work of the
  handler for each of at most `c.qP` queries, leaving the original query step as slack.

The reductions make queries of their own: the `Prove` query of `A′` for `π_iu` and the
`Prove` queries of the `Present` oracle of `D′`, each forwarded and charged one step, and the
query of `D′` and `A″` to the simulation oracle, answered with one run of the simulator of
`ZKP_cmz.iu` on the local table, `tSimIu lam` with the work on the table. The queries of a run
of an algorithm of a proof system inside a reduction are counted in its supplied running
time. In `D′` the queries of the run of `πis.verify` inside `credIssueUsr₂` are also routed,
so the count of routed queries of `D′` has the term `kv lam`. The queries of the runs of
`πp.prove` inside `A′` are forwarded and counted in `tProveP lam`: the table of `A′` has no
term for them, and its hash budget has `c.qP * kp lam` (`Budgets.lean`).

**Slack.** Besides the extra step per routed query and per `Present` query, the proposed
bounds include the following allowances.
- `6 * n lam + 6` group operations for the elements of a presentation. This counts `r • σ.1`
  in `U'` and again in each `Cᵢ`, and `r' • H` in `C_V` and again in `Z`, as
  `credPresentElems` writes them. Computing each of the two once gives `5 * n lam + 5`.
- In `A″`, both outputs are charged, where the larger one suffices: one addition on an
  answer of the issuer, and `tProveIs lam` without one. The run of `D` inside `c.time` is
  slack as well, since `A″` does not make it.
- A table charges every step of the longest branch. The reduction does less when `Prove`
  or the issuer gives no answer, and when a `Present` query fails.

**Phases.** Three phases of the user's side of μCMZ occur in more than one table, and each
is a definition with its count: the commitment of issuance (`anonCommitTime`, in the three
tables), the unblinding (`anonUnblindTime`, in the tables of `A′` and `D′`) and a
presentation without its proof (`anonPresentTime`, in the tables of `A′` and `D′`). A
change of a count changes every table that has the phase. What follows each phase in a
table differs from one reduction to another: a `Prove` query or a run of the simulator of
`ZKP_cmz.iu` after the commitment, a run of `πp.prove` or a `Prove` query after a
presentation. The section *Checks on the tables* writes each table out in full. -/

/-- The commitment of issuance, in the first move of the user (`credIssueUsr₁`), without its
proof: one draw of `s` (`credIssueCoins`) and `2 * n lam + 2` group operations for
`C' = Σᵢ mᵢ • Xᵢ + s • G` (`credIssueCommit`): `n lam` scalar multiplications, `n lam`
additions from zero, `s • G` and the last addition. The three transforms charge it once. -/
def anonCommitTime (lam : ℕ) : ℕ :=
  1 + (2 * n lam + 2)

/-- The unblinding, the second move of the user (`credIssueUsr₂`): one run of `πis.verify`
(`tVerifyIs lam`), one nonzero draw of `r`, and six steps: the test `U' = 0` and the five
group operations `C' + Xᵣ`, `r • U'`, `s • U'`, the subtraction and `r • (V' - s • U')`.
The transforms of `A′` and `D′` charge it once. -/
def anonUnblindTime (tVerifyIs : ℕ → ℕ) (lam : ℕ) : ℕ :=
  tVerifyIs lam + 1 + 6

/-- An answer of the `Present` oracle to a request `φ'` of `D`, without its proof: one
evaluation of `φ' m` (`tPred lam`), `n lam + 2` draws for `r`, `r'` and the coordinates of
`r⃗` (`credPresentCoins`), and `6 * n lam + 6` group operations for `credPresentElems`, as
it writes them (the list of slack in the section *Running-time transforms*). The transforms
of `A′` and `D′` charge it for each of at most `c.qP` `Present` queries. -/
def anonPresentTime (tPred : ℕ → ℕ) (lam : ℕ) : ℕ :=
  tPred lam + (n lam + 2) + (6 * n lam + 6)

/-- The running-time transform of `A′` (`anonIuRed`), declared: a table read off the code
by hand. Nothing checks the table against the code. Its terms, in order:
- `c.time`, the moves of the issuer and the run of `D`, whose hash and coin queries `A′`
  forwards;
- the issuance request: the commitment (`anonCommitTime`) and one `Prove` query;
- the unblinding (`anonUnblindTime`);
- for each of at most `c.qP` `Present` queries: the presentation without its proof
  (`anonPresentTime`) and one run of `πp.prove` (`tProveP lam`), whose hash queries `A′`
  forwards.

The section *Running-time transforms* lists the slack. -/
def anonIuRedTime (tVerifyIs tProveP tPred : ℕ → ℕ) (lam : ℕ) (c : AnonCost) : ℕ :=
  c.time + (anonCommitTime n lam + 1) + anonUnblindTime tVerifyIs lam +
    c.qP * (anonPresentTime n tPred lam + tProveP lam)

/-- The running-time transform of `D′` (`anonPRedSim` through `ZKSimAdversary.toZKIn`),
declared: a table read off the code by hand. Nothing checks the table against the code.
Its terms, in order:
- `c.time`, the moves of the issuer and the run of `D`;
- the issuance request: the commitment (`anonCommitTime`) and one query to the simulation
  oracle, answered by one run of the simulator of `ZKP_cmz.iu` on the local table
  (`tSimIu lam`);
- the unblinding (`anonUnblindTime`);
- for each of at most `c.qP` `Present` queries: the presentation without its proof
  (`anonPresentTime`) and one `Prove` query, forwarded;
- for each of at most `c.q₁ + c.q₂ + kv lam + c.qD` hash queries that `toZKIn` routes, those
  of the issuer, of the run of `πis.verify` and of `D`: one test of the region
  (`tRegion lam`) and one step of slack.

The section *Running-time transforms* lists the slack. -/
def anonPRedTime (kv tVerifyIs tSimIu tPred tRegion : ℕ → ℕ) (lam : ℕ) (c : AnonCost) : ℕ :=
  c.time + (anonCommitTime n lam + tSimIu lam) + anonUnblindTime tVerifyIs lam +
    c.qP * (anonPresentTime n tPred lam + 1) +
    (c.q₁ + c.q₂ + kv lam + c.qD) * (tRegion lam + 1)

/-- The running-time transform of `A″` (`anonIsRedSim` through `KSNDSimAdversary.toKSNDIn`),
declared: a table read off the code by hand. Nothing checks the table against the code.
Its terms, in order:
- `c.time`, the moves of the issuer, and the run of `D`, which `A″` does not make;
- the issuance request: as in `anonPRedTime`, the commitment (`anonCommitTime`) and
  `tSimIu lam`;
- the output, both branches: one addition `C' + Xᵣ` on an answer `(U', V', π_is)` of the
  issuer, and `defaultRisProof` without one, charged one run of `πis.prove`
  (`tProveIs lam`);
- for each of at most `c.q₁ + c.q₂` hash queries that `toKSNDIn` routes, those of the issuer:
  one test of the region (`tRegion lam`) and one step of slack. `A″` runs neither `D` nor a
  verifier, and it forwards its coin queries.

`defaultRisProof` is the result of the prover at the crs `H` on the statement
`(0, 0, 0, 0)` and the witness `(0, 0)` when every query of the prover is answered with a
default value, and `A″` makes no query for it. Computing it takes at most `tProveIs lam`
steps when `tProveIs lam` bounds the prover on every sequence of answers, a default answer
costing one step as an answer does. The proof is a constant of `A″` at `H`, so `A″` may
also hold it built in, as it holds the instance.

The section *Running-time transforms* lists the slack. -/
def anonIsRedTime (tSimIu tProveIs tRegion : ℕ → ℕ) (lam : ℕ) (c : AnonCost) : ℕ :=
  c.time + (anonCommitTime n lam + tSimIu lam) + (1 + tProveIs lam) +
    (c.q₁ + c.q₂) * (tRegion lam + 1)

/-! ## The supplied costs

The costed theorems take two records of supplied numbers, and each has the records of what is
assumed of it.
- `μCMZPrimitiveCosts`: the costs of the algorithms that the reductions run, with polynomial
  bounds (`μCMZPrimitiveCosts.PolyBounded`) and with the hash budgets that the code of the
  proof systems keeps (`μCMZPrimitiveCosts.BoundsHashQueries`).
- `μCMZSuppliedTimes`: the costs of the adversary families, with the inequalities between
  the times of the reductions and their tables (`μCMZSuppliedTimes.ReductionsBounded`). -/

/-- The supplied costs of the algorithms that the reductions run, as functions of the security
parameter: two hash budgets and six running times. Nothing ties a running time to the code. -/
structure μCMZPrimitiveCosts where
  /-- The hash budget of one run of `πp.prove`. -/
  kp : ℕ → ℕ
  /-- The hash budget of one run of `πis.verify`. -/
  kv : ℕ → ℕ
  /-- The running time of `πp.prove`. -/
  tProveP : ℕ → ℕ
  /-- The running time of `πis.verify`. -/
  tVerifyIs : ℕ → ℕ
  /-- The running time of the simulator of `ZKP_cmz.iu`. -/
  tSimIu : ℕ → ℕ
  /-- The running time of the prover behind `defaultRisProof`. -/
  tProveIs : ℕ → ℕ
  /-- The running time of one evaluation of a predicate. -/
  tPred : ℕ → ℕ
  /-- The running time of one test of the region of the simulator of `ZKP_cmz.iu`. -/
  tRegion : ℕ → ℕ

/-- Every component of the primitive costs `c` is polynomially bounded. -/
structure μCMZPrimitiveCosts.PolyBounded (c : μCMZPrimitiveCosts) : Prop where
  /-- `kp` is polynomially bounded. -/
  kp : Framework.PolyBounded c.kp
  /-- `kv` is polynomially bounded. -/
  kv : Framework.PolyBounded c.kv
  /-- `tProveP` is polynomially bounded. -/
  tProveP : Framework.PolyBounded c.tProveP
  /-- `tVerifyIs` is polynomially bounded. -/
  tVerifyIs : Framework.PolyBounded c.tVerifyIs
  /-- `tSimIu` is polynomially bounded. -/
  tSimIu : Framework.PolyBounded c.tSimIu
  /-- `tProveIs` is polynomially bounded. -/
  tProveIs : Framework.PolyBounded c.tProveIs
  /-- `tPred` is polynomially bounded. -/
  tPred : Framework.PolyBounded c.tPred
  /-- `tRegion` is polynomially bounded. -/
  tRegion : Framework.PolyBounded c.tRegion

/-- The code of the proof systems `Z` keeps the hash budgets of `c` at `n` attributes, at every
security parameter, every crs, `0` included, and every input. -/
structure μCMZPrimitiveCosts.BoundsHashQueries (c : μCMZPrimitiveCosts) : Prop where
  /-- One run of `πp.prove` makes at most `kp` hash queries. -/
  hkp_prove : ∀ lam H x w,
    IsQueryBoundP (((Z lam).p (n lam)).prove H x w) isHash (c.kp lam)
  /-- One run of `πis.verify` makes at most `kv` hash queries. -/
  hkv_verify : ∀ lam H x π, IsQueryBoundP ((Z lam).is.verify H x π) isHash (c.kv lam)

/-- The supplied costs of the anonymity adversaries and the supplied running times of the
adversaries of the three proof systems, each a function of the whole family. Nothing ties them
to the code. -/
structure μCMZSuppliedTimes where
  /-- The cost of a family of anonymity adversaries, without its instances. -/
  cost : (∀ lam, AdvAt Z gen lam) → ℕ → AnonCost
  /-- The running time of a family of zero-knowledge adversaries of `ZKP_cmz.iu`. -/
  timeIu : (∀ lam, IuAt Z gen n lam) → ℕ → ℕ
  /-- The running time of a family of zero-knowledge adversaries of `ZKP_cmz.p`. -/
  timeP : (∀ lam, PAt Z gen n lam) → ℕ → ℕ
  /-- The running time of a family of knowledge-soundness adversaries of `ZKP_cmz.is`. -/
  timeIs : (∀ lam, IsAt Z gen lam) → ℕ → ℕ

variable {Z gen n} in
/-- The supplied running time of each reduction is at most its table at the primitive costs `c`,
for every efficient family (`EffAnon`) whose instances are in the class `Inst`. `Piu` is the
region of the simulator of `ZKP_cmz.iu`, which `D′` and `A″` use. These are inequalities
between supplied numbers, and nothing checks them against the code. -/
structure μCMZSuppliedTimes.ReductionsBounded (T : μCMZSuppliedTimes Z gen n)
    (c : μCMZPrimitiveCosts) (Piu : ∀ lam, Region (HS lam))
    (Inst : (∀ lam, InstAt (F := F) gen n lam) → Prop) : Prop where
  /-- The time of `A′` is at most `anonIuRedTime`. -/
  htIu : ∀ A, EffAnon T.cost A → Inst (fun l => (A l).inst) → ∀ lam,
    T.timeIu (anonIuRedFam A) lam ≤
      anonIuRedTime n c.tVerifyIs c.tProveP c.tPred lam (T.cost (fun l => (A l).adv) lam)
  /-- The time of `D′` is at most `anonPRedTime`. -/
  htP : ∀ A, EffAnon T.cost A → Inst (fun l => (A l).inst) → ∀ lam,
    T.timeP (anonPRedFam Piu A) lam ≤
      anonPRedTime n c.kv c.tVerifyIs c.tSimIu c.tPred c.tRegion lam
        (T.cost (fun l => (A l).adv) lam)
  /-- The time of `A″` is at most `anonIsRedTime`. -/
  htIs : ∀ A, EffAnon T.cost A → Inst (fun l => (A l).inst) → ∀ lam,
    T.timeIs (anonIsRedFam Piu A) lam ≤
      anonIsRedTime n c.tSimIu c.tProveIs c.tRegion lam (T.cost (fun l => (A l).adv) lam)

/-! ## Steps, carriers and predicates

The costed theorems assume polynomial bounds on the auxiliary inputs of the tables.
Interpreting a table entry in terms of bit operations requires more. The carriers have
no encoding and a predicate has no description. This section explains the step counts
and what a caller would need to justify them for concrete groups, hashes and predicates.
These conventions are separate from the numerical inequalities `htIu`, `htP` and `htIs`.

**One step.** A table counts one step for each of:
- an addition, a subtraction or a scalar multiplication in `G lam`, whatever the scalar,
  and an equality test of two elements of `G lam`, a test against `0` included;
- a uniform draw from `F lam`, from its nonzero elements or from `G lam`; a vector in
  `Fin (n lam) → F lam` is `n lam` draws, one for each coordinate, as its sampler draws it;
- a query, whatever its argument: a `Prove` query costs one step whatever statement it
  holds, and a hash query one step whatever value it hashes;
- the answer of a routed hash query from the local table: the lookup and, at a point not
  yet in the table, the draw from the range of the hash and the insertion. This is the work
  of the random oracle of a game on a hash query, which costs one step.

An expression costs its operations each time the definition writes it, and a value bound by
`let` costs them once. Reading a coordinate of a vector or a component of a tuple, passing a
value and control flow cost nothing.

In this interpretation, `tProveP`, `tVerifyIs`, `tSimIu` and `tProveIs` bound single runs
of the corresponding algorithms, `tRegion` bounds a region test and `tPred` bounds a
predicate evaluation. To justify such a bound as a function of the security parameter
alone, the caller must cover all relevant inputs at that parameter. Count one step per
query and include the work a simulator does on its table.

A count that charges the lookup, the draw and the insertion one step each makes an answer
from the local table three steps. That is two more than the step counted for the query,
where the tables of `D′` and `A″` charge one more. Such a count is met by the same tables
with `tRegion lam + 1` in place of `tRegion lam`, which keeps a polynomial bound
(`PolyBounded.add`). So the transforms need no change for it (*Checks on the tables*).

The table, a cache in a game and in a reduction, is a function on the hash domain
(`HashSpec.Cache`), with no size. A local table holds at most the points of the routed
queries in the region and the points that the simulator of `ZKP_cmz.iu` programs: a
polynomial number of entries when the budgets are polynomial and the simulator programs a
polynomial number of points, which nothing here bounds. For one answer to be a
polynomial number of bit operations, a concrete reading owes a finite representation of the
table, with a lookup and an insertion polynomial in its number of entries and in the
length of an entry, and a draw from the range of the hash in polynomial time.

**The carriers.** `F`, `G` and `HS` are arbitrary families of types, and `gen` is any family
of elements. At each security parameter the classes make `G lam` a cyclic and simple group,
so a group of prime order, on which the field `F lam` acts (`Core/Group.lean`). They relate
no two security parameters and they fix no representation.
- There is no group generator. Nothing computes `G lam` and `gen lam` from `lam`. The order
  need not grow with `lam`, and it may be 2, where §3, p. 24 draws a group of odd prime
  order from `GrGen(1^λ)`. No hardness assumption is made on the group: the bound of
  Theorem 5.8 has the three advantages of the proof systems and no term for the group.
- There is no encoding. An element has no length. A hash domain `(HS lam).Dom` is any type
  with decidable equality, where the paper hashes strings, and a hash range is any type with
  uniform sampling. `Core/Hash.lean` states what an encoding of a hash domain owes.

For one step to be a number of bit operations polynomial in `lam`, a concrete instantiation
owes: encodings of the elements of `F lam` and of `G lam` and of the hashed values, of
length polynomial in `lam`; the group operations and the equality tests on these encodings
in polynomial time; draws that are exactly uniform, as the games draw with `$ᵗ`; and
`gen lam` computed from `lam`. A family whose order does not grow is not excluded: no
statement here needs the order to grow, and a premise on a proof system may fail for it.

**The predicates.** A predicate is a Boolean function on attribute vectors (`Policy`). At
`lam` the predicates are a finite type with `2 ^ (card (F lam) ^ n lam)` members. A
predicate holds no description, so it has no size, and two descriptions of one function are
one predicate. Definition 4.1 (§4.1, p. 28) asks a predicate efficiently computable, in
a family closed under conjunction. Here the family is every function, and nothing records
an algorithm. Closure under conjunction bounds no cost: the conjunction of a predicate with
itself is the same predicate.

A reduction meets a predicate in these places.
- The predicate `φ` of the instance is a constant of the three reductions. The issuer
  receives it in `prepare`, inside the `time` of its cost. `A′` passes it in the statement
  of its `Prove` query: one step. `D′` and `A″` pass it in the statement of their simulation
  query, which `toZKIn` and `toKSNDIn` answer with one run of the simulator of `ZKP_cmz.iu`:
  `tSimIu lam`. The issuance code has no separate test of `φ m`.
- For each `Present` query of `D`, `A′` and `D′` return `none` if there is no credential.
  Otherwise they test the requested predicate `φ'` on `m` once (`tPred lam`).
- If the test succeeds, `A′` runs `πp.prove` on a statement with `φ'` (`tProveP lam`).
  `D′` passes that statement in one `Prove` query (one step).
- `A″` runs no `D`: its table reads neither `tPred` nor the `Present` budget.

For fixed `B` and `lam`, each table gives the same number for all instance families.
The cost reads only `B`, and the other inputs depend only on `lam`. The time inequalities
compare this number with the supplied time of each reduction only for pairings that meet
both `EffAnon` and `Inst`. Treating a predicate as one object in the table does not by
itself prove any of these inequalities.

**Charging for the issuance predicate.** Take `Inst` to allow all families. Suppose `enc`
assigns distinct bit strings to distinct policies (`henc`) and `timeIu` covers the length
of the issuance policy's encoding for every paired family (`hlen`). Fix an instance family
`inst` and an adversary family `B` with polynomial cost (`hB`) that keeps its reachable
budgets at every instance (`hBud`). At each `lam` put `N = card (F lam) ^ n lam`. Holding
the vector `m` fixed leaves `2 ^ (N - 1)` policies true at `m`, one free bit at each other
vector. Fewer binary strings have length below `N - 1`. Some valid policy therefore needs
at least `N - 1` bits. Padding can make every description longer.

Choose such a policy at each parameter, keeping the rest of `inst` fixed. The resulting
pair still meets `EffAnon`, so `htIu` forces the table for `B` to be at least `N - 1`.
This contradicts a polynomial upper bound on the table if `N - 1` has no polynomial
bound. This happens for `n lam = lam`, or for `n lam = 1` and `card (F lam) ≥ 2 ^ lam`.
The upper bound follows from `hB` and polynomial bounds on `n`, `tVerifyIs`, `tProveP`
and `tPred` (`anonIuRedTime_costClassMap`).
The example below proves the lower bound for `A′`. Similar arguments for `D′` and `A″`
would require corresponding length charges and are not formalized here.

**What a family of described predicates owes.** A caller can use `Inst` to require
`size lam (inst lam).φ ≤ L lam` at every parameter. Suppose `hcharge` bounds the time
of `A′` by its table plus the issuance predicate's size for every paired family. Then
adding `L` to `tVerifyIs` raises the table by exactly `L` and suffices on this class.
This uses only the size bound and arithmetic. An arbitrary `Inst` need not supply a common
polynomial size bound. The source cost can include a common allowance, but cannot read
the particular instance. A concrete application still needs an encoding, an evaluator
and time bounds for passing the statement to `Prove` and simulating on it.

The class alone cannot constrain the adaptive predicates that `D` sends to `Present`.
For a concrete time bound, account for evaluating those requests and for running
`πp.prove` on successful presentations in `A′`. This needs bounds covering the requests
that can occur. For example, a machine that writes one bit per step can issue only
descriptions as long as its running time permits. No such machine model is assumed here.

The last examples in *Checks on the predicates* move these charges into `c.time`
separately. At a fixed parameter, `A′` needs the increment `c.qP * (tPred + tProveP)`
for equality, and `D′` needs only `c.qP * tPred`. For one shared cost, add the first
increment and set both charges to zero in the tables. This preserves the total for `A′`,
raises that for `D′` by `c.qP * tProveP` and raises that for `A″` by the full increment.
All three totals thus still bound what the old totals covered. The increment is
polynomially bounded when the inputs `c.qP`, `tPred` and `tProveP` are. -/

/-! ## The cost of the simulator

No statement here bounds the running time of `μCMZAnonSimulator`. Definition 4.4 (§4.3,
p. 30) asks for a simulator and puts no bound on its running time, and the simulator of
Theorem 5.8 runs the extractor `extIs`, which carries no running time: with
`TraceExtractor.choose` the simulator is not an algorithm (departure 1 of
`KVAC/Schemes/MicroCMZ/Anonymity.lean`). The anonymity of the theorems is relative to this
simulator, whatever its running time. Against a distinguisher with at most `qP` `Present`
queries, the simulator takes at most `T₁ + T₂ + qP * T_P` steps, counted as in the section
*Steps, carriers and predicates*:
- `T₁`, for `Sim.I₁`: one draw of `C'` from `G lam` and one run of `simIu` on the table of
  the game;
- `T₂`, for `Sim.I₂`: the test `U' = 0`, one addition `C' + Xᵣ`, one read of the table, one
  run of `πis.verify` with its hash queries answered from the table of the game (at most
  `kv lam` answers), one run of `extIs` on the statement, the proof and the table, and the
  test of `R_cmz.is` on the witness: four scalar multiplications, one addition and three
  equality tests;
- `T_P`, for `Sim.P` on a `Present` query that holds: one nonzero draw for `u'`, one draw of
  `C_V` from `G lam`, `n lam` draws for `γ`, `3 * n lam + 6` group operations with `U'`
  computed once, and one run of `simP` on the table of the game.

Three of these costs are not arguments of any statement: the running time of `simP`, the
running time of `extIs`, and the number of points that `simIu` and `simP` program, which sets
the size of the table. With polynomial bounds on these, on `tSimIu`, `tVerifyIs`, `kv` and
`n`, and on the budgets of the adversary, the sum is polynomial.

The bound on `extIs` is the one in doubt. The Fiat–Shamir proofs of §9 of the paper (p. 77)
have simulators that sample a proof and program one point of the table. For extraction, §9
asks that the simulator extract a witness without rewinding, and it proves this in the
algebraic group model, from the algebraic representations of the group elements that the
adversary outputs. A trace extractor receives the statement, the proof and the table, and no
such representation. The table is a function on the hash domain, with no size, so an
efficient `extIs` also needs the table as its finitely many entries and a running time
polynomial in their number. -/

/-! ## Checks on the efficiency classes

The examples check, on the definitions, what the section *Efficiency classes* states about
a running time and about the budgets. -/

/-- `2 ^ lam` has no polynomial bound. -/
private theorem not_polyBounded_two_pow : ¬ PolyBounded (fun lam => 2 ^ lam) := by
  rintro ⟨c, d, h⟩
  have key : ∀ᶠ k : ℕ in Filter.atTop, ((2 * c + 1 : ℕ) : ℝ) * (k : ℝ) ^ d < (2 : ℝ) ^ k := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) (by norm_num)
    have hpos : (0 : ℝ) < 1 / ((2 * c + 1 : ℕ) : ℝ) := by positivity
    filter_upwards [ht.eventually (gt_mem_nhds hpos)] with k hk
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hk
    linarith
  obtain ⟨k, hk, hk1⟩ := (key.and (Filter.eventually_ge_atTop 1)).exists
  have h3 : 1 ≤ k ^ d := Nat.one_le_pow _ _ hk1
  have h4 : 2 ^ k ≤ (2 * c + 1) * k ^ d := by nlinarith [h k]
  have h5 : (2 : ℝ) ^ k ≤ ((2 * c + 1 : ℕ) : ℝ) * (k : ℝ) ^ d := by exact_mod_cast h4
  linarith

/-- A running time without a polynomial bound empties the class: with the running time
`2 ^ lam` at every family, no family is in `EffAnon`, whatever its code and its budgets. -/
example (q₁ q₂ qD qP : ℕ) (A : ∀ lam, AnonAt Z gen n lam) :
    ¬ EffAnon (fun _ lam => ⟨2 ^ lam, q₁, q₂, qD, qP⟩) A := by
  rintro ⟨⟨b, ⟨hb, -⟩, hle⟩, -⟩
  exact not_polyBounded_two_pow (hb.mono fun lam => (hle lam).1)

/-- A constant cost excludes no family by its running time: membership in `EffAnon` is
then budget compliance alone, whatever the family computes. -/
example (c : AnonCost) (A : ∀ lam, AnonAt Z gen n lam) :
    EffAnon (fun _ _ => c) A ↔ ∀ lam, (A lam).ReachBudgeted c :=
  ⟨fun h => h.2, fun h => ⟨⟨fun _ => c, ⟨.const _, .const _, .const _, .const _, .const _⟩,
    fun _ => le_rfl⟩, h⟩⟩

/-- No running time relaxes the budgets: a family of `EffAnon` keeps, at its instances,
the budgets of a family of costs with five polynomially bounded components. -/
example (cost : (∀ lam, AdvAt Z gen lam) → ℕ → AnonCost)
    (A : ∀ lam, AnonAt Z gen n lam) (h : EffAnon cost A) :
    ∃ b : ℕ → AnonCost, PolyBoundedCost b ∧ ∀ lam, (A lam).ReachBudgeted (b lam) := by
  obtain ⟨⟨b, hb, hle⟩, hbud⟩ := h
  refine ⟨b, hb, fun lam => ?_⟩
  obtain ⟨-, h1, h2, h3, h4⟩ := hle lam
  obtain ⟨b1, b2, b3, b4⟩ := hbud lam
  exact ⟨b1.mono h1, fun pre hpre μ => (b2 pre hpre μ).mono h2,
    fun pre hpre μ r hr => (b3 pre hpre μ r hr).mono h3,
    fun pre hpre μ r hr => (b4 pre hpre μ r hr).mono h4⟩

/-! ## Checks on the budgets

The examples check, on the definitions, what the section *Efficiency classes* states about
the states at which the budgets are asked. -/

/-- `k` hash queries at the point `d`, one after the other. -/
private def hashQueries {H : HashSpec} (d : H.Dom) : ℕ → OracleComp (ZKRO H) Unit
  | 0 => pure ()
  | k + 1 => do let _ ← query (spec := ZKRO H) (Sum.inr d); hashQueries d k

/-- `k` hash queries keep the hash budget `b` exactly when `k ≤ b`. -/
private theorem isQueryBoundP_hashQueries {H : HashSpec} (d : H.Dom) (k b : ℕ) :
    IsQueryBoundP (hashQueries d k) isHash b ↔ k ≤ b := by
  induction k generalizing b with
  | zero => simp [hashQueries]
  | succ k ih =>
    refine (isQueryBoundP_query_bind_iff isHash (Sum.inr d) _ b).trans ?_
    simp only [isHash, Sum.isRight_inr, not_true_eq_false, false_or, if_true]
    constructor
    · rintro ⟨hb, h⟩
      have := (ih (b - 1)).1 (h (SampleableType.selectElem (β := H.Rng)).defaultResult)
      omega
    · exact fun h => ⟨by omega, fun _ => (ih (b - 1)).2 (by omega)⟩

/-- A counted query needs a positive budget even when its answer is not used. -/
example {H : HashSpec} (d : H.Dom) {α : Type} (x : α) :
    ¬ IsQueryBoundP (do let _ ← query (spec := ZKRO H) (Sum.inr d); pure x :
      OracleComp (ZKRO H) α) isHash 0 := fun h => by
  simpa [isHash] using ((isQueryBoundP_query_bind_iff isHash (Sum.inr d) _ 0).1 h).1

/-- The budgets are asked at unreachable states. Take the issuer with a natural number as its
private state, whose `prepare` returns `0` and whose `respond` makes as many hash queries as
its private state, and any `D`. On the runs of the interaction, `prepare` and `respond` keep
zero hash budgets, and the pair keeps the budgets of a cost exactly when `D` keeps them. At
every state, the pair keeps the budgets of no cost. So the classes, which ask the budgets on
the runs (`BudgetedFam`), do not exclude it, and `AnonAt.Budgeted` would. -/
example (lam : ℕ) (d : (HS lam).Dom) (inst : InstAt (F := F) gen n lam)
    (D : AnonDistinguisher (HS lam)
      ((Z lam).credential (gen lam))
      (fun _ => Unit))
    (μ : ((Z lam).credential (gen lam)).IssueMsg
      (secParam := lam) (n := n lam) inst.H) (c : AnonCost) :
    let a : AnonAt Z gen n lam := ⟨inst,
      ⟨{ Pre := fun _ => ℕ, StA := fun _ => Unit, prepare := fun _ _ _ _ _ => pure 0,
         respond := fun _ pre _ => do hashQueries d pre; pure (none, ()) }, D⟩⟩
    (a.ReachBudgeted { c with q₁ := 0, q₂ := 0 } ↔
      (∀ r, IsQueryBoundP (D.run (secParam := lam) (n := n lam) inst.H r) isHashIn c.qD) ∧
        ∀ r, IsQueryBoundP (D.run (secParam := lam) (n := n lam) inst.H r) isOwn c.qP) ∧
      ¬ a.Budgeted c := by
  intro a
  refine ⟨⟨fun h => ⟨fun r => ?_, fun r => ?_⟩, fun ⟨hD, hP⟩ => ?_⟩, fun h => ?_⟩
  · exact h.2.2.1 0 (by simp [a]) μ (none, r) (by simp [a, hashQueries])
  · exact h.2.2.2 0 (by simp [a]) μ (none, r) (by simp [a, hashQueries])
  · refine ⟨trivial, fun pre hpre _ => ?_, fun _ _ _ r _ => hD r.2, fun _ _ _ r _ => hP r.2⟩
    obtain rfl : pre = 0 := by simpa [a] using hpre
    simp [a, hashQueries]
  · replace h := h.2.1 (c.q₂ + 1) μ
    simp only [a, bind_pure_comp, isQueryBoundP_map_iff] at h
    have := (isQueryBoundP_hashQueries d _ _).1 h
    omega

/-! ## Checks on the predicates

The examples check, on the definitions, what the section *Steps, carriers and predicates*
states about the type of predicates, about a running time that charges a description or a
size, with and without a class of instances, and about the two ways to charge a request of
`D`. -/

/-- Descriptions by lists of bits that tell the predicates on `k` attributes over `K` apart:
some predicate has a description of `card K ^ k` bits or more. There are `2 ^ (card K ^ k)`
predicates and fewer shorter lists. -/
private theorem exists_le_length_of_injective {K : Type} [Fintype K] {k : ℕ}
    (enc : Policy K k → List Bool) (h : Function.Injective enc) :
    ∃ φ : Policy K k, Fintype.card K ^ k ≤ (enc φ).length := by
  classical
  by_contra hcon
  replace hcon : ∀ φ, (enc φ).length < Fintype.card K ^ k := fun φ =>
    not_le.1 fun hle => hcon ⟨φ, hle⟩
  -- a shorter description is a length below `card K ^ k` and a vector of that length
  have key : Fintype.card (Policy K k) ≤
      Fintype.card (Σ l : Fin (Fintype.card K ^ k), List.Vector Bool l) :=
    Fintype.card_le_of_injective (fun φ => ⟨⟨(enc φ).length, hcon φ⟩, ⟨enc φ, rfl⟩⟩)
      fun φ ψ hφψ => h (congrArg
        (fun s : Σ l : Fin (Fintype.card K ^ k), List.Vector Bool l => s.2.1) hφψ)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_sigma] at key
  simp only [card_vector, Fintype.card_bool] at key
  rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l) (Fintype.card K ^ k),
    Nat.geomSum_eq le_rfl (Fintype.card K ^ k), show (2 : ℕ) - 1 = 1 from rfl, Nat.div_one] at key
  exact absurd key (not_le.2 (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos))

/-- The same among the predicates that hold at one attribute vector `m`, the predicates of
the instances with `m`: one of them has a description of `card K ^ k - 1` bits or more. -/
private theorem exists_le_length_of_injective_of_holds {K : Type} [Fintype K] {k : ℕ}
    (enc : Policy K k → List Bool) (h : Function.Injective enc) (m : Fin k → K) :
    ∃ φ : Policy K k, φ m = true ∧ Fintype.card K ^ k - 1 ≤ (enc φ).length := by
  classical
  -- describe `φ` by its value at `m` and by the description of `φ` set to `true` at `m`
  let force : Policy K k → Policy K k := fun φ m' => if m' = m then true else φ m'
  have hinj : Function.Injective fun φ : Policy K k => φ m :: enc (force φ) := by
    intro φ ψ hφψ
    obtain ⟨h0, h1⟩ := List.cons.inj hφψ
    funext m'
    by_cases hm : m' = m
    · rw [hm]; exact h0
    · simpa only [force, if_neg hm] using congrFun (h h1) m'
  obtain ⟨φ, hφ⟩ := exists_le_length_of_injective _ hinj
  refine ⟨force φ, if_pos rfl, ?_⟩
  rw [List.length_cons] at hφ
  omega

/-- The predicates on `k` attributes over `K` are a finite type with `2 ^ (card K ^ k)`
members: every Boolean function on attribute vectors is one. -/
example {K : Type} [Fintype K] [DecidableEq K] {k : ℕ} :
    Fintype.card (Policy K k) = 2 ^ (Fintype.card K ^ k) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]

/-- Closure under conjunction bounds no size: the conjunction of a predicate with itself is
the same predicate. -/
example {K : Type} {k : ℕ} (φ : Policy K k) : andPolicy φ φ = φ :=
  funext fun m => Bool.and_self (φ m)

/-- With `lam` attributes at the security parameter `lam`, over types with two elements or
more, as a field has, no polynomially bounded `L` bounds the length of the descriptions. -/
example {K : ℕ → Type} [∀ lam, Fintype (K lam)] (hK : ∀ lam, 2 ≤ Fintype.card (K lam))
    (enc : ∀ lam, Policy (K lam) lam → List Bool) (h : ∀ lam, Function.Injective (enc lam))
    (L : ℕ → ℕ) (hL : ∀ lam φ, (enc lam φ).length ≤ L lam) : ¬ PolyBounded L := fun hpoly =>
  not_polyBounded_two_pow (hpoly.mono fun lam => by
    obtain ⟨φ, hφ⟩ := exists_le_length_of_injective (enc lam) (h lam)
    exact (Nat.pow_le_pow_left (hK lam) lam).trans (hφ.trans (hL lam φ)))

/-- A constant number of attributes does not bound the length: with one attribute, over
types with `2 ^ lam` elements or more, no polynomially bounded `L` bounds it. -/
example {K : ℕ → Type} [∀ lam, Fintype (K lam)] (hK : ∀ lam, 2 ^ lam ≤ Fintype.card (K lam))
    (enc : ∀ lam, Policy (K lam) 1 → List Bool) (h : ∀ lam, Function.Injective (enc lam))
    (L : ℕ → ℕ) (hL : ∀ lam φ, (enc lam φ).length ≤ L lam) : ¬ PolyBounded L := fun hpoly =>
  not_polyBounded_two_pow (hpoly.mono fun lam => by
    obtain ⟨φ, hφ⟩ := exists_le_length_of_injective (enc lam) (h lam)
    exact (hK lam).trans ((pow_one _).symm.le.trans (hφ.trans (hL lam φ))))

/-- Suppose `htIu` holds on `EffAnon` with all instance families allowed. At each `lam`,
`henc` makes the bit encoding injective and `hlen` charges its length to `A′` for every
paired family. Fix `B` of polynomial cost (`hB`) with reachable budgets at every instance
(`hBud`). In the supplied family `inst` we may substitute any predicate holding at the
chosen `m` at each parameter. Among these, some predicate needs at least
`card (F lam) ^ n lam - 1` bits. The same lower bound follows for the table of `B`. -/
example (tVerifyIs tProveP tPred : ℕ → ℕ)
    (cost : (∀ lam, AdvAt Z gen lam) → ℕ → AnonCost)
    (timeIu : (∀ lam, IuAt Z gen n lam) → ℕ → ℕ)
    (htIu : ∀ A, EffAnon cost A → ∀ lam,
      timeIu (anonIuRedFam A) lam ≤
        anonIuRedTime n tVerifyIs tProveP tPred lam (cost (fun l => (A l).adv) lam))
    (enc : ∀ lam, Policy (F lam) (n lam) → List Bool) (henc : ∀ lam, Function.Injective (enc lam))
    (hlen : ∀ (A : ∀ lam, AnonAt Z gen n lam) (lam : ℕ),
      (enc lam (A lam).inst.φ).length ≤ timeIu (anonIuRedFam A) lam)
    (B : ∀ lam, AdvAt Z gen lam)
    (hB : SecurityGame.EfficientFor cost PolyBoundedCost B)
    (hBud : ∀ lam (i : InstAt (F := F) gen n lam),
      (AnonAt.mk i (B lam)).ReachBudgeted (cost B lam))
    (inst : ∀ lam, InstAt (F := F) gen n lam) (lam : ℕ) :
    Fintype.card (F lam) ^ n lam - 1 ≤
      anonIuRedTime n tVerifyIs tProveP tPred lam (cost B lam) := by
  -- at every security parameter, a predicate with a long description that holds at `m`
  choose φ hφ hlong using fun l =>
    exists_le_length_of_injective_of_holds (enc l) (henc l) (inst l).m
  let A : ∀ lam, AnonAt Z gen n lam :=
    fun l => ⟨{ inst l with φ := φ l, hφ := hφ l }, B l⟩
  exact (hlong lam).trans ((hlen A lam).trans (htIu A ⟨hB, fun l => hBud l _⟩ lam))

/-- Assume `hcharge` for every paired family `A`. The time of `A′` is at most the table
plus the size of the issuance predicate. On families where this size is at most `L lam`
at each `lam`, adding `L` to `tVerifyIs` suffices for `htIu` because the table counts
`tVerifyIs` once. The proof does not use efficiency. The sum is polynomially bounded
if both summands are (`PolyBounded.add`). This calculation supplies no encoding,
evaluation algorithm or measurement of running time. -/
example (tVerifyIs tProveP tPred L : ℕ → ℕ)
    (cost : (∀ lam, AdvAt Z gen lam) → ℕ → AnonCost)
    (timeIu : (∀ lam, IuAt Z gen n lam) → ℕ → ℕ)
    (size : ∀ lam, Policy (F lam) (n lam) → ℕ)
    (hcharge : ∀ (A : ∀ lam, AnonAt Z gen n lam) (lam : ℕ),
      timeIu (anonIuRedFam A) lam ≤
        anonIuRedTime n tVerifyIs tProveP tPred lam (cost (fun l => (A l).adv) lam) +
          size lam (A lam).inst.φ) :
    ∀ A, EffAnon cost A → (∀ lam, size lam (A lam).inst.φ ≤ L lam) →
      ∀ lam, timeIu (anonIuRedFam A) lam ≤
        anonIuRedTime n (fun l => tVerifyIs l + L l) tProveP tPred lam
          (cost (fun l => (A l).adv) lam) := by
  intro A _ hInst lam
  have hL : ∀ c : AnonCost, anonIuRedTime n (fun l => tVerifyIs l + L l) tProveP tPred lam c =
      anonIuRedTime n tVerifyIs tProveP tPred lam c + L lam := fun c => by
    simp only [anonIuRedTime, anonUnblindTime]; ring
  exact ((hcharge A lam).trans (Nat.add_le_add_left (hInst lam) _)).trans_eq (hL _).symm

/-- The work of `A′` on the requests of `D` is charged in the table or in the cost, for the
same number: the transform at `tPred` and `tProveP` is the transform at zero of the cost with
`c.qP * (tPred lam + tProveP lam)` more running time. -/
example (tVerifyIs tProveP tPred : ℕ → ℕ) (lam : ℕ) (c : AnonCost) :
    anonIuRedTime n tVerifyIs tProveP tPred lam c =
      anonIuRedTime n tVerifyIs (fun _ => 0) (fun _ => 0) lam
        { c with time := c.time + c.qP * (tPred lam + tProveP lam) } := by
  simp only [anonIuRedTime, anonPresentTime]
  ring

/-- The same for `D′` and `tPred`. -/
example (kv tVerifyIs tSimIu tPred tRegion : ℕ → ℕ) (lam : ℕ) (c : AnonCost) :
    anonPRedTime n kv tVerifyIs tSimIu tPred tRegion lam c =
      anonPRedTime n kv tVerifyIs tSimIu (fun _ => 0) tRegion lam
        { c with time := c.time + c.qP * tPred lam } := by
  simp only [anonPRedTime, anonPresentTime]
  ring

/-- `A″` runs no `D`: its transform reads neither the `Present` budget nor the hash budget
of `D`, and it takes no running time of a predicate. -/
example (tSimIu tProveIs tRegion : ℕ → ℕ) (lam : ℕ) (c : AnonCost) (qD qP : ℕ) :
    anonIsRedTime n tSimIu tProveIs tRegion lam { c with qD := qD, qP := qP } =
      anonIsRedTime n tSimIu tProveIs tRegion lam c := rfl

/-! ## Checks on the tables

The first three examples write each table out in full, with the counts of its phases, by
`rfl`: the phases are names for these terms and change no number. The other two check, on the
definitions, what the section *Steps, carriers and predicates* states about a count that
charges an answer from the local table in three steps: the transforms of `D′` and `A″` at
`tRegion + 1` add one step for each routed query. -/

/-- The table of `A′` in full. -/
example (tVerifyIs tProveP tPred : ℕ → ℕ) (lam : ℕ) (c : AnonCost) :
    anonIuRedTime n tVerifyIs tProveP tPred lam c =
      c.time + (1 + (2 * n lam + 2) + 1) + (tVerifyIs lam + 1 + 6) +
        c.qP * (tPred lam + (n lam + 2) + (6 * n lam + 6) + tProveP lam) := rfl

/-- The table of `D′` in full. -/
example (kv tVerifyIs tSimIu tPred tRegion : ℕ → ℕ) (lam : ℕ) (c : AnonCost) :
    anonPRedTime n kv tVerifyIs tSimIu tPred tRegion lam c =
      c.time + (1 + (2 * n lam + 2) + tSimIu lam) + (tVerifyIs lam + 1 + 6) +
        c.qP * (tPred lam + (n lam + 2) + (6 * n lam + 6) + 1) +
        (c.q₁ + c.q₂ + kv lam + c.qD) * (tRegion lam + 1) := rfl

/-- The table of `A″` in full. -/
example (tSimIu tProveIs tRegion : ℕ → ℕ) (lam : ℕ) (c : AnonCost) :
    anonIsRedTime n tSimIu tProveIs tRegion lam c =
      c.time + (1 + (2 * n lam + 2) + tSimIu lam) + (1 + tProveIs lam) +
        (c.q₁ + c.q₂) * (tRegion lam + 1) := rfl

/-- The transform of `D′` at `tRegion + 1` adds one step for each of the
`c.q₁ + c.q₂ + kv lam + c.qD` hash queries that `toZKIn` routes. -/
example (kv tVerifyIs tSimIu tPred tRegion : ℕ → ℕ) (lam : ℕ) (c : AnonCost) :
    anonPRedTime n kv tVerifyIs tSimIu tPred (fun l => tRegion l + 1) lam c =
      anonPRedTime n kv tVerifyIs tSimIu tPred tRegion lam c + (c.q₁ + c.q₂ + kv lam + c.qD) := by
  simp only [anonPRedTime]
  ring

/-- The transform of `A″` at `tRegion + 1` adds one step for each of the `c.q₁ + c.q₂` hash
queries that `toKSNDIn` routes. -/
example (tSimIu tProveIs tRegion : ℕ → ℕ) (lam : ℕ) (c : AnonCost) :
    anonIsRedTime n tSimIu tProveIs (fun l => tRegion l + 1) lam c =
      anonIsRedTime n tSimIu tProveIs tRegion lam c + (c.q₁ + c.q₂) := by
  simp only [anonIsRedTime]
  ring

/-! ## Checks on the attribute count

Definition 4.2 (§4.1, p. 28) gives setup a positive number of attributes, and Definition 4.4
(§4.3, p. 30) asks `n ≤ poly(λ)`. The statements over the security parameter take any
`n : ℕ → ℕ`, with `PolyBounded n` where a polynomial bound is asked. `PolyBounded` admits
`n lam = 0` at some or at every `lam`, and it does not ask `n` to be monotone. The examples
check both, and what an instance is at zero attributes. -/

/-- No attribute at any security parameter is a polynomially bounded attribute count. -/
example : PolyBounded (fun _ => 0) := PolyBounded.const 0

/-- An attribute count that is `0` at the even security parameters and `lam` at the odd ones
is polynomially bounded, and it is not monotone. -/
example : PolyBounded (fun lam => if lam % 2 = 0 then 0 else lam) ∧
    ¬ Monotone (fun lam : ℕ => if lam % 2 = 0 then 0 else lam) := by
  refine ⟨⟨1, 1, fun lam => ?_⟩, fun h => absurd (h (show (1 : ℕ) ≤ 2 by decide)) (by decide)⟩
  rw [pow_one, one_mul]
  exact (ite_le_sup _ _ _).trans (sup_le (Nat.zero_le _) (Nat.le_succ lam))

/-- At zero attributes there is one attribute vector, the empty one, and a predicate that
holds of it is `trivialPolicy`. So an instance hides no attribute; the statements still bound
the advantage against the simulator, whose messages must look like the user's. -/
example (lam : ℕ) (m m' : Fin 0 → F lam) (φ : Policy (F lam) 0) (hφ : φ m = true) :
    m' = m ∧ φ = trivialPolicy :=
  ⟨Subsingleton.elim _ _, funext fun x => by rw [Subsingleton.elim x m, hφ]; rfl⟩

end KVAC.Schemes.MicroCMZ
