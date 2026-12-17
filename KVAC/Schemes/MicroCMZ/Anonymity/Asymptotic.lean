/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity.Cost
import KVAC.Schemes.MicroCMZ.Anonymity.Statements
import KVAC.Schemes.MicroCMZ.Anonymity.CostClasses
import KVAC.Schemes.MicroCMZ.Anonymity.Budgets

/-!
# Theorem 5.8 over the security parameter

O24 Theorem 5.8 (§5.4, p. 40) states that μCMZ is anonymous for `n = poly(λ)`
attributes. The results here are conditional. `μCMZ_anonymity_secureAgainst` covers
adversary families paired with instances, subject to `EffAnon` and `Inst`.
`μCMZ_anonymity_negligible` fixes one adversary family of polynomial cost that keeps
its budgets throughout `Inst`, then takes an instance family in that class. Both
results use the same hypotheses `hgen` to `hksndIs`. They follow from
`μCMZ_anonymity_negligible_of_reductions`, which uses no cost or class.

At each security parameter the three reductions use the fixed credential crs of the instance
under convention (β) of the crs annex of issue #274. The cost-free theorem assumes
negligibility for the three reductions of one given family. The other two assume it for
each admitted proof-system adversary family, with a bound that may depend on the family.
The docstring of `μCMZ_anonymity_secureAgainst` compares these premises with §3.3.

In the three theorems anonymity is with respect to `μCMZAnonSimulator`, whose running time
no statement bounds: it runs `extIs`, which carries no running time (`Cost.lean`, *The cost
of the simulator*).

Two readings of Definition 4.4 hold in the three theorems.
- The attribute count `n` is any function of the security parameter, with `PolyBounded n`
  where a polynomial bound is asked (`hn`). It may be `0` at some or at every security
  parameter, where Definition 4.2 (§4.1, p. 28) gives setup a positive count, and it need
  not be monotone. The theorems hold at every such `n`, so at every positive one, and their
  proofs use no positivity (`Cost.lean`, *Checks on the attribute count*).
- The oracle `Present` answers a request `φ'` with a presentation under `φ'`, honest or
  simulated, where the printed oracle presents under the predicate `φ` of the issuance. The
  oracle checks `φ'(m) = 1`, and `φ'` is part of the statement of `π_p`, so with `φ' ≠ φ`
  that both hold of `m` the two readings present different statements. For every pair
  of adversaries the queried reading gives the printed one, through a wrapper that
  stores `m` and `φ`, evaluates `φ'(m)` at each request and forwards the other queries
  (`Framework/Anonymity.lean`, an argument on paper). To transfer a theorem here, the
  wrapped family must meet the hypotheses that the theorem places on the adversary
  family, which no statement here shows.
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

/-- **O24 Theorem 5.8 over the security parameter, without a cost.** Let `A` be any family
of anonymity adversaries with their instances. If the advantages of the families of the
reductions `A′`, `D′` and `A″` of `A` at its instances (`anonIuRedFam`, `anonPRedFam` and
`anonIsRedFam`), each in the game of its proof system, are negligible (`hIu`, `hP` and
`hIs`), then the anonymity advantage of `A` with
respect to `μCMZAnonSimulator` is negligible. The other hypotheses are `gen lam ≠ 0` and
the part of the condition of Remark 5.9 that hybrids H2 and H3 use, at every security
parameter, with regions indexed by the security parameter (`hgen` to `hiu_p`). Each
confinement hypothesis is asked at every nonzero `H` and, at each, of the algorithms run at
the crs `H` only, as in `μCMZ_anonymity` (departure 4 of `Anonymity.lean`). A proof system
that leaves its region at the crs `0` only meets them. The regions do not depend on `H`;
regions that depend on `H` as well would allow more proof systems. At each security
parameter the inequality is `μCMZ_anonymity`. In
`hIu`, `hP` and `hIs` each advantage is taken at the crs of the instance of `A`, which is
fixed and not sampled, for the relation of its view exactly, and `hIs` is about the
extractor `extIs` that the simulator runs.

The statement has no efficiency class, no supplied running time and no query budget, and
`n` is any function of the security parameter. To conclude anonymity from the bound, the
paper leaves implicit that the three reductions of an efficient adversary are efficient.
Here that step is the three premises: a caller that knows a proof system secure against a
set of adversary families owes that the reduced family of `A` is in that set. The reduced
family at `lam` has the instance of `A lam` built in: the crs of the instance is the crs
of its game, and the keys, the attribute vector and the predicate of the instance are
constants of its code. `μCMZ_anonymity_secureAgainst` derives the three premises for the
classes of `Cost.lean`, from assumed inequalities on running times and from derived query
budgets.

Applied at every family, the statement has the form of the statistical anonymity of
Definition 4.4 (§4.3, p. 30), which the paper draws from the bound after Theorem 5.2
(§5.2, p. 35): if the three advantages are negligible for every family, then so is the
anonymity advantage of every family.

The statement bounds no running time of `μCMZAnonSimulator` (`Cost.lean`, *The cost of the
simulator*). -/
theorem μCMZ_anonymity_negligible_of_reductions
    (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k))
    (simP : ∀ lam k, RpSimulator (HS lam) (πp lam k))
    (extIs : ∀ lam, RisExtractor (HS lam) (πis lam))
    (hgen : ∀ lam, gen lam ≠ 0) (Piu Pis Pp : ∀ lam, Region (HS lam))
    (hiuSim : ∀ lam (H : G lam), H ≠ 0 → ∀ x : RiuStmt (G lam) (F lam) (n lam),
      (Piu lam).Confined (simIu lam (n lam) H x))
    (hisVerify : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RisStmt (G lam)) (π : (πis lam).Proof),
      (Pis lam).Confined (simulateQ (zkROImpl (HS lam)) ((πis lam).verify H x π)))
    (hext : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RisStmt (G lam)) (π : (πis lam).Proof)
      (c : (HS lam).Cache), extIs lam H x π c = extIs lam H x π ((Pis lam).restrict c))
    (hpProve : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RpStmt (G lam) (F lam) (n lam))
      (w : RpWitness (F lam) (n lam)),
      (Pp lam).Confined (simulateQ (zkROImpl (HS lam)) ((πp lam (n lam)).prove H x w)))
    (hpSim : ∀ lam (H : G lam), H ≠ 0 → ∀ x : RpStmt (G lam) (F lam) (n lam),
      (Pp lam).Confined (simP lam (n lam) H x))
    (hiu_is : ∀ lam, (Piu lam).Disjoint (Pis lam)) (hiu_p : ∀ lam, (Piu lam).Disjoint (Pp lam))
    (A : ∀ lam, AnonAt HS gen n πiu πis πp lam)
    (hIu : negligible ((zkIuGame HS gen n πiu simIu).advantage (anonIuRedFam A)))
    (hP : negligible ((zkPGame HS gen n πp simP).advantage (anonPRedFam simIu Piu A)))
    (hIs : negligible ((ksndIsGame HS gen πis extIs).advantage (anonIsRedFam simIu Piu A))) :
    negligible ((anonGame HS gen n πiu πis πp simIu simP extIs).advantage A) := by
  refine negligible_of_le (fun lam => ?_) (negligible_add (negligible_add hIu hP) hIs)
  -- the inequality at `lam` is `μCMZ_anonymity`
  have h := μCMZ_anonymity (HS lam) (gen lam) (πiu lam) (πis lam) (πp lam) (simIu lam)
    (simP lam) (extIs lam) (hgen lam) (secParam := lam) (A lam).inst.H (A lam).inst.hH
    (A lam).inst.sk (A lam).inst.pp (A lam).inst.hkeys (A lam).inst.m (A lam).inst.φ
    (A lam).inst.hφ (A lam).adv.issuer (A lam).adv.D (Piu lam) (Pis lam) (Pp lam)
    (hiuSim lam _ (A lam).inst.hH) (hisVerify lam _ (A lam).inst.hH)
    (hext lam _ (A lam).inst.hH) (hpProve lam _ (A lam).inst.hH) (hpSim lam _ (A lam).inst.hH)
    (hiu_is lam) (hiu_p lam)
  exact (ENNReal.ofReal_le_ofReal h).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le ENNReal.ofReal_toReal_le))

/-- **O24 Theorem 5.8 over the security parameter.** The anonymity game of μCMZ with the
simulator `μCMZAnonSimulator` of `simIu`, `simP` and `extIs` is secure against the
efficient families of anonymity adversaries with their instances, `EffAnon` for the cost
`cost`, whose instances are in the class `Inst`. The hypotheses are `gen lam ≠ 0` and the
part of the condition of Remark 5.9 that hybrids H2 and H3 use, at every security parameter,
with regions indexed by the security parameter (`hgen` to `hiu_p`), and those below.

Lean derives the external query bounds for `A′`, `D′` and `A″` from their code, the source
budgets and the hash budgets `kp` and `kv` for one run of `πp.prove` and `πis.verify`
(`hkp_prove`, `hkv_verify`). It derives polynomial bounds on the supplied reduction
times from the time inequalities and polynomial bounds on the inputs to the tables.

The budgets of a family are asked at its own instances, on the runs of the interaction
(`AnonAt.ReachBudgeted`, through `BudgetedFam`): at every answer of the oracles and every
request, and at the private states of the issuer and the states of `D` that these runs reach.
What a family would do from a state that no run reaches does not matter. These are the
budgets from which the query budgets of the reductions are derived
(`anonIuRed_isQueryBoundP_of_reachBudgeted` and its two companions).
`hkp_prove` and `hkv_verify` bound one run of `πp.prove` and of `πis.verify` at every crs,
also `0`, and at every statement and witness or proof, as for an algorithm bounded on every
input. The reductions run them at the crs of the instance, and `πis.verify` on the proof
that the issuer sends, in a statement that holds its `U'` and `V'`.

The caller proves `htIu`, `htP` and `htIs`. Each compares a supplied reduction time
with a proposed bound computed from the source cost. These comparisons apply only to
families in `EffAnon` whose instance families satisfy `Inst`. Reachable budgets alone
do not suffice. All five components of the supplied source cost must have polynomial
bounds. The hypotheses `hn` through `hRegion` bound `n`, `kp`, `kv` and the auxiliary
times polynomially.

`Inst` is an arbitrary property of instance families. It may constrain `H`, keys,
attributes or predicates. Even when `Inst` allows all families, the time inequalities
and the conclusion still require `EffAnon` for the pair under consideration.

The statement is relative to the supplied `cost`, `timeIu`, `timeP` and `timeIs`, which
are arbitrary functions, and to the classes that they define (`Cost.lean`, *Efficiency
classes*). It is an implication between statements about these classes, and nothing
identifies the classes with the probabilistic polynomial-time adversaries of the paper.
To apply it to an intended set of adversaries, a caller owes that every intended family
with its instances is in `EffAnon cost` and has its instances in `Inst`, and that each
proof system is secure against all of its class `EffIu timeIu`, `EffP timeP` or
`EffIs timeIs`. Under these hypotheses the reductions of each admitted pair belong to
their target classes. The security premises cover every member of those classes, even
one outside the image of the corresponding reduction.

Setting all three target times to zero makes the inequalities automatic. The target
classes then require only the existence of polynomial query bounds. Even with zero
source time, `EffAnon` still checks that the supplied budgets are polynomially bounded
and respected. With all five components zero, an idle issuer and a distinguisher using
only coins pass, but a hash query in `prepare` exceeds the budget. With `q₁ = 2 ^ lam`
for every family, the source class is empty even at zero time.

Assigning time `2 ^ lam` to every source and target family empties all four classes.
Then the time inequalities, security premises and security conclusion hold vacuously.
The structural hypotheses, primitive query bounds and polynomial bounds on the auxiliary
inputs remain separate obligations.

`Cost.lean`, *Steps, carriers and predicates*, explains what would justify reading
the supplied numbers as running times. Two points matter here.

The carriers. `F`, `G` and `HS` are arbitrary families of types. No group generator relates
them to the security parameter, the order of the group need not grow, and no element has an
encoding, where §3, p. 24 draws the group from `GrGen(1^λ)` and hashes strings. A step is
a number of bit operations polynomial in `lam` only for a concrete group and hash that meet
the conditions listed there. The statement asks no hardness assumption on the group, as the
bound of Theorem 5.8 has no term for one.

The predicates. Definition 4.1 (p. 28) requires efficient evaluation and a family
containing the true predicate and closed under conjunction. A `Policy` is any Boolean
function on attribute vectors. An instance requires `φ m = true` (Definition 4.4, p. 30).
Restricting issuance predicates through `Inst` supplies neither an evaluator nor a
restriction on the adaptive requests of `D`.

For fixed `B` and `lam`, the table for `A′` is independent of the instance. Suppose
`Inst` allows all families and `timeIu` covers the length of an injective bit encoding
of the issuance predicate on every paired family. Given an instance family and `B`
satisfying `hB` and `hBud` of `μCMZ_anonymity_negligible`, we can vary the predicate
over all policies true at the chosen `m`. Then `htIu` forces a lower bound of
`card (F lam) ^ n lam - 1` on the table. If this grows faster than every polynomial,
the hypotheses are incompatible, since `hB` and the polynomial bounds on the table
inputs give a polynomial upper bound. This argument concerns `A′` only.

Alternatively, suppose the time of `A′` is at most its table plus the size of the
issuance predicate for every paired family. If `Inst` bounds this size by `L`, adding
`L` to `tVerifyIs` suffices for `htIu`. An arbitrary class need not impose such a bound.
Both calculations are in `Cost.lean`, *Checks on the predicates*.

The crs. Definition 4.4 (p. 30) quantifies over each supported credential crs `(Γ, H)`. Section 3.3
(pp. 25–26) samples a proof-system crs. The paper leaves open whether setup samples `H`.
Under convention (β) we fix `(Γ, H)` first. Each proof system may then sample its own crs
with independent coins conditional only on `(Γ, H)`. Here `Γ` is supplied and each view returns
`pure H`, without further randomness or oracle queries. All three protocols receive `H`.
Only `risRel` and `rpRel` use it (Equations 10 and 11). `riuRel` ignores it (Equation 9).

The quantifiers. Each family in `EffIu timeIu`, `EffP timeP` or `EffIs timeIs` supplies
one nonzero `H` per security parameter. Each of `hzkIu`, `hzkP` and `hksndIs` asks that
every family in its class have negligible advantage. The bound may depend on the family.
A negligible estimate uniform over supported `H` for the relevant adversaries would suffice
and remains open for concrete proof systems. Separately, the five conditions from
`hiuSim` through `hpSim` hold at every nonzero `H`, and `hkp_prove` and `hkv_verify` cover
even `H = 0`.

Under (α), proof-system setup samples `H`. For fixed `Γ`, the extra bit in departure 5
of `Anonymity.lean` leaks only at `H = gen`, adding at most
`1/p` in Figure 9 or `1/(p − 1)` under the corrected sampler to the sampled advantage.
Both are negligible if `p` grows faster than every polynomial in `λ`. Neither estimate
controls the leak at `gen` itself.

Conversely, fix an adversary in the sampled game. With the same law of `H` in both worlds,
match the conditional games at each supported `H`, including the cache, simulator,
extractor and adversary. For signed probability gaps
`Δ(H)`, the sampled advantage satisfies `|E Δ| ≤ E |Δ| ≤ max_H |Δ(H)|`. To use the maximum,
give a uniform negligible bound or show that the family selecting a maximizing `H` at each
parameter belongs to the class covered by the premise. The class name alone does not
guarantee this. The nonzero views cover the corrected support. Figure 9 also requires
accounting for `H = 0`. The averaging argument is informal.

The adversaries. Section 3.3 asks for zero knowledge against any adversary and knowledge
soundness against efficient adversaries. Here all three premises use the indicated classes
with supplied times and polynomial query budgets. This restriction is separate from (β).

The extractor. `hksndIs` is about the one trace extractor `extIs`, the extractor that
`μCMZAnonSimulator` runs, where §3.3 asks that some extractor exists, one that reads the
code and coins of the adversary. Knowledge soundness of another extractor of `πis` does
not give `hksndIs`. The statement puts no running-time condition on `extIs`: with an
`extIs` that is not an algorithm the simulator is not one either (departure 1).

The relations. The three games are for `R_cmz.iu`, `R_cmz.p` and `R_cmz.is` exactly, where
Theorem 5.8 is printed for `R ⊇ R_cmz`. For the two zero-knowledge premises this loses
nothing, for classes closed under `ProofSystemFor.guardAdv` (`zkAdv_riuNIZKP_eq` and
`zkAdv_rpNIZKP_eq`). The proof needs `R_cmz.is` exactly (departure 4).

The running time of the simulator is not claimed, and Definition 4.4 asks for none. The
section *The cost of the simulator* of `Cost.lean` lists the costs of its three moves, with
the extraction, the work on the table and `simP`, and names the three that no statement
bounds: the running times of `simP` and of `extIs`, and the number of points that the two
simulators program. -/
theorem μCMZ_anonymity_secureAgainst (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k))
    (simP : ∀ lam k, RpSimulator (HS lam) (πp lam k))
    (extIs : ∀ lam, RisExtractor (HS lam) (πis lam))
    -- `gen ≠ 0` and the part of the condition of Remark 5.9 that the proof uses, at every
    -- security parameter and at the crs of each instance, as in `μCMZ_anonymity`, with regions
    -- indexed by the security parameter
    (hgen : ∀ lam, gen lam ≠ 0) (Piu Pis Pp : ∀ lam, Region (HS lam))
    (hiuSim : ∀ lam (H : G lam), H ≠ 0 → ∀ x : RiuStmt (G lam) (F lam) (n lam),
      (Piu lam).Confined (simIu lam (n lam) H x))
    (hisVerify : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RisStmt (G lam)) (π : (πis lam).Proof),
      (Pis lam).Confined (simulateQ (zkROImpl (HS lam)) ((πis lam).verify H x π)))
    (hext : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RisStmt (G lam)) (π : (πis lam).Proof)
      (c : (HS lam).Cache), extIs lam H x π c = extIs lam H x π ((Pis lam).restrict c))
    (hpProve : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RpStmt (G lam) (F lam) (n lam))
      (w : RpWitness (F lam) (n lam)),
      (Pp lam).Confined (simulateQ (zkROImpl (HS lam)) ((πp lam (n lam)).prove H x w)))
    (hpSim : ∀ lam (H : G lam), H ≠ 0 → ∀ x : RpStmt (G lam) (F lam) (n lam),
      (Pp lam).Confined (simP lam (n lam) H x))
    (hiu_is : ∀ lam, (Piu lam).Disjoint (Pis lam)) (hiu_p : ∀ lam, (Piu lam).Disjoint (Pp lam))
    -- the hash budgets of one run of `πp.prove` and of `πis.verify`, at every input
    (kp kv : ℕ → ℕ)
    (hkp_prove : ∀ lam H x w, IsQueryBoundP ((πp lam (n lam)).prove H x w) isHash (kp lam))
    (hkv_verify : ∀ lam H x π, IsQueryBoundP ((πis lam).verify H x π) isHash (kv lam))
    -- supplied running times: one run of `πp.prove`, of `πis.verify`, of the simulator of
    -- `ZKP_cmz.iu` and of the prover behind `defaultRisProof`, one evaluation of a predicate,
    -- one test of the region `Piu lam`; then the polynomial bounds
    (tProveP tVerifyIs tSimIu tProveIs tPred tRegion : ℕ → ℕ)
    (hn : PolyBounded n) (hkp : PolyBounded kp) (hkv : PolyBounded kv)
    (hProveP : PolyBounded tProveP) (hVerifyIs : PolyBounded tVerifyIs)
    (hSimIu : PolyBounded tSimIu) (hProveIs : PolyBounded tProveIs) (hPred : PolyBounded tPred)
    (hRegion : PolyBounded tRegion)
    -- supplied costs of the anonymity adversaries and running times of the adversaries of the
    -- three proof systems
    (cost : (∀ lam, AdvAt HS gen πiu πis πp lam) → ℕ → AnonCost)
    (timeIu : (∀ lam, IuAt HS gen n πiu lam) → ℕ → ℕ) (timeP : (∀ lam, PAt HS gen n πp lam) → ℕ → ℕ)
    (timeIs : (∀ lam, IsAt HS gen πis lam) → ℕ → ℕ)
    -- a class of families of instances; assumed, for the efficient families whose instances are
    -- in the class: the running time of each reduction is at most its transform
    (Inst : (∀ lam, InstAt (F := F) gen n lam) → Prop)
    (htIu : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeIu (anonIuRedFam A) lam ≤
        anonIuRedTime n tVerifyIs tProveP tPred lam (cost (fun l => (A l).adv) lam))
    (htP : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeP (anonPRedFam simIu Piu A) lam ≤
        anonPRedTime n kv tVerifyIs tSimIu tPred tRegion lam (cost (fun l => (A l).adv) lam))
    (htIs : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeIs (anonIsRedFam simIu Piu A) lam ≤
        anonIsRedTime n tSimIu tProveIs tRegion lam (cost (fun l => (A l).adv) lam))
    -- each admitted family supplies a nonzero H at each parameter and has negligible advantage
    (hzkIu : (zkIuGame HS gen n πiu simIu).secureAgainst (EffIu HS gen n πiu timeIu))
    (hzkP : (zkPGame HS gen n πp simP).secureAgainst (EffP HS gen n πp timeP))
    (hksndIs : (ksndIsGame HS gen πis extIs).secureAgainst (EffIs HS gen πis timeIs)) :
    (anonGame HS gen n πiu πis πp simIu simP extIs).secureAgainst
      (fun A => EffAnon HS gen n πiu πis πp cost A ∧ Inst (fun l => (A l).inst)) := by
  rintro A ⟨⟨hAeff, hAbud⟩, hInst⟩
  -- polynomial bounds on the four query budgets of the cost of the adversary family
  have ⟨_, hbound, hle⟩ := hAeff
  obtain ⟨-, hq₁, hq₂, hqD, hqP⟩ := hbound.mono hle
  -- the family of `A′` is in `EffIu`: its running time by the transform, then its query
  -- budgets, derived from those of `A`
  have hIu : EffIu HS gen n πiu timeIu (anonIuRedFam A) :=
    ⟨(anonIuRedWithCost HS gen n πiu πis πp tVerifyIs tProveP tPred cost timeIu Inst
        htIu).efficientFor_image (A := ⟨A, ⟨hAeff, hAbud⟩, hInst⟩) hAeff
      (anonIuRedTime_costClassMap n tVerifyIs tProveP tPred hn hVerifyIs hProveP hPred),
    fun _ => 1, _, PolyBounded.const 1, (((hq₁.add hq₂).add hkv).add hqD).add (hqP.mul hkp),
    fun lam => anonIuRed_isQueryBoundP_of_reachBudgeted HS gen n πiu πis πp (A lam) _
      (hAbud lam) (kp lam) (kv lam) (hkp_prove lam) (hkv_verify lam)⟩
  -- the family of `D′` is in `EffP`
  have hP : EffP HS gen n πp timeP (anonPRedFam simIu Piu A) :=
    ⟨(anonPRedWithCost HS gen n πiu πis πp simIu Piu kv tVerifyIs tSimIu tPred tRegion cost
        timeP Inst htP).efficientFor_image (A := ⟨A, ⟨hAeff, hAbud⟩, hInst⟩) hAeff
      (anonPRedTime_costClassMap n kv tVerifyIs tSimIu tPred tRegion hn hkv hVerifyIs hSimIu
        hPred hRegion),
    _, _, hqP, ((hq₁.add hq₂).add hkv).add hqD,
    fun lam => anonPRedSim_toZK_isQueryBoundP_of_reachBudgeted HS gen n πiu πis πp simIu
      (A lam) _ (hAbud lam) (kv lam) (hkv_verify lam) (Piu lam)⟩
  -- the family of `A″` is in `EffIs`
  have hIs : EffIs HS gen πis timeIs (anonIsRedFam simIu Piu A) :=
    ⟨(anonIsRedWithCost HS gen n πiu πis πp simIu Piu tSimIu tProveIs tRegion cost timeIs Inst
        htIs).efficientFor_image (A := ⟨A, ⟨hAeff, hAbud⟩, hInst⟩) hAeff
      (anonIsRedTime_costClassMap n tSimIu tProveIs tRegion hn hSimIu hProveIs hRegion),
    _, hq₁.add hq₂,
    fun lam => anonIsRedSim_toKSND_isQueryBoundP_of_reachBudgeted HS gen n πiu πis πp simIu
      (A lam) _ (hAbud lam) (Piu lam)⟩
  -- the advantages of the three families are negligible, by the premises at their classes
  exact μCMZ_anonymity_negligible_of_reductions HS gen n πiu πis πp simIu simP extIs hgen Piu
    Pis Pp hiuSim hisVerify hext hpProve hpSim hiu_is hiu_p A (hzkIu _ hIu) (hzkP _ hP)
    (hksndIs _ hIs)

/-- **Conditional anonymity for one adversary family.** Under the hypotheses of
`μCMZ_anonymity_secureAgainst`, take `B` of polynomial cost (`hB`) that keeps its
reachable budgets at every family in `Inst` (`hBud`). For any chosen `inst` in that
class (`hInst`), the anonymity advantage of `B` at `inst` with `μCMZAnonSimulator`
is negligible. Definition 4.4 (p. 30) lists the instances first. Here `B` comes first,
as in `AnonymousPoly`. The universal quantifiers commute because the conditions on `B`
refer to the whole class and are independent of the chosen `inst`.

This result alone does not establish `AnonymousPoly` for μCMZ. That definition has one hash
specification and one credential syntax for all security parameters, one issuer and one
distinguisher whose methods take the security parameter, instances `AnonInstance` with the
tables of setup and key generation, the attribute count quantified inside, the conjunct
`NonemptyMsg` and a predicate `isPPT` on the adversary, where this theorem has families of
carriers, proof systems and adversaries indexed by the security parameter, instances
`InstAt` played from the empty table, one attribute count `n` with its bound as a
hypothesis, and the supplied `cost`. `Anonymity/Bridge.lean` connects the two for one syntax
fixed across the security parameter: it derives the inner part of `AnonymousPoly` at `n` from
the hypotheses of this theorem with `Inst` set to all families and assumed `isPPT` coverage
(`μCMZ_anonymous_slice_of_negligible`), and `AnonymousPoly` from such a part at every
polynomially bounded `n` (`μCMZ_anonymousPoly_of_slices`). Here `hBud` ranges over the
whole class, whereas `μCMZ_anonymity_secureAgainst` checks budgets along each paired
instance family. In both results `AnonAt.Budgeted` suffices for `AnonAt.ReachBudgeted`
by `AnonAt.Budgeted.reachBudgeted`. Neither bounds the time of `μCMZAnonSimulator`. -/
theorem μCMZ_anonymity_negligible (simIu : ∀ lam k, RiuSimulator (HS lam) (πiu lam k))
    (simP : ∀ lam k, RpSimulator (HS lam) (πp lam k))
    (extIs : ∀ lam, RisExtractor (HS lam) (πis lam))
    (hgen : ∀ lam, gen lam ≠ 0) (Piu Pis Pp : ∀ lam, Region (HS lam))
    (hiuSim : ∀ lam (H : G lam), H ≠ 0 → ∀ x : RiuStmt (G lam) (F lam) (n lam),
      (Piu lam).Confined (simIu lam (n lam) H x))
    (hisVerify : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RisStmt (G lam)) (π : (πis lam).Proof),
      (Pis lam).Confined (simulateQ (zkROImpl (HS lam)) ((πis lam).verify H x π)))
    (hext : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RisStmt (G lam)) (π : (πis lam).Proof)
      (c : (HS lam).Cache), extIs lam H x π c = extIs lam H x π ((Pis lam).restrict c))
    (hpProve : ∀ lam (H : G lam), H ≠ 0 → ∀ (x : RpStmt (G lam) (F lam) (n lam))
      (w : RpWitness (F lam) (n lam)),
      (Pp lam).Confined (simulateQ (zkROImpl (HS lam)) ((πp lam (n lam)).prove H x w)))
    (hpSim : ∀ lam (H : G lam), H ≠ 0 → ∀ x : RpStmt (G lam) (F lam) (n lam),
      (Pp lam).Confined (simP lam (n lam) H x))
    (hiu_is : ∀ lam, (Piu lam).Disjoint (Pis lam)) (hiu_p : ∀ lam, (Piu lam).Disjoint (Pp lam))
    (kp kv : ℕ → ℕ)
    (hkp_prove : ∀ lam H x w, IsQueryBoundP ((πp lam (n lam)).prove H x w) isHash (kp lam))
    (hkv_verify : ∀ lam H x π, IsQueryBoundP ((πis lam).verify H x π) isHash (kv lam))
    (tProveP tVerifyIs tSimIu tProveIs tPred tRegion : ℕ → ℕ)
    (hn : PolyBounded n) (hkp : PolyBounded kp) (hkv : PolyBounded kv)
    (hProveP : PolyBounded tProveP) (hVerifyIs : PolyBounded tVerifyIs)
    (hSimIu : PolyBounded tSimIu) (hProveIs : PolyBounded tProveIs) (hPred : PolyBounded tPred)
    (hRegion : PolyBounded tRegion)
    (cost : (∀ lam, AdvAt HS gen πiu πis πp lam) → ℕ → AnonCost)
    (timeIu : (∀ lam, IuAt HS gen n πiu lam) → ℕ → ℕ) (timeP : (∀ lam, PAt HS gen n πp lam) → ℕ → ℕ)
    (timeIs : (∀ lam, IsAt HS gen πis lam) → ℕ → ℕ)
    (Inst : (∀ lam, InstAt (F := F) gen n lam) → Prop)
    (htIu : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeIu (anonIuRedFam A) lam ≤
        anonIuRedTime n tVerifyIs tProveP tPred lam (cost (fun l => (A l).adv) lam))
    (htP : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeP (anonPRedFam simIu Piu A) lam ≤
        anonPRedTime n kv tVerifyIs tSimIu tPred tRegion lam (cost (fun l => (A l).adv) lam))
    (htIs : ∀ A, EffAnon HS gen n πiu πis πp cost A → Inst (fun l => (A l).inst) → ∀ lam,
      timeIs (anonIsRedFam simIu Piu A) lam ≤
        anonIsRedTime n tSimIu tProveIs tRegion lam (cost (fun l => (A l).adv) lam))
    (hzkIu : (zkIuGame HS gen n πiu simIu).secureAgainst (EffIu HS gen n πiu timeIu))
    (hzkP : (zkPGame HS gen n πp simP).secureAgainst (EffP HS gen n πp timeP))
    (hksndIs : (ksndIsGame HS gen πis extIs).secureAgainst (EffIs HS gen πis timeIs))
    (B : ∀ lam, AdvAt HS gen πiu πis πp lam)
    (hB : SecurityGame.EfficientFor cost PolyBoundedCost B)
    (hBud : ∀ inst : ∀ lam, InstAt (F := F) gen n lam, Inst inst →
      ∀ lam, (AnonAt.mk (inst lam) (B lam)).ReachBudgeted (cost B lam))
    (inst : ∀ lam, InstAt (F := F) gen n lam) (hInst : Inst inst) :
    negligible ((anonGame HS gen n πiu πis πp simIu simP extIs).advantage
      fun lam => ⟨inst lam, B lam⟩) :=
  μCMZ_anonymity_secureAgainst HS gen n πiu πis πp simIu simP extIs hgen Piu Pis Pp
    hiuSim hisVerify hext hpProve hpSim hiu_is hiu_p kp kv hkp_prove hkv_verify tProveP tVerifyIs
    tSimIu tProveIs tPred tRegion hn hkp hkv hProveP hVerifyIs hSimIu hProveIs hPred hRegion cost
    timeIu timeP timeIs Inst htIu htP htIs hzkIu hzkP hksndIs _ ⟨⟨hB, hBud inst hInst⟩, hInst⟩

end KVAC.Schemes.MicroCMZ
