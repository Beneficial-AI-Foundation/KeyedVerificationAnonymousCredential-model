/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Christiano Braga
-/
import KVAC.Schemes.MicroCMZ.Credential
import KVAC.Framework.Anonymity
import KVAC.Core.NIZKP.Composition

/-!
# Anonymity of μCMZ (§5.4, Theorem 5.8)

The setting of Theorem 5.8 (§5.4) for `μCMZCredentialSyntax` of Figure 9,
with the simulator `Sim = (Sim.I, Sim.P)` of its proof (pp. 40 to 41). The
sections below hold, in order, the three proof systems
as §3.3 objects, the simulators and the extractor they provide, the simulation
oracle of Remark 5.9, and the simulator of Theorem 5.8. The theorem is
`μCMZ_anonymity` in `Anonymity/Statements.lean`, the bound at one security
parameter and one instance.

Over the security parameter, `Anonymity/Asymptotic.lean` states three results
on families indexed by the security parameter.
- `μCMZ_anonymity_negligible_of_reductions`: if the advantages of the three
  reductions of an adversary family are negligible, so is its anonymity
  advantage. It has no cost, no class and no polynomial bound.
- `μCMZ_anonymity_secureAgainst` covers each adversary family paired with
  an instance family in `Inst` for which the pair meets `EffAnon`. This
  requires polynomial cost and reachable budgets along those instances.
  The caller supplies the times, the inequalities `htIu`, `htP` and `htIs`
  on these pairs, polynomial bounds on `n`, `kp`, `kv` and the auxiliary
  times, and security of the proof systems against their classes. Lean
  derives the external query bounds from the source and primitive budgets.
- `μCMZ_anonymity_negligible` uses the same hypotheses. It fixes one
  adversary family of polynomial cost that keeps its budgets at every
  instance family in `Inst`, then takes any one of those instance families.
  Definition 4.4 lists instances first. The universal quantifiers commute.

All three take the security premises at a fixed nonzero crs (departure 5) and
bound no running time of the simulator (departure 1).

## Departures from the printed text

The statement and the simulator depart from the printed text in seven points.
Each is a correction of the paper or a hypothesis the paper uses without
stating. `docs/DESIGN_ALTERNATIVES.md` records the decisions and
`docs/presentations/rolf-status/errata.md` the errors.

### 1. The extractor reads the oracle table, not the adversary

**Printed.** The §3.3 extractor "takes as input the random coins and the code
of the p.p.t. adversary A" (p. 26), and `KSNDExtractor` takes the adversary
value. `Sim.I` "invokes the extractor" on `π_is` (p. 40).

**Gap.** `Sim.I` runs inside the anonymity game, where it holds the issuer's
message and the oracle table and nothing else, and Definition 4.4 (p. 30)
fixes `Sim` before the adversary. So `Sim.I` has no adversary to hand to the
extractor.

**Formalized.** The simulator takes a `TraceExtractor` of
`Core/NIZKP/Composition`, a function of the crs, the statement, the proof and
the oracle table. `toKSND` makes it a `KSNDExtractor`, so the printed
`Adv^ksnd` applies to it.

**What the theorem asks of the extractor.** The extractor `extIs` is a
field of `μCMZProofSystems`, the record of proof systems that the theorem takes.
`μCMZAnonSimulator` runs this `extIs`, and the knowledge-soundness term of the
bound is `Adv^ksnd` of this `extIs`. §3.3 asks
that "there exists an extractor". That some extractor of `ZKP_cmz.is` has a
negligible advantage says nothing about `extIs`: the extractor that returns
`none` loses whenever the verifier accepts. A user of the theorem owes
knowledge soundness of the extractor that the simulator runs.

Extractors carry no running-time bound, so a proof system with a §3.3
extractor has a trace extractor of at most its advantage,
`TraceExtractor.choose`, which is confined to every region (`ksndAdv_choose_le`,
`TraceKnowledgeSound.of_knowledgeSound` and `TraceExtractor.choose_confinedTo`
in `Core/NIZKP/Composition`). It returns a witness whenever one exists, selected
with `Classical.choice`, and it is not an algorithm: for `R_cmz.is` its result
holds the discrete logarithm of `X₀` to the base `H`. With it the theorem gives
a simulator that is not an algorithm either. No result here makes an efficient
trace extractor from an efficient §3.3 extractor, and the theorem makes no
claim about the running time of the simulator. An efficient simulator needs an
efficient trace extractor, which the instantiation of issue #3 must supply.

### 2. `Z` carries the term `xᵣ•U'`

**Printed.** The server of Figure 9 (p. 34) recomputes
`Z = (x₀ + xᵣ)•U' + Σᵢ xᵢ•Cᵢ − C_V`. `Sim.P` and hybrid H5 (pp. 40 to 41)
compute `Z = x₀•U' + Σᵢ γᵢ•Xᵢ − C_V`, without `xᵣ•U'`.

**Gap.** The simulated `π_p` is a proof for a statement the server never
checks.

**Formalized.** `Sim.P` holds neither `xᵣ` nor `m`, but with `U' = u'•G` for
a scalar `u'` it chooses, `u'•Xᵣ = xᵣ•U'` is computable from the public `Xᵣ`.
The simulator computes `Z = x₀•U' + u'•Xᵣ + Σᵢ γᵢ•Xᵢ − C_V`, which equals the
server's `Z` since `γᵢ•Xᵢ = xᵢ•Cᵢ` as well. Errata item 15, recorded on
issue #149.

### 3. `U'` is a nonzero element

**Printed.** `Sim.P` samples `U' ←$ 𝔾` (p. 40), and hybrid H5 calls `U'`
"perfectly indistinguishable from the real one".

**Gap.** The honest `U' = r•U` has `r ←$ ℤ_p×` (§5.1, p. 33, and errata
item 8) and `U ≠ 0`, so it is uniform on the nonzero elements. The two
distributions differ by `1/p`.

**Formalized.** The simulator samples `u' ←$ ℤ_p×`, so `U' = u'•G` is uniform
on the nonzero elements as well. Errata item 14, recorded on issue #149.

### 4. The condition of Remark 5.9 is a hypothesis

**Printed.** Hybrid H3 (p. 41) extracts from a `π_is` that the issuer produced
after receiving the simulated `π_iu` of H1, and the reduction of H2 runs the
simulator of `ZKP_cmz.iu` inside the zero-knowledge game of `ZKP_cmz.p`.
Remark 5.9 (p. 42) raises the extraction case only, in the mirror direction,
`π_iu` after simulated `π_is`. It names simulation extractability with
"different setup strings (or random oracles)" as the general route, asserts
that knowledge soundness suffices for Schnorr proofs because "the vector sizes
mismatch", and gives no proof. The theorem has no hypothesis about it.

**Gap.** The §3.3 games offer the random oracle only, so neither step follows
from the printed advantages alone. Theorem 5.8 (p. 40) is printed for any
"proof system for the relation R ⊇ R_cmz", and its proof holds under a
condition of the kind that the Remark describes, in the direction of H2 and H3,
which the Remark does not treat. The proof of Theorem 5.8 also needs the
relation of `ZKP_cmz.is` to agree with `R_cmz.is` (Eq. 10) on every statement
that reaches extraction, and `risNIZKP` takes `R_cmz.is` exactly: hybrid H3
(p. 41) checks the three equations of Eq. 10 on the pair `(x₀, u)` that the
extractor returns, and an accepted `π_is` whose pair fails the check is charged
to `Adv^ksnd`; H4 uses two of the equations. Knowledge soundness for a larger
relation gives a pair of that relation only, which need not satisfy them.

**The relations.** The views `riuNIZKP`, `risNIZKP` and `rpNIZKP` take
`R_cmz.iu`, `R_cmz.is` and `R_cmz.p` exactly. For `ZKP_cmz.is` this is what the
proof uses. `Sim.I` accepts the issuer's response only if the extracted
`(x₀, u)` satisfies Eq. 10 at the statement `(X₀, C'', U', V')`, that is
`X₀ = x₀•H`, `U' = u•G` and `V' = x₀•U' + u•C''`. With `H ≠ 0` the first
equation fixes the key `x₀` used by `Sim.P` (`smul_left_injective`). The three
equations together make the user's unblinded `(U', V' − s•U')` satisfy the MAC
equation for the key and `m` (`extract_unblind_eq`), the identity that hybrid
H4 uses. Under knowledge soundness for a relation `R ⊋ R_cmz.is` the extractor
may return a witness of `R` that fails Eq. 10. `Sim.I` then rejects a response
that the honest user accepts, and the knowledge-soundness advantage for `R`
does not bound that event.

For `ZKP_cmz.iu` and `ZKP_cmz.p` the exact relations lose nothing. Zero
knowledge for a relation `R ⊇ R_cmz.iu` or `R ⊇ R_cmz.p` gives the advantage of
the theorem, with the same prover and the same simulator (`zkAdv_riuNIZKP_eq`
and `zkAdv_rpNIZKP_eq` in `Anonymity/RelationInclusion`).

**Formalized.** `μCMZ_anonymity` states what the printed proof proves. It adds
the part of the condition that the proof uses as the hypothesis `hsep`, the record
`μCMZProofSystems.SeparatedAt` over three regions, which a user of the theorem must
supply for this argument. The fields of the record, listed below, are
the Remark's
"different setup strings (or random oracles)" within one oracle, the mechanism
the Remark names and not its requirement that simulated proofs "cannot be
turned into proofs" of the other relation, which has no formal counterpart.
For the intended instantiation, the Fiat–Shamir Schnorr proofs, no call site
discharges them until the compiled Σ-protocols of issue #3 exist, so Theorem
5.3 and Theorem 1 carry them as well. The fields can be met by other proof
systems: a prover, verifier, simulator or extractor that reads and writes no
entry of the table, one that returns a constant for instance, is confined to
every region (`Region.confined_pure`, `TraceExtractor.choose_confinedTo`), the
empty one included, and the empty region is disjoint from every region. Such a
system is not the one of the paper, and meeting the fields says nothing
about the three security premises.

Each field is asked at the credential crs `H` of the statement, the
only crs that the setup `pure H` of the views returns. The regions and the
fields are:

- `Piu`, `Pis` and `Pp`, three regions of the hash domain, one per proof
  system.
- `iu_sim`, the simulator of `ZKP_cmz.iu` is confined to `Piu`
  (`Region.Confined`): its run from a table equals its run from the restriction
  of the table to `Piu`, with the entries outside `Piu` merged back.
- `is_verify`, the verifier of `ZKP_cmz.is` is confined to `Pis`, and `is_ext`,
  the extractor of `ZKP_cmz.is` is the same computation on a table as on its
  restriction to `Pis`.
- `p_prove` and `p_sim`, the prover and the simulator of `ZKP_cmz.p` are
  confined to `Pp`.
- `iu_is` and `iu_p`, the region of `ZKP_cmz.iu` is disjoint from the two
  others.

These are the part of hypothesis 3 of the corrected statement of Theorem 5.8
posted on issue #274 (14 Dec 2026) that the proof uses. Hypothesis 3 asks for
three pairwise disjoint regions and for the prover, the verifier, the simulator
and the extractor of each proof system confined to its own region.
At the credential crs `H`, `μCMZRegionsAt` keeps the pairwise disjointness
and weakens the confinement requirement of hypothesis 3. `Region.Confined`
constrains the result and the final table, so an algorithm may read outside
its region and discard the answer. `μCMZ_anonymity_of_regionsAt` proves the
same bound under this weaker condition.

**What the proof uses.** Hybrid H2 uses `iu_sim`, `p_prove`, `p_sim` and
`iu_p`, through `zkSimAdv_eq_zkAdv_of_confined`. Hybrid H3 uses `iu_sim`,
`is_verify`, `is_ext` and `iu_is`, through `ksndSimAdv_le_ksndAdv_of_confined`.
The statement asks nothing more than these: nothing of the prover or the
verifier of `ZKP_cmz.iu`, of the prover of `ZKP_cmz.is` or of the verifier of
`ZKP_cmz.p`, and nothing of `Pis` against `Pp`, all of which hypothesis 3 asks,
because no step needs them. Hybrid H1 replaces the proof of `ZKP_cmz.iu`
by a simulated one at the plain zero-knowledge advantage, before any region
enters the proof. From H0 to H1, `A′` plays the zero-knowledge game of
`ZKP_cmz.iu`: it runs the issuer, the verifier of `ZKP_cmz.is`, `D` and the
prover of `ZKP_cmz.p` itself and sends every hash query to the oracle of that
game, which zero knowledge allows, so no region separates them. In H2 the
reduction `D′` answers the queries in `Piu` from a table of its own and forwards
every other query to its game. The verifier of `ZKP_cmz.is` is part of the code
of the adversary `anonPRedSim`, its queries are forwarded like those of any
adversary, and `zkSimAdv_eq_zkAdv_of_confined` holds for every adversary. In H3,
`A″` outputs the statement and `π_is` on every issuer answer, even if `U' = 0`.
With no answer it outputs `(0, 0, 0, 0)` and `defaultRisProof`. It runs no
presentation, so `Pis` and `Pp` may be one region disjoint from
`Piu`. The setup of each view makes no oracle query, so nothing is asked of it,
as convention 4 of the corrected statement says. The Remark's remedy of an
oracle for each proof type, three confined systems on pairwise disjoint regions,
implies the fields.

**At the credential crs.** The statements over the security parameter ask the
fields at every nonzero crs `H`, the crs of an instance, and each field is
asked of the algorithms run at that `H` only. The games of the bound run them
nowhere else: setup returns `H`, and the lemmas of `Core/NIZKP/Composition` ask
confinement at the crs in the support of setup only. A proof system whose prover
writes outside its region at the crs `0` only, or at one `H'` only, meets
`p_prove` at every other `H`. The proof-system crs of the views is empty, and
`H` serves as both crs; hypothesis 1 of the corrected statement allows a
proof-system crs that setup samples after `H`, which the views do not cover. The
regions depend only on the security parameter. Allowing them to depend
on `H` as well would cover more proof systems.

**Why regions.** They keep the statement faithful to the paper. The paper has
one random oracle `H_p` for every proof system (§3, p. 24), the anonymity
game threads one table through every party, and the Remark's remedy is
"different setup strings (or random oracles)". Confining each system to its own
region of the one oracle is the same thing. The restriction of a lazy random
oracle to a region is a random oracle on that region, and the restrictions to
disjoint regions are independent. So three systems confined to disjoint
regions behave as three systems with three oracles, while the game, the
parties and the printed advantages keep the single oracle. For the
Fiat–Shamir Σ-protocols the region of a system is the set of transcript hashes
of its statement shape, and the disjointness is the Remark's mismatch of
vector sizes.

**The lemma.** `ksndSimAdv_le_ksndAdv_of_confined` is the Remark's assertion
for one extraction. Its hypotheses are the part of the condition that hybrid H3
uses, at the crs that setup returns: the simulator of `ZKP_cmz.iu` confined to
`Piu` (`iu_sim`), the verifier of `ZKP_cmz.is` and its extractor confined to
`Pis` (`is_verify`, `is_ext`), and `Piu` disjoint from `Pis` (`iu_is`). Its
companion `ksndSimAdv_le_ksndAdv_of_domainSeparated` asks the same at every crs,
through the record `DomainSeparated`. The instance fact for the Fiat–Shamir
Σ-protocols belongs to issue #3.

### 5. Fixing the credential crs before the §3.3 games

**Convention (β).** Definition 4.4 (p. 30) quantifies over each supported credential crs
`(Γ, H)`. Section 3.3 (pp. 25–26) samples a proof-system crs. The paper leaves
open whether that setup samples `H`. Following the crs annex of issue #274,
fix `(Γ, H)` first. Each proof system may then sample its own crs with independent
coins conditional only on those parameters. Here `Γ` is supplied and the three
views return `pure H`, with no further setup randomness or oracle queries.
The protocol for Equation 9 sees `H` even though `riuRel` ignores it.
Both `risRel` and `rpRel` use it (Equations 10 and 11).

**What Lean assumes.** `μCMZ_anonymity` bounds one instance by three
advantages at its own nonzero `H`. The cost-free family theorem assumes
negligibility only for the three reductions of the given family. In the
theorems with costs, each admitted proof-system adversary family supplies a nonzero
`H` at each security parameter. Its negligible bound may depend on the family.
A negligible estimate uniform over supported `H` for the adversaries in question
would suffice for these security premises. Proving such an estimate for the
compiled protocols of issue #3 remains open.
The separate restrictions on adversaries, extractor and relations are detailed
in `Anonymity/Asymptotic.lean`.

**Limitation of (α).** Suppose instead that proof-system setup samples `H`.
Starting with a proof system secure for this sampler, append a bit to each real
issuance proof `π_iu`. The verifier ignores the bit.
The bit is one exactly when `H = gen` and the attribute vector is zero. The simulator
appends zero. Compare with an adversary in the original game that appends
zero to every proof it forwards. The simulated runs agree and the real runs
agree unless `H = gen`, so the sampled zero-knowledge advantage increases
by at most the probability of that event. For fixed `Γ` and nonzero generator
`gen`, Figure 9 gives probability `1/p` (the full group)
and the corrected `setup` gives `1/(p − 1)` (the nonzero elements). Both are
negligible if the group order `p` grows faster than every polynomial in `λ`.

Yet `gen` is supported by both samplers. At `H = gen` take `n > 0`, the zero
vector and a nonzero vector, the same supported keys and a predicate true
on both. Let the issuer ignore its attribute input and pass just the bit to
the distinguisher, who returns it without making any queries. The real
acceptance probabilities are one and zero. Any one simulator of Definition 4.4
sees the same inputs in both cases, so it gives the same acceptance probability
`q` in both. The two absolute anonymity advantages sum to at least one, since
`|1 − q| + |0 − q| = 1`. Thus a negligible sampled error can hide a failure at
a supported crs. This argument concerns (α) with unrestricted adversaries.

**Averaging in the other direction** (informal). Fix an adversary in the
sampled game. Match the conditional experiments at each supported `H`,
including the oracle cache, simulator, extractor and adversary. For the signed difference
`Δ(H)` of acceptance probabilities and the same law of `H` in both worlds,
the sampled advantage satisfies
`|E Δ| ≤ E |Δ| ≤ max_H |Δ(H)|`. A negligible upper bound on the maximum follows
from a uniform negligible estimate or from security of an admitted family selecting a
maximizer at each parameter. A shared class name alone gives no such closure.
The nonzero views cover only the corrected support. Averaging over Figure 9
also requires accounting for `H = 0`.

### 6. `gen ≠ 0` and `H ≠ 0`

**Printed.** `G` is a generator and the crs `H` is sampled from the group
(Figure 9), and the proof uses both tacitly.

**Gap.** With `H = 0` every `x₀` opens `X₀ = 0`, so the extracted `x₀` need
not be the key's and `Sim.P` computes a `Z` that differs from the server's.
With `gen = 0` every public base is `0`, the honest `C'` is always `0` and the
simulated one is uniform.

**Formalized.** Both are hypotheses of the theorem. `H ≠ 0` is the crs of
issue #149.

### 7. The game starts from the empty oracle table

**Printed.** Definition 4.4 runs setup and key generation first, and for μCMZ
both are oracle-free, so the table is empty when the issuer and the user
start, as it is in the §3.3 games.

**Formalized.** The framework's game takes an initial table as a parameter,
and the theorem fixes it to the empty one, which the lifted setup and key
generation leave by `runRO_liftM`.
-/

namespace KVAC.Schemes.MicroCMZ

open KVAC.Core KVAC.Framework

set_option autoImplicit false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
/-! ## Instances of Theorem 5.8 -/

/-- An instance of the quantifier prefix of Definition 4.4 for μCMZ with `n`
attributes: a crs `H ≠ 0`, keys in the support of key generation, an attribute
vector `m` and a predicate `φ` with `φ(m) = 1`. Unlike the framework's
`AnonInstance` it holds no random-oracle table: setup and key generation of μCMZ
make no oracle query, so the games start from the empty one (departure 7). -/
structure μCMZInstance (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    {G : Type} [DecidableEq G] [SampleableGroup F G] (gen : G) (n : ℕ) where
  /-- The credential crs. -/
  H : G
  /-- The crs is nonzero. -/
  hH : H ≠ 0
  /-- The secret key. -/
  sk : Key F n
  /-- The public parameters. -/
  pp : Params G n
  /-- `(sk, pp) ∈ [K(H)]`. -/
  hkeys : (sk, pp) ∈ support (keygen (F := F) (n := n) H gen)
  /-- The attribute vector. -/
  m : Fin n → F
  /-- The predicate. -/
  φ : Policy F n
  /-- `φ(m) = 1`. -/
  hφ : φ m = true

variable (HS : HashSpec) (gen : G)

/-! ## The proof systems as §3.3 objects

The views of issue #176 follow convention (β) of departure 5. Given the group parameters,
`riuNIZKP`, `risNIZKP` and `rpNIZKP` return the fixed credential parameter `H`
from setup. They use no additional proof-system crs. All three protocols receive
`H`, but only the last two relations depend on it. -/

/-- `ZKP_cmz.iu` as a §3.3 proof system at the crs `H` for `R_cmz.iu` (O24 Eq. 9). -/
def riuNIZKP {n : ℕ} (H : G) (π : RiuProofSystem HS G F n) :
    NIZKPSyntax (OracleComp (ZKRO HS)) :=
  π.toNIZKPSyntax (fun _ => pure H) (fun _ x w => riuRel gen x w = true)

/-- `ZKP_cmz.is` as a §3.3 proof system at the crs `H` for `R_cmz.is` (O24 Eq. 10). -/
def risNIZKP (H : G) (π : RisProofSystem HS G F) :
    NIZKPSyntax (OracleComp (ZKRO HS)) :=
  π.toNIZKPSyntax (fun _ => pure H) (fun H' x w => risRel gen H' x w = true)

/-- `ZKP_cmz.p` as a §3.3 proof system at the crs `H` for `R_cmz.p` (O24 Eq. 11). -/
def rpNIZKP {n : ℕ} (H : G) (π : RpProofSystem HS G F n) :
    NIZKPSyntax (OracleComp (ZKRO HS)) :=
  π.toNIZKPSyntax (fun _ => pure H) (fun H' x w => rpRel gen H' x w = true)

/-- The relation of `riuNIZKP` is decidable. -/
abbrev riuDecRel {n : ℕ} (H : G) (π : RiuProofSystem HS G F n) :
    (riuNIZKP HS gen H π).DecidableRelation :=
  fun _ x w => show Decidable (riuRel gen x w = true) from inferInstance

/-- The relation of `risNIZKP` is decidable. -/
abbrev risDecRel (H : G) (π : RisProofSystem HS G F) :
    (risNIZKP HS gen H π).DecidableRelation :=
  fun H' x w => show Decidable (risRel gen H' x w = true) from inferInstance

/-- The relation of `rpNIZKP` is decidable. -/
abbrev rpDecRel {n : ℕ} (H : G) (π : RpProofSystem HS G F n) :
    (rpNIZKP HS gen H π).DecidableRelation :=
  fun H' x w => show Decidable (rpRel gen H' x w = true) from inferInstance

/-! ## The simulators and the extractor

Definition 4.4 asks for an algorithm that plays the user without the attributes
`m`. The proof of Theorem 5.8 (§5.4, p. 40) builds it from three objects that
the proof systems provide. The zero-knowledge simulator of `ZKP_cmz.iu`
produces `π_iu` from the statement `(C', X, φ)` alone. The extractor of
`ZKP_cmz.is` recovers the witness `(x₀, u)` of the issuer's proof `π_is`. The
zero-knowledge simulator of `ZKP_cmz.p` produces `π_p` from the statement
`(U', X, C, Z, φ')` alone.

The extractor is a `TraceExtractor`, a function of the crs, the statement, the
proof and the oracle table, departure 1 of the module docstring. -/

/-- The zero-knowledge simulator of `ZKP_cmz.iu`, a function of the crs `H : G`.
It does not fix `H`, since Definition 4.4 fixes the simulator before the crs. -/
abbrev RiuSimulator {n : ℕ} (π : RiuProofSystem HS G F n) : Type :=
  G → RiuStmt G F n → StateT HS.Cache ProbComp π.Proof

/-- The zero-knowledge simulator of `ZKP_cmz.p`, a function of the crs `H : G`. -/
abbrev RpSimulator {n : ℕ} (π : RpProofSystem HS G F n) : Type :=
  G → RpStmt G F n → StateT HS.Cache ProbComp π.Proof

/-- The trace extractor of `ZKP_cmz.is`, a function of the crs `H : G`. -/
abbrev RisExtractor (π : RisProofSystem HS G F) : Type :=
  G → RisStmt G → π.Proof → HS.Cache → ProbComp (Option (RisWitness F))

/-- A `RiuSimulator` as the `ZKSimulator` of `riuNIZKP`. -/
def riuSimToZK {n : ℕ} (H : G) (π : RiuProofSystem HS G F n) (s : RiuSimulator HS π) :
    ZKSimulator HS (riuNIZKP HS gen H π) :=
  fun {_} crs x => s crs x

/-- An `RpSimulator` as the `ZKSimulator` of `rpNIZKP`. -/
def rpSimToZK {n : ℕ} (H : G) (π : RpProofSystem HS G F n) (s : RpSimulator HS π) :
    ZKSimulator HS (rpNIZKP HS gen H π) :=
  fun {_} crs x => s crs x

/-- A `RisExtractor` as the `TraceExtractor` of `risNIZKP`. -/
def risExtToTrace (H : G) (π : RisProofSystem HS G F) (e : RisExtractor HS π) :
    TraceExtractor HS (risNIZKP HS gen H π) :=
  fun {_} crs x pr c => e crs x pr c

variable (πiu : ∀ n, RiuProofSystem HS G F n) (πis : RisProofSystem HS G F)
  (πp : ∀ n, RpProofSystem HS G F n)

/-! ## The simulation oracle of Remark 5.9

**Hybrid H3** (p. 41) extracts from a `π_is` that the issuer produced after
receiving the simulated `π_iu` of H1. That is knowledge soundness of
`ZKP_cmz.is` with a simulation oracle for `ZKP_cmz.iu`, the game `ksndSimGame`
of `Core/NIZKP/Composition` with advantage `KSNDSimAdv`, not the printed
`Adv^ksnd`.

**Hybrid H2** runs, in its reduction, the same simulator of `ZKP_cmz.iu`
inside the zero-knowledge game of `ZKP_cmz.p`.

**The hypotheses.** Theorem 5.8 (p. 40) is printed for any "proof system for
the relation R ⊇ R_cmz", and its proof holds under a condition of the kind that
Remark 5.9 describes, in the direction of H2 and H3. Remark 5.9 discusses the
opposite direction: extracting from `π_iu` after simulated `π_is`, as in the
proof of Theorem 5.10, and names two ways to rule out that a simulated proof of
one relation is reused as a proof of another: simulation extractability, or
separate setup strings or random oracles per proof type; hypothesis 3 of the
corrected statement is the second. The Remark asserts, without proof, that
knowledge soundness suffices for Schnorr proofs. The proof of Theorem 5.8 also
needs the relation of `ZKP_cmz.is` to agree with `R_cmz.is` (Eq. 10) on every
statement that reaches extraction, and `risNIZKP` takes `R_cmz.is` exactly:
hybrid H3 (p. 41) checks the three equations of Eq. 10 on the pair `(x₀, u)`
that the extractor returns, and an accepted `π_is` whose pair fails the check is
charged to `Adv^ksnd`; H4 uses two of the equations. Knowledge soundness for a
larger relation gives a pair of that relation only, which need not satisfy them.
The theorem states what the printed proof proves and takes the condition
as hypotheses for this argument. At the credential crs
`H`, the simulator of `ZKP_cmz.iu`, the verifier of `ZKP_cmz.is` with its
extractor, and the prover of `ZKP_cmz.p` with its simulator are each confined
to a region of the random-oracle domain, and the region of `ZKP_cmz.iu` is
disjoint from the two others (departure 4 says why no more is asked). That is
the Remark's "different random oracles" within one oracle, wider than the
Schnorr instance. For the intended Schnorr instance no call site discharges the
hypotheses until the compiled Σ-protocols of issue #3 exist; systems that leave
the table alone meet them trivially (departure 4).

**The oracle.** `riuSimulationOracle` is the simulator of `ZKP_cmz.iu` as the
simulation oracle with respect to `ZKP_cmz.is`, the oracle the issuer holds
when it produces `π_is` in hybrid H3, where the lemma
`ksndSimAdv_le_ksndAdv_of_confined` applies. -/

/-- The simulator of `ZKP_cmz.iu` as the simulation oracle with respect to
`ZKP_cmz.is`, the oracle the issuer holds when it produces `π_is` in hybrid H3.
The simulator is the §3.3 object of `riuNIZKP` at the crs `H`, the one `iu_sim`
confines at the crs `H` in the theorem. -/
def riuSimulationOracle (n : ℕ) (H : G)
    (simIu : ZKSimulator HS (riuNIZKP HS gen H (πiu n))) :
    SimulationOracle HS (risNIZKP HS gen H πis) where
  Query := fun _ => RiuStmt G F n
  spec := fun _ _ => (πiu n).Proof
  impl := fun {secParam} H' x => simIu (secParam := secParam) H' x

/-! ## The simulator of Theorem 5.8

`μCMZAnonSimulator` takes the two simulators and the extractor as parameters
and wires them as follows. `AnonSimulator` splits the interactive `Sim.I` of
the paper into its two moves, `simI₁` before the issuer's response and `simI₂`
after it, written `Sim.I₁` and `Sim.I₂` below, and `Sim.P` is `simP`.

`Sim.I₁`. Sample `C' ←$ 𝔾` and send it with a simulated `π_iu`. The
honest commitment `Σᵢ mᵢ•Xᵢ + s•G` has the same distribution, since `s` is
uniform.

`Sim.I₂`. On the issuer's response `(U', V', π_is)`, check `U' ≠ 0`
and verify `π_is` on `(X₀, C' + Xᵣ, U', V')`, as the honest user does, and
reject otherwise. Then extract `(x₀, u)` from `π_is`, check that it satisfies
`R_cmz.is`, and store `x₀`. The scalar `x₀` is the discrete logarithm of `X₀`
in base `H`, the only part of the issuer's key that presentations need. A
failed extraction is a rejection, the abort of hybrid H3.

`Sim.P`. Sample `u' ←$ ℤ_p×`, `C_V ←$ 𝔾` and `γᵢ ←$ ℤ_p`, and set `U' = u'•G`
and `Cᵢ = γᵢ•G`. The honest `r•U`, `V' + r'•H` and `mᵢ•U' + rᵢ•G` have the same
distributions. Compute `Z = x₀•U' + u'•Xᵣ + Σᵢ γᵢ•Xᵢ − C_V`, which equals the
server's `Z = (x₀ + xᵣ)•U' + Σᵢ xᵢ•Cᵢ − C_V`, since `u'•Xᵣ = xᵣ•U'` and
`γᵢ•Xᵢ = xᵢ•Cᵢ`. Send `(U', C_V, C)` with a simulated `π_p` for that `Z`.

The term `u'•Xᵣ` and the nonzero `U'` are departures 2 and 3 of the module
docstring.

The state is one type for `Sim.I₁`, `Sim.I₂` and `Sim.P`, as
`AnonSimulator` requires. It holds the public parameters, `C'` and `x₀`, with
`0` in place of `x₀` before extraction. -/

/-- The simulator state `st_Sim`, the public parameters, the commitment `C'` and
the extracted `x₀`, `0` before extraction. -/
abbrev μCMZSimState (n : ℕ) : Type := Params G n × G × F

/-- The simulator `Sim = (Sim.I, Sim.P)` of Theorem 5.8 (§5.4, p. 40), over
the simulators of `ZKP_cmz.iu` and `ZKP_cmz.p` and an extractor of
`ZKP_cmz.is`. `Sim.I` is the two moves `simI₁` and `simI₂`, before and after
the issuer's response, and `Sim.P` is `simP`. -/
noncomputable def μCMZAnonSimulator (simIu : ∀ n, RiuSimulator HS (πiu n))
    (simP : ∀ n, RpSimulator HS (πp n)) (extIs : RisExtractor HS πis) :
    AnonSimulator HS (μCMZCredentialSyntax F HS gen πiu πis πp) where
  SimState := fun {_ n} _ => μCMZSimState (F := F) (G := G) n
  -- Sim.I₁. A random C' and a simulated π_iu for (C', X, φ).
  simI₁ := fun {_ n} H pp φ => do
    let C' ← liftM ($ᵗ G)
    let π ← simIu n H (C', pp.2.2, φ)
    pure ((pp, C', (0 : F)), (C', π))
  -- Sim.I₂. Check U' ≠ 0 and π_is, then extract (x₀, u).
  simI₂ := fun {_ _} H st σ' => do
    let (pp, C', _) := st
    let (U', V', π') := σ'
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
          if risRel gen H stmt w then pure (some (pp, C', w.1)) else pure none
        | none => pure none
      else
        pure none
  -- Sim.P. Random U' = u'•G, C_V and Cᵢ = γᵢ•G, Z from x₀, u' and the γᵢ, and a
  -- simulated π_p for (U', X, C, Z, φ').
  simP := fun {_ n} H st φ' => do
    let (pp, _, x₀) := st
    let u' ← liftM (uniformUnits F)
    let CV ← liftM ($ᵗ G)
    let γ ← liftM ($ᵗ (Fin n → F))
    let U' := u' • gen
    let C : Fin n → G := fun i => γ i • gen
    let Z := x₀ • U' + u' • pp.2.1 + (∑ i, γ i • pp.2.2 i) - CV
    let π ← simP n H (U', pp.2.2, C, Z, φ')
    pure (U', CV, C, π)

/-! ## The proof systems of Theorem 5.8 -/

/-- The three proof systems of μCMZ, with the simulators and the extractor that
`μCMZAnonSimulator` runs. The record holds algorithms only and says nothing about
their security. -/
structure μCMZProofSystems (HS : HashSpec) (G F : Type) [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] [DecidableEq G] [SampleableGroup F G] where
  /-- `ZKP_cmz.iu`, the proof system of the user's issuance proof. -/
  iu : ∀ n, RiuProofSystem HS G F n
  /-- `ZKP_cmz.is`, the proof system of the server's issuance proof. -/
  is : RisProofSystem HS G F
  /-- `ZKP_cmz.p`, the proof system of the presentation proof. -/
  p : ∀ n, RpProofSystem HS G F n
  /-- The zero-knowledge simulator of `ZKP_cmz.iu`. -/
  simIu : ∀ n, RiuSimulator HS (iu n)
  /-- The zero-knowledge simulator of `ZKP_cmz.p`. -/
  simP : ∀ n, RpSimulator HS (p n)
  /-- The trace extractor of `ZKP_cmz.is`. -/
  extIs : RisExtractor HS is

section Advantages

variable {HS}

/-! ## The advantages of Theorem 5.8

The left-hand side of Theorem 5.8 and the three terms of its bound, which the games
over families of `Anonymity/Cost.lean` also take. They are
abbreviations, so they unfold in proofs. -/

/-- The credential system μCMZ of Figure 9 over the proof systems `Z`. -/
noncomputable abbrev μCMZProofSystems.credential (Z : μCMZProofSystems HS G F) (gen : G) :=
  μCMZCredentialSyntax F HS gen Z.iu Z.is Z.p

/-- `Adv^anon_{μCMZ,A,D}` of Definition 4.4 (O24 §4.3, p. 30) at the instance `I`,
with respect to the simulator `μCMZAnonSimulator` over `Z`, with the games started
from the empty random-oracle table. -/
noncomputable abbrev μCMZProofSystems.anonAdv (Z : μCMZProofSystems HS G F) {gen : G} {n : ℕ}
    (I : μCMZInstance F gen n) (issuer : AnonIssuer HS (Z.credential gen))
    (D : AnonDistinguisher HS (Z.credential gen) issuer.StA) (secParam : ℕ) : ℝ :=
  AnonAdv HS (Z.credential gen) issuer D
    (μCMZAnonSimulator HS gen Z.iu Z.is Z.p Z.simIu Z.simP Z.extIs)
    (secParam := secParam) (n := n) I.H I.sk I.pp I.m I.φ ∅

/-- `Adv^zk_{ZKP_cmz.iu,A}` (O24 §5.4, p. 40) at the crs `H`, with respect to the
simulator `sim`, for `R_cmz.iu` exactly. -/
noncomputable abbrev riuZKAdv {gen H : G} {n : ℕ} {π : RiuProofSystem HS G F n}
    (A : ZKAdversary HS (riuNIZKP HS gen H π)) (sim : RiuSimulator HS π) (secParam : ℕ) : ℝ :=
  ZKAdv HS (riuNIZKP HS gen H π) (riuDecRel HS gen H π) A (riuSimToZK HS gen H π sim) secParam

/-- `Adv^zk_{ZKP_cmz.p,A}` (O24 §5.4, p. 40) at the crs `H`, with respect to the
simulator `sim`, for `R_cmz.p` exactly. -/
noncomputable abbrev rpZKAdv {gen H : G} {n : ℕ} {π : RpProofSystem HS G F n}
    (A : ZKAdversary HS (rpNIZKP HS gen H π)) (sim : RpSimulator HS π) (secParam : ℕ) : ℝ :=
  ZKAdv HS (rpNIZKP HS gen H π) (rpDecRel HS gen H π) A (rpSimToZK HS gen H π sim) secParam

/-- `Adv^ksnd_{ZKP_cmz.is,A}` (O24 §5.4, p. 40) at the crs `H`, with respect to the
trace extractor `ext`, for `R_cmz.is` exactly. -/
noncomputable abbrev risKSNDAdv {gen H : G} {π : RisProofSystem HS G F}
    (A : KSNDAdversary HS (risNIZKP HS gen H π)) (ext : RisExtractor HS π) (secParam : ℕ) :
    ENNReal :=
  KSNDAdv HS (risNIZKP HS gen H π) (TraceExtractor.toKSND (risExtToTrace HS gen H π ext)) A
    (risDecRel HS gen H π) secParam

end Advantages

end KVAC.Schemes.MicroCMZ
