/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import VersoManual
import VersoBlueprint
import KVAC.Core.Group
import KVAC.Core.Hash
import KVAC.Core.ZKProof
import KVAC.Core.NIZKP.Security
import KVAC.Core.NIZKP.Extraction
import KVAC.Core.NIZKP.Composition
import KVAC.Core.AlgebraicMAC
import KVAC.Core.AlgebraicMAC.Security

open Verso.Genre Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true


#doc (Manual) "Core" =>
%%%
tag := "core"
%%%

Shared abstract algebra (Track 0). These typeclasses define the API contract
that every higher chapter imports: a prime-order group, hash and
random-oracle interfaces, a generic NIZK proof system, the CRS and
key-generation skeleton shared by every keyed scheme, and the algebraic
MAC syntax of O24, Section 3.2. The interfaces are designed once and
remain stable across the life of the project; concrete instantiations
live in the *Concrete run* chapter.

Per `docs/PLAN.md`, `KVAC/Core/` may import VCV-io (for the project-wide
`SampleableType` convention) but must not depend on any
deployment-specific structure.

# Prime-order group

:::group "core_group"
Prime-order group
:::

The algebraic backbone: an abelian, finite, cyclic, simple group `G` with
scalars in a generic field `F`. Equivalent — for a finite abelian group —
to `G ≃ ZMod p` for a prime `p`. Together with the `Module F G` action,
this is the abstract setting of O24, Section 3.1.

Two `class abbrev`s bundle the convention. Non-game files use the lighter
`PrimeOrderGroup`; game-construction files use `SampleableGroup`, which
extends it with VCV-io's `SampleableType G` for the `$ᵗ` sampling
notation.

:::definition "prime_order_group" (lean := "KVAC.Core.PrimeOrderGroup") (parent := "core_group")
The base algebraic convention: an `AddCommGroup G` that is `Fintype`,
`IsAddCyclic`, and `IsSimpleAddGroup`, together with a `Module F G`
action over a generic field `F`. Sufficient for abstract-syntax and
correctness files that do not sample group elements.
:::

:::definition "sampleable_group" (lean := "KVAC.Core.SampleableGroup, KVAC.Core.SampleableType.ofNonemptySubtype") (parent := "core_group")
A `PrimeOrderGroup F G` plus `SampleableType G`, intended for
security-game files that need VCV-io sampling on the group. Requires the
F-side `Fintype`, `DecidableEq`, `SampleableType` binders, and
`DecidableEq G` at the call site (see the docstring for the canonical
variable block).
:::

The notation convention is *additive* throughout, matching O24, Section
3.1 — the paper's `xG = X` becomes `x • G₀ = X` in Lean. See
`docs/STYLE_GUIDE.md` for the project-wide rule.

# Hash and random-oracle interfaces

:::group "core_hash"
Hash and random-oracle interfaces
:::

Abstract interface for the two hash functions of O24, both modelled as
random oracles: a transcript hash `H_p` mapping bit-strings to `ZMod p`
(used in Fiat–Shamir), and a hash-to-curve `H_G` mapping bit-strings to
group elements. `HashSpec` packages a hash's domain and range with the
instances a random-oracle implementation needs; `HashSpec.spec` is the
induced VCV-io `OracleSpec` signature `Dom →ₒ Rng`, and `HashSpec.roImpl`
binds it to VCV-io's lazy caching `randomOracle` over a `QueryCache`.
`transcriptHashSpec` and `curveHashSpec` name the paper's two
instantiations. Domains stay abstract (structured per scheme); the
injective-encoding and domain-separation obligations of the paper's
`{0,1}*` domain are discharged at the instantiation layer.

:::definition "random_oracle_hashes" (lean := "KVAC.Core.HashSpec, KVAC.Core.HashSpec.spec, KVAC.Core.HashSpec.Cache, KVAC.Core.HashSpec.roImpl, KVAC.Core.HashSpec.transcriptHashSpec, KVAC.Core.HashSpec.curveHashSpec") (parent := "core_hash") (tags := "paper, O24 §3")
*O24 Section 3, Notation.* The two random-oracle hashes used throughout
the paper: `H_p : {0,1}* → ℤ_p` for Fiat–Shamir transcript hashing and
`H_G : {0,1}* → 𝔾` for hash-to-curve.
:::

# Generic NIZK proof system

:::group "core_zkproof"
Generic NIZK proof system
:::

A non-interactive zero-knowledge proof system `ZKP = (S, P, V)` over a
relation family `R`. Setup yields a CRS; the prover takes `(crs, x, w)`
with `(x, w)` in `R`; the verifier checks a proof `π`. The four security
properties are completeness, knowledge soundness, zero-knowledge, and
(optionally) simulation-extractability — knowledge soundness under access
to simulated proofs.

:::definition "nizkp_syntax" (lean := "KVAC.Core.NIZKPSyntax, KVAC.Core.NIZKP, KVAC.Core.PerfectlyComplete, KVAC.Core.NIZKPSyntax.DecidableRelation") (parent := "core_zkproof") (tags := "milestone")
The paper-faithful proof-system carrier of O24 Section 3.3: crs-indexed
statement, witness, and proof families with monad-polymorphic `setup`,
`prove`, and `verify`, the perfect-completeness predicate, decidability
of the relation family, and the syntax-plus-completeness bundle.
:::

:::definition "zk_game" (lean := "KVAC.Core.ZKQuery, KVAC.Core.ZKProveSpec, KVAC.Core.ZKRO, KVAC.Core.ZKAdvSpec, KVAC.Core.ZKAdversary, KVAC.Core.ZKSimulator, KVAC.Core.zkROImpl, KVAC.Core.zkProveReal, KVAC.Core.zkProveSim, KVAC.Core.zkRun, KVAC.Core.zkGameReal, KVAC.Core.zkGameSim, KVAC.Core.ZKAdv, KVAC.Core.runRO") (parent := "core_zkproof") (tags := "milestone")
The two-world zero-knowledge game of O24 Section 3.3 on a
{uses "nizkp_syntax"}[] carrier: a Proveᵦ oracle answering with the real
prover or the simulator behind the `(x, w) ∈ R` guard, the lazy random
oracle of {uses "random_oracle_hashes"}[] with a reprogrammable cache,
and the absolute distinguishing advantage `ZKAdv`. Section 3.3 (p. 26)
asks for zero knowledge against any adversary. Restricting it to efficient
adversaries gives a computational specialization.
:::

:::theorem "runro_lift" (lean := "KVAC.Core.zkROImpl_eq_unifFwd_add, KVAC.Core.runRO_liftM, KVAC.Core.mem_support_runRO_liftM_iff, KVAC.Core.mem_support_runRO_bind, KVAC.Core.mem_support_runRO_pure") (parent := "core_zkproof") (tags := "milestone")
Oracle-free computations under `runRO`. A `ProbComp` computation lifted into
the `OracleComp (ZKRO H)` carrier of {uses "zk_game"}[] never queries the
random oracle, so `runRO` returns the cache it was given paired with each
output of the original computation (`runRO_liftM`), with the support form
`mem_support_runRO_liftM_iff`. The lemmas `mem_support_runRO_bind` and
`mem_support_runRO_pure` give the support of `runRO` on a bind and on `pure`.
A scheme uses this lift to reuse oracle-free
algorithms at the oracle carrier, for instance the μCMZ base MAC's `setup`
and `keygen` (issue #118), and the oracle-carrier correctness `CorrectRO`
relies on it.
:::

:::definition "extraction_game" (lean := "KVAC.Core.NIZKPSyntax.DecidableEqStmt, KVAC.Core.NIZKPSyntax.DecidableEqProof, KVAC.Core.witnessValid, KVAC.Core.KSNDAdversary, KVAC.Core.KSNDExtractor, KVAC.Core.ksndGame, KVAC.Core.KSNDAdv, KVAC.Core.SEQuery, KVAC.Core.SESpec, KVAC.Core.SEAdvSpec, KVAC.Core.SEAdversary, KVAC.Core.SimLog, KVAC.Core.SEState, KVAC.Core.seOracleImpl, KVAC.Core.SEExtractor, KVAC.Core.seGame, KVAC.Core.SEAdv") (parent := "core_zkproof") (tags := "milestone")
The knowledge-soundness and strong simulation-extractability games of O24
Section 3.3 on a {uses "nizkp_syntax"}[] carrier at `OracleComp (ZKRO H)`,
building on the simulator and random oracle of {uses "zk_game"}[]:
white-box extractors receiving the adversary value and the run's
observables (the output pair, the random-oracle cache at the end of the
adversary's run, and for SE the simulation log), the two experiments
`ksndGame` and `seGame` with `verify` threaded through that cache, and the
advantages `KSNDAdv` and `SEAdv`. The SE extractor returns a candidate
statement (O24 Section 3.3, p. 25). The `verify` no-sampling constraint is
deferred (issue #101).
:::

:::definition "trace_extractor" (lean := "KVAC.Core.TraceExtractor, KVAC.Core.TraceExtractor.toKSND, KVAC.Core.KnowledgeSoundWith, KVAC.Core.KnowledgeSound, KVAC.Core.TraceKnowledgeSound, KVAC.Core.KnowledgeSound.of_trace") (parent := "core_zkproof") (tags := "milestone")
An extractor from the crs, the statement, the proof and the random-oracle
table, without the adversary's code and coins that the white-box extractor of
{uses "extraction_game"}[] receives. The simulator of Theorem 5.8 invokes
the extractor inside the anonymity game, where no adversary is in scope, since
Definition 4.4 fixes the simulator before the adversary, so this is the
extractor it can call. The map `toKSND` embeds a trace extractor into the
white-box type, so the printed knowledge-soundness advantage applies to it. The
lemma `KnowledgeSound.of_trace` states that knowledge soundness with a trace
extractor implies the §3.3 notion, "there exists an extractor Ext" with
negligible advantage. Extractors carry no running-time bound, so the converse
holds as well, by classical choice
({bpref "trace_extractor_choice"}[]). The §9 extractor of the algebraic group
model is straight-line in this sense, but it also reads algebraic
representations that the table does not hold.
:::

:::definition "ksnd_simulation_oracle" (lean := "KVAC.Core.SimulationOracle, KVAC.Core.KSNDSimSpec, KVAC.Core.KSNDSimAdversary, KVAC.Core.ksndSimGame, KVAC.Core.KSNDSimAdv, KVAC.Core.Region, KVAC.Core.Region.restrict, KVAC.Core.Region.merge, KVAC.Core.Region.Disjoint, KVAC.Core.Region.Confined, KVAC.Core.TraceExtractor.ConfinedTo, KVAC.Core.ConfinedSystem, KVAC.Core.ZKSimulatorConfinedTo, KVAC.Core.DomainSeparated, KVAC.Core.regionROImpl, KVAC.Core.simulationOracleImpl, KVAC.Core.KSNDSimAdversary.toKSND, KVAC.Core.KSNDSimAdversary.toKSNDIn, KVAC.Core.KSNDSimAdversary.toKSND_eq_toKSNDIn") (parent := "core_zkproof") (tags := "milestone")
Knowledge soundness of a proof system of {uses "extraction_game"}[] while the
adversary holds a simulation oracle for other proof systems over the same
random oracle. This is the property hybrid H3 of Theorem 5.8 uses. The
other proof systems enter as a simulation oracle over the shared cache.
The extractor is a trace extractor, {uses "trace_extractor"}[]. Domain
separation is the "different random oracles" of Remark 5.9 within one
oracle, the mechanism the Remark names and not its requirement. A computation
is confined to a region of the random-oracle domain when its run from a table
equals its run from the restriction of the table to the region, with the part of
the table outside the region merged back into the final table. Its result and
its final table inside the region then depend on the restriction only, and every
final table agrees with the first one outside the region. This is an equation,
not a record of each access. A proof system or a simulator is confined when each
of its computations is, and an extractor when it returns the same on a table and
on its restriction. Domain separation confines the simulators of the other
systems and the system under extraction to disjoint regions. The reduction
serves the simulation region from a local table. It can be built from the
simulation region alone. With a domain-separation record it is the reduction
at the record's simulation region.
:::

:::theorem "trace_extractor_choice" (lean := "KVAC.Core.TraceExtractor.choose, KVAC.Core.ksndAdv_choose_le, KVAC.Core.TraceKnowledgeSound.of_knowledgeSound, KVAC.Core.TraceExtractor.choose_confinedTo") (parent := "core_zkproof") (tags := "milestone")
The converse of `KnowledgeSound.of_trace` of {uses "trace_extractor"}[]. The
trace extractor `TraceExtractor.choose` returns a witness of the statement
whenever one exists, selected with `Classical.choice`, and reads neither the
proof nor the table. Against every adversary and at every security parameter,
its knowledge-soundness advantage of {uses "extraction_game"}[] is at most that
of any white-box extractor (`ksndAdv_choose_le`). So a proof system that is
knowledge sound in the sense of §3.3, "there exists an extractor Ext", is
knowledge sound with a trace extractor
(`TraceKnowledgeSound.of_knowledgeSound`), and this extractor is confined to
every region of {uses "ksnd_simulation_oracle"}[]
(`TraceExtractor.choose_confinedTo`). The statement is about existence. The
proof gives no algorithm for turning an efficient white-box extractor into
an efficient trace extractor. Knowledge soundness stays a property of the one
extractor that is run: the extractor that returns no witness loses whenever the
verifier accepts, whatever another extractor of the same proof system does.
:::

:::proof "trace_extractor_choice"
An extractor loses a run when the verifier accepts and its output is not a
witness of the statement. On a statement with a witness the choice extractor
returns one. So it loses only when the verifier accepts a statement without a
witness, and there every extractor loses. Hence, run by run, its advantage is
at most that of any extractor. It does not read the table, so it is confined to
every region.
:::

:::theorem "oracle_split" (lean := "KVAC.Core.simulateQ_split_eq_gen, KVAC.Core.simulateQ_split_eq, KVAC.Core.Region.restrict_merge, KVAC.Core.Region.merge_merge_left, KVAC.Core.Region.merge_merge_right, KVAC.Core.Region.restrict_merge_of_disjoint, KVAC.Core.Region.merge_comm_of_disjoint") (parent := "core_zkproof") (tags := "milestone")
Let one handler answer oracle queries on one shared random-oracle table, and
let a second handler keep a local table for a region and forward every other
query to an outer handler with its own table, as the reduction of
{uses "ksnd_simulation_oracle"}[] does for the simulation region. If, for every
query and every pair of a local and an outer table, the first handler on the
merge of the pair equals the second on the pair with its two resulting tables
merged, then the same equation holds for every computation that makes such
queries. The lemma `simulateQ_split_eq_gen` states this for any state types and
any merge function, and `simulateQ_split_eq` is its instance at `Region.merge`,
which reads the local table inside the region and the outer table outside it.
The five identities of `Region.restrict` and `Region.merge` say that a merge
reads its first argument inside the region only and its second argument outside
it only, that a second region, disjoint from the first, reads the second
argument of the merge, and that merges at two disjoint regions commute.
:::

:::proof "oracle_split"
The second handler, run under the outer handler, is one handler on pairs of a
local and an outer table. Running a computation under the pair handler equals
running it under the second handler and then under the outer one. The
hypothesis says that the merge of the pair turns each query of the pair handler
into the same query of the first handler. A map of states that commutes with
every query commutes with the run of every computation, by induction on the
computation. This gives `simulateQ_split_eq_gen`, and `simulateQ_split_eq`
takes `Region.merge` for the merge function. Each of the five identities is an
equality of tables, checked at each point by cases on whether the point lies in
the region, or in one of the two disjoint regions.
:::

:::theorem "confined_on_merged_table" (lean := "KVAC.Core.Region.Confined.run_merge, KVAC.Core.Region.Confined.run_merge_of_disjoint, KVAC.Core.map_merge_run_simulateQ_liftM, KVAC.Core.simulationOracleImpl_run_merge") (parent := "core_zkproof") (tags := "milestone")
Confined computations on a merged table. Regions, confinement, the merge of
two tables and the reduction's handler `simulationOracleImpl` are those of
{uses "ksnd_simulation_oracle"}[]. A first table merged with a second reads
the first inside the region and the second outside it. Fix a region, a local
table and an outer table. A computation confined to the region, run on the
local table merged with the outer table, equals its run on the local table,
with its final table merged with the outer table
(`Region.Confined.run_merge`). A computation confined to a second region,
disjoint from the first, run on the same merged table, equals its run on the
outer table, with the local table merged with its final table
(`Region.Confined.run_merge_of_disjoint`). Let a `ProbComp` computation return
a value and a table. Lift it to the carrier `OracleComp (ZKRO H)` and run it
under the handler `zkROImpl` of {uses "zk_game"}[] from the outer table. With
the returned table merged with the final outer table, this run equals the
computation with its returned table merged with the outer table
(`map_merge_run_simulateQ_liftM`). The handler `simulationOracleImpl` runs a
simulation-oracle query on the local table and lifts the result. If the query
is confined to the region, then its run on the merged table equals the run of
this handler from the local table, under `zkROImpl` from the outer table, with
its final local table merged with its final outer table
(`simulationOracleImpl_run_merge`).
:::

:::proof "confined_on_merged_table"
By definition, a computation confined to a region runs on a table as it runs
on that table restricted to the region, with its final table merged with the
table it started on. Use this on the merged table and on the local table; in
the disjoint case, on the merged table and on the outer table. The identities
of {uses "oracle_split"}[] then give the same computation on both sides. A
lifted computation never queries the random oracle, so its run returns the
outer table it was given ({uses "runro_lift"}[]). The handler
`simulationOracleImpl` is the lift of the query's run on the local table, so
the last statement follows from the lifted case and from the first statement.
:::

:::theorem "random_oracle_on_merged_table" (lean := "KVAC.Core.Region.merge_not, KVAC.Core.roImpl_run_merge_of_mem, KVAC.Core.roImpl_run_merge_of_not_mem, KVAC.Core.map_merge_run_simulateQ_lift_query, KVAC.Core.regionROImpl_run_merge") (parent := "core_zkproof") (tags := "milestone")
One random-oracle query on a merged table. Regions, the merge of two tables
and the reduction's handler `regionROImpl` are those of
{uses "ksnd_simulation_oracle"}[]. The handler `zkROImpl` is that of
{uses "zk_game"}[]: its queries are uniform samples and random-oracle points.
The lazy random oracle `HashSpec.roImpl` is that of
{uses "random_oracle_hashes"}[]. Fix a region, a local table and an outer
table. The merge at the complement of the region, with the two tables
swapped, equals the merge at the region (`Region.merge_not`). At a point of
the region, the lazy random oracle, run on the local table merged with the
outer table, equals its run on the local table, with its final table merged
with the outer table (`roImpl_run_merge_of_mem`). At a point outside the
region, the same run equals its run on the outer table, with the local table
merged with its final table (`roImpl_run_merge_of_not_mem`). A handler
forwards a query when it sends the query on to the outer handler and leaves
its local table as it is. A forwarded query, run from the local table under
`zkROImpl` from the outer table, with its final local table merged with its
final outer table, equals `zkROImpl` on that query from the outer table, with
the local table merged with its final table
(`map_merge_run_simulateQ_lift_query`). The handler `regionROImpl` answers a
point of the region from the lazy random oracle on the local table and
forwards every other query. For every query, `zkROImpl` on the merged table
equals the run of `regionROImpl` from the local table, under `zkROImpl` from
the outer table, with its final local table merged with its final outer
table (`regionROImpl_run_merge`). This equation needs no hypothesis on the
region or on the two tables. It is the hypothesis of
{bpref "oracle_split"}[], with `zkROImpl` as the handler on the shared table
and as the outer handler, and with `regionROImpl` as the handler that keeps
the local table.
:::

:::proof "random_oracle_on_merged_table"
The merge identity holds at each point, by cases on whether the point is in
the region. The lazy random oracle of VCV-io answers from the table when the
table holds the point. Otherwise it samples an answer uniformly and writes
it at that point. At a point of the region the merged table reads the local
table, so the two runs hit or miss together. On a hit both return the stored
answer and leave their tables as they are. On a miss both sample, and
writing the answer in the merged table gives the local table with the answer
written, merged with the outer table. The case outside the region is the
case inside at the complement of the region with the two tables swapped, by
the merge identity. A forwarded query returns the local table it was given,
and `zkROImpl` answers the query it was sent. For the equation of
`regionROImpl`, take cases on the query. A uniform sample is forwarded, and
on a uniform sample `zkROImpl` returns the table it was given, so both sides
are the sample paired with the merged table. At a point of the region,
`regionROImpl` is the lift of the lazy random oracle's run on the local
table, so the lifted case of {uses "confined_on_merged_table"}[] and the
case inside the region apply. Every other point is forwarded, and the case
outside the region applies.
:::

:::theorem "domain_separated_game_equality" (lean := "KVAC.Core.Region.Confined.run_empty_of_disjoint, KVAC.Core.ksndSimGame_eq_ksndGame_of_domainSeparated, KVAC.Core.ksndSimGame_eq_ksndGame_of_confined") (parent := "core_zkproof") (tags := "milestone")
The two games under domain separation. Regions, confinement, the merge of
two tables, domain separation, the game with a simulation oracle and its
reduction are those of {uses "ksnd_simulation_oracle"}[]. The
knowledge-soundness game is that of {uses "extraction_game"}[]. A trace
extractor, and its form as an extractor of that game, are those of
{uses "trace_extractor"}[]. Let a computation be confined to a region, and
let a second region share no point with the first. The run of the
computation from the empty table equals the same run with the empty table
merged with its final table, at the second region
(`Region.Confined.run_empty_of_disjoint`). So the computation, run from the
empty table, leaves the second region empty. Under domain separation, the
game with a simulation oracle, played by an adversary with a trace
extractor, is the same program as the knowledge-soundness game played by
the reduction of that adversary, with the trace extractor as its extractor
(`ksndSimGame_eq_ksndGame_of_domainSeparated`). The equation is between the
two programs, so the two games also have the same output distribution. The
same equation holds at one security parameter with the confinement asked only
where the game uses it: setup confined to the region of the system under
extraction, and the simulation oracle, the verifier and the extractor confined
at every crs that setup can return (`ksndSimGame_eq_ksndGame_of_confined`). A
system that leaves its region at a crs that setup never returns meets these
hypotheses; domain separation asks confinement at every crs.
:::

:::proof "domain_separated_game_equality"
For the first statement, take the disjoint case of
{uses "confined_on_merged_table"}[] with the empty table as the local table
and as the outer table. The merge of two empty tables is the empty table.
For the second, rewrite the game with a simulation oracle stage by stage.
Setup is confined to the region of the system under extraction. By the
first statement, the game continues from the empty table merged with the
table that setup leaves, at the simulation region. The reduction starts
from the empty local table. By {uses "oracle_split"}[], the adversary's run
on that merged table equals its run under the reduction's two handlers from
the local table, under the handler of the knowledge-soundness game from the
outer table, with the final local table merged with the final outer table.
The hypothesis of the split holds at each query. For a simulation-oracle
query it is `simulationOracleImpl_run_merge`, since the query is confined
to the simulation region. For every other query it is the last equation of
{uses "random_oracle_on_merged_table"}[]. So after the adversary's run the
game with a simulation oracle holds the final local table merged with the
final outer table, and the knowledge-soundness game played by the reduction
holds the final outer table. The extractor reads the region of the system
under extraction only, and that region reads the outer table of a merge at
the simulation region. So the extractor on the merged table is the
extractor on the outer table. The verifier is confined to the same region.
By the disjoint case, its run on the merged table equals its run on the
outer table, with the local table merged with its final table. Both games
drop the verifier's final table. As an extractor of the knowledge-soundness
game, the trace extractor ignores the adversary. What remains is the
knowledge-soundness game played by the reduction.
:::

:::theorem "remark_59" (lean := "KVAC.Core.ksndSimAdv_le_ksndAdv_of_domainSeparated, KVAC.Core.ksndSimAdv_le_ksndAdv_of_confined") (parent := "core_zkproof") (tags := "milestone")
*O24 Remark 5.9.* Under domain separation, the advantage in the
game with a simulation oracle of {uses "ksnd_simulation_oracle"}[] is bounded by the
knowledge-soundness advantage of {uses "extraction_game"}[] for a reduction.
The reduction runs the simulators of the other systems on a local table of the region and
forwards every other query. This is the Remark's assertion that "knowledge
soundness suffices" when "the vector sizes mismatch", stated for any proof
system with a region in place of the mismatch. The Remark gives that assertion
for Schnorr proofs alone and without a proof, while Theorems 5.8 and 5.10 are
printed for any proof system for a relation containing `R_cmz`. The Remark's own
requirement, that simulated proofs "cannot be turned into proofs" of the other
relation, and the Schnorr instance have no formal counterpart. The bound also
holds at one security parameter with confinement asked only at the crs that
setup can return, for the reduction at the simulation region
(`ksndSimAdv_le_ksndAdv_of_confined`).
:::

:::proof "remark_59"
The game with a simulation oracle is the same program as the
knowledge-soundness game played by the reduction
({uses "domain_separated_game_equality"}[]). The bound follows from this
equation. Throughout, the shared cache of the game with a
simulation oracle equals the reduction's local table on the simulation region
and the cache of {uses "extraction_game"}[] outside it. With confinement
asked at the crs that setup can return only, the same argument runs at the crs
that the game samples, which is one of these. This holds after
setup: setup starts from the empty cache and is confined to the region of
the system under extraction, which is disjoint from the simulation region,
so it leaves the simulation region empty, and the reduction's local table
starts empty. The simulation oracle preserves the invariant by confinement
({uses "confined_on_merged_table"}[]). Both tables sample fresh points
uniformly ({uses "random_oracle_on_merged_table"}[]). The shared and outer
tables agree on the verifier's region, so confinement gives the same
verification result and the same final cache there. The extractor has the
same output distribution on either table by restriction.
:::

:::theorem "zk_simulation_oracle" (lean := "KVAC.Core.ZKSimSpec, KVAC.Core.ZKSimAdversary, KVAC.Core.zkSimRun, KVAC.Core.ZKSimAdv, KVAC.Core.ZKDomainSeparated, KVAC.Core.zkFwdProveImpl, KVAC.Core.zkSimulationOracleImpl, KVAC.Core.zkRegionROImpl, KVAC.Core.ZKSimAdversary.toZK, KVAC.Core.zkSimAdv_eq_zkAdv_of_domainSeparated, KVAC.Core.ZKSimAdversary.toZKIn, KVAC.Core.ZKSimAdversary.toZK_eq_toZKIn, KVAC.Core.zkSimAdv_eq_zkAdv_of_confined") (parent := "core_zkproof") (tags := "milestone")
Zero knowledge of a proof system while the adversary holds a simulation
oracle of {uses "ksnd_simulation_oracle"}[] for other proof systems over the
same random oracle. This is the property hybrid H2 of Theorem 5.8 uses,
since its reduction runs the simulator of one proof system inside the
zero-knowledge game of another. Domain separation confines the simulators of
the other systems to one region of the random-oracle domain, and setup, the
prover and the simulator of the proof system itself to a disjoint one. The
game runs the prover or the simulator and never the verifier, so these two
stand where the domain separation of the knowledge-soundness game has the
verifier and the extractor. Under domain separation, the advantage in the
game with a simulation oracle equals the zero-knowledge advantage of
{uses "zk_game"}[] for a reduction. The reduction forwards each `Prove` query,
runs the simulators of the other systems on a local table, answers a hash
query inside the simulation region from that table and forwards every other
query. It can be built from the simulation region alone; built with a record,
it is the reduction at the record's simulation region. The equality also holds
at one security parameter with confinement asked only where the game uses it:
setup confined to the region of the proof system, and the simulators of the
other systems, the prover and the simulator of the proof system confined at
every crs that setup can return (`zkSimAdv_eq_zkAdv_of_confined`).
:::

:::proof "zk_simulation_oracle"
Domain separation confines the prover and the simulator of the proof system
to its region, so every answer of the `Prove` oracle, in either world, is
confined there too ({uses "prove_oracle_on_merged_table"}[]). Hence, in
each world, the run of the game with a simulation oracle is the same program
as the run of the game of {uses "zk_game"}[] on the reduction
({uses "zk_domain_separated_run_equality"}[]). Throughout, the shared cache
of the first equals the reduction's local table on the simulation region and
the cache of the second outside it. This holds after setup, which is
confined to the region of the proof system and so leaves the simulation
region empty, as the local table is at its start. Each query preserves it.
The other simulators are confined to the simulation region. In either
world the `Prove` oracle is confined to the disjoint proof-system region.
A hash query is answered from the table that holds its point, and
both tables sample fresh points uniformly
({uses "zk_simulation_and_random_oracle_on_merged_table"}[]). Both games
discard the caches at the end, so the adversary's bit has the same
distribution in the two games, in each world, and the two advantages are
equal.
:::

:::theorem "prove_oracle_on_merged_table" (lean := "KVAC.Core.Region.confined_pure, KVAC.Core.Region.Confined.map, KVAC.Core.zkProveReal_confined, KVAC.Core.zkProveSim_confined, KVAC.Core.hstep_prove") (parent := "core_zkproof") (tags := "milestone")
One `Prove` query on a merged table. Regions, confinement and the merge of
two tables are those of {uses "ksnd_simulation_oracle"}[]. The `Prove`
oracles `zkProveReal` of the real world and `zkProveSim` of the simulated
world, and the handler `zkROImpl`, are those of {uses "zk_game"}[]. The
reduction's handler `zkFwdProveImpl` is that of
{uses "zk_simulation_oracle"}[]: it forwards each `Prove` query to the
`Prove` oracle of the zero-knowledge game and leaves its local table as it
is. The computation `pure a` returns `a`, leaves the table as it is, and is
confined to every region (`Region.confined_pure`). The map of a computation
confined to a region is confined to that region (`Region.Confined.map`).
Fix a crs and a region. If the prover at that crs, run under `zkROImpl`, is
confined to the region on every statement and witness, then every answer of
`zkProveReal` is confined to the region (`zkProveReal_confined`). If the
simulator at that crs is confined to the region on every statement, then
every answer of `zkProveSim` is confined to the region
(`zkProveSim_confined`). Let every answer of a `Prove` handler at that crs
be confined to the region, and let a second region share no point with the
first. Fix a local table and an outer table. For every `Prove` query, the
handler's answer, run on the local table merged with the outer table at the
second region, equals the run of `zkFwdProveImpl` from the local table,
under the `Prove` handler and `zkROImpl` from the outer table, with its
final local table merged with its final outer table (`hstep_prove`). This
equation is the hypothesis of {bpref "oracle_split"}[] at a `Prove` query,
with the `Prove` handler on the shared table, the `Prove` handler and
`zkROImpl` as the outer handler, and `zkFwdProveImpl` as the handler that
keeps the local table.
:::

:::proof "prove_oracle_on_merged_table"
By definition, a computation confined to a region runs on a table as it runs
on that table restricted to the region, with its final table merged with the
table it started on. For `pure a`, the restriction of a table to the region,
merged with the table, is the table. For a map, apply the function to the
returned value on both sides of the equation of the computation. An answer of
`zkProveReal` is the prover's run under `zkROImpl`, with its proof mapped to
`some`, when the statement and the witness are in the relation, and
`pure none` otherwise. An answer of `zkProveSim` is the same with the run of
the simulator. So the first two statements give the next two. For the last
statement, the run of `zkFwdProveImpl` from the local table is the forwarded
query, followed by the return of its answer with the local table. Under the
`Prove` handler and `zkROImpl`, the forwarded query is the answer of the
`Prove` handler. So the right side is that answer run from the outer table,
with the local table merged with its final table. The disjoint case of
{uses "confined_on_merged_table"}[] gives the same for the left side.
:::

:::theorem "zk_simulation_and_random_oracle_on_merged_table" (lean := "KVAC.Core.zkSimulationOracleImpl_run_merge, KVAC.Core.zkRegionROImpl_run_merge") (parent := "core_zkproof") (tags := "milestone")
A simulation-oracle query and a query of `ZKRO` on a merged table, under the
handlers of the zero-knowledge game. Regions, confinement, the merge of two
tables and the simulation oracle are those of
{uses "ksnd_simulation_oracle"}[]. The interface `ZKRO` of uniform samples and
random-oracle points, and its handler `zkROImpl`, are those of
{uses "zk_game"}[]. The reduction's handlers `zkSimulationOracleImpl` and
`zkRegionROImpl` are those of {uses "zk_simulation_oracle"}[]. The first runs
a simulation-oracle query on the local table and lifts the result to the
interface of the zero-knowledge game. The second answers a point of the region
from the lazy random oracle on the local table and forwards every other query.
Fix a crs, a `Prove` handler at that crs, a region, a local table and an outer
table. Let a query of the simulation oracle at that crs be confined to the
region. The simulation oracle's answer to the query, run on the local table
merged with the outer table at the region, equals the run of
`zkSimulationOracleImpl` on the query from the local table, under the `Prove`
handler and `zkROImpl` from the outer table, with its final local table merged
with its final outer table (`zkSimulationOracleImpl_run_merge`). For every
query of `ZKRO`, the answer of `zkROImpl`, run on the merged table, equals the
run of `zkRegionROImpl` on the query from the local table, under the `Prove`
handler and `zkROImpl` from the outer table, with its final local table merged
with its final outer table (`zkRegionROImpl_run_merge`). This equation needs
no hypothesis on the region or on the two tables. The two equations are the
hypothesis of {bpref "oracle_split"}[] at a simulation-oracle query and at a
query of `ZKRO`, with the simulation oracle and `zkROImpl` on the shared
table, the `Prove` handler and `zkROImpl` as the outer handler, and
`zkSimulationOracleImpl` and `zkRegionROImpl` as the handlers that keep the
local table.
:::

:::proof "zk_simulation_and_random_oracle_on_merged_table"
The run of `zkSimulationOracleImpl` from the local table is the simulation
oracle's run on the local table, lifted to the interface of the
zero-knowledge game. That run never queries the random oracle. Under the
`Prove` handler and `zkROImpl`, each of its uniform samples is a uniform
sample that leaves the outer table as it is. So the right side of the first
equation is the run on the local table, with its final table merged with the
outer table. The first statement of {uses "confined_on_merged_table"}[] gives
the same for the left side. The run of `zkRegionROImpl` from the local table
is the run of `regionROImpl` on the local table, lifted from the interface
`ZKRO` to that of the zero-knowledge game. A computation lifted in this way
makes no `Prove` query, so the `Prove` handler and `zkROImpl` together run it
as `zkROImpl` alone does. So the second equation is the last equation of
{uses "random_oracle_on_merged_table"}[].
:::

:::theorem "zk_domain_separated_run_equality" (lean := "KVAC.Core.zkSimRun_eq_zkRun_of_domainSeparated, KVAC.Core.zkSimRun_eq_zkRun_of_confined") (parent := "core_zkproof") (tags := "milestone")
The two runs of the zero-knowledge game under domain separation. Regions and
confinement are those of {uses "ksnd_simulation_oracle"}[]. The run of the
zero-knowledge game with a given `Prove` oracle is that of
{uses "zk_game"}[]. The run with a simulation oracle, domain separation and
the reduction are those of {uses "zk_simulation_oracle"}[]. Fix an adversary
with a simulation oracle, a security parameter and a `Prove` oracle. Under
domain separation, suppose that every answer of the `Prove` oracle, at every
crs of that security parameter, is confined to the region of the proof
system. Then the run with a simulation oracle and this `Prove` oracle is the
same program as the run of the zero-knowledge game with the same `Prove`
oracle, played by the reduction of the adversary
(`zkSimRun_eq_zkRun_of_domainSeparated`). The equation is between the two
programs, so the two runs also have the same output distribution. The same
holds with the confinement of the simulation oracle and of the `Prove` oracle
asked only at the crs that setup can return, and setup confined to the region
of the proof system (`zkSimRun_eq_zkRun_of_confined`).
:::

:::proof "zk_domain_separated_run_equality"
Rewrite the run with a simulation oracle stage by stage. Setup is confined to
the region of the proof system, which shares no point with the simulation
region. By the first statement of {uses "domain_separated_game_equality"}[],
the run continues from the empty table merged with the table that setup
leaves, at the simulation region. The reduction starts from the empty local
table. By {uses "oracle_split"}[], the adversary's run on that merged table
equals its run under the reduction's three handlers from the local table,
under the `Prove` oracle and `zkROImpl` from the outer table, with the final
local table merged with the final outer table. The hypothesis of the split
holds at each query. For a `Prove` query it is the last equation of
{uses "prove_oracle_on_merged_table"}[], since the answers of the `Prove`
oracle are confined to the region of the proof system, which is disjoint
from the simulation region. For a simulation-oracle query it is the first
equation of {uses "zk_simulation_and_random_oracle_on_merged_table"}[],
since domain separation confines the query to the simulation region. For a
query of `ZKRO` it is the second equation of the same node. Both runs return
the adversary's bit and drop their final tables, so they are the same
program.
:::

# Keyed setup

:::group "core_keyed_setup"
Keyed setup
:::

A Lean-level factoring rather than an O24 object. The algebraic MAC of
Definition 3.1 and the keyed-verification credential system of
Definition 4.2 open the same way, sampling a CRS `crs ← S(1^λ, n)` and
then a key pair `(sk, pp) ← K(crs)` over a CRS-selected message space.
`KeyedSetupSyntax` carries that shared preamble, so the intrinsic-typing
discipline is stated once instead of being repeated. `AlgebraicMACSyntax`
extends it directly; the framework's `KVACSyntax` extends it through the
credential predicate family.

:::definition "keyed_setup" (lean := "KVAC.Core.KeyedSetupSyntax, KVAC.Core.KeyedSetupSyntax.MsgVec, KVAC.Core.KeyedSetupSyntax.instDecidableEqMsg, KVAC.Core.issueChain") (parent := "core_keyed_setup") (tags := "milestone")
The CRS and key-generation skeleton common to every keyed scheme: the
CRS family `Crs secParam n`, the carriers `Msg`, `Sk`, and `Pp` selected
by a CRS, and the algorithms `setup` and `keygen`. `MsgVec` abbreviates
the attribute vector `Fin n → Msg crs`, the paper's `m⃗ ∈ M^n`.
`DecidableEqMsg` carries decidable equality on the message space, which
the security games need for their freshness checks. `issueChain` is the
state threading of three-move blind issuance (user request, optional server
response, user finalize) that the credential and anonymous-token
`issue` algorithms both instantiate.
:::

# Algebraic MAC

:::group "core_amac"
Algebraic MAC
:::

The syntax of O24 Section 3.2, Definition 3.1: an algebraic MAC
`MAC = (S, K, M, V)` for `n` attributes over a message family, with
correctness (every honestly generated MAC verifies) and UF-CMVA
(unforgeability under chosen-message and verification attacks) as the
target security notion. The abstract framework's extractability chapter
then proves the bridge from MAC UF-CMVA to KVAC extractability.

:::definition "algebraic_mac" (lean := "KVAC.Core.AlgebraicMACSyntax, KVAC.Core.Correct, KVAC.Core.AlgebraicMAC") (parent := "core_amac") (tags := "paper, O24 Def 3.1")
*O24 Definition 3.1.* Syntax of an algebraic message authentication code
for `n` attributes over a prime-order group: the algorithms `Setup`,
`KeyGen`, `MAC`, and `Verify`. The setup half is inherited from
{uses "keyed_setup"}[].
:::

:::definition "ufcmva_game" (lean := "KVAC.Core.SignedLog, KVAC.Core.UFQuery, KVAC.Core.UFOracleSpec, KVAC.Core.ufOracleImpl, KVAC.Core.UFAdversary, KVAC.Core.UF_CMVAGame, KVAC.Core.UF_CMVAAdv") (parent := "core_amac") (tags := "paper, O24 Fig 5")
*O24 Figure 5.* The unforgeability-under-chosen-message-and-verification
(UF-CMVA) security game for an algebraic MAC {uses "algebraic_mac"}[]: the
adversary holds signing and verification oracles and a private coin oracle
beside them, and must forge a valid MAC code on an unqueried message vector.
:::
