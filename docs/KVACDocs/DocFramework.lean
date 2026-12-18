/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import VersoManual
import VersoBlueprint
import KVAC.Framework

open Verso.Genre Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true


#doc (Manual) "Framework — abstract KVAC" =>
%%%
tag := "framework"
%%%

The abstract KVAC framework of O24, Section 4. The files under
`KVAC/Framework/` mirror Definitions 4.1–4.5 of the paper directly, and
`KVAC/Framework.lean` is the umbrella that bundles the syntax with a
correctness proof:

- `PredicateFamily.lean` — Definition 4.1 — Track F1, merged.
- `Syntax.lean` — Definition 4.2 — Track F1, merged.
- `Correctness.lean` — Definition 4.3 — Track F1, merged.
- `Anonymity.lean` — Definition 4.4 — Track F2, not yet written.
- `Extractability.lean` — Definition 4.5 — Track F2, not yet written.

The definitions are *scheme-agnostic* — both μCMZ and μBBS prove their
constructions satisfy these same paper-level statements, which is the
formalisation-correctness guarantee of the framework. The recommendation
from `docs/PLAN.md` is to drive these definitions from O24 Section 4
directly rather than from μCMZ's algebra; if the typeclass shapes mirror
the paper, μBBS will fit without contortions.

# Syntax (Definition 4.2)

:::group "framework_syntax"
KVAC syntax
:::

A KVAC scheme is a tuple of algorithms `(S, K, I, P)`:

- `S` — system setup,
- `K` — issuer key generation,
- `I` — interactive issuance, parametrised by a credential predicate,
- `P` — presentation.

The credential predicate family, describing which attributes the holder
reveals or proves about, is a structure that the syntax extends rather
than a parameter it takes. Extensions (rate-limiting, pseudonyms,
time-based policies) are therefore realised by the `Pred` type and
`holds` semantics a scheme supplies in its own instance.

:::definition "credential_predicate" (lean := "KVAC.Framework.PredicateFamily, KVAC.Framework.PredicateFamily.instDecidableEqPred") (parent := "framework_syntax") (tags := "paper, O24 Def 4.1")
*O24 Definition 4.1.* A credential predicate family: a per-CRS type of
predicate descriptions `Pred` with Boolean semantics `holds`, containing
the trivial predicate `φ₁` and closed under conjunction. Extends
{uses "keyed_setup"}[], because Definition 4.2 has the setup implicitly
define both the attribute space and the family.
Beyond Definition 4.1 the structure carries two game-support fields, the
exact-attribute predicate `φ_m⃗` that Figure 8's `NewUsr` oracle needs as
data, and decidable equality on predicate descriptions.
:::

:::definition "kvac_syntax" (lean := "KVAC.Framework.KVACSyntax, KVAC.Framework.KVACSyntax.instDecidableEqPresentMsg, KVAC.Framework.KVACSyntax.issue, KVAC.Framework.KVACSyntax.present, KVAC.Framework.KVACSyntax.mac") (parent := "framework_syntax") (tags := "paper, O24 Def 4.2")
*O24 Definition 4.2.* A keyed-verification credential system
`KVAC = (S, K, I, P)` for a predicate family
{uses "credential_predicate"}[]. Each one-round protocol is split into
its non-interactive moves as the paper does, issuance into `issueUsr₁`,
`issueSrv`, and `issueUsr₂`, presentation into `presentUsr` and
`presentSrv`. Both rejections are carried by `Option`, the issuer's
`σ' = ⊥` of this definition and the user's abort on the `check` lines of
Figure 9. The derived `issue` and `present` chain those moves into the
full interactions, generalising the paper's `KVAC.M` and `KVAC.V`
shorthands from `φ_m⃗` to an arbitrary predicate. The further shorthand
`mac` is the paper's `KVAC.M(sk, m⃗)` itself, `issue` specialised to the
exact-attribute predicate `φ_m⃗`.
:::

# Correctness (Definition 4.3)

:::group "framework_correctness"
KVAC correctness
:::

An honestly-generated credential, when presented under any predicate it
satisfies, always verifies. The *honestly generated* part is what makes
this a correctness rather than an unforgeability statement.

Definition 4.3 already quantifies over the supports of setup and key
generation, and `Correct` follows it there. Where it departs is the
experiment itself: the paper asks that presentation accept with
probability overwhelming in λ, whereas `Correct` quantifies over the
supports of `issue` and `present` and so demands probability one. That
strengthening is faithful for the perfectly-correct schemes here and
matches the algebraic MAC layer.

*TODO (Tracks CMZ-C, BBS-C).* The same definition also restricts the
predicate family to one containing every partial-disclosure predicate
`φ_a⃗`. The abstract family supplies the full-disclosure member `φ_m⃗` as
the `exactPred` field, but not the wildcard members. `Correct` is stated for all `φ` and `φ'`, so
it never needs them to exist. Exhibiting them is a scheme-level
obligation, discharged when μCMZ and μBBS build their predicate-family
instances.

:::definition "kvac_correctness" (lean := "KVAC.Framework.Correct, KVAC.Framework.KVAC, KVAC.Framework.CorrectOutcome, KVAC.Framework.RunSem, KVAC.Framework.GenCorrect, KVAC.Framework.probRunSem, KVAC.Framework.roRunSem, KVAC.Framework.CorrectRO, KVAC.Framework.KVACRO") (parent := "framework_correctness") (tags := "paper, O24 Def 4.3")
*O24 Definition 4.3.* Correctness for a KVAC scheme {uses "kvac_syntax"}[]:
honestly issued credentials always produce accepting presentations for
the predicates they satisfy. Stated as two halves, issuance never
rejects or aborts and presentation always accepts, so downstream proofs
can cite each. The bundled object `KVAC` pairs the syntactic algorithms
over `ProbComp` with a correctness proof, as O24 Definition 4.2 closes.

The statement is carrier generic. `GenCorrect` is the support-based form of
Definition 4.3 over a run semantics `RunSem`, which fixes the state an algorithm threads and the
relation "computation `c` can produce `a` from state `s` to `s'`", with the
conclusion `CorrectOutcome`. `Correct` is `GenCorrect` at `probRunSem`, the
stateless support-based semantics. `CorrectRO` is `GenCorrect` at
`roRunSem`, which threads one random-oracle cache through `setup`, `keygen`,
`issue` and `present` by `runRO`, the statement a Fiat–Shamir scheme over
the oracle carrier proves. Its first consumer is the proof that the extraction
game's `NewUsr` oracle never takes its `none` branch, in the stacked PR #140.

`KVACRO H` is the bundle at the oracle carrier, the syntax paired with
`CorrectRO H`, as `NIZKP H` is for proof systems.
:::

:::theorem "correct_lift_bridge" (lean := "KVAC.Framework.KVACSyntax.lift, KVAC.Framework.lift_setup, KVAC.Framework.lift_keygen, KVAC.Framework.lift_issue, KVAC.Framework.lift_present, KVAC.Framework.correct_of_correctRO, KVAC.Framework.correctRO_of_correct, KVAC.Framework.KVAC.toKVACRO") (parent := "framework_correctness") (tags := "milestone")
The two carriers of {uses "kvac_correctness"}[] agree on oracle-free schemes. A
credential system of {uses "kvac_syntax"}[] given at `ProbComp` embeds into the
oracle carrier by lifting each algorithm, and the O24 Definition 4.3 statement
at `ProbComp` is equivalent to the statement at the oracle carrier for the lift.
`KVAC.toKVACRO` carries a bundle across.
:::

:::proof "correct_lift_bridge"
A lifted algorithm never queries the oracle, so every cache of the run is the
empty table, and each `Runs` fact translates by the support lemma of
{uses "runro_lift"}[]. The derived issuance and presentation of the lift are the
lifts of the originals, since `liftM` commutes with `bind`.
:::

# Anonymity (Definition 4.4)

:::group "framework_anonymity"
KVAC anonymity
:::

The real-vs-simulated indistinguishability game. The notion has two
variants O24 distinguishes:

- *Statistical anonymity* — indistinguishability holds against unbounded
  adversaries; μCMZ achieves this.
- *Everlasting forward anonymity* — indistinguishability holds even
  against an adversary who later learns the issuer's secret key;
  relevant for μBBS.

Anonymity requires a simulator that can produce indistinguishable
transcripts for both issuance and presentation.

`Framework/Anonymity.lean` defines the game and its advantage at fixed
crs, keys, attribute vector, predicate and random-oracle cache, then the
predicate `Anonymous` over families of such instances indexed by the
security parameter, its statistical and everlasting forward variants, and
`AnonymousPoly` with the `n ≤ poly(λ)` side condition. The issuer adversary
and the distinguisher are two structures, so the variants constrain them
separately.

:::definition "kvac_anonymity" (lean := "KVAC.Framework.AnonSimulator, KVAC.Framework.AnonQuery, KVAC.Framework.AnonPresentSpec, KVAC.Framework.AnonComp, KVAC.Framework.anonPresentImpl, KVAC.Framework.anonROImpl, KVAC.Framework.AnonDistSpec, KVAC.Framework.AnonIssuer, KVAC.Framework.AnonDistinguisher, KVAC.Framework.anonIssuance, KVAC.Framework.anonGameRun, KVAC.Framework.anonGameReal, KVAC.Framework.anonGameSim, KVAC.Framework.AnonAdv, KVAC.Framework.AnonInstance, KVAC.Framework.AnonInstance.adv, KVAC.Framework.NonemptyMsg, KVAC.Framework.Anonymous, KVAC.Framework.StatisticallyAnonymous, KVAC.Framework.EverlastingForwardAnonymous, KVAC.Framework.AnonymousPoly") (parent := "framework_anonymity") (tags := "paper, O24 Def 4.4")
*O24 Definition 4.4.* Anonymity for a KVAC scheme {uses "kvac_syntax"}[].
An issuer adversary `A` holding the secret key interacts with the honest
user or with a simulator `Sim.I` that does not know the attributes, and a
distinguisher `D` then queries a `Present` oracle answered by the honest
user or by `Sim.P`. The advantage `AnonAdv` is the distinguishing advantage
between the two worlds at fixed crs, keys, attributes and predicate. The
scheme is anonymous when one simulator makes it negligible for every
efficient pair `(A, D)` at every family of instances, and statistically
anonymous when the guard is dropped. The advantage is an absolute difference.

On p. 30 the query predicate `φ′` gates the answer, but a successful call uses
the issuance predicate `φ`. Lean passes `φ′` to the presentation algorithm.
Informally, an issuer can save the attributes and `φ` for the distinguisher,
which answers failed tests locally and otherwise requests `φ`, true at issuance.
Failed issuance still yields `none`. Local answers leave the cache unchanged.
For a restricted class the wrapped pair must qualify, including the cost of
storage, evaluation and forwarding.
:::

# Extractability (Definition 4.5)

:::group "framework_extract"
KVAC extractability
:::

The multi-user man-in-the-middle extractability game. The extractor must
recover the attributes from any successful issuance or presentation
transcript, including in settings where the adversary mediates between
honest parties. The lemma that this implies the original CMZ14
single-user unforgeability is included as a sanity check.

*TODO (Track F2).* Define the extractability game (Definition 4.5) and
prove the reduction to CMZ14 unforgeability as a corollary.

:::definition "extractability_game" (lean := "KVAC.Framework.Extractor, KVAC.Framework.EXTQuery, KVAC.Framework.EXTOracleSpec, KVAC.Framework.EXTState, KVAC.Framework.EXTState.empty, KVAC.Framework.EXTComp, KVAC.Framework.liftRO, KVAC.Framework.getEXTState, KVAC.Framework.modifyEXTState, KVAC.Framework.extOracleImpl, KVAC.Framework.EXTAdvSpec, KVAC.Framework.EXTAdversary, KVAC.Framework.extROImpl, KVAC.Framework.EXTGame, KVAC.Framework.extSecurityGame, KVAC.Framework.EXTAdv") (parent := "framework_extract") (tags := "paper, O24 Fig 8") (effort := "medium") (priority := "high")
*O24 Figure 8.* The extractability game for a keyed-verification credential
system, with attribute extractors `Ext.I` and `Ext.P` run against the
adversary's issuance and presentation transcripts. The extractors receive the
random-oracle table as of the call besides the arguments Figure 8 prints, since
the extractors of O24 §5.5 are those of the proof systems. Those read the trace
of random-oracle queries.
:::

:::theorem "newusr_never_fails" (lean := "KVAC.Framework.support_zkROImpl_inl_run, KVAC.Framework.roImpl_run_some, KVAC.Framework.roImpl_run_none, KVAC.Framework.roImpl_step_of_le, KVAC.Framework.zkROImpl_step_of_le, KVAC.Framework.runRO_support_of_le, KVAC.Framework.newUsr_mac_isSome") (parent := "framework_extract") (tags := "milestone")
The `NewUsr` oracle of {uses "extractability_game"}[] never takes its
failure branch. Under the oracle-carrier correctness {uses "kvac_correctness"}[],
every result of the honest MAC code generation run from any random-oracle
cache at least as large as the keygen cache is a credential, so the user
counter always advances as in O24 Figure 8. The run is transported back to
the keygen cache by a cache transport lemma for `runRO`, built from one-step
support lemmas for the uniform-sampling and hash oracles of the random-oracle handler.
:::

:::proof "newusr_never_fails"
Transport the run from the game's cache `c` to the keygen cache `c₁ ≤ c`,
rewrite `mac` as `issue` at the exact-attribute predicate, specialise
`CorrectRO` there through `holds_exactPred`, and read `isSome` off the
`CorrectOutcome` conclusion. The transport lemma replays the lazily sampled
oracle query by query, a query cached in `c₁` answering identically, one
cached only in `c` being a fresh sample that returns the cached value.
:::

:::definition "kvac_extractability" (lean := "KVAC.Framework.Extractable, KVAC.Framework.PolyBounded, KVAC.Framework.ExtractablePoly") (parent := "framework_extract") (tags := "paper, O24 Def 4.5") (effort := "medium") (priority := "high")
*O24 Definition 4.5.* Extractability for a KVAC scheme {uses "kvac_syntax"}[]:
an extractor recovers the certified attributes from any accepting
presentation, in the game of {uses "extractability_game"}[]. The node
carries the predicates only. The clause "μCMZ is extractable" of O24
Theorem 5.10 is the predicate at the μCMZ instance, stated once a
λ-indexed group family gives negligibility its content (issue #148), and
the inequality of Theorem 5.10 is the node `mucmz_extractability`.
:::

:::theorem "kvac_polybounded_closure" (lean := "KVAC.Framework.PolyBounded.const, KVAC.Framework.PolyBounded.add, KVAC.Framework.PolyBounded.mul, KVAC.Framework.PolyBounded.mono") (parent := "framework_extract") (tags := "milestone")
The polynomially bounded functions of {uses "kvac_extractability"}[] contain the
constant functions and are closed under pointwise addition and multiplication. A
function that is at most a polynomially bounded function at every `lam` is
polynomially bounded.
:::

:::proof "kvac_polybounded_closure"
Bound each function by `c * lam ^ d + c`. Every power `lam ^ e` with `e ≤ d` is at
most `lam ^ d + 1`. So a sum is bounded with the larger exponent and a product with
the sum of the exponents, each with a larger constant.
:::
