/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import VersoManual
import VersoBlueprint
import KVAC.Schemes.MicroCMZ.Construction
import KVAC.Schemes.MicroCMZ.Relations
import KVAC.Schemes.MicroCMZ.ProofSystems
import KVAC.Schemes.MicroCMZ.Credential
import KVAC.Schemes.MicroCMZ.CredentialCorrectness
import KVAC.Schemes.MicroCMZ.CredentialGames
import KVAC.Schemes.MicroCMZ.Anonymity
import KVAC.Schemes.MicroCMZ.Anonymity.Reductions
import KVAC.Schemes.MicroCMZ.Anonymity.Statements
import KVAC.Schemes.MicroCMZ.Anonymity.Cost
import KVAC.Schemes.MicroCMZ.Anonymity.CostClasses
import KVAC.Schemes.MicroCMZ.Anonymity.Budgets
import KVAC.Schemes.MicroCMZ.Anonymity.Asymptotic
import KVAC.Schemes.MicroCMZ.Anonymity.SetupSupport
import KVAC.Schemes.MicroCMZ.Anonymity.Bridge
import KVAC.Schemes.MicroCMZ.Anonymity.RelationInclusion
import KVAC.Schemes.MicroCMZ.Anonymity.Hybrids
import KVAC.Schemes.MicroCMZ.Anonymity.HybridIu
import KVAC.Schemes.MicroCMZ.Anonymity.HybridP
import KVAC.Schemes.MicroCMZ.Anonymity.HybridIs
import KVAC.Schemes.MicroCMZ.Anonymity.Algebra
import KVAC.Schemes.MicroCMZ.Anonymity.Present
import KVAC.Schemes.MicroCMZ.Anonymity.Perfect
import KVAC.Schemes.MicroCMZ.Extractability

import KVAC.Schemes.MicroCMZ.AGMPolynomial
import KVAC.Schemes.MicroCMZ.AlgebraicMAC
import KVAC.Schemes.MicroCMZ.SignMask
import KVAC.Schemes.MicroCMZ.AGMReduction
import KVAC.Schemes.MicroCMZ.UFCMVA
import KVAC.Schemes.MicroCMZ.UFCMVAHelp
import KVAC.Schemes.MicroCMZ.ATVariant
import KVAC.Schemes.MicroCMZ.ATVariantPiIs
import KVAC.Schemes.MicroCMZ.OneMoreUnforgeability

open Verso.Genre Manual
open Informal

set_option verso.blueprint.externalCode.strictResolve true


#doc (Manual) "μCMZ" =>
%%%
tag := "microcmz"
%%%

The first concrete instantiation of the abstract framework, corresponding
to O24, Section 5. μCMZ improves on Chase–Meiklejohn–Zaverucha (2014):
O(1) issuance cost (down from O(n)), statistical anonymity, and security
in the algebraic group model under 3-DL. The CMZ family it improves is
deployed at scale (Signal private groups, Tor's Lox).

Files delivered under `KVAC/Schemes/MicroCMZ/`:

- `Construction.lean` — Section 5.1, base MAC.
- `Relations.lean` — Section 5.1, Eqs. 9–11 Σ-protocols.
- `Credential.lean` — Section 5.1, the credential of Figure 9.
- `ProofSystems.lean` — Section 5.1, Figure 9, the three proof-system
  parameters of the credential.
- `AlgebraicMAC.lean` — Section 5.3, AGM game and its forgetful map to the
  UF-CMVA game with the oracle Help.
- `AGMPolynomial.lean` — Section 5.3, Lemma 5.4 polynomial layer.
- `SignMask.lean` — Section 5.3, sign-mask distributions.
- `AGMReduction.lean` (with `AGMReduction/Core.lean`, `Coupling.lean`,
  `SignCoupling.lean`, `RedFull.lean`, `SecurityN1.lean`,
  `AttributeCollapse.lean`, `GapDLReduction.lean`, and `Security.lean`) —
  Section 5.3, the Lemma 5.4 reduction core, coupling lemmas, Sign-oracle
  coupling and analysis experiment, the Lemma 5.4 statement, the Claim 5.7
  reduction to `n = 1`, the Claim 5.6 gap-DL reduction, and the Lemma 5.5
  statement.
- `UFCMVAHelp.lean` — Section 5.2, the UF-CMVA game with the oracle Help.
- `UFCMVA.lean` — Section 5.2, Theorem 5.1 in the UF-CMVA game with the
  oracle Help.
- `ATVariant.lean` — Section 5.6, the `μCMZ_AT` core scheme.
- `OneMoreUnforgeability.lean` (with `OneMoreUnforgeability/Game.lean`,
  `Polynomial.lean`, `Transcript.lean`, `CaseEvents.lean` and
  `Statements.lean`) — Section 5.6, the AGM OMUF game over the
  core, the Equations 17 to 22 polynomial layer, the game trace with its
  case events, and the Theorem 5.11 statements.
- `Anonymity.lean` — Section 5.4, the simulator of Theorem 5.8.
- `Anonymity/Reductions.lean` — Section 5.4, the three reductions of the proof of
  Theorem 5.8, the simulation oracle of hybrid H2 and the domain-separation
  records of hybrids H2 and H3.
- `Anonymity/Statements.lean` — Section 5.4, the bound of Theorem 5.8 at one
  instance, and the same bound under a weaker form of hypothesis 3 of the
  corrected statement on issue #274, expressed via `Region.Confined`.
- `Anonymity/Cost.lean` — Section 5.4, the families over the security parameter on
  which Theorem 5.8 is read asymptotically: the query kinds that budgets count, the
  adversaries with their nonzero crs, the four games, the efficiency classes, the
  budgets and the running-time transforms of the three reductions.
- `Anonymity/CostClasses.lean` — Section 5.4, the cost classes of the three reductions
  of Theorem 5.8: their running-time transforms keep polynomial bounds, and each
  reduction is a reduction with cost over the efficient families.
- `Anonymity/Budgets.lean` — Section 5.4, the query budgets of the reductions of
  Theorem 5.8, derived from the adversary and primitive query bounds.
- `Anonymity/Asymptotic.lean` — Section 5.4, Theorem 5.8 over the security
  parameter, under hypotheses on the proof systems and on supplied costs.
- `Anonymity/SetupSupport.lean` — Section 5.4, the crs that the setup of μCMZ
  returns are the nonzero elements.
- `Anonymity/Bridge.lean` — Section 5.4, `AnonymousPoly` for μCMZ from Theorem
  5.8 over the security parameter, for one syntax fixed across the security
  parameter.
- `Anonymity/RelationInclusion.lean` — Section 5.4, zero knowledge for a relation
  containing `R_cmz.iu` or `R_cmz.p` bounds the corresponding term when the
  adversary class contains the guarded reduction.
- `Anonymity/Hybrids.lean` — Section 5.4, the hybrids H1, H2 and H3 of the proof
  of Theorem 5.8, and two lemmas: the statements that the user proves at
  issuance and at a presentation satisfy their relations.
- `Anonymity/HybridIu.lean` — Section 5.4, the step from H0 to H1 of the proof
  of Theorem 5.8: the two worlds of the zero-knowledge game of `ZKP_cmz.iu`,
  played by `A′`, the reduction against zero knowledge of `ZKP_cmz.iu`
  (§5.4, p. 41), are H0 and H1.
- `Anonymity/HybridP.lean` — Section 5.4, the step from H1 to H2 of the proof
  of Theorem 5.8: the two worlds of the zero-knowledge game of `ZKP_cmz.p` with
  the simulation oracle of `ZKP_cmz.iu`, played by the adversary of hybrid H2,
  are H1 and H2.
- `Anonymity/HybridIs.lean` — Section 5.4, the step from H2 to H3 of the proof
  of Theorem 5.8: each of the two hybrids as one shared prefix, which runs the
  extractor of `ZKP_cmz.is`, followed by a continuation of its own. The
  continuations differ only on an event that is at most as likely as a win of
  `anonIsRedSim`, the reduction against knowledge soundness of `ZKP_cmz.is`
  (§5.4, p. 41), in the knowledge-soundness game of `ZKP_cmz.is` with the
  simulation oracle of `ZKP_cmz.iu`. Under the part of the condition of Remark 5.9
  that H3 uses at the crs `H`, the distinguishing advantage between H2 and H3
  is at most the term
  `Adv^ksnd_{ZKP_cmz.is,A″}` of the bound of Theorem 5.8.
- `Anonymity/Algebra.lean` — Section 5.4, the facts about scalars and group
  elements on which hybrids H4 and H5 of the proof of Theorem 5.8 rest, and one
  fact about distributions.
- `Anonymity/Present.lean` — Section 5.4, one presentation by the user in hybrid
  H3 and one by the simulator of Theorem 5.8, and the lift of that
  comparison to every run of the distinguisher.
- `Anonymity/Perfect.lean` — Section 5.4, hybrid H3 of the proof of Theorem 5.8
  against the simulated world of the anonymity game: the two have the same
  output distribution.
- `Extractability.lean` — Section 5.5, the proof systems at the sampled crs, the
  candidate `Z` and the single-user extraction adversary.

:::theorem "mucmz_is_kvac" (tags := "paper, O24 Thm 1") (effort := "small") (priority := "medium")
*O24 Theorem 1.* μCMZ is a keyed-verification anonymous credential
system: extractable (in the algebraic group model) and anonymous, and
its variant `μCMZ_AT` is one-more unforgeable, each with the stated
advantage bound.
:::

:::proof "mucmz_is_kvac"
The credential claims are {uses "mucmz_extractable_kvac"}[] (whose proof
already combines anonymity and extractability); the variant claim is
{uses "mucmz_at_omuf"}[].
:::

# Construction (Section 5.1)

:::group "cmz_construction"
μCMZ construction
:::

The four protocol algorithms: `KeyGen`, `Setup`, `Issue` (with predicate
`φ`), and `Present`. Stated over the abstract `SampleableGroup F G`
(setup samples group elements, and the MAC samples its base `U`) — no curve, hash
function, or deployment is committed to here.

The base MAC of the construction and the credential around it, issuance
and presentation over the three proof systems of Figure 9, are both
delivered. The theorem {bpref "mucmz_correctness"}[] proves the correctness of
the credential at the oracle carrier.

:::definition "mucmz_base_mac" (lean := "KVAC.Schemes.MicroCMZ.Params, KVAC.Schemes.MicroCMZ.Key, KVAC.Schemes.MicroCMZ.Code, KVAC.Schemes.MicroCMZ.keygen, KVAC.Schemes.MicroCMZ.setup, KVAC.Schemes.MicroCMZ.macScalar, KVAC.Schemes.MicroCMZ.mac, KVAC.Schemes.MicroCMZ.verify, KVAC.Schemes.MicroCMZ.helpEq, KVAC.Schemes.MicroCMZ.μCMZBaseMACSyntax, KVAC.Schemes.MicroCMZ.μCMZBaseMAC, KVAC.Schemes.MicroCMZ.μCMZBaseMAC_correct, KVAC.Schemes.MicroCMZ.uniformNonzero, KVAC.Schemes.MicroCMZ.mem_support_uniformNonzero, KVAC.Schemes.MicroCMZ.mem_support_setup, KVAC.Schemes.MicroCMZ.instSampleableTypeNeZero") (parent := "cmz_construction") (tags := "milestone")
The μCMZ base MAC over an abstract prime-order group
({uses "sampleable_group"}[]): key sampling, the scalar-side MAC
`V = (x₀ + xᵣ + Σᵢ xᵢmᵢ)·U` with a nonvanishing base `U`, deterministic
verification, the equation of the oracle `Help` of §5.2 that the games with
`Help` share, the packaging as an algebraic MAC ({uses "algebraic_mac"}[])
with its correctness proof, and the sampler of nonzero group elements
`uniformNonzero` for `G×`.
:::

:::definition "mucmz_keygen_support" (lean := "KVAC.Schemes.MicroCMZ.mem_support_keygen, KVAC.Schemes.MicroCMZ.uniformUnits, KVAC.Schemes.MicroCMZ.mem_support_uniformUnits") (parent := "cmz_construction") (tags := "milestone")
Support-level utilities on the base MAC of {uses "mucmz_base_mac"}[] that
the scheme layers read: the support characterization of `keygen`, which
determines the public parameters `(x₀·H, xᵣ·G₀, xᵢ·G₀)` from the secret
key, and the sampler of nonzero scalars `uniformUnits` for the paper's
`ℤ_p^×` draws, with its support lemma.
:::

:::definition "mucmz_policy_layer" (lean := "KVAC.Schemes.MicroCMZ.Policy, KVAC.Schemes.MicroCMZ.PublicBases, KVAC.Schemes.MicroCMZ.Enforces, KVAC.Schemes.MicroCMZ.trivialPolicy, KVAC.Schemes.MicroCMZ.andPolicy, KVAC.Schemes.MicroCMZ.exactPolicy, KVAC.Schemes.MicroCMZ.exactPolicy_eq_true_iff, KVAC.Schemes.MicroCMZ.riu_enforces_trivialPolicy, KVAC.Schemes.MicroCMZ.rp_enforces_trivialPolicy") (parent := "cmz_construction") (tags := "milestone")
Credential policies `φ` over attribute vectors, the public issuer bases,
the enforcement predicate connecting a relation to its policy, and the
trivial policy with its enforcement lemmas. Conjunction and the
full-disclosure policy `φ_m⃗` complete the predicate family of O24
Definitions 4.1 and 4.3 over policies.
:::

:::definition "mucmz_proof_system_parameters" (lean := "KVAC.Schemes.MicroCMZ.ProofSystemFor, KVAC.Schemes.MicroCMZ.ProofSystemFor.instDecidableEqProof, KVAC.Schemes.MicroCMZ.ProofSystemFor.toNIZKPSyntax, KVAC.Schemes.MicroCMZ.RiuProofSystem, KVAC.Schemes.MicroCMZ.RisProofSystem, KVAC.Schemes.MicroCMZ.RpProofSystem, KVAC.Schemes.MicroCMZ.instDecidableEqRpStmt") (parent := "cmz_construction") (tags := "milestone")
The prover and verifier of a non-interactive proof system with fixed crs,
statement and witness types, over the shared random oracle. Both take the
crs element `H`, which `R_is` and `R_p` mention. The μCMZ credential takes three
of them as parameters, for {uses "riu_relation"}[], {uses "ris_relation"}[],
and {uses "rp_relation"}[]. A conversion to `NIZKPSyntax`, given a setup and
a relation, makes the proof-system properties apply. Decidable equality on
`R_p` statements supports the simulation-extractability game.
:::

:::theorem "mucmz_sigma_protocols" (lean := "KVAC.Schemes.MicroCMZ.riuSigma, KVAC.Schemes.MicroCMZ.riuSigma_complete, KVAC.Schemes.MicroCMZ.riuSigma_hvzk, KVAC.Schemes.MicroCMZ.riuSigma_speciallySoundAt, KVAC.Schemes.MicroCMZ.riuSigma_speciallySoundAt_trivial, KVAC.Schemes.MicroCMZ.riuSimTranscript, KVAC.Schemes.MicroCMZ.risSigma, KVAC.Schemes.MicroCMZ.risSigma_complete, KVAC.Schemes.MicroCMZ.risSigma_hvzk, KVAC.Schemes.MicroCMZ.risSigma_speciallySound, KVAC.Schemes.MicroCMZ.risSimTranscript, KVAC.Schemes.MicroCMZ.rpSigma, KVAC.Schemes.MicroCMZ.rpSigma_complete, KVAC.Schemes.MicroCMZ.rpSigma_hvzk, KVAC.Schemes.MicroCMZ.rpSigma_speciallySoundAt, KVAC.Schemes.MicroCMZ.rpSigma_speciallySoundAt_trivial, KVAC.Schemes.MicroCMZ.rpSimTranscript") (parent := "cmz_construction") (tags := "milestone")
Interactive Σ-protocols for the three relations {uses "riu_relation"}[],
{uses "ris_relation"}[], and {uses "rp_relation"}[], each with
completeness, honest-verifier zero-knowledge via an explicit simulated
transcript, and special soundness, over a {uses "sampleable_group"}[]
carrier. Their Fiat–Shamir compilation into a `NIZKPSyntax` is future
work (see the *Proof systems* chapter).
:::

:::proof "mucmz_sigma_protocols"
Each protocol commits with fresh uniform masks, responds linearly
(`z = ρ + c·w`), and verifies the corresponding linear identity.
Completeness is algebra; honest-verifier zero-knowledge samples the
response first and solves for the commitment; special soundness
subtracts two accepting transcripts.
:::

:::definition "mucmz_construction" (lean := "KVAC.Schemes.MicroCMZ.credIssueCoins, KVAC.Schemes.MicroCMZ.credPresentCoins, KVAC.Schemes.MicroCMZ.credBases, KVAC.Schemes.MicroCMZ.credIssueCommit, KVAC.Schemes.MicroCMZ.credPresentElems, KVAC.Schemes.MicroCMZ.credIssueUsr₁, KVAC.Schemes.MicroCMZ.credIssueSrv, KVAC.Schemes.MicroCMZ.credIssueUsr₂, KVAC.Schemes.MicroCMZ.credPresentUsr, KVAC.Schemes.MicroCMZ.credPresentSrv, KVAC.Schemes.MicroCMZ.μCMZCredKeyedSetup, KVAC.Schemes.MicroCMZ.μCMZCredentialSyntax, KVAC.Schemes.MicroCMZ.nonemptyMsg_μCMZCredentialSyntax") (parent := "cmz_construction") (tags := "paper, O24 Fig 9")
*O24 Figure 9.* The μCMZ keyed-verification credential system
construction (a variant of `MAC_GGM`), instantiating the KVAC syntax
{uses "kvac_syntax"}[] from an algebraic MAC {uses "algebraic_mac"}[]; the boxed
part is removable for the one-more unforgeable variant. The MAC side is
{uses "mucmz_base_mac"}[]. Issuance and presentation are
`μCMZCredentialSyntax`, a `KVACSyntax` at the oracle carrier over the three
proof systems of {uses "mucmz_proof_system_parameters"}[], with setup and key
generation those of the base MAC lifted through `liftM`. The issuance nonces
and the presentation rerandomizer are drawn from the nonzero scalars, and the
presentation server checks `U' ≠ 0` outside `R_cmz.p`, as Figure 9 does.
The extraction game {bpref "extractability_game"}[] and the anonymity game
{bpref "kvac_anonymity"}[] elaborate at this instance, in `CredentialGames.lean`,
which also proves that the message family is non-empty, the standing assumption
of {bpref "kvac_anonymity"}[].
:::

:::theorem "mucmz_correctness" (lean := "KVAC.Schemes.MicroCMZ.ProofSystemFor.CompleteRO, KVAC.Schemes.MicroCMZ.ProofSystemFor.verify_of_perfectlyComplete, KVAC.Schemes.MicroCMZ.credIssue_correct, KVAC.Schemes.MicroCMZ.credPresent_correct, KVAC.Schemes.MicroCMZ.μCMZCredential_correctRO") (parent := "cmz_construction") (tags := "milestone")
The credential of {uses "mucmz_construction"}[] satisfies the oracle-carrier
correctness {uses "kvac_correctness"}[]. The hypotheses are a nonzero
generator and the perfect completeness of `π_iu`, `π_is` and `π_p` for the
relations {uses "riu_relation"}[], {uses "ris_relation"}[] and
{uses "rp_relation"}[], with the scheme's crs setup `H ←$ G×`. The
abbreviation `ProofSystemFor.CompleteRO` states this completeness.
:::

:::proof "mucmz_correctness"
Perfect completeness fixes only the empty starting cache. The cache transport
of {uses "newusr_never_fails"}[] replays every prover and verifier run from the
empty cache, so each proof verifies from every cache. Issuance then yields a
MAC code that passes the check of {uses "mucmz_base_mac"}[], by the unblinding
algebra `V' − s·U' = (x₀ + xᵣ + Σᵢ xᵢmᵢ)·U'`. On such a MAC code the server's recomputed `Z`
equals the user's, so presentation accepts.
:::

:::definition "riu_relation" (lean := "KVAC.Schemes.MicroCMZ.RiuStmt, KVAC.Schemes.MicroCMZ.RiuWitness, KVAC.Schemes.MicroCMZ.riuRel") (parent := "cmz_construction") (tags := "paper, O24 Eq 9")
*O24 Equation 9.* `R_iu`, the μCMZ issuance user-proof relation of
{uses "mucmz_construction"}[]: knowledge of an opening of the attribute commitment
`C'` satisfying the policy `φ` ({uses "mucmz_policy_layer"}[]).
:::

:::definition "ris_relation" (lean := "KVAC.Schemes.MicroCMZ.RisStmt, KVAC.Schemes.MicroCMZ.RisWitness, KVAC.Schemes.MicroCMZ.risRel") (parent := "cmz_construction") (tags := "paper, O24 Eq 10")
*O24 Equation 10.* `R_is`, the μCMZ issuance server-proof relation of
{uses "mucmz_construction"}[]: knowledge of `(x₀, u)` consistent with the issuer
parameters and the returned blinded pair `(U', V')`.
:::

:::definition "rp_relation" (lean := "KVAC.Schemes.MicroCMZ.RpStmt, KVAC.Schemes.MicroCMZ.RpWitness, KVAC.Schemes.MicroCMZ.rpRel") (parent := "cmz_construction") (tags := "paper, O24 Eq 11")
*O24 Equation 11.* `R_p`, the μCMZ presentation-proof relation of
{uses "mucmz_construction"}[]: knowledge of `(r', r⃗, m⃗)` opening the presentation
commitments over `U'` and `Z`, with the policy `φ`
({uses "mucmz_policy_layer"}[]) satisfied.
:::

# Algebraic-MAC security (Section 5.3)

:::group "cmz_amac"
μCMZ MAC security
:::

*Theorem 5.1.* μCMZ, viewed as an algebraic MAC under the *Core*
algebraic-MAC interface, is UF-CMVA in the algebraic group model under
3-DL and gap-DL. The proof factors through two lemmas:

- *Lemma 5.4* — the `n = 1` attribute case,
- *Lemma 5.5* — the general `n`-attribute case, lifted from Lemma 5.4.

This is the load-bearing security result for μCMZ; extractability
(Section 5.5) factors through it. The anonymous-token one-more
unforgeability (Section 5.6) is a separate direct AGM analysis and does
not route through this theorem.

The Lemma 5.4 workshop is merged: the AGM game, the verification
polynomial with its identity case, and the sign-mask distribution
lemmas. The `AGMReduction` core is merged on top — the game-polynomial
eval bridge, the challenge embedding, the simulated oracle, and
discrete-log root recovery — and with it the first slice of the
probability bound: the coupling lemmas the oracle-fidelity argument is
built from, and the static Schwartz–Zippel bound for a fixed
verification polynomial. What remains for Lemma 5.4 itself is to run the
coupling over the whole game and to carry Schwartz–Zippel over to the
adversary's own polynomial, which depends on its view.

*TODO (Section 5.3).* Finish the reduction's success-probability bound
from these pieces, then assemble Lemma 5.4, and prove Lemma 5.5.

:::definition "agm_model" (lean := "KVAC.Schemes.MicroCMZ.AGMRepr, KVAC.Schemes.MicroCMZ.AGMRepr.eval, KVAC.Schemes.MicroCMZ.AGMRepr.evalParams, KVAC.Schemes.MicroCMZ.AGMQuery, KVAC.Schemes.MicroCMZ.AGMOracleSpec, KVAC.Schemes.MicroCMZ.AGMLog, KVAC.Schemes.MicroCMZ.agmOracleImpl, KVAC.Schemes.MicroCMZ.agmUFImpl, KVAC.Schemes.MicroCMZ.agmUFImpl_inr, KVAC.Schemes.MicroCMZ.AGMUFAdversary, KVAC.Schemes.MicroCMZ.AGM_UF_CMVAGame, KVAC.Schemes.MicroCMZ.AGM_UF_CMVAAdv, KVAC.Schemes.MicroCMZ.glog, KVAC.Schemes.MicroCMZ.glog_smul, KVAC.Schemes.MicroCMZ.glog_smul_self, KVAC.Schemes.MicroCMZ.glog_add, KVAC.Schemes.MicroCMZ.glog_smul_scalar, KVAC.Schemes.MicroCMZ.gen_ne_zero") (parent := "cmz_amac") (tags := "milestone")
The UF-CMVA game of {uses "ufcmva_game"}[] specialised to algebraic
adversaries, with a private coin oracle beside the oracles, against the
`n`-attribute base MAC
({uses "mucmz_base_mac"}[]): adversaries give every group element they submit
by its AGM representation alone, the challenger evaluates the representations
and answers honestly on the evaluated elements, and the discrete-log
bookkeeping runs through `glog` with its linearity laws, over a
{uses "sampleable_group"}[] carrier.
:::

:::theorem "identity_case_lem54" (lean := "KVAC.Schemes.MicroCMZ.AGMPoly.spec, KVAC.Schemes.MicroCMZ.AGMPoly.identity_case, KVAC.Schemes.MicroCMZ.AGMPoly.toPoly_eq_zero_of_verifPoly_eq_zero") (parent := "cmz_amac") (tags := "milestone")
Case 1 of Lemma 5.4: if the verification identity
{uses "agm_verification_polynomial"}[] holds over the polynomial ring
for a fresh forgery message, the representation of `U*` is the zero
polynomial, so the forgery is invalid. Proved by power-separating
specialisation through the algebra map `spec`.
:::

:::proof "identity_case_lem54"
Eight coefficient read-offs. Each specialises the multivariate identity
through `spec` with a power-separating assignment, isolating one
coefficient of the forgery representation on a distinct power of `X`;
freshness of the forged message cancels the `(m* − mⱼ)` factors.
:::

:::theorem "sign_masks" (lean := "KVAC.Schemes.MicroCMZ.instSampleableNonVanishingMasks, KVAC.Schemes.MicroCMZ.reductionMaskSample, KVAC.Schemes.MicroCMZ.signMaskFun, KVAC.Schemes.MicroCMZ.signMaskFun_bijective, KVAC.Schemes.MicroCMZ.signMaskEquiv, KVAC.Schemes.MicroCMZ.sign_U_dist_eq, KVAC.Schemes.MicroCMZ.sign_masked_tag_dist_eq, KVAC.Schemes.MicroCMZ.sign_U_bu_dist_eq") (parent := "cmz_amac") (tags := "milestone")
Distributional lemmas for the sign oracle of {uses "mucmz_base_mac"}[]:
masks conditioned on a nonvanishing base `U`, the shear bijection making
the mask coordinate perfectly hidden, and the identical-distribution
statements the reduction consumes.
:::

:::proof "sign_masks"
The shear map `(aᵤ, bᵤ) ↦ (Uⱼ, bᵤ)` is a bijection on the conditioned
mask space, so every fiber has equal size and the masked MAC code's
distribution matches the honest sign oracle's; the mask coordinate stays
uniform on every fiber.
:::

:::theorem "agm_eval_bridge" (lean := "KVAC.Schemes.MicroCMZ.AGMRepr.toReprCoeffs, KVAC.Schemes.MicroCMZ.gamePoint, KVAC.Schemes.MicroCMZ.sum_zipWith_eq_fin_sum_getD, KVAC.Schemes.MicroCMZ.agmRepr_eval_eq_eval_toPoly, KVAC.Schemes.MicroCMZ.agm_n1_identity_Ustar_eq_zero") (parent := "cmz_amac") (tags := "milestone")
The dictionary joining the AGM game {uses "agm_model"}[] to the
polynomial layer {uses "agm_verification_polynomial"}[]: a game-layer
representation's coefficients read as polynomial coefficients, the
transcript's discrete-log evaluation point, and the bridge itself — a
representation's group evaluation equals its polynomial evaluated at that
point, scaled onto the generator. Its corollary carries
{uses "identity_case_lem54"}[] across the bridge: a fresh forgery whose
verification polynomial vanishes identically forces `U* = 0`, which
{uses "mucmz_construction"}[] rejects.
:::

:::proof "agm_eval_bridge"
Surjectivity of `(· • gen)` names the transcript's discrete logs, so both
sides become scalar multiples of the generator. The fold over issued MAC
codes is reconciled by a `zipWith`-to-`Fin`-sum lemma reading the shorter
coefficient list with a zero default, matching the truncation in the
game's evaluation; the honesty hypothesis on issued MAC codes rewrites each `Vⱼ` into its
key multiple of `Uⱼ`. The identity corollary then rewrites through the
bridge and the polynomial-layer identity case, leaving `0 • gen`.
:::

:::definition "challenge_embedding" (lean := "KVAC.Schemes.MicroCMZ.FixedMasks, KVAC.Schemes.MicroCMZ.FixedMasks.embed, KVAC.Schemes.MicroCMZ.FixedMasks.keyCoeff, KVAC.Schemes.MicroCMZ.EmbeddedParams, KVAC.Schemes.MicroCMZ.AGMRepr.evalAt, KVAC.Schemes.MicroCMZ.embedMask_eq, KVAC.Schemes.MicroCMZ.embedX0_eq, KVAC.Schemes.MicroCMZ.macScalar_eq_keyCoeff, KVAC.Schemes.MicroCMZ.microCMZ3DLReduction, KVAC.Schemes.MicroCMZ.microCMZ3DLReductionExp, KVAC.Schemes.MicroCMZ.microCMZ3DLReductionAdv") (parent := "cmz_amac") (tags := "paper, O24 Eq 13")
*O24 Equation 13.* The 3-DL challenge embedding of the μCMZ public
parameters: each fixed secret exponent is masked as `a + χ·b`, so `H`,
`X₀`, `Xᵣ` and `X₁` are built from the challenge powers alone and the
reduction simulates {uses "agm_model"}[] holding no secret key. The
masks and the embedded basis points are bundled as two records; the
reduction adversary runs the AGM adversary against
{bpref "simulated_sign_oracle"}[] and extracts through
{uses "dlog_root_recovery"}[]. Its experiment and advantage fix the
challenge base to the generator by construction, so the reduction can
never be run at a base where it is unsound.

The four equations are bundled as one hypothesis in
{bpref "embedded_vanishing_lem54"}[].

Against genuine challenge powers the embedding is *honest* at the challenge
exponent: `H`, `Xᵣ` and `X₁` are the masked scalars' generator multiples,
`X₀` is `x₀·H`, and the masked key scalar is the honest one of
{uses "mucmz_construction"}[]. These are named identities rather than
arithmetic in a comment, because the deferred proof that the simulated and
real games are distributed identically has to cite exactly them.

O24 prints `X₀`'s `X`-coefficient as `(a_h·b₀ + b_h)`, dropping the `a₀`
factor; the correct coefficient `a₀·b_h + b₀·a_h` is the one used here.
Equation 13 draws the η masks unrestricted; here they are conditioned on
`H ≠ 0` ({uses "sign_masks"}[]), matching the setup's `H` drawn from the
nonzero elements.
:::

:::definition "simulated_sign_oracle" (lean := "KVAC.Schemes.MicroCMZ.SignRecord, KVAC.Schemes.MicroCMZ.RedLog, KVAC.Schemes.MicroCMZ.RedLog.tags, KVAC.Schemes.MicroCMZ.RedLog.msg, KVAC.Schemes.MicroCMZ.RedLog.aMask, KVAC.Schemes.MicroCMZ.RedLog.bMask, KVAC.Schemes.MicroCMZ.RedLog.maskedSubst, KVAC.Schemes.MicroCMZ.RedLog.maskedRepr, KVAC.Schemes.MicroCMZ.maskLift, KVAC.Schemes.MicroCMZ.maskLift_eval, KVAC.Schemes.MicroCMZ.embedTag_eq, KVAC.Schemes.MicroCMZ.exponentEval, KVAC.Schemes.MicroCMZ.exponentEval_eq, KVAC.Schemes.MicroCMZ.reductionSignStep, KVAC.Schemes.MicroCMZ.reductionVerifyStep, KVAC.Schemes.MicroCMZ.reductionHelpStep, KVAC.Schemes.MicroCMZ.reductionOracleImpl") (parent := "cmz_amac") (tags := "paper, O24 Eq 14")
*O24 Equation 14.* The reduction's simulated oracle for
{uses "agm_model"}[], run under the embedding
{uses "challenge_embedding"}[] with no secret key. The simulated Sign oracle issues
`Uⱼ = a_{u,j}·G + b_{u,j}·X` with `Vⱼ` its key multiple expanded over the
challenge powers, drawing masks conditioned on a nonvanishing base `U`
({uses "sign_masks"}[]) and logging one record per query. The Verify and
Help oracles evaluate the represented check "in the exponent": each
mask-derived univariate and each represented transcript polynomial is
degree `≤ 3` in the challenge exponent, so the answer is a fixed
combination of `g, X, X', X''` that agrees with evaluation at the
unknown exponent. As with {uses "challenge_embedding"}[], the two
identities the coupling will cite are named: each issued MAC code `(Uⱼ, Vⱼ)` has `Vⱼ`
the honest key multiple of `Uⱼ` at the challenge exponent, and each
mask-derived univariate evaluates there to the mask it lifts. The
fidelity sentence — each issued MAC code honestly distributed — is discharged
per query in {bpref "sign_oracle_coupling"}[]; the run-level coupling
that lifts it across a whole transcript is {bpref "run_level_coupling"}[].

Two departures from O24. Equation 14 prints `Vⱼ`'s `G`-coefficient with a
spurious `a_h` factor; the correct key coefficient `a₀ + aᵣ + a₁mⱼ` is
used here. And O24 gives Verify only `(X, X')`, on the grounds that the
resulting polynomial has degree at most 2; the represented check is a
degree-1 key against a degree-`≤ 2` representation, so both the Verify and Help
oracles need `X''`.
:::

:::theorem "dlog_root_recovery" (lean := "KVAC.Schemes.MicroCMZ.gamePoint_eq_embed_affine, KVAC.Schemes.MicroCMZ.recoverDlog, KVAC.Schemes.MicroCMZ.recoverDlog_eq, KVAC.Schemes.MicroCMZ.recoverDlog_verifPoly_eq") (parent := "cmz_amac") (tags := "milestone")
The reduction's extraction step: given the masked univariate `ψ` of
{uses "partial_evaluation_psi"}[] and the challenge `X`, return the root
of `ψ` whose generator-multiple is `X`. Honest extraction — it consults
only `ψ`'s root multiset and a decidable equality test, never the
noncomputable discrete logarithm. When `ψ` is nonzero and the challenge
exponent is one of its roots, the step returns exactly that exponent.

The step is reached by a change of evaluation point. Under the masking of
{uses "challenge_embedding"}[], and once every logged MAC code is in embedded
form, the transcript's discrete-log point of {uses "agm_eval_bridge"}[] *is*
the masked point `v ↦ a v + χ·b v`. That equality is what lets the vanishing
{bpref "consistency_case_lem54"}[] delivers at the transcript point meet the
substitution of {uses "partial_evaluation_psi"}[], which is stated at the
masked one.
:::

:::proof "dlog_root_recovery"
The challenge exponent lies in `ψ`'s root multiset, so the search
succeeds; injectivity of `(· • g)` for a nonzero `g` makes the root it
finds equal to the challenge exponent. Composed with the evaluation law
of {uses "partial_evaluation_psi"}[], a forgery whose verification
polynomial vanishes at the embedded point and whose `ψ` is nonzero — the
Schwartz–Zippel good event — yields the discrete logarithm. The change of
evaluation point is a case split over the variables: the `η` and `uⱼ`
coordinates are the embedded-mask identity read off the generator, and the
three fixed-secret coordinates hold by definition.
:::

:::definition "reduction_coupling_bricks" (lean := "KVAC.Schemes.MicroCMZ.RedLog.aMask_def, KVAC.Schemes.MicroCMZ.RedLog.bMask_def, KVAC.Schemes.MicroCMZ.RedLog.msg_def, KVAC.Schemes.MicroCMZ.RedLog.tags_def, KVAC.Schemes.MicroCMZ.RedLog.maskedSubst_def, KVAC.Schemes.MicroCMZ.RedLog.maskedRepr_def, KVAC.Schemes.MicroCMZ.evalDist_smul_gen_uniform, KVAC.Schemes.MicroCMZ.evalDist_affine_gen_uniform, KVAC.Schemes.MicroCMZ.relTriple_map_eq, KVAC.Schemes.MicroCMZ.maskedKey, KVAC.Schemes.MicroCMZ.macScalar_maskedKey_eq, KVAC.Schemes.MicroCMZ.redLogInv, KVAC.Schemes.MicroCMZ.redLogHonestInv") (parent := "cmz_amac") (tags := "milestone")
The supporting lemmas from which the proof that
{uses "simulated_sign_oracle"}[] is indistinguishable from the honest
oracle of {uses "agm_model"}[] will be assembled.

Six normal forms bridge the packaged forms the oracle and the reduction
emit to the per-index lambdas and bare substitution that the coupling, the
shift lemma below and {uses "dlog_root_recovery"}[] are stated in. Two
uniformity lemmas say the embedding hides its masks — a uniform scalar
multiple of the generator is a uniform group element, and so is an affine
shift of one — so each of `Xᵣ` and `X₁` in
{uses "challenge_embedding"}[] is uniform taken by itself. `H`, whose
masks are conditioned on `H ≠ 0`, takes its law from
{bpref "sign_masks"}[] instead, and `X₀` is excluded: it is not of this
single-mask affine form. A
deterministic-map coupling lemma lifts an equality of evaluation
distributions to a relation between two computations, the form the Sign
oracle needs on top of {uses "sign_masks"}[].

Finally the reduction ↔ honest state invariant: the honest log is the
reduction log with masks projected away, and every logged entry has both
the embedded base shape and the honest MAC relation at the masked
secrets. The MAC relation is stated through the scheme's own key scalar
rather than expanded, so it is literally what the signing oracle of
{uses "mucmz_construction"}[] emits.
:::

:::theorem "masked_key_normal_form_bridge" (lean := "KVAC.Schemes.MicroCMZ.macScalar_maskedKey_expand") (parent := "cmz_amac") (tags := "milestone")
The masked-key normal-form bridge for the Sign oracle of
{bpref "simulated_sign_oracle"}[], built on the lemmas of
{uses "reduction_coupling_bricks"}[].

The masked key scalar has two normal forms. The state invariant of
{bpref "reduction_coupling_bricks"}[] states it through the scheme's own
key scalar, so that it is literally what the signing oracle emits; the
eval bridge lemmas of {bpref "agm_eval_bridge"}[] instead take it
spelled out as `x₀ + xᵣ + m·x₁` at the masked secrets. One lemma trades
one form for the other, and it also witnesses that at a single attribute
the scalar reads its message only at index `0`.
:::

:::proof "masked_key_normal_form_bridge"
Unfolding the key scalar at one attribute leaves a polynomial identity in
the masks, closed by ring normalisation.
:::

:::theorem "sign_oracle_coupling" (lean := "KVAC.Schemes.MicroCMZ.reductionSignStep_relTriple") (parent := "cmz_amac") (tags := "milestone")
The deterministic half of the reduction ↔ honest-game coupling for the
Sign oracle of {uses "simulated_sign_oracle"}[], built on the lemmas of
{uses "reduction_coupling_bricks"}[] and stated through the normal form of
{uses "masked_key_normal_form_bridge"}[]. The reduction's `sign` step is
coupled with the honest one, preserving the state invariant across the log
append — the first oracle to establish this, because it is the only one that
extends the log. Per-query honesty itself is the `embedTag_eq` of
{uses "simulated_sign_oracle"}[], read at the masked key.
:::

:::proof "sign_oracle_coupling"
Per-query honesty is module algebra at the real discrete logs; the coupling
triple lifts it through the mask sampling, which {uses "sign_masks"}[] shows
is honestly distributed, and threads the invariant through the log append.
:::

:::theorem "coin_oracle_coupling" (lean := "KVAC.Schemes.MicroCMZ.reductionCoinStep_relTriple") (parent := "cmz_amac") (tags := "milestone")
The coin case of the per-step couplings, beside {uses "sign_oracle_coupling"}[]: a coin
query of the adversary is answered by {uses "simulated_sign_oracle"}[] and by the game of
{uses "agm_model"}[] with the same uniform draw, and neither changes its log, so the
answers agree and the state invariant of {uses "reduction_coupling_bricks"}[] is
preserved.
:::

:::proof "coin_oracle_coupling"
Both sides run the same draw and pair its answer with their own log. The identity coupling
of the draw gives equal answers, and the invariant holds after the query as before it.
:::

:::theorem "sz_static_core" (lean := "KVAC.Schemes.MicroCMZ.eval_shift_eq_zero_of_affineSubst_eq_zero, KVAC.Schemes.MicroCMZ.card_filter_eval_eq_zero_le, KVAC.Schemes.MicroCMZ.probEvent_eval_shift_eq_zero_le") (parent := "cmz_amac") (tags := "milestone")
The view-independent half of the Schwartz–Zippel argument. The shift
lemma turns "the partial evaluation {uses "partial_evaluation_psi"}[]
vanishes identically" into "the multivariate polynomial vanishes at the
real-log point shifted by the `b`-side masks", which is what aims
Schwartz–Zippel at the multivariate polynomial directly — the source of
the `3/p` in {bpref "single_attribute_mac"}[], against the `1/p` O24 prints.
The bound is then stated for a *fixed* nonzero polynomial of total degree
`≤ 3` and a *fixed* offset, over a uniform shift: at most a `3/p` fraction
of shifts make it vanish. Given as a cardinality bound and then in
probability form.

Two steps remain before this becomes the bad event. The offset must be
decoupled from the shift — the reparametrization sending the mask pair to
(real-log point, free `b`), O24's "the `b`'s are uniformly random and
perfectly hidden by the respective `a`'s", which must also survive the
nonzero-`U` conditioning of {uses "sign_masks"}[]. And the polynomial is
the adversary's, so it depends on its view.
:::

:::proof "sz_static_core"
If the affine restriction is the zero polynomial then it vanishes at
`χ = x + 1` in particular, so by the evaluation law of
{uses "partial_evaluation_psi"}[] the multivariate polynomial vanishes at
the real-log point shifted by the `b`-side masks. Reindexing and
translating are both bijections, so for a fixed offset the shifted point
ranges over the whole evaluation space as the shift does; the count of
vanishing shifts is therefore the Schwartz–Zippel count for the
multivariate polynomial, `≤ 3` times the fiber size. Dividing by the
shift space gives the probability form. No top-coefficient or
homogeneous-component lemma is needed.
:::

The rest of the Lemma 5.4 chain. The nodes without a `lean :=` anchor are
registered now so the summary's denominator is honest; each is
anchored by the pull request of the stack that delivers it.

:::theorem "verify_help_oracle_coupling" (parent := "cmz_amac") (tags := "milestone") (effort := "medium") (priority := "high")
The Verify and Help oracles of {uses "simulated_sign_oracle"}[] answer as
the honest oracle of {uses "agm_model"}[] does, the counterpart of
{uses "sign_oracle_coupling"}[] for the two oracles that leave the log
untouched. Both evaluate the represented check in the exponent, so the
statement is an equality of answers rather than of distributions.
:::

:::theorem "verification_polynomial_consistency" (parent := "cmz_amac") (tags := "milestone") (effort := "medium") (priority := "high")
The consistency step for {uses "agm_verification_polynomial"}[]: on the
non-identity branch a represented transcript that passes the reduction's
check has its verification polynomial vanishing at the embedded point, and
its base component `U*` vanishes there too. What turns a winning forgery
into a root of {uses "partial_evaluation_psi"}[] for
{uses "dlog_root_recovery"}[].
:::

:::theorem "consistency_case_lem54" (lean := "KVAC.Schemes.MicroCMZ.verifPoly_eval_eq_zero_of_keySmul") (parent := "cmz_amac") (tags := "milestone")
Case 2 of Lemma 5.4, the companion of {uses "identity_case_lem54"}[]: where
that one reads `U* = 0` off a verification polynomial that vanishes over the
polynomial ring, this one *produces* a vanishing, at the transcript's
discrete-log point of {uses "agm_eval_bridge"}[]. O24 §5.3's "Equation (12)
does not hold over `Z_p[…]` but does hold when evaluated in the relative
discrete logarithms", for {uses "agm_verification_polynomial"}[].

The hypotheses are exactly log-honesty of the transcript and the verification
relation between the two representations. Neither freshness of `m*` nor
`U* ≠ 0` is assumed; those belong to the case split the caller performs.
:::

:::proof "consistency_case_lem54"
Push both representations through the bridge of {uses "agm_eval_bridge"}[] and
cancel the generator by injectivity, turning the group relation into a scalar
identity, which the verification polynomial's `α · keyPoly − β` shape reads
off against the key polynomial's evaluation.
:::

:::theorem "embedded_vanishing_lem54" (lean := "KVAC.Schemes.MicroCMZ.RedEmbedding, KVAC.Schemes.MicroCMZ.AGMRepr.evalAt_of_redEmbedding, KVAC.Schemes.MicroCMZ.verifPoly_eval_embed_eq_zero, KVAC.Schemes.MicroCMZ.Ustar_eq_zero_of_verifPoly_zero") (parent := "cmz_amac") (tags := "milestone")
{bpref "consistency_case_lem54"}[] restated against the embedding bundle: the
four equations of {uses "challenge_embedding"}[] as one `RedEmbedding`
hypothesis, its `evalAt` rewrite into the explicit embedded form, and the
vanishing lemma at an abstract arity `q` tied to the transcript by
`tags.length = q`. It takes the transcript facts of
{uses "transcript_index_transport"}[] as hypotheses, and the key in the `macScalar`
form of {bpref "masked_key_normal_form_bridge"}[]; alongside it, the same
packaging of the identity branch of {uses "agm_eval_bridge"}[], forcing `U* = 0`
from an identically vanishing polynomial on a fresh forgery. The vanishing and
identity halves of {bpref "embedded_consistency_bricks"}[].
:::
:::proof "embedded_vanishing_lem54"
Open the embedding, convert the `macScalar` key to the spelled-out one with
the `macScalar_maskedKey_expand` of {uses "masked_key_normal_form_bridge"}[],
and apply the Core lemma of {uses "consistency_case_lem54"}[] at the cast
index. The identity-branch companion rewrites the represented `U*` through
`evalAt_of_redEmbedding`, substitutes the arity, and applies the Core identity
lemma of {uses "agm_eval_bridge"}[].
:::

:::theorem "embedded_consistency_bricks" (lean := "KVAC.Schemes.MicroCMZ.represented_value_eq_affineSubst_eval") (parent := "cmz_amac") (tags := "milestone")
The represented-value bridge built on the embedding bundle of
{uses "embedded_vanishing_lem54"}[]: each represented value as the affinely
substituted evaluation of its own polynomial, the form
{uses "partial_evaluation_psi"}[] reads and the `verify`/`help` step
couplings take their hypotheses in. The abstract arity is tied to the
transcript by its length, so the index casts collapse.
:::
:::proof "embedded_consistency_bricks"
Substituting the arity away collapses the `Fin.cast`s. The
`macScalar_maskedKey_expand` of {uses "masked_key_normal_form_bridge"}[]
converts the transcript facts of {uses "transcript_index_transport"}[],
which enter as hypotheses, into the key form the bridge takes; the `evalAt` rewrite of {uses "embedded_vanishing_lem54"}[] puts the
represented value into the explicit embedded form; {uses "agm_eval_bridge"}[]
then evaluates it, the `U`-form transcript fact turning the game point into
the masked point `v ↦ a v + χ·b v`, and the evaluation law of
{uses "partial_evaluation_psi"}[] restates that multivariate evaluation as the
univariate evaluation of `affineSubst` at `χ`.
:::

:::theorem "transcript_invariants" (lean := "KVAC.Schemes.MicroCMZ.reductionOracleImpl_preservesInv, KVAC.Schemes.MicroCMZ.redLog_honest, KVAC.Schemes.MicroCMZ.redLog_U_form") (parent := "cmz_amac") (tags := "milestone")
The per-entry half of the state invariant of {uses "sign_oracle_coupling"}[],
established for a whole run: at any log reachable from
{uses "simulated_sign_oracle"}[], every logged MAC code is honest and every logged
base `Uⱼ` has the embedded `U`-form `Uⱼ = auⱼ·g + buⱼ·X`. Both are conjuncts of
one predicate preserved by the simulated oracle, stated in the same key-scalar
form as {uses "reduction_coupling_bricks"}[]'s state invariant, so a caller
holding the state invariant and a caller holding only support membership
produce interchangeable facts; the honest-log correspondence conjunct is not
carried here. The represented forgery is bounded in degree by
{uses "agm_verification_polynomial"}[].
:::

:::proof "transcript_invariants"
An induction over the simulated oracle's query cases, of which only `sign`
appends to the log; the Sign oracle appends an honest entry by the `embedTag_eq` of
{uses "simulated_sign_oracle"}[], retyped through the `macScalar_maskedKey_eq`
of {uses "reduction_coupling_bricks"}[], while `verify`, `help` and coin queries leave the
log unchanged. Restating these facts by index is
{bpref "transcript_index_transport"}[].
:::

:::theorem "transcript_index_transport" (lean := "KVAC.Schemes.MicroCMZ.RedLog.length_tags, KVAC.Schemes.MicroCMZ.redLog_transcript_facts") (parent := "cmz_amac") (tags := "milestone")
The facts of {uses "transcript_invariants"}[] transported from the log's
entries onto the transcript index: for every position `j`, the `j`-th logged
MAC code is honest and has the embedded `U`-form, stated in the MAC-code-list, message
and mask normal forms of {uses "reduction_coupling_bricks"}[]. The evaluation
bridge of {bpref "agm_eval_bridge"}[] is reached from here by converting the
index type and the key spelling at the use site.
:::

:::proof "transcript_index_transport"
The `j`-th MAC code of the mapped list is the `j`-th entry's MAC code, and `macScalar` at
arity 1 reads its message only at `0`, so the entry's own message and the
transcript-indexed one agree.
:::

:::theorem "run_level_coupling" (lean := "KVAC.Schemes.MicroCMZ.AGM_UF_CMVAGame_evalDist_eq") (parent := "cmz_amac") (tags := "milestone")
The run-level coupling: the game of {uses "agm_model"}[] and the win-bit
marginal of {uses "reduction_analysis_experiment"}[] — the adversary run
against {uses "simulated_sign_oracle"}[] — are identically distributed, so
the AGM advantage is read as an event probability on the experiment.
:::

:::proof "run_level_coupling"
The keygen reparametrization trades the honest key for the masks of
{uses "challenge_embedding"}[] by a uniform-preserving shear, the η pair,
conditioned on `H ≠ 0`, taking the law of the nonzero crs from
{uses "sign_masks"}[]; the per-step
couplings {uses "sign_oracle_coupling"}[], {uses "coin_oracle_coupling"}[] and
{uses "verify_help_oracle_coupling"}[] are then lifted across the whole
transcript by induction on the oracle calls, carrying the state invariant and
mask-uniformity lemmas of {uses "reduction_coupling_bricks"}[]; the win bit is a
function of the matched transcripts on both sides.
:::

:::theorem "sz_adaptive_bound" (lean := "KVAC.Schemes.MicroCMZ.redFull_szBit_le") (parent := "cmz_amac") (tags := "milestone")
The Schwartz–Zippel bad event at `3/p` for the adversary's *own*
polynomial, stated as the `3/p` bound on the shift bit of
{uses "reduction_analysis_experiment"}[]. Upgrades the fixed-polynomial
statement of {bpref "sz_static_core"}[] to the adaptive one by decoupling the
offset from the shift — O24's "the `b`'s are uniformly random and perfectly
hidden by the respective `a`'s" — surviving the nonzero-`U` conditioning of
{bpref "sign_masks"}[].
:::

:::proof "sz_adaptive_bound"
The shear `(a, b) ↦ (a + x·b, b)` is a uniform-preserving bijection for each
challenge, under which the adversary's view and hence its polynomial depend on
the sheared masks only; the nonzero-`U` conditioning of {uses "sign_masks"}[]
survives the shear, the shifted evaluation point is then uniform and
independent of the polynomial, and {uses "sz_static_core"}[] finishes.
:::

:::definition "reduction_trace" (lean := "KVAC.Schemes.MicroCMZ.RedTrace, KVAC.Schemes.MicroCMZ.redTrace, KVAC.Schemes.MicroCMZ.RedTrace.verifPoly, KVAC.Schemes.MicroCMZ.RedTrace.psi, KVAC.Schemes.MicroCMZ.RedTrace.shiftPoint") (parent := "cmz_amac") (tags := "milestone")
The reduction's run as a record: the masks and embedded points of
{uses "challenge_embedding"}[], the adversary's forgery with its two AGM
representations, and the log of {uses "simulated_sign_oracle"}[]; with the
forgery's verification polynomial {uses "agm_verification_polynomial"}[] and its
masked univariate {uses "partial_evaluation_psi"}[] and the shifted real-log
point read off it. The reduction adversary keeps only the root search on the
masked univariate; the analysis experiment keeps the whole record.
:::

:::definition "reduction_analysis_experiment" (lean := "KVAC.Schemes.MicroCMZ.RedBits, KVAC.Schemes.MicroCMZ.redFull") (parent := "cmz_amac") (tags := "milestone")
The run of {uses "reduction_trace"}[] at the genuine challenge powers, with
the challenge exponent in scope and the record kept, returning four bits. The win
bit applies the real μCMZ win predicate to the key the masks embed at the
challenge exponent; the extraction bit is the reduction's own output test
(the root search of {uses "dlog_root_recovery"}[]); the
bad bit says the forgery's verification polynomial is nonzero but its partial
evaluation {uses "partial_evaluation_psi"}[] vanishes; the shift bit says it is
nonzero but vanishes at the trace's shifted real-log point, the form
Schwartz–Zippel bounds. Every Lemma 5.4 sub-lemma is an event on these bits.
:::

:::theorem "extraction_marginal" (lean := "KVAC.Schemes.MicroCMZ.redFull_recBit_eq") (parent := "cmz_amac") (tags := "milestone")
The extraction bit of {uses "reduction_analysis_experiment"}[] is distributed
as the 3-DL experiment of {uses "challenge_embedding"}[]: both run the same
trace at the challenge powers, so its marginal probability is the 3-DL
advantage.
:::

:::proof "extraction_marginal"
Both experiments are {uses "reduction_trace"}[] under two spellings of the
challenge powers of {uses "challenge_embedding"}[]; the monad laws identify the
two `do` blocks once the powers are aligned.
:::

:::theorem "win_without_extraction_forces_bad" (lean := "KVAC.Schemes.MicroCMZ.redTrace_support_facts, KVAC.Schemes.MicroCMZ.redFull_badBit_of_winBit_of_not_recBit") (parent := "cmz_amac") (tags := "milestone")
On the support of {uses "reduction_analysis_experiment"}[], a win the
reduction fails to extract from forces the bad bit: the forgery's verification
polynomial is nonzero (a winning forgery is non-degenerate) while its partial
evaluation vanishes (otherwise {bpref "dlog_root_recovery"}[] would have
recovered the challenge exponent). The support facts of one run of
{uses "reduction_trace"}[] — the embedding certificate and the log invariants —
are read off once here.
:::

:::proof "win_without_extraction_forces_bad"
Destructure the run's support once for the embedding certificate and the
log-honesty and `U`-form invariants of {uses "transcript_invariants"}[],
transported by {uses "transcript_index_transport"}[]; the vanishing lemma at
abstract arity of {uses "embedded_vanishing_lem54"}[] then gives `eval (a + x·b) φ = 0`,
and the two contrapositives close: a non-identity forgery gives `φ ≠ 0` through
the identity-branch companion in the same node, its key relation spelled through
{uses "reduction_coupling_bricks"}[], and failed root recovery gives `ψ = 0`
through {uses "dlog_root_recovery"}[].
:::

:::theorem "bad_bit_forces_shift_bit" (lean := "KVAC.Schemes.MicroCMZ.redFull_badBit_le_szBit") (parent := "cmz_amac") (tags := "milestone")
In {uses "reduction_analysis_experiment"}[], the bad bit implies the shift
bit: a polynomial whose partial evaluation {bpref "partial_evaluation_psi"}[]
vanishes also vanishes at the masks shifted by one challenge step, so the bad
event's probability is at most the shift event's.
:::

:::proof "bad_bit_forces_shift_bit"
The shift lemma of {uses "sz_static_core"}[] applied pointwise on the support,
then monotonicity of the event probability.
:::

:::theorem "lem54_bound_assembly" (parent := "cmz_amac") (tags := "milestone") (effort := "medium") (priority := "high")
The union bound that assembles {bpref "single_attribute_mac"}[], over
{uses "reduction_analysis_experiment"}[], split on the extraction bit: a win
is either a 3-DL extraction — its probability read by
{uses "extraction_marginal"}[] — or, by
{uses "win_without_extraction_forces_bad"}[], the bad event (the identity
branch of {bpref "identity_case_lem54"}[] is absorbed there), which by
{uses "bad_bit_forces_shift_bit"}[] falls under the `3/p` of
{uses "sz_adaptive_bound"}[], so the advantage is at most
`Adv^{3-dl} + 3/p`.
:::

:::proof "lem54_bound_assembly"
Read on the AGM game through the run-level coupling
{uses "run_level_coupling"}[], which gives the game's win and the experiment's
`winBit` the same law; there the union bound of the body splits the win as stated.
:::

:::theorem "agm_forget_transfer" (lean := "KVAC.Schemes.MicroCMZ.agmQueryToHelp, KVAC.Schemes.MicroCMZ.AGMUFAdversary.forget, KVAC.Schemes.MicroCMZ.UF_CMVAHelpAdv_forget") (parent := "cmz_amac") (tags := "milestone")
The forgetful map turns an algebraic adversary of {uses "agm_model"}[] into an
adversary of the game with `Help` of {uses "mucmz_ufcmva_help_game"}[]: it keeps
the MAC codes it receives, and it submits the elements that the algebraic
adversary's representations evaluate to. The advantage of the forgetful
adversary in the game with `Help` equals the advantage of the algebraic
adversary in the AGM game, with no condition on the adversary.
:::

:::proof "agm_forget_transfer"
Induction on the adversary's program. The MAC codes the forgetful adversary
keeps are those of the AGM game's log, so both games answer each query on the
same elements, a coin query is answered by the same uniform draw in both games,
and the game with `Help` records the log's messages in reverse order, which
freshness does not see, so the forged message is fresh in one game exactly when
it is in the other.
:::

:::theorem "mucmz_mac_security" (lean := "KVAC.Schemes.MicroCMZ.microCMZ_ufcmvaHelp_le") (parent := "cmz_amac") (tags := "paper, O24 Thm 5.1")
*O24 Theorem 5.1.* For μCMZ with `n` attributes, the advantage of an algebraic
adversary in the UF-CMVA game with `Help` of {uses "mucmz_ufcmva_help_game"}[]
is at most the 3-DL advantage ({uses "hardness_assumptions"}[]) of the reduction
to `n = 1` ({bpref "attribute_collapse_reduction"}[]) plus the gap discrete-log
advantage of the collision reduction ({bpref "collision_gap_dl_reduction"}[])
plus `5/p`; this is the bound of Lemma 5.5. O24 prints
`Adv^{3-dl} + Adv^{dl} + 3/p`. O24's conclusion that μCMZ is an algebraic MAC
({uses "algebraic_mac"}[]) is not stated: it needs the asymptotic layer of issue #148.
:::

:::proof "mucmz_mac_security"
The advantage of an algebraic adversary in the game with `Help` equals its
advantage in the AGM game of {uses "agm_model"}[] ({uses "agm_forget_transfer"}[]),
which {uses "attribute_lifting"}[] bounds.
:::

:::theorem "single_attribute_mac" (lean := "KVAC.Schemes.MicroCMZ.agm_ufcmva_le_n1_explicit") (parent := "cmz_amac") (tags := "paper, O24 Lem 5.4")
*O24 Lemma 5.4.* Base case of {bpref "mucmz_mac_security"}[]: in the algebraic group
model, single-attribute μCMZ is an algebraic MAC over `ℤ_p`, UF-CMVA
secure in the AGM game of {uses "agm_model"}[] under 3-DL ({uses "hardness_assumptions"}[]),
with advantage at most the 3-DL advantage of its reduction plus `3/p`.
:::

:::proof "single_attribute_mac"
Played in the AGM game {uses "agm_model"}[], read through the
game-polynomial bridge {uses "agm_eval_bridge"}[]. Case split on the
adversary's algebraic representation of the forgery. If the
verification identity {uses "agm_verification_polynomial"}[] holds over
the polynomial ring, {uses "identity_case_lem54"}[] makes the forgery
invalid; otherwise {uses "challenge_embedding"}[] plants a 3-DL
challenge, {uses "simulated_sign_oracle"}[] answers the adversary's
queries without a key (masked through {uses "sign_masks"}[]), and the
partial evaluation {uses "partial_evaluation_psi"}[] has the challenge's
discrete logarithm among at most 3 roots, recovered by
{uses "dlog_root_recovery"}[].

The steps this decomposes into, in the order the stack delivers them: the
reduction trace {uses "reduction_trace"}[] and the analysis experiment
{uses "reduction_analysis_experiment"}[] every bound is read on, with its
extraction marginal {uses "extraction_marginal"}[], the deterministic core
{uses "win_without_extraction_forces_bad"}[], and its bad-to-shift step
{uses "bad_bit_forces_shift_bit"}[]; the per-step couplings
{uses "sign_oracle_coupling"}[], {uses "coin_oracle_coupling"}[] and
{uses "verify_help_oracle_coupling"}[], stated through
{uses "masked_key_normal_form_bridge"}[]; the consistency step
{uses "consistency_case_lem54"}[], its embedded restatements
{uses "embedded_vanishing_lem54"}[] and {uses "embedded_consistency_bricks"}[] and
{uses "verification_polynomial_consistency"}[], and the
{uses "transcript_invariants"}[] they read, restated by index in
{uses "transcript_index_transport"}[]; the run-level coupling
{uses "run_level_coupling"}[]; the bad-event bound
{uses "sz_adaptive_bound"}[] over the static core
{uses "sz_static_core"}[]; and the union bound
{uses "lem54_bound_assembly"}[].
:::

:::definition "attribute_collapse_dictionary" (lean := "KVAC.Schemes.MicroCMZ.AGMRepr.collapseRepr, KVAC.Schemes.MicroCMZ.linCombCollapseUVLen, KVAC.Schemes.MicroCMZ.AGMRepr.linCombCollapse") (parent := "cmz_amac") (tags := "milestone")
The representation translations of {bpref "forgery_case_mac"}[], the reduction
to `n = 1` of O24 Claim 5.7 (the collapse of the Lean identifiers): at the
scalars `r⃗`, an `n`-attribute
representation of {uses "agm_model"}[] is
translated to a 1-attribute one by combining the attribute coefficients into
`Σᵢ rᵢ·xᵢ` and keeping every other coefficient, and a weighted sum `Σᵢ rᵢ•Aᵢ` of
represented elements gets the combined representation whose coefficients for issued
MAC codes are merged position by position. The evaluation bridges, that each
translation, against the 1-attribute basis, evaluates as the original does
against the embedded basis `Xᵢ = rᵢ•X₁`: that of the first translation is
{bpref "attribute_collapse_evaluation_bridges"}[], that of the second is not yet stated.
:::

:::definition "attribute_collapse_reduction" (lean := "KVAC.Schemes.MicroCMZ.collapseMsg, KVAC.Schemes.MicroCMZ.collapseOracleImpl, KVAC.Schemes.MicroCMZ.nTo1Adversary, KVAC.Schemes.MicroCMZ.microCMZN3DLReduction, KVAC.Schemes.MicroCMZ.microCMZN3DLReductionExp, KVAC.Schemes.MicroCMZ.microCMZN3DLReductionAdv") (parent := "cmz_amac") (tags := "milestone")
The reduction adversaries of {bpref "forgery_case_mac"}[]. The wrapper draws
scalars `r⃗`, the paper's `zᵢ` of Claim 5.7, through its private coin oracle and runs
the `n`-attribute adversary of
{uses "agm_model"}[] with public parameters `Xᵢ = rᵢ•X₁` and answers its queries
through a translation oracle that forwards each query to the 1-attribute game
with the message `Σᵢ mᵢrᵢ` and representations through
{uses "attribute_collapse_dictionary"}[], with a `help` query's vector of
representations translated to the representation of the weighted sum
`Σᵢ rᵢ•Aᵢ`. The general-`n` 3-DL reduction
runs the `n = 1` reduction of {uses "challenge_embedding"}[] on
the wrapped adversary; its experiment and advantage fix the base to `gen`.
:::

:::theorem "attribute_collapse_evaluation_bridges" (lean := "KVAC.Schemes.MicroCMZ.AGMRepr.eval_collapseRepr, KVAC.Schemes.MicroCMZ.macScalar_collapseMsg, KVAC.Schemes.MicroCMZ.verify_collapse") (parent := "cmz_amac") (tags := "milestone")
The evaluation bridges of {uses "attribute_collapse_dictionary"}[]: a collapsed
representation, evaluated against the 1-attribute basis, evaluates as the
original does against the embedded basis `Xᵢ = rᵢ•X₁`; and the MAC scalar and
the verification equation at the embedded key `xᵢ = rᵢx₁` are those of the
collapsed message `Σᵢ mᵢrᵢ` at the 1-attribute key `x₁`.
:::

:::proof "attribute_collapse_evaluation_bridges"
Unfolding the definitions, each is a regrouping of a finite sum over the
attributes, by `Finset.sum_smul` and `Finset.mul_sum`.
:::

:::theorem "collapse_oracle_coupling" (parent := "cmz_amac") (tags := "milestone") (effort := "medium") (priority := "medium")
Per query, the translation oracle of {uses "attribute_collapse_reduction"}[] composed
with the honest 1-attribute oracle answers as the honest `n`-attribute oracle
does under the embedded key `xᵢ = rᵢx₁`, on all inputs.
:::

:::proof "collapse_oracle_coupling"
Case split on the oracle; each answer is decided in the exponent, where the two
evaluation bridges of {uses "attribute_collapse_evaluation_bridges"}[] rewrite the
translated check into the `n`-attribute one at the embedded key.
:::

:::theorem "collapse_freshness_transfer" (parent := "cmz_amac") (tags := "milestone") (effort := "medium") (priority := "medium")
When the forgery's attribute combination collides with no signed message and
`x₁ ≠ 0`, the translated forgery message `Σᵢ m*ᵢrᵢ` is fresh among the translated
signed messages, so a win of the `n`-attribute adversary is a win of the wrapper
of {uses "attribute_collapse_reduction"}[].
:::

:::proof "collapse_freshness_transfer"
A collision `Σᵢ m*ᵢrᵢ = Σᵢ mᵢrᵢ` with a signed `m⃗ ≠ m⃗*` is a nonzero linear
form in `r⃗` vanishing at the sampled scalars, which the collision-free
hypothesis excludes; the wrapper's forgery is then fresh by definition.
:::

:::theorem "collapse_embedded_key_uniform" (parent := "cmz_amac") (tags := "milestone") (effort := "medium") (priority := "medium")
Off the event `x₁ = 0`, the embedded key `x⃗ = r⃗·x₁`, for the scalars `r⃗` the
wrapper draws and a uniform `x₁`, is the uniform `n`-attribute key, so the
`n`-attribute game run inside the wrapper is the honest one except with
probability `1/p`.
:::

:::proof "collapse_embedded_key_uniform"
The scalars `r⃗` are a fresh draw of the wrapper, independent of `x₁`. For
`x₁ ≠ 0` the map `r⃗ ↦ r⃗·x₁` is a bijection of `Fⁿ`, so the conditional law of
`x⃗` is uniform; the excluded event `x₁ = 0` has mass `1/p`.
:::

:::definition "collision_gap_dl_simulator" (lean := "KVAC.Schemes.MicroCMZ.gapSignScalarSample, KVAC.Schemes.MicroCMZ.gapDlEmbedParams, KVAC.Schemes.MicroCMZ.gapDlKeyParts, KVAC.Schemes.MicroCMZ.gapDlOracleImpl") (parent := "cmz_amac") (tags := "milestone")
The oracle simulator of {bpref "forgery_case_gap_dl"}[]. Holding the gap
discrete-log challenge `X = x•g` of {uses "hardness_assumptions"}[] and
self-sampled masks, it presents the public parameters `Xᵢ = aaᵢ•g + bbᵢ•X`,
`X₀ = z•H`, `Xᵣ = xᵣ•g` to the adversary of {uses "agm_model"}[] and answers its
queries: `sign` with a nonzero scalar `u` and `V = c•U + u•(d•X)`, where `c` and
`d` are the known and the `x`-multiplied parts of the key on the message;
`verify` and `help` by evaluating the submitted representations followed by
one DDH decision on the `x`-dependent part of the equation. On verify and help the
oracle answers equal the honest answers; for a generator `g`, sign answers are
identically distributed with the honest ones, `u ↦ u•g` carrying the scalar
sampler onto `U ←$ G∖{0}`.
:::

:::definition "collision_gap_dl_reduction" (lean := "KVAC.Schemes.MicroCMZ.gapDlReduction") (parent := "cmz_amac") (tags := "milestone")
Given an adversary of {uses "agm_model"}[], the gap discrete-log adversary of
{uses "hardness_assumptions"}[] for {bpref "forgery_case_gap_dl"}[]. It samples
the masks `aa⃗, bb⃗`, the scalars `z, xᵣ` and the crs `H`, runs the adversary through
{uses "collision_gap_dl_simulator"}[], and looks for a message `m⃗ⱼ ≠ m⃗*`
queried to the MAC oracle with `Σᵢ mⱼ,ᵢ•Xᵢ = Σᵢ m*ᵢ•Xᵢ`, a decidable equality
on known group elements that needs no DDH query. On such a collision it returns
`x = (Σᵢ aaᵢ(m*ᵢ − mⱼ,ᵢ))·(Σᵢ bbᵢ(mⱼ,ᵢ − m*ᵢ))⁻¹`, and `0` when the
denominator vanishes (`0⁻¹ = 0` in the field) or no collision is found.
:::

:::theorem "attribute_lifting" (lean := "KVAC.Schemes.MicroCMZ.agm_ufcmva_le_explicit") (parent := "cmz_amac") (tags := "paper, O24 Lem 5.5")
*O24 Lemma 5.5.* In the AGM game of {uses "agm_model"}[], the advantage of an
`n`-attribute adversary is at most the 3-DL advantage of the reduction to `n = 1`
plus the gap discrete-log advantage of the collision reduction
({uses "hardness_assumptions"}[]) plus `5/p`.
:::

:::proof "attribute_lifting"
Split the win event on whether the forgery's attribute combination collides
with that of a message queried to the MAC oracle. The colliding case is {uses "forgery_case_gap_dl"}[];
the other is {uses "forgery_case_mac"}[], which ends in
{uses "single_attribute_mac"}[] on the wrapper of the reduction to `n = 1`,
which draws its scalars `r⃗` itself. The additive constant `5/p` is `3/p` from the single-attribute
bound, `1/p` from the keygen shear `x₁ = 0` and `1/p` from the vanishing
denominator.
:::

:::theorem "forgery_case_gap_dl" (parent := "cmz_amac") (tags := "paper, O24 Claim 5.6") (effort := "medium") (priority := "medium")
*O24 Claim 5.6.* In the μCMZ unforgeability proof, the first forgery
case is bounded by the gap discrete-log advantage ({uses "hardness_assumptions"}[]).
:::

:::proof "forgery_case_gap_dl"
The forgery's attribute combination `Σᵢ m*ᵢXᵢ` equals that of a message
`m⃗ⱼ ≠ m⃗*` queried to the MAC oracle. The reduction of
{uses "collision_gap_dl_reduction"}[] presents the adversary with the honest
game (on verify and help the oracle answers equal the honest answers; on sign
they are identically distributed) and solves the collision relation for the
challenge exponent `x`. The only loss is the event that the denominator
`Σᵢ bbᵢ(mⱼ,ᵢ − m*ᵢ)` vanishes, a degree-1 condition on the perfectly hidden
`bb⃗`, of probability at most `1/p`.
:::

:::theorem "forgery_case_mac" (parent := "cmz_amac") (tags := "paper, O24 Claim 5.7") (effort := "medium") (priority := "medium")
*O24 Claim 5.7.* In the μCMZ unforgeability proof, the second forgery
case is bounded by the single-attribute MAC's UF-CMVA advantage
({uses "ufcmva_game"}[]).
:::

:::proof "forgery_case_mac"
The forgery's attribute combination `Σᵢ m*ᵢXᵢ` differs from that of every
signed message. The wrapper of {uses "attribute_collapse_reduction"}[] turns the
`n`-attribute run into a 1-attribute run whose `sign`, `verify` and `help`
answers agree with the honest `n`-attribute oracle under the embedded key
`xᵢ = rᵢx₁` ({uses "collapse_oracle_coupling"}[]); for `x₁ ≠ 0` the translated
forgery message `Σᵢ m*ᵢrᵢ` is then fresh among the translated signed messages, so
a win transfers to the wrapped adversary ({uses "collapse_freshness_transfer"}[])
and {uses "single_attribute_mac"}[] bounds it. The marginal of `x⃗ = r⃗·x₁` is
uniform off `x₁ = 0`, which costs `1/p` ({uses "collapse_embedded_key_uniform"}[]).
:::

:::definition "agm_verification_polynomial" (lean := "KVAC.Schemes.MicroCMZ.AGMPoly.Var, KVAC.Schemes.MicroCMZ.AGMPoly.instDecidableEqVar, KVAC.Schemes.MicroCMZ.AGMPoly.instFintypeVar, KVAC.Schemes.MicroCMZ.AGMPoly.P, KVAC.Schemes.MicroCMZ.AGMPoly.η, KVAC.Schemes.MicroCMZ.AGMPoly.x₀, KVAC.Schemes.MicroCMZ.AGMPoly.x₁, KVAC.Schemes.MicroCMZ.AGMPoly.xᵣ, KVAC.Schemes.MicroCMZ.AGMPoly.u, KVAC.Schemes.MicroCMZ.AGMPoly.keyPoly, KVAC.Schemes.MicroCMZ.AGMPoly.ReprCoeffs, KVAC.Schemes.MicroCMZ.AGMPoly.ReprCoeffs.toPoly, KVAC.Schemes.MicroCMZ.AGMPoly.ReprCoeffs.eval_toPoly, KVAC.Schemes.MicroCMZ.AGMPoly.eval_eq_zero_of_toPoly_eq_zero, KVAC.Schemes.MicroCMZ.AGMPoly.keyPoly_eval, KVAC.Schemes.MicroCMZ.AGMPoly.verifPoly, KVAC.Schemes.MicroCMZ.AGMPoly.verifPoly_eval, KVAC.Schemes.MicroCMZ.AGMPoly.verifPoly_eq_zero_iff, KVAC.Schemes.MicroCMZ.AGMPoly.totalDegree_keyPoly_le, KVAC.Schemes.MicroCMZ.AGMPoly.totalDegree_toPoly_le, KVAC.Schemes.MicroCMZ.AGMPoly.totalDegree_verifPoly_le") (parent := "cmz_amac") (tags := "paper, O24 Eq 12")
*O24 Equation 12.* The AGM verification polynomial identity for μCMZ
unforgeability at `n = 1`: a winning forgery against {uses "mucmz_construction"}[]
would force this identity in the secret exponents
`(η, x₀, xᵣ, x₁, u₁ … u_q)` over the polynomial ring.
:::

:::definition "partial_evaluation_psi" (lean := "KVAC.Schemes.MicroCMZ.AGMPoly.affineSubst, KVAC.Schemes.MicroCMZ.AGMPoly.eval_affineSubst, KVAC.Schemes.MicroCMZ.AGMPoly.natDegree_affineSubst_le") (parent := "cmz_amac") (tags := "paper, O24 Eq 16")
*O24 Equation 16.* The partial evaluation `ψ(χ)` of the verification
polynomial {uses "agm_verification_polynomial"}[]: substituting one fresh variable `χ`
for the perfectly hidden mask pairs leaves a nonzero polynomial of degree at
most 3 that vanishes at the challenge's discrete logarithm. The affine
substitution and its degree bound are what this node covers; the
at-most-3-roots count is not formalized, and root recovery does not need
it — only that `ψ` is nonzero and the challenge exponent is one of its
roots.
:::

# Anonymity (Section 5.4)

:::group "cmz_anonymity"
μCMZ anonymity
:::

*Theorem 5.8* (§5.4, p. 40) states that μCMZ is anonymous. The Lean theorem
`μCMZ_anonymity` is the inequality of its proof at one instance: a nonzero crs,
a key pair, an attribute vector and a predicate that holds of it. The results
over the security parameter derive a negligible anonymity advantage from
hypotheses that no concrete proof system or machine model discharges yet. The
paper node of Theorem 5.8 anchors `μCMZ_anonymity`. The results over the security
parameter have their own milestone. The anonymity predicate of *Framework*
without these extra hypotheses and the statistical anonymity corollary both
remain open for μCMZ.

:::definition "mucmz_proof_systems_fixed_crs" (lean := "KVAC.Schemes.MicroCMZ.riuNIZKP, KVAC.Schemes.MicroCMZ.risNIZKP, KVAC.Schemes.MicroCMZ.rpNIZKP, KVAC.Schemes.MicroCMZ.riuDecRel, KVAC.Schemes.MicroCMZ.risDecRel, KVAC.Schemes.MicroCMZ.rpDecRel") (parent := "cmz_anonymity") (tags := "milestone")
The proof system parameters `ZKP_cmz.iu`, `ZKP_cmz.is` and `ZKP_cmz.p` of
{uses "mucmz_construction"}[] read as proof systems of {uses "zk_arguments"}[]
for the relations {uses "riu_relation"}[], {uses "ris_relation"}[] and
{uses "rp_relation"}[] at the crs `H` of the Theorem 5.8 statement, through
{uses "mucmz_proof_system_parameters"}[], with their relations decidable. The
views read each proof system at the crs `H` of the anonymity game: the setup of
each view returns `H`, with no randomness of its own and no oracle query.
Definition 4.4 (p. 30) quantifies over each supported crs, while the §3.3 games
(pp. 25–26) sample one, and the paper leaves open whether the setup of the proof
systems samples `H`. Security at a sampled crs does not give security at each
fixed crs. We fix the credential parameters `(Γ, H)` first. Proof-system setup
could then use fresh coins conditional on them. Here Γ is supplied and each
view returns `pure H`. Equation 9 ignores `H` although the protocol sees it.
Equations 10 and 11 use it.
:::

:::definition "mucmz_simulators_extractor" (lean := "KVAC.Schemes.MicroCMZ.RiuSimulator, KVAC.Schemes.MicroCMZ.RpSimulator, KVAC.Schemes.MicroCMZ.RisExtractor, KVAC.Schemes.MicroCMZ.riuSimToZK, KVAC.Schemes.MicroCMZ.rpSimToZK, KVAC.Schemes.MicroCMZ.risExtToTrace") (parent := "cmz_anonymity") (tags := "milestone")
The zero-knowledge simulators of `ZKP_cmz.iu` and `ZKP_cmz.p` and the trace
extractor of `ZKP_cmz.is` ({uses "trace_extractor"}[]) at the crs `H`, the
three objects from which the proof of Theorem 5.8 (§5.4, p. 40) builds its
simulator, with their conversions to the §3.3 views of
{uses "mucmz_proof_systems_fixed_crs"}[].
:::

:::definition "mucmz_remark_59_oracle" (lean := "KVAC.Schemes.MicroCMZ.riuSimulationOracle") (parent := "cmz_anonymity") (tags := "milestone")
The §3.3 simulator of `ZKP_cmz.iu` at the crs `H`
({uses "mucmz_simulators_extractor"}[]) as the simulation oracle of
{uses "ksnd_simulation_oracle"}[] with respect to
`ZKP_cmz.is`, the oracle the issuer holds when it produces `π_is` in hybrid H3
of Theorem 5.8, where {bpref "remark_59"}[] applies.
:::

:::definition "mucmz_domain_separation" (lean := "KVAC.Schemes.MicroCMZ.riuSimulationOracleP, KVAC.Schemes.MicroCMZ.dsIs, KVAC.Schemes.MicroCMZ.dsP") (parent := "cmz_anonymity") (tags := "milestone")
The §3.3 simulator of `ZKP_cmz.iu` at the crs `H`
({uses "mucmz_simulators_extractor"}[]) as the simulation oracle of
{uses "zk_simulation_oracle"}[] with respect to `ZKP_cmz.p`, the oracle that
the reduction of hybrid H2 of Theorem 5.8 (§5.4, p. 41) runs inside the
zero-knowledge game of `ZKP_cmz.p`. With it, the domain-separation records of
hybrids H3 and H2, with confinement asked at every crs. For H3, the record of
{uses "ksnd_simulation_oracle"}[] for `ZKP_cmz.is` and the oracle
{uses "mucmz_remark_59_oracle"}[]: the simulator of `ZKP_cmz.iu` in one region,
the setup, the verifier and the extractor of `ZKP_cmz.is` in a disjoint one.
For H2, the record of zero knowledge with a simulation oracle for `ZKP_cmz.p`
and the oracle above: the simulator of `ZKP_cmz.iu` in one region, the setup,
the prover and the simulator of `ZKP_cmz.p` in a disjoint one.
{bpref "mucmz_anonymity"}[] does not use the records. It asks confinement at
the crs `H` only, the one crs that setup returns, and its reductions take the
region of the simulator of `ZKP_cmz.iu` directly. A reduction built with a
record is the reduction at the record's simulation region, so the records
give a sufficient condition for the hypotheses of the theorem.
:::

:::definition "mucmz_anonymity_reductions" (lean := "KVAC.Schemes.MicroCMZ.defaultRisProof, KVAC.Schemes.MicroCMZ.anonIuRedPresentImpl, KVAC.Schemes.MicroCMZ.anonIuRed, KVAC.Schemes.MicroCMZ.anonPRedSimPresentImpl, KVAC.Schemes.MicroCMZ.anonPRedSim, KVAC.Schemes.MicroCMZ.anonIsRedSim") (parent := "cmz_anonymity") (tags := "milestone")
The three reductions of the proof of Theorem 5.8 (§5.4, p. 41). Each runs
the issuance of the anonymity game of {uses "kvac_anonymity"}[] for the
credential {uses "mucmz_construction"}[] with the issuer, at the crs `H` of the
statement, inside a game of one proof system
({uses "mucmz_proof_systems_fixed_crs"}[]), and forwards the random-oracle
queries to that game. `A′` plays the zero-knowledge game of
{uses "zk_game"}[] for `ZKP_cmz.iu`. It asks the `Prove` oracle for `π_iu` on
`(C', X, φ)` with the witness `(m, s)`, and answers the `Present` queries of the
distinguisher with the honest presentation. The adversary of hybrid H2 plays
the game of {uses "zk_simulation_oracle"}[] for `ZKP_cmz.p` with the simulation
oracle of {uses "mucmz_domain_separation"}[]. It takes `π_iu` from that oracle
and answers each `Present` query with a `π_p` from the `Prove` oracle, and the
reduction of {uses "zk_simulation_oracle"}[] at the region `Piu` of the
simulator of `ZKP_cmz.iu` makes it `D′`. The adversary of
hybrid H3 plays the game of {uses "ksnd_simulation_oracle"}[] for `ZKP_cmz.is`
with the simulation oracle {uses "mucmz_remark_59_oracle"}[]. It takes `π_iu`
from that oracle and outputs the statement and the proof `π_is` of the issuer's
answer, even if `U' = 0`, or `(0, 0, 0, 0)` and a default proof when the issuer gives
no answer, and the reduction of {uses "ksnd_simulation_oracle"}[] at the region
`Piu` makes it `A″`. Each of `D′` and `A″` answers the random-oracle queries in
`Piu` from a table of its own and forwards every other query to its game.
:::

:::definition "mucmz_anonymity_hybrids" (lean := "KVAC.Schemes.MicroCMZ.h1Usr₁, KVAC.Schemes.MicroCMZ.realUsr₂, KVAC.Schemes.MicroCMZ.realPres, KVAC.Schemes.MicroCMZ.h2Pres, KVAC.Schemes.MicroCMZ.h3Usr₂, KVAC.Schemes.MicroCMZ.hybridH1, KVAC.Schemes.MicroCMZ.hybridH2, KVAC.Schemes.MicroCMZ.hybridH3") (parent := "cmz_anonymity") (tags := "milestone")
The hybrids H1, H2 and H3 of the proof of Theorem 5.8 (§5.4, p. 41). Each
is one run of the anonymity game of {uses "kvac_anonymity"}[] for the
credential {uses "mucmz_construction"}[], at the crs `H` of the statement and
from the empty random-oracle table, with the user's two issuance moves and the
presentation as arguments. The real game H0 takes the honest ones, run against
the random oracle; `realUsr₂` and `realPres` name its second move and its
presentation. H1 takes a first move in which the simulator of `ZKP_cmz.iu`
({uses "mucmz_simulators_extractor"}[]) makes `π_iu` on the statement
`(C', X, φ)`. H2 takes, in addition, a presentation in which the simulator of
`ZKP_cmz.p` makes `π_p` on the statement `(U', X, C, Z, φ')`. H3 takes, in
addition, a second move that checks `U' ≠ 0` and verifies `π_is` as the honest
one does, then runs the extractor of `ZKP_cmz.is` on the random-oracle table
saved before the verification. The user keeps the credential only when the
extractor returns a witness of {uses "ris_relation"}[].
:::

:::theorem "mucmz_relation_guards" (lean := "KVAC.Schemes.MicroCMZ.rpRel_present, KVAC.Schemes.MicroCMZ.riuRel_issue") (parent := "cmz_anonymity") (tags := "milestone")
The statement and the witness of each of the user's two proofs in
{bpref "mucmz_construction"}[] satisfy the relation of that proof. At
issuance, let `C' = Σᵢ mᵢ•Xᵢ + s•G` and let `φ` hold of `m`. Then the statement
`(C', X, φ)` and the witness `(m, s)` satisfy {uses "riu_relation"}[]. At a
presentation, let `(U, V)` be any credential, a valid MAC code or not, let
`(r, r', r⃗)` be the coins, and let `φ'` hold of `m`. With `U' = r•U`,
`Cᵢ = mᵢ•U' + rᵢ•G` and `Z = Σᵢ rᵢ•Xᵢ − r'•H`, the statement
`(U', X, C, Z, φ')` and the witness `(r', r⃗, m)` satisfy
{uses "rp_relation"}[]. The `Prove` oracle of {bpref "zk_game"}[] answers
behind the guard `(x, w) ∈ R`, and these are the pairs that the reductions of
{bpref "mucmz_anonymity_reductions"}[] send to it.
:::

:::proof "mucmz_relation_guards"
Each relation is a conjunction of group equations and the predicate. The
equations hold by the definition of the elements, and the predicate holds by
hypothesis.
:::

:::theorem "mucmz_anonymity_h0_h1" (lean := "KVAC.Schemes.MicroCMZ.anonPresentImpl_snd_invariant, KVAC.Schemes.MicroCMZ.handler_snd_invariant, KVAC.Schemes.MicroCMZ.anonIuRedPresentImpl_run, KVAC.Schemes.MicroCMZ.simulateQ_anonIuRedPresentImpl_run', KVAC.Schemes.MicroCMZ.anonGameReal_eq_anonGameRun, KVAC.Schemes.MicroCMZ.zkGameReal_anonIuRed, KVAC.Schemes.MicroCMZ.zkGameSim_anonIuRed, KVAC.Schemes.MicroCMZ.advantage_H0_H1") (parent := "cmz_anonymity") (tags := "milestone")
The step from H0 to H1 of the proof of Theorem 5.8 (§5.4, p. 41). Fix a
crs `H`, keys `sk` and `pp`, an issuer, a distinguisher, an attribute vector
`m` and a predicate `φ` with `φ m = true`, and let `A′` be the reduction
against zero knowledge of `ZKP_cmz.iu` of {uses "mucmz_anonymity_reductions"}[].
Then the real world of the
zero-knowledge game of {uses "zk_game"}[] for `ZKP_cmz.iu`, played by `A′`, is
the real anonymity game H0 of {uses "kvac_anonymity"}[] from the empty
random-oracle table. The simulated world of that game, with any simulator of
`ZKP_cmz.iu`, is the hybrid H1 of {uses "mucmz_anonymity_hybrids"}[] with that
simulator. Both are equalities of programs. So the distinguishing advantage
between H0 and H1 equals the zero-knowledge advantage of `A′` against
`ZKP_cmz.iu`. The statements take no hypothesis on the regions of the random
oracle: `A′` forwards every random-oracle query to the zero-knowledge game,
and each game runs on one table. The paper says that an adversary `A′` against
`ZKP_cmz.iu` can be built and does not write it out.
:::

:::proof "mucmz_anonymity_h0_h1"
The setup of `ZKP_cmz.iu` returns `H` and makes no random-oracle query, so the
zero-knowledge game runs `A′` at the crs `H` from the empty table. The two
sides of each equality then run the same issuance steps in the same order.
`A′` sends the statement `(C', X, φ)` and the witness `(m, s)` to the `Prove`
oracle. By {uses "mucmz_relation_guards"}[] the pair is in `R_cmz.iu`, so the
oracle answers with a proof: the prover's in the real world, the simulator's
in the simulated world. After issuance the distinguisher runs. In the
zero-knowledge game it runs under two handler layers: the `Present` oracle of
`A′` with the forwarded random oracle, and below them the handlers of that
game. In H0 and in H1 it runs under the handlers of the anonymity game, whose
state is the random-oracle table and the stored credential, if any. A query to
those handlers leaves the stored credential as it was, so the stored
credential can be removed from the state. The two handlers then give the same
result on every query, and so on every run of the distinguisher. The equality
of the advantages follows from the two equalities of programs.
:::

:::theorem "mucmz_anonymity_h1_h2" (lean := "KVAC.Schemes.MicroCMZ.anonPRedSimPresentImpl_run_real, KVAC.Schemes.MicroCMZ.anonPRedSimPresentImpl_run_sim, KVAC.Schemes.MicroCMZ.simulateQ_anonPRedSimPresentImpl_run', KVAC.Schemes.MicroCMZ.zkSimRun_real_anonPRedSim, KVAC.Schemes.MicroCMZ.zkSimRun_sim_anonPRedSim, KVAC.Schemes.MicroCMZ.advantage_H1_H2") (parent := "cmz_anonymity") (tags := "milestone")
The step from H1 to H2 of the proof of Theorem 5.8 (§5.4, p. 41). Fix a
crs `H`, keys `sk` and `pp`, an issuer, a distinguisher, an attribute vector
`m`, a predicate `φ` and a simulator of `ZKP_cmz.iu`. Let the adversary of
hybrid H2 of {uses "mucmz_anonymity_reductions"}[] play the zero-knowledge
game of {uses "zk_simulation_oracle"}[] for `ZKP_cmz.p`, with the simulation
oracle of {uses "mucmz_domain_separation"}[]. Then the real world of that
game is the hybrid H1 of {uses "mucmz_anonymity_hybrids"}[], and its simulated
world, with any simulator of `ZKP_cmz.p`, is the hybrid H2 with that
simulator. Both are equalities of programs and take no hypothesis; the
predicate `φ` need not hold of `m`. Suppose further that, at the crs `H`, the
simulator of `ZKP_cmz.iu` is confined to one region `Piu` of the random-oracle
domain, and the prover and the simulator of `ZKP_cmz.p` to a disjoint one.
Then the distinguishing advantage between H1 and H2 equals the zero-knowledge
advantage against `ZKP_cmz.p` of `D′`, the adversary of hybrid H2 made into an
adversary of the zero-knowledge game at the region `Piu`. Nothing is asked at
another crs: the setup of `ZKP_cmz.p` returns `H` only.
:::

:::proof "mucmz_anonymity_h1_h2"
The setup of `ZKP_cmz.p` returns `H` and makes no random-oracle query, so the
game runs the adversary at the crs `H` from the empty table, on one table that
the `Prove` oracle, the simulation oracle and the random oracle share. The two
sides of each equality then run the same issuance steps in the same order.
The adversary takes `π_iu` from the simulation oracle, which runs the
simulator of `ZKP_cmz.iu` on that table, as the first move of H1 and H2 does.
After issuance the distinguisher runs. In the game it runs under two handler
layers: the `Present` oracle of the adversary with the forwarded random
oracle, and below them the handlers of the game. In H1 and H2 it runs under
the handlers of the anonymity game. On a `Present` query with a stored
credential and a predicate that holds of `m`, the adversary sends the
statement and the witness of the presentation to the `Prove` oracle, and by
{uses "mucmz_relation_guards"}[] the pair is in `R_cmz.p`. So the oracle
answers with the prover's proof in the real world and with the simulator's
in the simulated world, as the presentations of H1 and H2 do. A query to the
handlers of the anonymity game leaves the stored credential as it was
({uses "mucmz_anonymity_h0_h1"}[]), so it can be removed from the state, and
the two handlers give the same result on every query, and so on every run of
the distinguisher. By the two equalities of programs, the distinguishing
advantage between H1 and H2 is the zero-knowledge advantage with the
simulation oracle, and {uses "zk_simulation_oracle"}[], with its hypotheses
at the crs that setup returns, here `H`, equates it with the zero-knowledge
advantage of `D′`.
:::

:::theorem "mucmz_anonymity_h2_h3" (lean := "KVAC.Schemes.MicroCMZ.advantage_H2_H3") (parent := "cmz_anonymity") (tags := "milestone")
The step from H2 to H3 of the proof of Theorem 5.8 (§5.4, p. 41). Fix a
crs `H`, keys `sk` and `pp`, an attribute vector `m`, a predicate `φ`, the
simulators and the extractor of {uses "mucmz_simulators_extractor"}[], an
issuer and a distinguisher. Suppose that, at the crs `H`, the simulator of
`ZKP_cmz.iu` is confined to one region `Piu` of the random oracle, that the
verifier of `ZKP_cmz.is` and its extractor are confined to a second region,
and that the two regions are disjoint: the part of the condition of Remark 5.9
that H3 uses, as the region predicates of {uses "ksnd_simulation_oracle"}[].
Nothing is asked at another crs: the setup of `ZKP_cmz.is` returns `H` only.
Then the distinguishing advantage between the hybrids H2 and H3 of
{uses "mucmz_anonymity_hybrids"}[] is at most the knowledge-soundness
advantage `Adv^ksnd_{ZKP_cmz.is,A″}` of {uses "extraction_game"}[]. Here `A″`
is the reduction of {uses "mucmz_anonymity_reductions"}[] at the region `Piu`.
This is the third term of the bound of
{bpref "mucmz_anonymity"}[]. The distinguishing advantage is the absolute
difference of the probabilities that H2 and H3 output `true`. The paper
writes the step as the one-sided bound
`Adv^{H3}_{A,D} ≥ Adv^{H2}_{A,D} − Adv^ksnd_{ZKP_cmz.is,A″}`. The statement
takes no hypothesis on the generator, the crs, the keys or the predicate.
:::

:::proof "mucmz_anonymity_h2_h3"
Up to the verification of `π_is`, H2 and H3 run the same issuance, so each is
one shared prefix followed by a continuation of its own. After an accepted
`π_is` the prefix also runs the extractor of `ZKP_cmz.is`. H2 does not use its
result, and this draw leaves the distribution of H2 as it was. The two
continuations have the same distribution unless the verifier accepted and the
extractor returned no witness of {uses "ris_relation"}[]. So the
distinguishing advantage is at most the probability of this event. The
adversary of hybrid H3, in the knowledge-soundness game with the simulation
oracle {uses "mucmz_remark_59_oracle"}[], runs the same issuance steps and
outputs the statement and the proof `π_is` of the issuer's answer. When the
issuer gives no answer, or `U' = 0`, the event does not hold, and the game may
still be won. Otherwise the event holds exactly when the game is won. So the
event is at most as likely as a win of that adversary, and
{uses "remark_59"}[], with its hypotheses at the crs that setup returns, here
`H`, bounds this probability by the knowledge-soundness advantage of `A″`.
:::

:::definition "mucmz_anonymity_simulator" (lean := "KVAC.Schemes.MicroCMZ.μCMZSimState, KVAC.Schemes.MicroCMZ.μCMZAnonSimulator") (parent := "cmz_anonymity") (tags := "milestone")
The simulator `Sim = (Sim.I, Sim.P)` of {uses "kvac_anonymity"}[] that the
proof of Theorem 5.8 (§5.4, p. 40) builds for the credential
{uses "mucmz_construction"}[], over the simulators and the extractor of
{uses "mucmz_simulators_extractor"}[]. `Sim.I` sends a
random commitment with a simulated `π_iu` and extracts the issuer's `x₀` from
`π_is` with a trace extractor. `Sim.P` sends random `U' = u'•G`,
`C_V` and `Cᵢ = γᵢ•G`, computes `Z = x₀•U' + u'•Xᵣ + Σᵢ γᵢ•Xᵢ − C_V` and
simulates `π_p`. The term `u'•Xᵣ` and the nonzero `U'` are errata items 15
and 14 of issue #149.
:::

:::theorem "mucmz_anonymity_algebra" (lean := "KVAC.Schemes.MicroCMZ.smul_bijective_of_ne_zero, KVAC.Schemes.MicroCMZ.extract_unblind_eq, KVAC.Schemes.MicroCMZ.pedersen_bij, KVAC.Schemes.MicroCMZ.evalDist_bind_uniform_bijective") (parent := "cmz_anonymity") (tags := "milestone")
The facts about scalars and group elements on which hybrids H4 and H5 of the
proof of Theorem 5.8 rest (§5.4, p. 41), for the credential
{uses "mucmz_construction"}[] over the base MAC {uses "mucmz_base_mac"}[], and
one fact about distributions. Let `G ≠ 0` be the generator and `H ≠ 0` the
crs, and let the key `(x₀, xᵣ, x)` have the public parameters `X₀ = x₀•H`,
`Xᵣ = xᵣ•G` and `Xᵢ = xᵢ•G`. For every `g ≠ 0`, the map `a ↦ a•g` is a
bijection from the scalars to the group. If `x₀•H = x₀'•H`, then `x₀ = x₀'`.
So the scalar that the extractor of hybrid H3 returns for `X₀` is the key's
`x₀`. Let `C' = Σᵢ mᵢ•Xᵢ + s•G` be the user's commitment, and let `(x₀', u)` be
a witness of {uses "ris_relation"}[] for the statement `(X₀, C' + Xᵣ, U', V')`.
Then `V' − s•U' = (x₀ + xᵣ + Σᵢ xᵢmᵢ)•U'`. So the unblinded pair
`(U', V' − s•U')` satisfies the MAC equation of the key on `m`. For every `m`
and all bases `X`, the map `s ↦ Σᵢ mᵢ•Xᵢ + s•G` is a bijection from the scalars
to the group. So the commitment of a uniform `s` is uniform, as is the `C'` of
{bpref "mucmz_anonymity_simulator"}[]. The fact about distributions holds for
every probabilistic computation of VCV-io. A uniform sample sent through a
bijection and given to a continuation has the distribution of a uniform sample
of the target type given to that continuation.
:::

:::proof "mucmz_anonymity_algebra"
The group is simple, so the multiples of a nonzero `g` are the whole group,
and the scalar action on a nonzero element is injective. This gives the first
two facts. For the third, the relation gives `U' = u•G`, `X₀ = x₀'•H` and
`V' = x₀'•U' + u•(C' + Xᵣ)`. The second fact gives `x₀' = x₀`, and the
equation follows by module algebra over `G`. The fourth is a translation after
the bijection `s ↦ s•G`. The fact about distributions is the VCV-io fact that
the image of a uniform sample under a bijection is uniform.
:::

:::theorem "mucmz_anonymity_presentation" (lean := "KVAC.Schemes.MicroCMZ.anonDistImpl, KVAC.Schemes.MicroCMZ.present_evalDist_congr, KVAC.Schemes.MicroCMZ.present_evalDist_congr_none, KVAC.Schemes.MicroCMZ.present_dist_eq, KVAC.Schemes.MicroCMZ.present_lift_eq") (parent := "cmz_anonymity") (tags := "milestone")
One presentation in the last hybrids of the proof of Theorem 5.8 (§5.4,
p. 41), by the user and by the simulator, for the credential
{uses "mucmz_construction"}[], and its lift to the distinguisher. Let `G ≠ 0`
be the generator and `H ≠ 0` the crs, and let the key `(x₀, xᵣ, x)` have the
public parameters `X₀ = x₀•H`, `Xᵣ = xᵣ•G` and `Xᵢ = xᵢ•G`. Let `(U, V)` be a
credential with `U ≠ 0` and `V = (x₀ + xᵣ + Σᵢ xᵢmᵢ)•U`, that is, a valid MAC
code on `m`. Then two presentations have the same distribution over the pair
of the presentation and the next random-oracle table, from every table, at
every predicate `φ'` and for every `C'`. The first is the presentation of
hybrid H3 ({uses "mucmz_anonymity_hybrids"}[]) on the credential `(U, V)`. The
second is `Sim.P` of {uses "mucmz_anonymity_simulator"}[] on the state
`(pp, C', x₀)`. The predicate `φ'` need not hold of `m`.

The equality lifts to the distinguisher of {uses "kvac_anonymity"}[], which
runs under the `Present` oracle and the random oracle. From every table, the
distinguisher has the same output distribution with the first presentation and
the stored credential `(U, V)` as with the second presentation and the stored
state `(pp, C', x₀)`. The lift holds for every credential system. Suppose that
two presentation procedures have the same distribution over the presentation
and the next table at two stored states, from every table and at every
predicate that `m` satisfies. Then every distinguisher has the same output
distribution under the two procedures, run from these stored states. When
neither side stores a state, the `Present` oracle answers `none` on both
sides, and every distinguisher has the same output distribution, for all
presentation procedures.
:::

:::proof "mucmz_anonymity_presentation"
Write `U = u•G` with `u ≠ 0`, by {uses "mucmz_anonymity_algebra"}[]. The
presentation of H3 samples `r ≠ 0`, `r'` and `r⃗`. It sets `U' = r•U`,
`C_V = r•V + r'•H`, `Cᵢ = mᵢ•U' + rᵢ•G` and `Z = Σᵢ rᵢ•Xᵢ − r'•H`. The simulator
samples `u' ≠ 0`, `C_V` and `γ`. It sets `U' = u'•G`, `Cᵢ = γᵢ•G` and
`Z = x₀•U' + u'•Xᵣ + Σᵢ γᵢ•Xᵢ − C_V`. Both then run the simulator of
`ZKP_cmz.p` on the statement `(U', X, C, Z, φ')` from the same table. Three
changes of variables, one sample at a time, send the coins of the first to
those of the second: `u' = r·u`, a bijection of the nonzero scalars;
`C_V = r•V + r'•H`, a bijection from the scalars to the group in `r'`, since
`H ≠ 0`; and `γᵢ = mᵢ·u' + rᵢ`, a shift. Under them the two values of `Z` are
equal, by the MAC equation and the equations `Xᵣ = xᵣ•G` and `Xᵢ = xᵢ•G`.

For the lift, a query to the two oracles leaves the stored state as it was
({uses "mucmz_anonymity_h0_h1"}[]), so the stored state can be removed from
the state of the handlers. On every query from every table, the two handlers
then have the same distribution over the answer and the next table. For a
`Present` query this is the equality above, or both answer `none`. For a
random-oracle query both run the same random oracle. A VCV-io fact then gives
the equality for every run of the distinguisher.
:::

:::theorem "mucmz_anonymity_h3_sim" (lean := "KVAC.Schemes.MicroCMZ.hybridH3_eq_anonGameSim") (parent := "cmz_anonymity") (tags := "milestone")
Hybrid H3 of the proof of Theorem 5.8 against the simulated world (§5.4,
pp. 41 to 42), for the credential {uses "mucmz_construction"}[]. Let `G ≠ 0`
be the generator and `H ≠ 0` the crs, and let the key `(x₀, xᵣ, x)` have the
public parameters `X₀ = x₀•H`, `Xᵣ = xᵣ•G` and `Xᵢ = xᵢ•G`. Then, for every
attribute vector `m`, every predicate `φ`, every issuer and every
distinguisher, two games have the same output distribution, both from the
empty random-oracle table. The first is hybrid H3 of
{uses "mucmz_anonymity_hybrids"}[]. The second is the simulated world of
{uses "kvac_anonymity"}[] with the simulator
{uses "mucmz_anonymity_simulator"}[]. The predicate `φ` need not hold of `m`,
and the statement takes no hypothesis on the regions of the random oracle.
The paper passes from H3 to the simulated interaction through the hybrids H4
and H5, each with equal output distributions, and then says that the last hybrid is the simulated
interaction. The statement here is the composition of these steps. H4 and H5
are not defined as games of their own.
:::

:::proof "mucmz_anonymity_h3_sim"
In H3 the user samples `s` and sends `C' = Σᵢ mᵢ•Xᵢ + s•G`. The simulator sends
a uniform `C'`. Once `C'` is fixed, the two games run the same issuance, from
the table that the issuer's preparation leaves. The simulator of `ZKP_cmz.iu`
makes `π_iu` for `(C', X, φ)`, and the issuer answers. The user side makes
three checks on an answer `(U', V', π_is)`: `U' ≠ 0`, the verifier accepts
`π_is` on `(X₀, C' + Xᵣ, U', V')`, and the extractor of `ZKP_cmz.is` returns a
witness `(x₀', u)` of {uses "ris_relation"}[] for that statement. So each game
is the preparation, the draw of `s` or of `C'`, this common issuance, and
then a run of the distinguisher.

Fix `s` and a result that the common issuance can return at the commitment of
`s`. If the issuer gave no answer or a check failed, neither game stores a
state, and the distinguisher has the same output distribution in both, by the
last fact of {uses "mucmz_anonymity_presentation"}[]. Otherwise H3 samples
`r ≠ 0` and stores the credential `(r•U', r•(V' − s•U'))`, and the simulator
stores `(pp, C', x₀')`. By {uses "mucmz_anonymity_algebra"}[], `x₀' = x₀` and
`V' − s•U' = (x₀ + xᵣ + Σᵢ xᵢmᵢ)•U'`. So the stored credential is a valid MAC
code on `m`, and `r•U' ≠ 0`. By the lift of
{bpref "mucmz_anonymity_presentation"}[], the distinguisher has the same
output distribution in both games, for every `r ≠ 0`. That lift needs a
credential with `U ≠ 0`. So the two runs of the distinguisher are compared
only at the results that the common issuance can return, and only at `r ≠ 0`.

After this, `s` occurs only in its commitment. By
{bpref "mucmz_anonymity_algebra"}[], the map `s ↦ Σᵢ mᵢ•Xᵢ + s•G` is a
bijection from the scalars to the group, and a uniform sample sent through a
bijection and given to a continuation has the distribution of a uniform
sample of the target type given to it. So the draw of `s` can be replaced by
the draw of `C'`, which gives the simulated world.
:::

:::definition "mucmz_anonymity_statement_data" (lean := "KVAC.Schemes.MicroCMZ.μCMZProofSystems, KVAC.Schemes.MicroCMZ.μCMZInstance, KVAC.Schemes.MicroCMZ.μCMZProofSystems.SeparatedAt, KVAC.Schemes.MicroCMZ.μCMZProofSystems.credential, KVAC.Schemes.MicroCMZ.μCMZProofSystems.anonAdv, KVAC.Schemes.MicroCMZ.riuZKAdv, KVAC.Schemes.MicroCMZ.rpZKAdv, KVAC.Schemes.MicroCMZ.risKSNDAdv") (parent := "cmz_anonymity") (tags := "milestone")
The data, the hypotheses and the advantages of Theorem 5.8 (§5.4, p. 40). The data
are the three proof systems of {uses "mucmz_proof_systems_fixed_crs"}[], the
simulators of `ZKP_cmz.iu` and `ZKP_cmz.p`, and the extractor of `ZKP_cmz.is`. An
instance is a crs `H ≠ 0`, keys in the support of key generation, an attribute
vector and a predicate holding of it.
The separation condition is the part of the condition of Remark 5.9 that the proof
uses, at the crs `H`, for three regions `Piu`, `Pis` and `Pp` of the hash domain, with
the region predicates of {uses "ksnd_simulation_oracle"}[]. It confines the simulator
of `ZKP_cmz.iu` to `Piu`, the verifier and the extractor of `ZKP_cmz.is` to `Pis`, and
the prover and the simulator of `ZKP_cmz.p` to `Pp`, and it asks that `Piu` be disjoint
from `Pis` and from `Pp`.
The advantages are the anonymity advantage {uses "kvac_anonymity"}[] of μCMZ at an
instance with respect to {uses "mucmz_anonymity_simulator"}[], the zero-knowledge
advantages of `ZKP_cmz.iu` and `ZKP_cmz.p` ({uses "zk_game"}[]), and the
knowledge-soundness advantage of `ZKP_cmz.is` ({uses "extraction_game"}[]), the last
three at the crs `H`.
:::

:::theorem "mucmz_anonymity" (lean := "KVAC.Schemes.MicroCMZ.μCMZ_anonymity") (parent := "cmz_anonymity") (tags := "paper, O24 Thm 5.8")
*O24 Theorem 5.8.* The bound of the theorem (§5.4, p. 40) at one instance, under
hypotheses, both of {uses "mucmz_anonymity_statement_data"}[]. Fix a generator
`gen ≠ 0`, a crs `H ≠ 0`, keys in the support of key
generation, an attribute vector and a predicate holding of it.
The anonymity advantage {uses "kvac_anonymity"}[] of μCMZ
({uses "mucmz_construction"}[]) from the empty random-oracle table with respect
to the simulator {uses "mucmz_anonymity_simulator"}[] is at most
`Adv^zk_{ZKP_cmz.iu,A′} + Adv^zk_{ZKP_cmz.p,D′} + Adv^ksnd_{ZKP_cmz.is,A″}`
for the reductions `A′`, `D′` and `A″` of
{uses "mucmz_anonymity_reductions"}[]. `D′` is the reduction of
{uses "zk_simulation_oracle"}[] on the adversary of hybrid H2, and `A″` that of
{uses "ksnd_simulation_oracle"}[] on the adversary of hybrid H3, each at the
region `Piu` of the simulator of `ZKP_cmz.iu`.
The terms are the zero-knowledge advantages of {uses "zk_game"}[] and the
knowledge-soundness advantage of {uses "extraction_game"}[], as printed.
The hypotheses are the part of the condition of Remark 5.9 that hybrids H2 and
H3 use, as the region predicates of {uses "ksnd_simulation_oracle"}[], each
asked at the crs `H` only, the one crs that the setup of each proof system
returns. Here the simulator of `ZKP_cmz.iu` is confined to a region `Piu`, the
verifier of `ZKP_cmz.is` and its extractor to a region `Pis`, the prover and the
simulator of `ZKP_cmz.p` to a region `Pp`, and `Piu` is disjoint from `Pis` and
from `Pp`. Nothing is asked of the prover or the verifier of `ZKP_cmz.iu`, the
prover of `ZKP_cmz.is`, the verifier of `ZKP_cmz.p`, or of `Pis` against `Pp`:
no step of the proof uses them. {bpref "mucmz_anonymity_regions_at"}[] states
hypothesis 3 of the corrected statement, which asks them, in the form of
`Region.Confined`: a condition on what each algorithm returns and leaves in the
table, not on which points it reads. The domain-separation
records of {uses "mucmz_domain_separation"}[], which ask confinement at every
crs, imply the hypotheses.
The printed theorem has no such hypothesis and is stated for any proof
system for a relation containing `R_cmz`, while its proof needs a condition
of the kind that the Remark describes, in the direction of H2 and H3. Remark
5.9 discusses the opposite direction: extracting from `π_iu` after simulated
`π_is`, as in the proof of Theorem 5.10, and names two ways to rule out that a
simulated proof of one relation is reused as a proof of another: simulation
extractability, or separate setup strings or random oracles per proof type;
hypothesis 3 of the corrected statement is the second. The Remark asserts,
without proof, that knowledge soundness suffices for Schnorr proofs.
The Lean proof assumes the
confinement and disjointness conditions above. It takes the three relations exactly, and
{bpref "mucmz_anonymity_relation_inclusion"}[] compares this with the printed
`R ⊇ R_cmz`. The three advantages are taken at the crs `H` that the setup of each
proof system returns, not at a sampled crs, and the knowledge-soundness term is
that of the extractor that the simulator runs. A `Present` query presents under
the queried predicate ({bpref "kvac_anonymity"}[]). The conclusion that μCMZ is
anonymous for `n = poly(λ)` is {bpref "mucmz_anonymity_asymptotic"}[], under
supplied costs.
:::

:::proof "mucmz_anonymity"
The hybrid argument of §5.4, pp. 40 to 41. H1 and H2 replace `π_iu` and
`π_p` by simulated proofs, charged to zero knowledge of `ZKP_cmz.iu` and
`ZKP_cmz.p`. The reduction of H2 runs the simulator of `ZKP_cmz.iu` inside the
zero-knowledge game of `ZKP_cmz.p`, as a simulation oracle, and under the
confinement hypotheses at `H` and the disjointness of `Piu` and `Pp`,
{uses "zk_simulation_oracle"}[] equates that advantage with plain zero knowledge
of `ZKP_cmz.p`.
H3 extracts `(x₀, u)` from `π_is` in the game with a simulation oracle for
`ZKP_cmz.iu`, {uses "mucmz_remark_59_oracle"}[], and {uses "remark_59"}[]
reduces that advantage to the printed knowledge-soundness term. H4 and H5
replace the commitment and the presentation elements by uniform ones, with
equal output distributions by the perfect hiding of Pedersen commitments and
the rerandomization of the MAC code.
Each step has a node of its own: the step from H0 to H1 is
{uses "mucmz_anonymity_h0_h1"}[], the step from H1 to H2 is
{uses "mucmz_anonymity_h1_h2"}[], the step from H2 to H3 is
{uses "mucmz_anonymity_h2_h3"}[], and the step from H3 to the simulated world
is {uses "mucmz_anonymity_h3_sim"}[]. The last step is the composition of the
steps through H4 and H5: H3 and the simulated world have the same output
distribution. By the triangle inequality for the distinguishing advantage, the
anonymity advantage is at most the sum of the bounds of the first three steps,
and the last step adds nothing.
:::

:::theorem "mucmz_anonymity_regions_at" (lean := "KVAC.Schemes.MicroCMZ.μCMZRegionsAt, KVAC.Schemes.MicroCMZ.μCMZ_anonymity_of_regionsAt") (parent := "cmz_anonymity") (tags := "milestone")
The bound under a stronger record of hypotheses at the credential crs `H`.
The three proof systems share a random oracle with three pairwise disjoint
regions. Each prover and verifier, the simulators of `ZKP_cmz.iu` and
`ZKP_cmz.p`, and the extractor of `ZKP_cmz.is` are confined to their own
regions in the sense of {uses "ksnd_simulation_oracle"}[]. This formulation
constrains results and final caches. It permits writes undone before return.
Nothing is asked of setup, which makes no oracle query. Under this hypothesis
the bound of {uses "mucmz_anonymity"}[] holds. The hypothesis asks more than
that theorem: the prover and the verifier of `ZKP_cmz.iu`, the prover of
`ZKP_cmz.is`, the verifier of `ZKP_cmz.p`, and the disjointness of the regions
of `ZKP_cmz.is` and `ZKP_cmz.p`.
:::

:::proof "mucmz_anonymity_regions_at"
The hypothesis contains the hypotheses of {uses "mucmz_anonymity"}[]: the
confinement of the simulator of `ZKP_cmz.iu`, of the verifier and the extractor
of `ZKP_cmz.is`, and of the prover and the simulator of `ZKP_cmz.p`, and the
disjointness of the region of `ZKP_cmz.iu` from the two others.
:::

:::theorem "mucmz_anonymity_relation_inclusion" (lean := "KVAC.Schemes.MicroCMZ.ProofSystemFor.guardImpl, KVAC.Schemes.MicroCMZ.ProofSystemFor.guardAdv, KVAC.Schemes.MicroCMZ.ProofSystemFor.zkAdv_guardAdv, KVAC.Schemes.MicroCMZ.zkAdv_riuNIZKP_eq, KVAC.Schemes.MicroCMZ.zkAdv_rpNIZKP_eq, KVAC.Schemes.MicroCMZ.ProofSystemFor.guardAdv_isQueryBoundP") (parent := "cmz_anonymity") (tags := "milestone")
Theorem 5.8 is printed for a proof system for a relation `R ⊇ R_cmz`, and
{bpref "mucmz_anonymity"}[] takes `R_cmz.iu`, `R_cmz.is` and `R_cmz.p` exactly
({uses "mucmz_proof_systems_fixed_crs"}[]). For `ZKP_cmz.iu` and `ZKP_cmz.p`
a guard gives a comparison. Let one prover and one verifier be a proof
system for a relation and for a larger one. The guarded form of a
zero-knowledge adversary for the smaller relation tests that relation before
each `Prove` query, and answers `none` itself when the test fails. The
zero-knowledge advantage {uses "zk_game"}[] of an adversary for the smaller
relation equals the advantage of its guarded form for the larger relation, with
the same simulator (`zkAdv_guardAdv`). The lemmas `zkAdv_riuNIZKP_eq` and
`zkAdv_rpNIZKP_eq` are the instances at `R_cmz.iu` and at `R_cmz.p`, at a fixed
crs. So zero knowledge for a relation that contains `R_cmz.iu` or `R_cmz.p`
bounds the first two terms of the theorem, for a set of adversaries that
contains the guarded forms. The guarded form makes at most the `Prove` queries
and exactly the random-oracle queries of the adversary, so the query budgets of
an efficiency class of {bpref "mucmz_anonymity_efficiency"}[] pass to it
(`guardAdv_isQueryBoundP`). No polynomial running time for the guard is proved.
For `ZKP_cmz.is` this proof needs extracted witnesses to satisfy Equation 10
on accepted, nonzero responses. Global equality suffices. The simulator
{bpref "mucmz_anonymity_simulator"}[] accepts the issuer's response only if the
extracted pair satisfies the three equations of Eq. 10, and a witness of a
larger relation need not satisfy them.
:::

:::proof "mucmz_anonymity_relation_inclusion"
The `Prove` oracle of the game answers `none` on a query outside its relation,
in the real world and in the simulated world. A `Prove` query of the guarded
adversary is in the smaller relation, hence in the larger one, so the oracle of
the larger relation answers it as the oracle of the smaller relation does. On a
query outside the smaller relation the guarded adversary answers `none` without
a query, which is the answer of the oracle of the smaller relation.
Random-oracle queries are forwarded. So in each world the two runs have the
same output distribution.
:::

:::definition "mucmz_anonymity_families" (lean := "KVAC.Schemes.MicroCMZ.isHash, KVAC.Schemes.MicroCMZ.isOwn, KVAC.Schemes.MicroCMZ.isHashIn, KVAC.Schemes.MicroCMZ.AdvAt, KVAC.Schemes.MicroCMZ.InstAt, KVAC.Schemes.MicroCMZ.AnonAt, KVAC.Schemes.MicroCMZ.IuAt, KVAC.Schemes.MicroCMZ.PAt, KVAC.Schemes.MicroCMZ.IsAt, KVAC.Schemes.MicroCMZ.anonGame, KVAC.Schemes.MicroCMZ.zkIuGame, KVAC.Schemes.MicroCMZ.zkPGame, KVAC.Schemes.MicroCMZ.ksndIsGame, KVAC.Schemes.MicroCMZ.anonIuRedAt, KVAC.Schemes.MicroCMZ.anonPRedAt, KVAC.Schemes.MicroCMZ.anonIsRedAt, KVAC.Schemes.MicroCMZ.anonIuRedFam, KVAC.Schemes.MicroCMZ.anonPRedFam, KVAC.Schemes.MicroCMZ.anonIsRedFam") (parent := "cmz_anonymity") (tags := "milestone")
Theorem 5.8 over the security parameter `lam` reads families with one member at
each `lam`. A family of proof systems has at each `lam` the three proof systems
of μCMZ with their two simulators and the extractor, the record of
{uses "mucmz_anonymity_statement_data"}[]. An anonymity adversary at `lam` is the issuer adversary and the
distinguisher of {uses "kvac_anonymity"}[] with an instance: a crs `H ≠ 0`, keys
in the support of key generation, an attribute vector and a predicate holding of
it. An adversary of `ZKP_cmz.iu`, `ZKP_cmz.p` or `ZKP_cmz.is` at `lam` fixes a
nonzero crs of the proof systems of {uses "mucmz_proof_systems_fixed_crs"}[].
The four games of the bound of {uses "mucmz_anonymity"}[] are VCV-io
`SecurityGame`s over these families. Budgets count three kinds of query: hash
queries, queries to the adversary's own oracle, and hash queries of an adversary
that has an oracle of its own. Each reduction `A′`, `D′` and `A″` of
{uses "mucmz_anonymity_reductions"}[] is one map from an anonymity adversary with
its instance at `lam` to an adversary of its proof system at the crs `H` of the
instance, lifted to families; the time hypotheses, the budgets and the security
premises over the security parameter name the reduced families through these maps.
:::

:::definition "mucmz_anonymity_efficiency" (lean := "KVAC.Schemes.MicroCMZ.EffIu, KVAC.Schemes.MicroCMZ.EffP, KVAC.Schemes.MicroCMZ.EffIs, KVAC.Schemes.MicroCMZ.AnonCost, KVAC.Schemes.MicroCMZ.AnonCost.instPreorder, KVAC.Schemes.MicroCMZ.PolyBoundedCost, KVAC.Schemes.MicroCMZ.AnonAt.Budgeted, KVAC.Schemes.MicroCMZ.AnonAt.ReachBudgeted, KVAC.Schemes.MicroCMZ.AnonAt.Budgeted.reachBudgeted, KVAC.Schemes.MicroCMZ.BudgetedFam, KVAC.Schemes.MicroCMZ.EffAnon, KVAC.Schemes.MicroCMZ.ZKPolyBudgets") (parent := "cmz_anonymity") (tags := "milestone")
A family of {uses "mucmz_anonymity_families"}[] is efficient when its supplied
cost is polynomially bounded in the sense of {uses "kvac_extractability"}[], a
VCV-io cost class, and its code keeps polynomially bounded query budgets on every
run. The cost of an anonymity adversary is a running time and four budgets: the
hash queries of the two moves of the issuer adversary, and the hash and `Present`
queries of the distinguisher. The cost reads the adversary family only, not its
instances. The budgets are asked on the runs of the interaction: the issuer's
second move at every private state its first move can return and every request, and the
distinguisher at every state that such a run can return. Budgets at every state
imply them (`AnonAt.Budgeted.reachBudgeted`). The two zero-knowledge classes ask
one budget profile of a family of runs: polynomially bounded `Prove` and hash
budgets.
:::

:::theorem "mucmz_anonymity_budgets" (lean := "KVAC.Schemes.MicroCMZ.anonIuRed_isQueryBoundP, KVAC.Schemes.MicroCMZ.anonPRedSim_toZK_isQueryBoundP, KVAC.Schemes.MicroCMZ.anonIsRedSim_toKSND_isQueryBoundP, KVAC.Schemes.MicroCMZ.anonIuRed_isQueryBoundP_of_reachBudgeted, KVAC.Schemes.MicroCMZ.anonPRedSim_toZK_isQueryBoundP_of_reachBudgeted, KVAC.Schemes.MicroCMZ.anonIsRedSim_toKSND_isQueryBoundP_of_reachBudgeted") (parent := "cmz_anonymity") (tags := "milestone")
The query budgets of the reductions `A′`, `D′` and `A″` of
{uses "mucmz_anonymity_reductions"}[], derived from the budgets of the anonymity
adversary of {uses "mucmz_anonymity_efficiency"}[] and, where a reduction runs
them, from the hash budgets `kp` of one run of `πp.prove` and `kv` of one run
of `πis.verify`. On every run, `A′` makes at most one `Prove` query and at
most `q₁ + q₂ + kv + qD + qP * kp` hash queries; `D′` makes at most `qP`
`Prove` queries and at most `q₁ + q₂ + kv + qD` hash queries; `A″` makes at
most `q₁ + q₂` hash queries. Coin queries are not counted. The budgets of `D′`
and `A″` hold at every region `Piu` of the simulator of `ZKP_cmz.iu` and ask no
confinement. Each budget follows from the budgets of the adversary on the runs
of the interaction alone (the `…_of_reachBudgeted` forms): a reduction runs the
issuer's second move on the state its first move returns, and the distinguisher
on the state that move returns, when it runs the distinguisher.
:::

:::proof "mucmz_anonymity_budgets"
Add the budgets of successive calls, using the bound on the continuation at
each reachable result. In `A′` issuance costs one `Prove` query and at most
`kv` verifier hashes beyond the issuer's queries. Each successful presentation
adds at most `kp` prover hashes. In `D′` the presentation handler instead sends
at most one `Prove` query per request. In `A″` only the issuer contributes
external hashes. Serving the simulation region locally cannot increase the
number forwarded. The bounds for all states imply the reachable ones.
:::

:::definition "mucmz_anonymity_running_times" (lean := "KVAC.Schemes.MicroCMZ.anonIuRedTime, KVAC.Schemes.MicroCMZ.anonPRedTime, KVAC.Schemes.MicroCMZ.anonIsRedTime, KVAC.Schemes.MicroCMZ.anonCommitTime, KVAC.Schemes.MicroCMZ.anonUnblindTime, KVAC.Schemes.MicroCMZ.anonPresentTime") (parent := "cmz_anonymity") (tags := "milestone")
The running time of each reduction `A′`, `D′` and `A″` of
{uses "mucmz_anonymity_reductions"}[] as a function of the cost of the anonymity
adversary of {uses "mucmz_anonymity_efficiency"}[]. Each is declared: a table
read off the code by hand, one step per group operation, draw and query. The
running times of `πp.prove`, of `πis.verify`, of the simulator of `ZKP_cmz.iu`,
of the prover behind the default proof of `ZKP_cmz.is`, of one predicate
evaluation and of one region test are arguments. Three phases of the user's side
occur in more than one table and are defined once with their counts: the
commitment of issuance (one draw and `2n + 2` group operations), the unblinding
(one run of `πis.verify`, one draw and six steps) and a presentation without its
proof (one predicate evaluation, `n + 2` draws and `6n + 6` group operations).
Nothing checks the table against the code.
:::

:::definition "mucmz_anonymity_supplied_costs" (lean := "KVAC.Schemes.MicroCMZ.μCMZPrimitiveCosts, KVAC.Schemes.MicroCMZ.μCMZPrimitiveCosts.PolyBounded, KVAC.Schemes.MicroCMZ.μCMZPrimitiveCosts.BoundsHashQueries, KVAC.Schemes.MicroCMZ.μCMZSuppliedTimes, KVAC.Schemes.MicroCMZ.μCMZSuppliedTimes.ReductionsBounded") (parent := "cmz_anonymity") (tags := "milestone")
The supplied numbers of the statements over the security parameter, in two
records. The first holds the costs of the algorithms that the reductions run: the
hash budgets of one run of `πp.prove` and of `πis.verify`, and the six running
times that the tables of {uses "mucmz_anonymity_running_times"}[] take. Two
conditions are stated on it: every component is polynomially bounded in the sense
of {uses "kvac_extractability"}[], and the two algorithms keep the hash budgets at
every crs and every input. The second record holds the cost of the anonymity
adversary families and the running times of the adversary families of the three
proof systems of {uses "mucmz_anonymity_families"}[]. The condition on it is that
the running time of each reduction is at most its table, at the families that are
efficient in the sense of {uses "mucmz_anonymity_efficiency"}[] and whose instances
are in a class of families of instances. Nothing checks a running time against
the code.
:::

:::theorem "mucmz_anonymity_cost_classes" (lean := "KVAC.Schemes.MicroCMZ.AnonCost.le_def, KVAC.Schemes.MicroCMZ.PolyBoundedCost.mono, KVAC.Schemes.MicroCMZ.anonIuRedTime_mono, KVAC.Schemes.MicroCMZ.anonPRedTime_mono, KVAC.Schemes.MicroCMZ.anonIsRedTime_mono, KVAC.Schemes.MicroCMZ.anonIuRedTime_costClassMap, KVAC.Schemes.MicroCMZ.anonPRedTime_costClassMap, KVAC.Schemes.MicroCMZ.anonIsRedTime_costClassMap, KVAC.Schemes.MicroCMZ.anonIuRedWithCost, KVAC.Schemes.MicroCMZ.anonPRedWithCost, KVAC.Schemes.MicroCMZ.anonIsRedWithCost") (parent := "cmz_anonymity") (tags := "milestone")
The transforms of {uses "mucmz_anonymity_running_times"}[] keep polynomial bounds.
Suppose that `n` and every supplied number that a transform reads are polynomially
bounded in the sense of {uses "kvac_extractability"}[]. Then the transform sends
every cost family of {uses "mucmz_anonymity_efficiency"}[] with five polynomially
bounded components to a polynomially bounded running time: it is a VCV-io cost
class map. A cost family below one with five polynomially bounded components has
five polynomially bounded components. Each reduction of
{uses "mucmz_anonymity_reductions"}[] is a VCV-io
reduction with cost over the efficient adversary families, of polynomially bounded
cost and keeping their budgets, whose instances are in a supplied class of
families of instances. Its cost bound, that
the supplied running time of the reduction is at most the transform of the
supplied cost, is a hypothesis of {uses "mucmz_anonymity_supplied_costs"}[].
:::

:::proof "mucmz_anonymity_cost_classes"
Each transform is a sum of products of the components of the cost, of `n`, of the
supplied numbers it reads and of constants, so {uses "kvac_polybounded_closure"}[]
bounds it. Each transform is monotone in the cost.
:::

:::theorem "mucmz_anonymity_of_reductions" (lean := "KVAC.Schemes.MicroCMZ.μCMZ_anonymity_negligible_of_reductions") (parent := "cmz_anonymity") (tags := "milestone")
Theorem 5.8 over the security parameter without efficiency classes. Let `A` be
any family of anonymity adversaries with their instances
({uses "mucmz_anonymity_families"}[]), one at each security parameter. Suppose
`gen ≠ 0` and the hypotheses of {uses "mucmz_anonymity"}[] at every security
parameter and at every nonzero crs, with regions indexed by the security
parameter only, and that
the families of the reductions `A′`, `D′` and `A″` of `A`
({uses "mucmz_anonymity_reductions"}[]), each at the crs of the instance of `A`,
have negligible advantage in the games of `ZKP_cmz.iu`, `ZKP_cmz.p` and
`ZKP_cmz.is`. Then the anonymity advantage of `A` with respect to the simulator
{uses "mucmz_anonymity_simulator"}[] is negligible. The statement has no
supplied cost, no query budget and no bound on `n`. It assumes negligibility
for these three reductions directly, without establishing their efficiency.
:::

:::proof "mucmz_anonymity_of_reductions"
At every security parameter, {uses "mucmz_anonymity"}[] bounds the anonymity
advantage of `A` by the sum of the three advantages. A sum of negligible
functions is negligible, and a function that is at most a negligible function
is negligible.
:::

:::theorem "mucmz_anonymity_asymptotic" (lean := "KVAC.Schemes.MicroCMZ.μCMZ_anonymity_secureAgainst, KVAC.Schemes.MicroCMZ.μCMZ_anonymity_negligible") (parent := "cmz_anonymity") (tags := "milestone")
Theorem 5.8 (§5.4, p. 40) over the security parameter, under hypotheses. For `n`
polynomially bounded, the anonymity advantage {uses "kvac_anonymity"}[] of μCMZ
with respect to the simulator {uses "mucmz_anonymity_simulator"}[] is negligible
for every family of {uses "mucmz_anonymity_efficiency"}[] that is efficient for a
supplied cost and whose instances are in a supplied class of families of
instances. The corollary takes one adversary family of polynomially bounded cost
that keeps its budgets at every family of instances in the class, then one family
of instances in the class. Definition 4.4 (p. 30) names the instances first. The
order can be exchanged here because the conditions on the adversary family do not
depend on the chosen family of instances. This is not `AnonymousPoly`, which
{bpref "mucmz_anonymous_poly"}[] derives from it for one fixed syntax. The class
may restrict the crs, the keys, the attribute vector and the predicate of
issuance. It supplies no evaluator for the predicates of Definition 4.1 (p. 28)
and does not restrict the predicates under which the distinguisher asks for
presentations.
The premises are zero knowledge of `ZKP_cmz.iu` and `ZKP_cmz.p`, and knowledge
soundness of `ZKP_cmz.is` for the trace extractor that the simulator runs, for
`R_cmz.iu`, `R_cmz.p` and `R_cmz.is` exactly. Each asks that every family in its
efficiency class have negligible advantage. Such a family fixes a nonzero crs at
each security parameter, and its game reads the proof system at that crs, not at
a crs sampled as in §3.3, p. 26. The negligible bound may depend on the family. A
negligible estimate uniform over the nonzero crs would suffice, and none is proved
for a concrete proof system. The other hypotheses are `gen ≠ 0` and the hypotheses
on the regions of {bpref "mucmz_anonymity"}[] at every security parameter
and every nonzero crs; hash budgets of `πp.prove` and `πis.verify` at every crs;
polynomial bounds on `n`, on those budgets and on every running time that a
transform of {uses "mucmz_anonymity_running_times"}[] reads
({uses "mucmz_anonymity_supplied_costs"}[]); and, for each reduction, that its supplied running time is at most its transform at the
efficient families whose instances are in the class. The query budgets of the
reductions and the polynomial bounds on their supplied running times are derived.
The costs and running times are supplied numbers, and nothing relates the
efficiency classes to the probabilistic polynomial-time adversaries of the paper.
Costs can be chosen that empty the classes, and then the security premises and
the conclusion hold vacuously. The running time of the simulator is not bounded:
no statement bounds the running times of the trace extractor and of the simulator
of `ZKP_cmz.p` that it runs.

Security averaged over `H` need not give these premises.
Suppose proof-system setup samples `H`. Start with a zero-knowledge system for
`R_cmz.iu` under this sampler. Append a bit to each proof, ignored by the verifier.
The real bit is one exactly when `H = gen` and the attribute vector is zero.
The simulator appends zero. Compare any adversary in this game with the same
adversary in the original game behind a wrapper that appends zero to each proof.
The real runs agree outside `H = gen` and the simulated runs always agree.
Thus the increase in advantage is at most `1/p` in Figure 9 or `1/(p − 1)`
with the nonzero sampler. Both are negligible if `p` grows faster than every
polynomial. At `H = gen` take `n > 0`,
the zero vector and a nonzero vector, the same supported keys and a predicate
true of both. Let the issuer ignore its attribute input and pass just the bit to
the distinguisher, who returns it. The real acceptance probabilities are one
and zero. A fixed anonymity simulator gives the same probability in both cases,
so the two absolute advantages sum to one. This example allows unrestricted
adversaries.

Conversely, match the conditional games, cache, simulator, extractor and
adversary at each `H`. For signed probability differences Δ, the sampled
advantage satisfies `|E Δ| ≤ E |Δ| ≤ max_H |Δ(H)|`. A uniform estimate or
admission of a family attaining the maximum at each parameter would suffice.
Neither follows from per-family negligibility alone. A nonzero-only bound
leaves the zero event in Figure 9, with contribution at most `1/p`. This
averaging argument is informal.
:::

:::proof "mucmz_anonymity_asymptotic"
Let `A` be an efficient family paired with instances in the supplied class. At
every security parameter, `gen ≠ 0` and the hypotheses on the regions hold at
the crs of the instance of `A`, so by
{uses "mucmz_anonymity_of_reductions"}[] it is enough that three families have
negligible advantage: the reductions `A′`, `D′` and `A″` of `A` at its
instances, each in the game of its proof system. Each of the three families
is efficient. Its supplied running time is polynomially bounded, because the
family is the image of `A` under a reduction with cost, whose cost bound is
assumed and whose transform is a cost class map
({uses "mucmz_anonymity_cost_classes"}[]). Its code keeps the query budgets of
{uses "mucmz_anonymity_budgets"}[]. These budgets are sums and products of the
four budgets of the cost of `A`, of the hash budgets of `πp.prove` and
`πis.verify` and of the constant one, so they are polynomially bounded by
{uses "kvac_polybounded_closure"}[]. Hence each of the three premises gives a
negligible advantage. The corollary is the theorem at the family of the pairs
of `inst lam` and `B lam`, for `inst` in the class: the cost reads the adversary
family only, and the adversary family keeps its budgets at every family of
instances of the class.
:::

:::theorem "mucmz_anonymous_poly" (lean := "KVAC.Schemes.MicroCMZ.mem_support_μCMZBaseMACSyntax_setup, KVAC.Schemes.MicroCMZ.instAtOfAnon, KVAC.Schemes.MicroCMZ.anonInstance_cache_eq_empty, KVAC.Schemes.MicroCMZ.diagAdv, KVAC.Schemes.MicroCMZ.anonInstance_adv_eq_anonGame, KVAC.Schemes.MicroCMZ.μCMZ_anonymous_slice, KVAC.Schemes.MicroCMZ.μCMZ_anonymous_slice_of_negligible, KVAC.Schemes.MicroCMZ.μCMZ_anonymousPoly_of_slices") (parent := "cmz_anonymity") (tags := "milestone")
`AnonymousPoly` of {uses "kvac_anonymity"}[] for μCMZ, for one syntax fixed
across the security parameter: the carriers, the hash specification, the
generator and the proof systems do not depend on it, and the simulators and the
extractor do not either. That the simulators and the extractor do not, and
that only the families playing one pair at every security parameter are
translated, are choices of this statement, not requirements of
`AnonymousPoly`: the methods of a framework issuer, distinguisher or simulator
take the security parameter, so one record can play the member of a family at
each security parameter, with the advantage of that member. A framework
instance of μCMZ is an instance of
{uses "mucmz_anonymity_families"}[]: setup and key generation of
{uses "mucmz_base_mac"}[] make no oracle query, so the table is empty, the crs
is nonzero and the keys are in the support of key generation. At every
security parameter the framework advantage of a pair of issuer and
distinguisher is the advantage, in the game of the families, of the family
that plays the pair at every security parameter. Hence the hypotheses of
{uses "mucmz_anonymity_asymptotic"}[] at the constant families, with every
family of instances, give the inner part of `AnonymousPoly` at an attribute
count `n`, under coverage: every pair that the predicate `isPPT` admits gives a
family whose supplied cost is polynomially bounded and that keeps its budgets
at every instance. Coverage is assumed; no machine model relates `isPPT` to the
supplied cost. From this part at every polynomially bounded `n`, μCMZ is
`AnonymousPoly` for `isPPT`. A family of groups whose order grows with the
security parameter is outside this statement.
:::

:::proof "mucmz_anonymous_poly"
The translation of instances keeps the crs, the keys, the attribute vector and
the predicate, and replaces the recorded table by the empty one, which it is.
The two advantages are then the same expression. Coverage puts the family of
each admitted pair in the class of the asymptotic theorem, which makes its
advantage negligible at every family of instances. The message space of μCMZ is
nonempty, the last conjunct of `AnonymousPoly`.
:::

# Extractability (Section 5.5)

:::group "cmz_extract"
μCMZ extractability
:::

*Theorem 5.2.* μCMZ is extractable (in the sense of *Framework*
extractability) in the algebraic group model. The proof uses
straight-line extraction from the *Proof systems* chapter plus Theorem
5.1.

*TODO (Section 5.5).* State and prove Theorem 5.2. The two key
ingredients are AGM straight-line extraction and the MAC unforgeability
result of Theorem 5.1.

:::theorem "mucmz_extractable_kvac" (parent := "cmz_extract") (tags := "paper, O24 Thm 5.2") (effort := "medium") (priority := "medium")
*O24 Theorem 5.2.* If ZKP proves the relation `R ⊇ R_cmz`
({uses "zk_arguments"}[]), then μCMZ ({uses "mucmz_construction"}[]) is an extractable
keyed-verification credential in the sense of {uses "kvac_extractability"}[].
:::

:::proof "mucmz_extractable_kvac"
Combines anonymity {uses "mucmz_anonymity"}[] and extractability
{uses "mucmz_extractability"}[].
:::

:::definition "mucmz_proof_systems_sampled_crs" (lean := "KVAC.Schemes.MicroCMZ.riuNIZKPSampled, KVAC.Schemes.MicroCMZ.risNIZKPSampled, KVAC.Schemes.MicroCMZ.rpNIZKPSampled, KVAC.Schemes.MicroCMZ.riuDecRelSampled, KVAC.Schemes.MicroCMZ.risDecRelSampled, KVAC.Schemes.MicroCMZ.rpDecRelSampled") (parent := "cmz_extract") (tags := "milestone")
The proof system parameters `ZKP_cmz.iu`, `ZKP_cmz.is` and `ZKP_cmz.p` of {uses "mucmz_construction"}[] read as proof systems of {uses "zk_arguments"}[] for the
relations {uses "riu_relation"}[], {uses "ris_relation"}[] and {uses "rp_relation"}[], with the crs sampled as the credential's setup samples it,
through {uses "mucmz_proof_system_parameters"}[], and their relations decidable.
Definition 4.5 samples the crs inside the game, so every advantage of the
Theorem 5.10 bound uses the same distribution of the crs. The views of {bpref "mucmz_proof_systems_fixed_crs"}[] fix it for the pointwise Definition 4.4.
:::

:::definition "mucmz_extractors_simulator" (lean := "KVAC.Schemes.MicroCMZ.RiuExtractor, KVAC.Schemes.MicroCMZ.RpExtractor, KVAC.Schemes.MicroCMZ.RisSimulator") (parent := "cmz_extract") (tags := "milestone")
The trace extractors of `ZKP_cmz.iu` and `ZKP_cmz.p`, functions of the crs, the
statement, the proof and the random-oracle table, and the zero-knowledge
simulator of `ZKP_cmz.is`, the three objects from which the proof of O24
Theorem 5.10 (§5.5, pp. 42 to 43) builds its extractor and its reduction.
:::

:::definition "mucmz_candidate_z" (lean := "KVAC.Schemes.MicroCMZ.ZCandidates, KVAC.Schemes.MicroCMZ.ZCandidatesSound") (parent := "cmz_extract") (tags := "milestone")
The candidate `Z` of O24 §5.5 (p. 42). The server recomputes `Z = (x₀ + xᵣ)•U' +
Σᵢ xᵢ•Cᵢ − C_V` from the secret key, which the reduction to unforgeability does
not hold, so the paper assumes "that the proof itself can provide a candidate
instance `Z`". The candidates are a list read from the crs, the statement of {uses "rp_relation"}[] without `Z`, the proof `π_p` and the random-oracle table. The
assumption is that `Z` is in the list whenever `π_p` verifies on it from that
table with no fresh query. A run with a fresh query samples the challenge, and
no function of the table returns the `Z` of each accepting run. A proof whose
`Z` the list misses is accepted with probability at most 1/p per `Present`
query once `0` is a candidate, a term the printed bound (p. 42) lacks and the
Theorem 5.10 statement has to account for. The instance fact for the
Fiat–Shamir Σ-protocols belongs to issue #3 and needs the query log, since the
table enumerates no queries.
:::

:::definition "mucmz_single_user_adversary" (lean := "KVAC.Schemes.MicroCMZ.SUEXTQuery, KVAC.Schemes.MicroCMZ.SUEXTOracleSpec, KVAC.Schemes.MicroCMZ.SUEXTAdvSpec, KVAC.Schemes.MicroCMZ.SUEXTAdversary, KVAC.Schemes.MicroCMZ.suQueryImpl, KVAC.Schemes.MicroCMZ.SUEXTAdversary.toEXTAdversary") (parent := "cmz_extract") (tags := "milestone")
An adversary of {uses "extractability_game"}[] in the single-user setting.
It queries `Issue`, `Present` and the random oracle only, and is embedded in
the full game of Figure 8 by `SUEXTAdversary.toEXTAdversary`, since §4.4
(p. 32) says "when proving our keyed-verification credential systems, we do
not consider the multi-user setting" and the reduction of Theorem 5.10
(p. 43) handles `Issue` and `Present` queries only. The full game admits a
win by a malleable proof of an honest presentation, whose attributes lie
outside `Qrs`. The multi-user extension is step 8 of item 13 of
`docs/MICROCMZ_REMAINING.md`.
:::

:::definition "mucmz_ufcmva_help_game" (lean := "KVAC.Schemes.MicroCMZ.UFHelpQuery, KVAC.Schemes.MicroCMZ.UFHelpOracleSpec, KVAC.Schemes.MicroCMZ.ufHelpOracleImpl, KVAC.Schemes.MicroCMZ.UFHelpAdversary, KVAC.Schemes.MicroCMZ.UF_CMVAHelpGame, KVAC.Schemes.MicroCMZ.UF_CMVAHelpAdv, KVAC.Schemes.MicroCMZ.ufQueryToHelp, KVAC.Schemes.MicroCMZ.ufAdversaryToHelp") (parent := "cmz_extract") (tags := "milestone")
The UF-CMVA game of {uses "ufcmva_game"}[] for the base MAC of
{uses "mucmz_construction"}[], with the oracle `Help(A₀, A⃗, Z)` of §5.2
(p. 35), which answers whether `Z = (x₀ + xᵣ)•A₀ + Σᵢ xᵢ•Aᵢ`. The challenger
holds the key and answers `Help` by evaluating the equation, and no query
carries a representation. The paper proves Theorem 5.1
({bpref "mucmz_mac_security"}[]), in the algebraic group model, for this game:
"the scheme is unforgeable even if the adversary is given one additional oracle
Help". The proof of Theorem 5.10 (p. 43) uses the answer of `Help` for its
candidate `Z`. The paper ties `Help` to no model. The AGM game of
{bpref "agm_model"}[] is the device of the proof of Lemma 5.4, where the
reduction answers `Help` from the representations of an algebraic adversary.
`Help` reads the key `(x₀, xᵣ, x⃗)`, so the game is specific to μCMZ. An
adversary of the generic game is an adversary of this game that never queries
`Help`, `ufAdversaryToHelp`, with the same advantage.
:::

:::theorem "mucmz_ufcmva_help_of_plain" (lean := "KVAC.Schemes.MicroCMZ.UF_CMVAHelpAdv_ufAdversaryToHelp") (parent := "cmz_extract") (tags := "milestone")
The embedding `ufAdversaryToHelp` of {uses "mucmz_ufcmva_help_game"}[]
preserves the advantage. An adversary of {uses "ufcmva_game"}[] at μCMZ has
the same advantage in the game with `Help`, so a bound on the game with
`Help` over all adversaries covers the plain game of Figure 5.
:::

:::proof "mucmz_ufcmva_help_of_plain"
Setup and key generation are shared by the two games. The oracles of the game
with `Help`, composed with the query translation `ufQueryToHelp`, are the
oracles of the plain game query by query, so the two runs of the adversary
are one computation and the win bits agree.
:::

:::theorem "mucmz_extractability" (parent := "cmz_extract") (tags := "paper, O24 Thm 5.10") (effort := "large") (priority := "medium")
*O24 Theorem 5.10.* If ZKP proves `R ⊇ R_cmz` ({uses "zk_arguments"}[]), then
μCMZ is extractable ({uses "kvac_extractability"}[]) for the supported attribute
family. The formal statement, `μCMZ_extractability` of the Theorem 5.10 PR, is
over the proof systems at the sampled crs {uses "mucmz_proof_systems_sampled_crs"}[]
and a candidate `Z` {uses "mucmz_candidate_z"}[], and it restricts the
adversary to the single-user setting {uses "mucmz_single_user_adversary"}[],
where the printed theorem quantifies over the full game of Figure 8.
:::

:::proof "mucmz_extractability"
The paper's proof (p. 43) builds the credential extractors from the extractors
of {uses "mucmz_extractors_simulator"}[] and its reduction simulates `π_is` with
the simulator of the same node. The reduction plays the UF-CMVA game with Help
{uses "mucmz_ufcmva_help_game"}[], whose bound is {uses "mucmz_mac_security"}[],
and Help checks the candidate instance `Z`.
:::

# One-more unforgeability (Section 5.6)

:::group "cmz_omuf"
μCMZ one-more unforgeability
:::

*Theorem 5.3.* The anonymous-token variant `μCMZ_AT` is anonymous and
one-more unforgeable, the latter in the algebraic group model under DL
and 2-DL. `μCMZ_AT` is the variant of μCMZ with the issuance-proof part
of Figure 9 removed, keeping all `n` attributes and yielding the
anonymous-token variant of the scheme.

The scheme itself is merged as the core with *both* issuance proofs
removed — the printed figure boxes only the user proof `π_iu`, but the
Theorem 5.11 proof analyzes the scheme without the server proof `π_is`
as well; see the deviation note in the node below. The unforgeability
analysis on top of it is open.

The AGM OMUF game over the core has two parts.
The oracle is {bpref "agm_omuf_oracle"}[]; the algebraic
adversary, the winning condition, the experiment and its advantage are
{bpref "agm_omuf_game"}[]. An algebraic adversary enters the plain game of
Figure 6 by forgetting its representations, with the same advantage
({bpref "agm_omuf_forget_transfer"}[]).

Theorem 5.11 is stated, `sorry`d, at `n = 1` as
{bpref "mucmz_at_agm_omuf_n1"}[] and for every `n` as
{bpref "mucmz_at_agm_omuf"}[], against named reductions whose bodies
arrive with the proofs. The Claims 5.12 to 5.14 of the `n = 1` proof are
stated the same way, a discrete-log reduction each for Claims 5.12 and 5.13
and the theorem's 2-DL reduction for Claim 5.14, as {bpref "omuf_case_i"}[],
{bpref "omuf_case_ii"}[] and {bpref "omuf_case_iii"}[].

The commitment polynomials of Equations 17 and 18 are
{bpref "omuf_commitment_polynomials"}[], the forgery polynomial of
Equation 22 with the case split of the proof is
{bpref "omuf_forgery_polynomial"}[], the game trace is
{bpref "omuf_transcript"}[], and the polynomials and case events read off
it are {bpref "omuf_case_events"}[]. The coefficient reading of Equations 20
and 21 is {bpref "omuf_forgery_coefficients"}[], and the pigeonhole step, the
server consistency of a run, the evaluation bridge and the case cover of the
proof at `n = 1` are {bpref "omuf_pigeonhole"}[],
{bpref "omuf_server_consistency"}[], {bpref "omuf_evaluation_bridge"}[] and
{bpref "omuf_case_cover"}[].

*TODO (Section 5.6).* The Theorem 5.3 one-more unforgeability clause,
then the proofs of the Claims and of Theorem 5.11.

:::definition "mucmz_at_core" (lean := "KVAC.Schemes.MicroCMZ.atIssueUsr₁, KVAC.Schemes.MicroCMZ.atIssueSrv, KVAC.Schemes.MicroCMZ.atIssueUsr₂, KVAC.Schemes.MicroCMZ.μCMZATCoreSyntax, KVAC.Schemes.MicroCMZ.μCMZATCore_correct, KVAC.Schemes.MicroCMZ.μCMZATCore") (parent := "cmz_omuf") (tags := "milestone")
The `μCMZ_AT` *core* scheme: Figure 9's anonymous-token variant with
both issuance proofs removed, instantiating the anonymous-token syntax
{uses "anonymous_tokens"}[] and sharing setup, key generation, and
verification with the base MAC {uses "mucmz_base_mac"}[] definitionally,
and reading the key generation support of {uses "mucmz_keygen_support"}[]
in its correctness proof.
Blind issuance is the Pedersen commitment `C' = Σᵢ mᵢ·Xᵢ + s·G₀`, the
unconditional server response `(U', V') = (u·G₀, x₀·U' + u·(C' + Xᵣ))`,
and the checked unblinding `σ = (r·U', r·(V' − s·U'))`; correctness is
proved support-based over a nonzero generator. Both issuance nonces are
drawn from the nonzero scalars where the printed figure samples
`ℤ_p` — `u` conditioned for probability-one correctness (the base MAC's
nonzero-`U` convention), `r` corrected per §5.1's `r ≠ 0` rerandomization
requirement — and the bundle certifies syntax and correctness only.
Deviation from the printed figure's boxes: O24 marks only the user proof
`π_iu` as removable, but the Theorem 5.11 proof answers its Sign queries
with the bare `(U', V')` and carries no zero-knowledge term, so the
scheme it analyzes drops the server proof `π_is` too — this core removes
both and says so in its name. The cost of dropping `π_is` is the
anonymity clause of Theorem 5.3: the anonymity simulator extracts from
`π_is` and the bound carries its knowledge-soundness term, so that clause
is stated only for the `π_is`-carrying variant, while the core is the
scheme over which Theorem 5.11 is stated. The `π_is`-carrying variant is
{bpref "mucmz_at_pi_is"}[]; a zero-knowledge lifting lemma relating the two
follows once the upstream erratum is settled, and the printed Theorem 5.3
node {bpref "mucmz_at_omuf"}[] stays unanchored meanwhile.
:::

:::definition "mucmz_at_pi_is" (lean := "KVAC.Schemes.MicroCMZ.atIssueSrvPiIs, KVAC.Schemes.MicroCMZ.atIssueUsr₁PiIs, KVAC.Schemes.MicroCMZ.μCMZATSyntax") (parent := "cmz_omuf") (tags := "milestone")
The anonymous-token variant `μCMZ_AT` of O24 Figure 9, the user proof `π_iu`
removed and the issuer's proof `π_is` kept, at the oracle carrier of
{bpref "omuf_game_ro"}[] with the proof system for `R_cmz.is` a parameter
({uses "mucmz_proof_system_parameters"}[]). Setup, key generation and the
user's second move come from the credential {uses "mucmz_construction"}[], the
user's first move is that of the core {uses "mucmz_at_core"}[] lifted to the
oracle carrier, verification is that of the base MAC {uses "mucmz_base_mac"}[],
and the server is the credential's server without the `π_iu` check.
:::

:::theorem "mucmz_at_pi_is_correctness" (lean := "KVAC.Schemes.MicroCMZ.μCMZAT_correctRO") (parent := "cmz_omuf") (tags := "milestone")
The variant {uses "mucmz_at_pi_is"}[] satisfies the oracle-carrier
correctness {uses "at_correctness_ro"}[]. The hypotheses are a nonzero
generator and the perfect completeness of `π_is` for {uses "ris_relation"}[]
with the crs setup `H ←$ G×`, stated by `ProofSystemFor.CompleteRO` of
{uses "mucmz_correctness"}[].
:::

:::proof "mucmz_at_pi_is_correctness"
As for the issuance half of {uses "mucmz_correctness"}[]: the completeness of
`π_is` discharges its verification, the nonzero `u` and generator pass the
check `U' ≠ 0`, and the unblinding algebra `V' − s·U' = (x₀ + xᵣ + Σᵢ xᵢmᵢ)·U'`
gives the MAC equation of {uses "mucmz_base_mac"}[].
:::

:::definition "agm_omuf_oracle" (lean := "KVAC.Schemes.MicroCMZ.AGMOMUFQuery, KVAC.Schemes.MicroCMZ.AGMOMUFOracleSpec, KVAC.Schemes.MicroCMZ.AGMOMUFLog, KVAC.Schemes.MicroCMZ.AGMOMUFLog.tags, KVAC.Schemes.MicroCMZ.AGMOMUFLog.tags_nil, KVAC.Schemes.MicroCMZ.AGMOMUFLog.tags_append_some, KVAC.Schemes.MicroCMZ.AGMOMUFLog.tags_append_none, KVAC.Schemes.MicroCMZ.AGMOMUFLog.tags_length_le, KVAC.Schemes.MicroCMZ.AGMRepr.normalize, KVAC.Schemes.MicroCMZ.AGMRepr.normalize_uv_length, KVAC.Schemes.MicroCMZ.AGMRepr.eval_normalize, KVAC.Schemes.MicroCMZ.AGMRepr.eval_append_of_length_eq, KVAC.Schemes.MicroCMZ.agmOMUFOracleImpl") (parent := "cmz_omuf") (tags := "milestone")
The Sign and Verify oracles of the algebraic-group-model
one-more unforgeability game for the core scheme {uses "mucmz_at_core"}[]
(O24 §5.6), the oracle side of the game of Figure 6
({uses "omuf_game"}[]) specialised to algebraic adversaries. Every
submitted group element is given by a representation of the MAC game's type
({uses "agm_model"}[]) over the fixed basis and the blinded pairs issued so
far, and the oracles evaluate it: Sign answers the evaluated commitment
through the core's server, and Verify runs the core's verification on the
evaluated token. Every Sign query is logged with its commitment, its
representation and the server's answer, so the log length is Figure 6's
counter while the issued pairs extend the representation basis. The log
keeps each representation for the Theorem 5.11 reduction, normalized to
exactly one pair coefficient per pair issued so far. Normalization does not
change the commitment a representation names, and a normalized
representation names the same element against every later transcript, the
final one included, so the proof reads the finished log against one list of
pairs (Equations 17 and 18). The MAC track's evaluation bridge does not
carry over, since a blind-issuance answer is not a MAC code on a known
message; see `DESIGN_ALTERNATIVES.md`. The carrier is `ProbComp`, the core
never calling a hash.
:::

:::definition "agm_omuf_game" (lean := "KVAC.Schemes.MicroCMZ.AGMOMUFQuery.isSign, KVAC.Schemes.MicroCMZ.AGMOMUFQuery.instDecidablePredIsSign, KVAC.Schemes.MicroCMZ.AGMOMUFForgery, KVAC.Schemes.MicroCMZ.AGMOMUFForgery.plain, KVAC.Schemes.MicroCMZ.AGMOMUFAdversary, KVAC.Schemes.MicroCMZ.AGMOMUFWins, KVAC.Schemes.MicroCMZ.AGM_OMUFGame, KVAC.Schemes.MicroCMZ.AGM_OMUFAdv") (parent := "cmz_omuf") (tags := "milestone")
The AGM one-more unforgeability game over the oracle
{uses "agm_omuf_oracle"}[]: the algebraic adversary, with a private coin
oracle beside the Sign and Verify oracles, returning a list of
forgeries, each an attribute vector with one representation per token
component (O24 Equation 19); the winning condition, namely the plain
Figure 6 condition of {uses "omuf_game"}[] at `q` = the number of Sign
queries made, on the tokens the representations name over the final
transcript; the experiment as a `ProbComp Bool` with setup and key
generation delegated to {uses "mucmz_at_core"}[]; its advantage; and the
decidable Sign predicate the static query-budget hypotheses of
Theorem 5.11 count. The proof singles out an unsupported forgery by
pigeonhole.
:::

:::theorem "agm_omuf_forget_transfer" (lean := "KVAC.Schemes.MicroCMZ.agmOMUFQueryToPlain, KVAC.Schemes.MicroCMZ.AGMOMUFAdversary.forget, KVAC.Schemes.MicroCMZ.OMUFAdv_forget") (parent := "cmz_omuf") (tags := "milestone")
The forgetful map turns an algebraic adversary of {uses "agm_omuf_game"}[]
into an adversary of the plain one-more unforgeability game of
{uses "omuf_game"}[] over the core scheme {uses "mucmz_at_core"}[]. At the
algebraic adversary's number of attributes, it keeps the pairs the server
issues and submits the elements that the algebraic adversary's
representations evaluate to, and its advantage in the plain game equals the
advantage of the algebraic adversary in the AGM game, with no condition on the
adversary. At any other number of attributes, it outputs no forgery.
:::

:::proof "agm_omuf_forget_transfer"
Induction on the adversary's program. The pairs the forgetful adversary keeps
are those the AGM game's log records as issued, so both games answer each
query on the same elements, and the plain game counts one request per Sign
query as the AGM log does, so the two winning conditions read the same count
and the same tokens.
:::

:::theorem "mucmz_at_omuf" (parent := "cmz_omuf") (tags := "paper, O24 Thm 5.3") (effort := "large") (priority := "low")
*O24 Theorem 5.3.* If ZKP proves `R ⊇ R_cmz.p ∪ R_cmz.is`
({uses "zk_arguments"}[]), the variant `μCMZ_AT` {uses "mucmz_at_pi_is"}[] is an
anonymous token ({uses "anonymous_tokens"}[]) with both an anonymity
advantage and, in the algebraic group model, a one-more unforgeability
advantage in the game of {uses "omuf_game_ro"}[].
:::

:::proof "mucmz_at_omuf"
Reduces to the AGM one-more unforgeability bound {uses "mucmz_at_agm_omuf"}[].
:::

:::theorem "mucmz_at_agm_omuf" (lean := "KVAC.Schemes.MicroCMZ.omufBound, KVAC.Schemes.MicroCMZ.omufToN1, KVAC.Schemes.MicroCMZ.omufGapDlOracleImpl, KVAC.Schemes.MicroCMZ.collidingForgeries, KVAC.Schemes.MicroCMZ.omufGapDLReduction, KVAC.Schemes.MicroCMZ.agm_omuf_le, KVAC.Schemes.MicroCMZ.microCMZAT_omuf_le") (parent := "cmz_omuf") (tags := "paper, O24 Thm 5.11")
*O24 Theorem 5.11.* In the algebraic group model, `μCMZ_AT` is a
one-more unforgeable anonymous token ({uses "omuf_game"}[]) for `n`
attributes. Stated for every `n > 0` over the merged core scheme
{uses "mucmz_at_core"}[] as `agm_omuf_le` in the AGM game
{uses "agm_omuf_game"}[] and as `microCMZAT_omuf_le` in the plain game for
the forgetful adversary `A.forget gen`, with the printed bound
`(q + 6)/p + (q + 1)·Adv^dl + 3·Adv^2-dl + Adv^gapdl` behind the named
definition `omufBound` ({uses "hardness_assumptions"}[]). The discrete-log
and 2-DL advantages are those of the `n = 1` reductions run on the
transformed adversary `omufToN1`, the gap-DL advantage that of the
collision-case reduction `omufGapDLReduction` (built: it embeds the challenge
as `Xᵢ = aaᵢ•g + bbᵢ•X`, answers Verify with one DDH query and extracts `x` from
two forgeries with equal attribute combination), while `omufToN1` is built (it samples the
collapse scalars, translates the adversary's queries and collapses its forgeries,
{bpref "omuf_attribute_collapse"}[]) and the proof that the bound for the
transformed adversary gives the bound for the original remains. *Note.* The constants are the paper's
and provisional: the core's nonzero issuance nonces condition the paper's
`ℤ_p` samplers away from their zero cases, so they transfer only up to
per-query `1/p` differences, and the proof of Theorem 5.11 decides
the stated bound, with an errata item on any change. The crs `H` is drawn by
`setup` from the nonzero elements of the group (`uniformNonzero`, the first
action of #149; it was previously drawn uniformly from the group), and the
statement bounds the game with `H ←$ 𝔾×`, a change estimated at
`(q + 3)/(p(p − 1))` at proof level and bounded by `1/p` by the black-box
transfer. The bound proved carries the degenerate probabilities of the `n = 1` Claims at the
transformed adversary, `omufDegenerateProbAll`
({uses "omuf_extraction_obligation"}[]), as an extra term.
:::

:::proof "mucmz_at_agm_omuf"
The case `n = 1` is {uses "mucmz_at_agm_omuf_n1"}[]. For `n > 1` the paper
splits the winning event by whether the forgeries' attribute combinations
`Σᵢ mᵢ·Xᵢ` are pairwise distinct, reducing the distinct case to the `n = 1`
bound and the colliding case to discrete log by an argument in the style
of Lemma 5.5 ({uses "attribute_lifting"}[]), which adds `2/p + Adv^gapdl` to Equation 23.
The bound in the plain game follows, since forgetting the representations
preserves the advantage ({uses "agm_omuf_forget_transfer"}[]).
:::

:::theorem "mucmz_at_agm_omuf_n1" (lean := "KVAC.Schemes.MicroCMZ.omufBoundN1, KVAC.Schemes.MicroCMZ.omufDLReduction, KVAC.Schemes.MicroCMZ.omufTwoDLReduction, KVAC.Schemes.MicroCMZ.dlogMix, KVAC.Schemes.MicroCMZ.dlogAdv_dlogMix, KVAC.Schemes.MicroCMZ.omufBoundN1_eq_of_mix, KVAC.Schemes.MicroCMZ.AGM_OMUFAdv_eq_probEvent_wins, KVAC.Schemes.MicroCMZ.AGM_OMUFAdv_le_cases, KVAC.Schemes.MicroCMZ.agm_omuf_le_n1") (parent := "cmz_omuf") (tags := "milestone")
Theorem 5.11 at `n = 1`, the case the paper proves directly. For every
algebraic adversary against the core {uses "mucmz_at_core"}[] in the
AGM game {uses "agm_omuf_game"}[] whose program makes at
most `q` Sign queries for every crs and public parameters, a static
hypothesis on the adversary, the advantage is at most Equation 23's
`(q + 4)/p + (q + 1)·Adv^dl + 3·Adv^2-dl` ({uses "hardness_assumptions"}[]),
the two advantages being those of the named reductions `omufDLReduction`
and `omufTwoDLReduction` built from the adversary. `omufDLReduction` is built,
the mixture of the two Claim reductions that extract a discrete logarithm, so that
`(q + 1)·Adv(mixture) = q·Adv(B_U) + Adv(B_η)`; the Claim reductions `omufDLReductionU` and
`omufDLReductionEta` are declared with `sorry` bodies until the proofs build them.
`omufTwoDLReduction` is built too, the uniform mixture of the three cases of the 2-DL reduction
({uses "omuf_two_dl_reduction"}[]). Claim 5.14 is proved. The theorem and Claims 5.12 and 5.13 are
stated and `sorry`d, and the reductions are named and built, not quantified over, since at
fixed parameters an existential quantification over unrestricted
reduction adversaries is vacuous and a bound below one on every
discrete-log adversary is false. The printed constants are provisional until the proofs
of Claims 5.12 to 5.14 decide them, with an errata item on any change, and the bound
sits behind the named definition `omufBoundN1` so the statement survives
such a change. *The bound proved is not Equation 23 alone*: it carries the degenerate probabilities of the
three Claims' extractions, summed as `omufDegenerateProbAll`
({uses "omuf_extraction_obligation"}[]), as an extra term, which the paper does not mention (it writes
"non-zero with high probability", p. 46, and "can be found with high probability", p. 47) and
which is not `0` for some adversaries (issue #251).
:::

:::proof "mucmz_at_agm_omuf_n1"
At the actual number of Sign queries, at most `q`, a win presents one
forgery more than there were Sign queries, hence more than the issued
pairs, so by pigeonhole one forgery is not the unblinding of any pair. Its
polynomial of Equation 22, {uses "omuf_forgery_polynomial"}[], read off
the run by {uses "omuf_case_events"}[], then has a nonzero monomial in one
of three variable groups, `u⃗`, `η`, or `x₀, xᵣ, x₁`
({uses "omuf_case_cover"}[]), and the three cases are bounded by {uses "omuf_case_i"}[], {uses "omuf_case_ii"}[], and
{uses "omuf_case_iii"}[]. The advantage is the trace probability of the win, which the
three events cover, so it is at most the sum of their probabilities by a union bound; the
Claims' constants add up to Equation 23 once the discrete-log advantage is the
mixture's.
:::

:::definition "omuf_commitment_polynomials" (lean := "KVAC.Schemes.MicroCMZ.AGMPoly.ReprCoeffs.toPolyAt, KVAC.Schemes.MicroCMZ.AGMPoly.ReprCoeffs.eval_toPolyAt, KVAC.Schemes.MicroCMZ.AGMPoly.omufCommitPolys, KVAC.Schemes.MicroCMZ.AGMPoly.omufCommitPolys_nil, KVAC.Schemes.MicroCMZ.AGMPoly.omufCommitPolys_append_singleton, KVAC.Schemes.MicroCMZ.AGMPoly.omufCommitPolys_length, KVAC.Schemes.MicroCMZ.AGMPoly.omufCommitPolys_getElem") (parent := "cmz_omuf") (tags := "milestone")
The commitment polynomials of O24 Equations 17 and 18 for the Theorem 5.11
proof at `n = 1`, over the ring of {uses "agm_verification_polynomial"}[]:
the exponent of a representation given the commitment polynomials
(Equation 17 in the exponent, the counterpart for the OMUF game of the MAC
layer's `toPoly`,
with `c_k` in place of `m_k·x₁` because a blind-issuance answer is
`u_k·(x₀ + xᵣ + c_k)`), with its evaluation at a point in closed form, and
the commitment polynomials `c_1, …, c_r` by a fold in issuance order, each
given the earlier polynomials as arguments (Equation 18), with its length and
one-step unrolling, and the `k`-th polynomial itself: `toPolyAt` of the `k`-th
representation with the earlier polynomials in the slots below `k` and `0` from
slot `k` on.
The arity `r` is the number of issued pairs, since a refused query gets no
variable. The game-level evaluation bridge, that at the discrete-log point of
a run `c_k` evaluates to the logarithm of the `k`-th issued commitment, is
{bpref "omuf_evaluation_bridge"}[].
:::

:::definition "omuf_forgery_polynomial" (lean := "KVAC.Schemes.MicroCMZ.AGMPoly.omufForgeryPoly, KVAC.Schemes.MicroCMZ.AGMPoly.HasUMonomial, KVAC.Schemes.MicroCMZ.AGMPoly.HasEtaMonomial, KVAC.Schemes.MicroCMZ.AGMPoly.HasXMonomial, KVAC.Schemes.MicroCMZ.AGMPoly.cases_of_mem_vars") (parent := "cmz_omuf") (tags := "milestone")
The forgery polynomial `φ` of O24 Equation 22 for the Theorem 5.11 proof at
`n = 1`, `toPolyAt α · (x₀ + xᵣ + m*·x₁) − toPolyAt β` for a forgery with
representations `α` of `U*` and `β` of `V*` over the commitment polynomials
of {uses "omuf_commitment_polynomials"}[], and the three variable groups of
the proof's case split, items (i) to (iii) of p. 45: a nonzero monomial in
some `u_j`, in `η`, or in `x₀`, `xᵣ` or `x₁`, as membership in Mathlib's
`vars`, with the lemma that a variable of `φ` falls in one of the three
groups. That the `φ` of the forgery the pigeonhole step selects is nonzero
and vanishes at the discrete-log point, hence has a variable, is
{bpref "omuf_pigeonhole"}[] and {bpref "omuf_case_cover"}[].
:::

:::theorem "omuf_forgery_coefficients" (lean := "KVAC.Schemes.MicroCMZ.AGMPoly.ReprCoeffs.uFree, KVAC.Schemes.MicroCMZ.AGMPoly.ev0, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_u, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_eta, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_x₀, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_xᵣ, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_x₁, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_toPolyAt, KVAC.Schemes.MicroCMZ.AGMPoly.pderiv_u_eta, KVAC.Schemes.MicroCMZ.AGMPoly.pderiv_u_x₀, KVAC.Schemes.MicroCMZ.AGMPoly.pderiv_u_xᵣ, KVAC.Schemes.MicroCMZ.AGMPoly.pderiv_u_x₁, KVAC.Schemes.MicroCMZ.AGMPoly.pderiv_u_u, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_pderiv_u_toPolyAt, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_keyPoly, KVAC.Schemes.MicroCMZ.AGMPoly.pderiv_u_keyPoly, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_forgeryPoly, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_pderiv_u_forgeryPoly, KVAC.Schemes.MicroCMZ.AGMPoly.ev0_omufCommitPolys_getElem, KVAC.Schemes.MicroCMZ.AGMPoly.spec_keyPoly', KVAC.Schemes.MicroCMZ.AGMPoly.spec_C, KVAC.Schemes.MicroCMZ.AGMPoly.spec_x₀, KVAC.Schemes.MicroCMZ.AGMPoly.spec_xᵣ, KVAC.Schemes.MicroCMZ.AGMPoly.spec_toPolyAt_uZero, KVAC.Schemes.MicroCMZ.AGMPoly.spec_uFree, KVAC.Schemes.MicroCMZ.AGMPoly.forgeryPoly_eq_zero_coeffs") (parent := "cmz_omuf") (tags := "milestone")
The coefficient reading of O24 Equations 20 and 21 for the Theorem 5.11 proof
at `n = 1`: if the forgery polynomial of {uses "omuf_forgery_polynomial"}[]
vanishes in the ring, and the `u`-free parts of the commitment polynomials of
{uses "omuf_commitment_polynomials"}[] are those of the issued representations,
then the representation `α` of `U*` has no coefficient outside the tag slots,
no `V` coefficient, and each nonzero `U` coefficient `α.cu j` sits at a slot
whose representation has `x₁` coefficient `m*`. With it, the `u`-free part of
the `j`-th commitment polynomial is that of the `j`-th representation,
whatever the earlier polynomials, and the supporting lemmas on the `u`-free
and `u_j`-linear parts and the univariate specializations. The pigeonhole step
that selects the forgery is {bpref "omuf_pigeonhole"}[]; the degree bounds are
the proof phase's.
:::

:::proof "omuf_forgery_coefficients"
Setting every `u_k` to `0` leaves a polynomial identity in `η, x₀, xᵣ, x₁`
alone, since the commitment polynomials enter only multiplied by some `u_k`,
and each tag coefficient is read off at a monomial the other side lacks.
Differentiating in `u_j` first and then setting the `u`s to `0` isolates the
`u_j`-linear part, where the `u`-free part of `c_j` is the representation's
by the commitment-polynomial fold; again one coefficient per monomial gives
the `V` coefficient and the `U` slot condition. The coefficients are read
through univariate specializations, which work over any field.
:::

:::definition "omuf_transcript" (lean := "KVAC.Schemes.MicroCMZ.OMUFTrace, KVAC.Schemes.MicroCMZ.agmOMUFTrace, KVAC.Schemes.MicroCMZ.AGM_OMUFGame_eq_trace") (parent := "cmz_omuf") (tags := "milestone")
The run of {uses "agm_omuf_game"}[] as a record, for the Theorem 5.11 proof
at `n = 1`: the trace holding the key, the crs, the public parameters, the
final transcript and the forgeries with their representations, the run with
the decision left out, and the lemma that the game is the trace followed by
the decision (proved), so that the game's success probability is the trace
probability of the win and bounds on events covering the win bound the
game. The paper's "execution", of which the Claims bound the probability
that an item happens, made an object, on the pattern of the MAC track's
reduction trace.
:::

:::definition "omuf_case_events" (lean := "KVAC.Schemes.MicroCMZ.OMUFTrace.issuedReprs, KVAC.Schemes.MicroCMZ.OMUFTrace.arity, KVAC.Schemes.MicroCMZ.OMUFTrace.issuedRepr, KVAC.Schemes.MicroCMZ.OMUFTrace.issuedCoeffs, KVAC.Schemes.MicroCMZ.OMUFTrace.issuedReprs_length, KVAC.Schemes.MicroCMZ.OMUFTrace.commitPolys, KVAC.Schemes.MicroCMZ.OMUFTrace.commitPolys_length, KVAC.Schemes.MicroCMZ.OMUFTrace.cs, KVAC.Schemes.MicroCMZ.OMUFTrace.cs_eq_getElem, KVAC.Schemes.MicroCMZ.OMUFTrace.forgeryPolys, KVAC.Schemes.MicroCMZ.OMUFTrace.Wins, KVAC.Schemes.MicroCMZ.OMUFTrace.CaseU, KVAC.Schemes.MicroCMZ.OMUFTrace.CaseEta, KVAC.Schemes.MicroCMZ.OMUFTrace.CaseX, KVAC.Schemes.MicroCMZ.OMUFTrace.CaseX0, KVAC.Schemes.MicroCMZ.OMUFTrace.CaseXr, KVAC.Schemes.MicroCMZ.OMUFTrace.CaseX1, KVAC.Schemes.MicroCMZ.OMUFTrace.caseX_imp") (parent := "cmz_omuf") (tags := "milestone")
The polynomials of a run and its case events, for the Theorem 5.11 proof
at `n = 1`: the issued representations of a trace of
{uses "omuf_transcript"}[], converted by {uses "agm_eval_bridge"}[] and
aligned with the issued pairs (proved), the commitment polynomials of
{uses "omuf_commitment_polynomials"}[] and the forgery polynomials of
{uses "omuf_forgery_polynomial"}[] read off the trace at the arity of
issued pairs, with the index lemmas showing the defaults are never reached
(proved), and the win and the three case events, items (i) to (iii) of
p. 45, the win conjoined with a forgery polynomial having a nonzero
monomial in the group, the events Claims 5.12 to 5.14 bound. The `j`-th issued
representation and its coefficients over the ring of the run are named
(`issuedRepr`, `issuedCoeffs`), so statements about slot `j` need no index
proofs. The game-level evaluation bridge, that at the discrete-log point of
a run each `c_j` evaluates to the logarithm of the `j`-th issued commitment
and, for a forgery, its `φ` vanishes when the verification equation holds of
the token its representations evaluate to, is
{bpref "omuf_evaluation_bridge"}[], and it needs the invariants of
{bpref "omuf_server_consistency"}[].
:::

:::theorem "omuf_attribute_collapse" (lean := "KVAC.Schemes.MicroCMZ.agmOMUFImpl, KVAC.Schemes.MicroCMZ.agmOMUFImpl_inr, KVAC.Schemes.MicroCMZ.instFintypeAGMOMUFQueryAGMOMUFOracleSpec, KVAC.Schemes.MicroCMZ.instInhabitedAGMOMUFQueryAGMOMUFOracleSpec, KVAC.Schemes.MicroCMZ.instIsUniformSpecAGMOMUFQueryAGMOMUFOracleSpec, KVAC.Schemes.MicroCMZ.omufCollapseImpl, KVAC.Schemes.MicroCMZ.AGMOMUFForgery.collapse, KVAC.Schemes.MicroCMZ.omufToN1_isQueryBoundP, KVAC.Schemes.MicroCMZ.omufWins_collapse, KVAC.Schemes.MicroCMZ.agmOMUFWins_collapse, KVAC.Schemes.MicroCMZ.CollapseCollision, KVAC.Schemes.MicroCMZ.collapse_nodup_or_collision, KVAC.Schemes.MicroCMZ.collapseLog, KVAC.Schemes.MicroCMZ.tags_collapseLog, KVAC.Schemes.MicroCMZ.collapseLog_append, KVAC.Schemes.MicroCMZ.simulateQ_omufCollapseImpl_sign, KVAC.Schemes.MicroCMZ.simulateQ_omufCollapseImpl_verify, KVAC.Schemes.MicroCMZ.collapse_step_sign, KVAC.Schemes.MicroCMZ.collapse_step_verify, KVAC.Schemes.MicroCMZ.collapse_step_coin, KVAC.Schemes.MicroCMZ.collapse_run") (parent := "cmz_omuf") (tags := "milestone")
The attribute collapse of the general-`n` Theorem 5.11 proof in the
AGM game of {uses "agm_omuf_game"}[], the facts about the
transformed adversary `omufToN1` of {bpref "mucmz_at_agm_omuf"}[]. The query
translation sends coin queries through and forwards Sign and Verify with the
collapsed representations and message of {uses "attribute_collapse_dictionary"}[],
and a forgery collapses along the same scalars, with the uniform-sampling
instances of the oracle specification that pushing `simulateQ` through it
needs. The transformed adversary preserves the Sign budget, each Sign query
being forwarded exactly once. A win at the scaled key `xᵢ = rᵢ·x₁` whose
collapsed messages are pairwise distinct collapses to a win at `n = 1`, with the
count, the distinct messages and the verification carried over by
{uses "attribute_collapse_evaluation_bridges"}[], and
either the collapsed messages are pairwise distinct or two forgeries
collide, the collision case being that of the gap-DL reduction. The run-level
coupling: running the collapsed adversary against the AGM oracle of
{uses "agm_omuf_oracle"}[] at a one-attribute key is running the original at the
scaled key, with the log mapped through the collapse, query by query for
coin, Sign and Verify.
:::

:::proof "omuf_attribute_collapse"
For the win, the count, the distinct messages and the verification are
`omufWins_collapse`, the tokens evaluated over the issued pairs, which the
collapse leaves unchanged (`tags_collapseLog`); `agmOMUFWins_collapse` puts the
three together. The Sign and Verify steps are the oracle's two arms unfolded on
both sides: the collapsed representation evaluates to the element the original
does at the scaled parameters (`AGMRepr.eval_collapseRepr`), the issued pairs
are those of the original log (`tags_collapseLog`), and the core's answer does
not depend on the representation. The run-level statement is the
state-projection transport of `OracleComp.map_run_simulateQ_eq_of_query_map_eq`
along `collapseLog`, applied to these steps.
:::

:::theorem "omuf_pigeonhole" (lean := "KVAC.Schemes.MicroCMZ.length_le_of_nodup_of_forall_mem_range, KVAC.Schemes.MicroCMZ.OMUFTrace.ev0_cs, KVAC.Schemes.MicroCMZ.OMUFTrace.msg_mem_of_forgeryPoly_eq_zero, KVAC.Schemes.MicroCMZ.OMUFTrace.exists_forgeryPoly_ne_zero") (parent := "cmz_omuf") (tags := "milestone")
The pigeonhole step of the Theorem 5.11 proof at `n = 1` (p. 45): a winning
run has a forgery whose polynomial of {uses "omuf_forgery_polynomial"}[] is
nonzero. The `u`-free part of the `k`-th commitment polynomial of
{uses "omuf_commitment_polynomials"}[] is that of the `k`-th issued
representation. A forgery with a vanishing polynomial and a nonzero `U` then
has its message at the `x₁` coefficient of some issued representation, by the
coefficient reading of {uses "omuf_forgery_coefficients"}[]. The `q + 1` forged
messages are pairwise distinct while there are at most as many such
coefficients as issued pairs, so not every forgery polynomial vanishes. The
counting is a generic lemma: a duplicate-free list whose entries are values of
a function out of `Fin n` has at most `n` entries.
:::

:::proof "omuf_pigeonhole"
If every forgery polynomial vanished, each forged message would be one of the
at most `r ≤ q` coefficients, since a verifying forgery has `U* ≠ 0`;
the messages are distinct and number `q + 1`, so the counting lemma is
contradicted.
:::

:::theorem "omuf_server_consistency" (lean := "KVAC.Schemes.MicroCMZ.AGMOMUFLog.issued, KVAC.Schemes.MicroCMZ.AGMOMUFLog.tags_eq_map_issued, KVAC.Schemes.MicroCMZ.OMUFTrace.issuedReprs_eq_map_issued, KVAC.Schemes.MicroCMZ.exists_index_of_getElem_filterMap, KVAC.Schemes.MicroCMZ.filterMap_take_eq_take, KVAC.Schemes.MicroCMZ.mem_support_atIssueSrv, KVAC.Schemes.MicroCMZ.AGMOMUFLog.Consistent, KVAC.Schemes.MicroCMZ.AGMOMUFLog.consistent_nil, KVAC.Schemes.MicroCMZ.AGMOMUFLog.consistent_append, KVAC.Schemes.MicroCMZ.agmOMUFImpl_preservesInv, KVAC.Schemes.MicroCMZ.OMUFTrace.ServerConsistent, KVAC.Schemes.MicroCMZ.OMUFTrace.serverConsistent_of_consistent, KVAC.Schemes.MicroCMZ.OMUFTrace.serverConsistent_of_mem_support") (parent := "cmz_omuf") (tags := "milestone")
The invariants of the run of {uses "omuf_transcript"}[] that the evaluation
bridge needs, from membership of the trace in the support of `agmOMUFTrace`.
The server's answer is `(u•g, x₀•(u•g) + u•(C' + xᵣ•g))` for a nonzero `u`.
A log is consistent when every issued entry of {uses "agm_omuf_oracle"}[] has a
representation with one coefficient per pair issued before it, evaluating to its
commitment over those pairs, and carries such an answer, stated at the entry's
own log position so that appending an entry leaves the earlier ones alone. The
AGM oracle preserves it, the
support of the run is consistent (a `simulateQ` induction through the
invariant-preservation theorem of VCV-io, with the public parameters read off
the key generator), and consistency at log positions gives it at issuance
positions, the form the evaluation bridge reads, by a statement about the
index of the `k`-th kept element of a `filterMap`.
:::

:::proof "omuf_server_consistency"
Coin queries and Verify leave the log alone, and Sign appends the commitment its
representation evaluates to, the representation normalized to the pairs issued
so far, and the support of the core's issuance. Positions are converted by
pairing each issued representation with its pair, so that the pairs and the
representations share one index.
:::

:::theorem "omuf_evaluation_bridge" (lean := "KVAC.Schemes.MicroCMZ.OMUFTrace.point, KVAC.Schemes.MicroCMZ.OMUFTrace.eval_eq_smul_eval_toPolyAt, KVAC.Schemes.MicroCMZ.OMUFTrace.tag_eq_of_eval, KVAC.Schemes.MicroCMZ.OMUFTrace.eval_point_cs, KVAC.Schemes.MicroCMZ.OMUFTrace.eval_point_forgeryPoly, KVAC.Schemes.MicroCMZ.OMUFTrace.eval_point_of_wins") (parent := "cmz_omuf") (tags := "milestone")
The game-level evaluation bridge of the Theorem 5.11 proof at `n = 1`, over
the invariants of {uses "omuf_server_consistency"}[]. At the discrete-log point of
a run, `η = log H`, the key, and `u_j` the logarithm of the `j`-th issued
`U'`, the group value of a representation is the evaluation of its polynomial
whenever the tags it reads satisfy `V_j = (x₀ + xᵣ + c_j)·U_j`, the
counterpart for the OMUF game of the evaluation bridge of
{uses "agm_eval_bridge"}[]; the tags do satisfy it, given the value of the
commitment polynomial. The `k`-th commitment polynomial of
{uses "omuf_commitment_polynomials"}[] evaluates to the logarithm of the `k`-th
issued commitment, and the forgery polynomial of {uses "omuf_forgery_polynomial"}[]
of a forgery whose token, the evaluation of its representations, satisfies the
verification equation vanishes.
:::

:::proof "omuf_evaluation_bridge"
The commitment polynomial is read by strong induction on the issuance
position: the fold of Equation 18 gives the earlier polynomials in the slots
below `k` and `0` from `k` on, the latter slots carrying a `0` coefficient since
the issued representations are normalized, and the honest answers turn the
earlier issued pairs into the exponents the polynomial evaluates to. The forgery
polynomial is then the difference of the two representations' values, scaled by
the key.
:::

:::theorem "omuf_case_cover" (lean := "KVAC.Schemes.MicroCMZ.omuf_cover") (parent := "cmz_omuf") (tags := "milestone")
The three cases of the Theorem 5.11 proof at `n = 1` cover a win
({uses "omuf_case_events"}[]): a winning run in the support of the trace has a
forgery polynomial with a nonzero monomial in some `u_j`, in `η`, or in
`x₀`, `xᵣ` or `x₁`. The polynomial of the forgery selected by
{uses "omuf_pigeonhole"}[] is nonzero and, by {uses "omuf_evaluation_bridge"}[],
vanishes at the discrete-log point, so it is not constant and has a variable.
:::

:::proof "omuf_case_cover"
A nonzero polynomial with a root is not a constant, and a polynomial with no
variable is a constant; a variable falls in one of the three groups of
{uses "omuf_forgery_polynomial"}[].
:::

:::definition "omuf_two_dl_reduction" (lean := "KVAC.Schemes.MicroCMZ.twoDLParams, KVAC.Schemes.MicroCMZ.TwoDLState, KVAC.Schemes.MicroCMZ.twoDLXTags, KVAC.Schemes.MicroCMZ.twoDLxEval, KVAC.Schemes.MicroCMZ.twoDLOracleImpl, KVAC.Schemes.MicroCMZ.twoDLImpl, KVAC.Schemes.MicroCMZ.twoDLSubst, KVAC.Schemes.MicroCMZ.twoDLExtract, KVAC.Schemes.MicroCMZ.TwoDLEmbed, KVAC.Schemes.MicroCMZ.TwoDLEmbed.key, KVAC.Schemes.MicroCMZ.twoDLEmbedAt, KVAC.Schemes.MicroCMZ.twoDLSampleEmbed, KVAC.Schemes.MicroCMZ.omufTwoDLReductionAt, KVAC.Schemes.MicroCMZ.uniformMix, KVAC.Schemes.MicroCMZ.twoDLMix, KVAC.Schemes.MicroCMZ.probOutput_uniformMix, KVAC.Schemes.MicroCMZ.qdlogAdv_twoDLMix") (parent := "cmz_omuf") (tags := "milestone")
The 2-DL reduction of {bpref "omuf_case_iii"}[] (O24 p. 47), built from an
algebraic one-more forger and run against the game of {uses "agm_omuf_game"}[]. The paper writes the `x₀`
case and calls `xᵣ` and `x₁` "almost identical"; all three are one construction with a key that is
affine in the challenge in every component, `(a₀ + b₀·x, aᵣ + bᵣ·x, a₁ + b₁·x)`, the case being
which slope is the drawn `b` and which are `0`. It samples the offsets, the slope and `η`, hands the forger `H = η·G`,
`X₀ = a₀·H + b₀·η·X`, `Xᵣ = aᵣ·G + bᵣ·X`, `X₁ = a₁·G + b₁·X`, and answers Sign as the paper prescribes,
`V = a₀·U + b₀·u·X + u·(C + Xᵣ)`, without the key. Verify tests `V = (x₀ + xᵣ + m·x₁)·U` as
`V = (a₀ + aᵣ + m·a₁)·U + (b₀ + bᵣ + m·b₁)·(x·U)`, the multiple `x·U` being computed from the
representation of `U`: each basis element has a known multiple by `x`, the quadratic terms using the
second challenge element, and the reduction records the multiples of the pairs it issues. At the end it
substitutes the key variables by their affine functions of `χ` into the forgery polynomials of
{uses "omuf_case_events"}[] and outputs the root `r` of the first nonzero one with `r·G = X`. The
theorem's 2-DL reduction mixes the three cases uniformly, so that three times its
advantage is the sum of the three. The coupling of its run with the real game is
{bpref "omuf_two_dl_run_coupling"}[], the law of the key and of `H` it presents is
{bpref "omuf_two_dl_key_law"}[], its run read as a trace is {bpref "omuf_two_dl_trace_coupling"}[],
the soundness of its extraction is {bpref "omuf_two_dl_extraction"}[], and that the substituted
polynomial need not be nonzero, which the degenerate probability of
{bpref "omuf_extraction_obligation"}[] accounts for.
:::

:::theorem "omuf_two_dl_run_coupling" (lean := "KVAC.Schemes.MicroCMZ.twoDLAuxOf, KVAC.Schemes.MicroCMZ.twoDLXTags_auxOf, KVAC.Schemes.MicroCMZ.smul_zipWith_sum_tags, KVAC.Schemes.MicroCMZ.twoDLParams_eq, KVAC.Schemes.MicroCMZ.twoDLxEval_eq, KVAC.Schemes.MicroCMZ.twoDLAuxOf_tags_append_some, KVAC.Schemes.MicroCMZ.twoDL_step_sign, KVAC.Schemes.MicroCMZ.twoDL_step_verify, KVAC.Schemes.MicroCMZ.twoDL_step_coin, KVAC.Schemes.MicroCMZ.twoDL_run") (parent := "cmz_omuf") (tags := "milestone")
The run of the 2-DL reduction of {uses "omuf_two_dl_reduction"}[] is the run of the game of
{uses "agm_omuf_game"}[] at the key `(a₀ + b₀·x, aᵣ + bᵣ·x, a₁ + b₁·x)`, the crs `η·G` and the
parameters the reduction presents, followed by the multiples it records, as an equality of
computations (O24 p. 47).
:::

:::proof "omuf_two_dl_run_coupling"
The Sign and Verify steps are the oracle's arms unfolded on both sides. The reduction's Sign
answer is the real one by module algebra over `x₀ = a + b·x`, and the record `x·V` it stores is
`x` times the real `V` once `x·C` is the multiple of the commitment's representation
(`twoDLxEval_eq`, with `C` that representation's evaluation). The Verify test is the real one,
since `x·U` is the multiple computed from the representation. The run-level statement is the
state-projection transport of the simulation along the log, through these steps, with the
records a function of the log (`twoDLAuxOf`).
:::

:::theorem "omuf_two_dl_key_law" (lean := "KVAC.Schemes.MicroCMZ.evalDist_map_uniformNonzero, KVAC.Schemes.MicroCMZ.evalDist_uniformUnits_smul_gen, KVAC.Schemes.MicroCMZ.evalDist_bind_uniform_const, KVAC.Schemes.MicroCMZ.evalDist_bind_congr', KVAC.Schemes.MicroCMZ.evalDist_bind_uniform_add_right, KVAC.Schemes.MicroCMZ.evalDist_bind_uniform_fin_one, KVAC.Schemes.MicroCMZ.omufCrsKey, KVAC.Schemes.MicroCMZ.twoDLEmbedAt_key, KVAC.Schemes.MicroCMZ.twoDLEmbedAt_indep, KVAC.Schemes.MicroCMZ.twoDLSampleEmbed_key") (parent := "cmz_omuf") (tags := "milestone")
At every slope pattern, challenge and slope, the crs `η·G` and the key that the 2-DL reduction of
{uses "omuf_two_dl_reduction"}[] presents have the law of the crs and key of
{uses "agm_omuf_game"}[], and the slope is independent of them, since the uniform offset absorbs
the slope times the challenge (O24 p. 47, "b is uniformly distributed and perfectly hidden by a").
:::

:::proof "omuf_two_dl_key_law"
At every slope `b`, including the degenerate `b = 0` of probability `1/p`, the crs and the key
the reduction presents have the distribution of the real game (`twoDLEmbedAt_key`), so the view
does not depend on `b` and the slope is independent of it (`twoDLEmbedAt_indep`): the slope times
the challenge only shifts the offsets, which are uniform, and `η·G` for `η` uniform among the
nonzero scalars is the nonzero crs of `setup`. Over the whole randomness of the reduction this
gives the real view for every slope pattern and challenge (`twoDLSampleEmbed_key`).
:::

:::theorem "omuf_two_dl_trace_coupling" (lean := "KVAC.Schemes.MicroCMZ.omufParams, KVAC.Schemes.MicroCMZ.omufTraceFrom, KVAC.Schemes.MicroCMZ.agmOMUFTrace_eq, KVAC.Schemes.MicroCMZ.twoDLRunAt, KVAC.Schemes.MicroCMZ.twoDLTraceOf, KVAC.Schemes.MicroCMZ.twoDLRunAt_trace") (parent := "cmz_omuf") (tags := "milestone")
The simulated run of the forger by the 2-DL reduction of {uses "omuf_two_dl_reduction"}[] at a
challenge, read as a trace of {uses "omuf_transcript"}[] (the key at the challenge, the crs and
public parameters it presented, the log and the forger's output), has the distribution of the
trace of the game of {uses "agm_omuf_game"}[]: the crs and key are the real ones
({uses "omuf_two_dl_key_law"}[]) and the simulated oracles answer as the real ones
({uses "omuf_two_dl_run_coupling"}[]).
:::

:::proof "omuf_two_dl_trace_coupling"
The game's trace is the run from the crs and key of the real game (`agmOMUFTrace_eq`). The
simulated run at the key of the challenge is the real run followed by the records of the final log
(`omuf_two_dl_run_coupling`), and the crs and key it starts from are the real ones
(`omuf_two_dl_key_law`), so reading the run as a trace (`twoDLRunAt`, `twoDLTraceOf`) gives the
trace of the game (`twoDLRunAt_trace`).
:::

:::theorem "omuf_two_dl_extraction" (lean := "KVAC.Schemes.MicroCMZ.twoDLRunAt_support, KVAC.Schemes.MicroCMZ.eval_aeval_polynomial, KVAC.Schemes.MicroCMZ.twoDLSubst_eval, KVAC.Schemes.MicroCMZ.twoDLExtract_eq_aux, KVAC.Schemes.MicroCMZ.twoDLExtract_eq, KVAC.Schemes.MicroCMZ.twoDLExp, KVAC.Schemes.MicroCMZ.twoDLOutput, KVAC.Schemes.MicroCMZ.qdlogExp_omufTwoDLReductionAt, KVAC.Schemes.MicroCMZ.probEvent_bind_le_of_imp, KVAC.Schemes.MicroCMZ.evalDist_twoDLExp_trace, KVAC.Schemes.MicroCMZ.twoDLTraceOf_mem_support, KVAC.Schemes.MicroCMZ.probEvent_sampleEmbed_le, KVAC.Schemes.MicroCMZ.probEvent_twoDLExp_le, KVAC.Schemes.MicroCMZ.probEvent_agmOMUFTrace_eq, KVAC.Schemes.MicroCMZ.qdlogAdv_omufTwoDLReductionAt, KVAC.Schemes.MicroCMZ.ennreal_union_bound, KVAC.Schemes.MicroCMZ.probEvent_le_of_covered, KVAC.Schemes.MicroCMZ.twoDL_claim_of_sound, KVAC.Schemes.MicroCMZ.twoDLEmbedAt_support, KVAC.Schemes.MicroCMZ.twoDLSampleEmbed_support, KVAC.Schemes.MicroCMZ.twoDLExp_facts") (parent := "cmz_omuf") (tags := "milestone")
The extraction half of the proof of {bpref "omuf_case_iii"}[] for the three cases, on top of the
reduction of {uses "omuf_two_dl_reduction"}[]. *Soundness*: on a winning run of the reduction whose
forgery polynomials do not all vanish identically in the embedded variable once the other variables
are set to the run's values, the reduction returns the challenge. The substituted polynomial of each
forgery vanishes at the challenge by the evaluation bridge ({uses "omuf_evaluation_bridge"}[]), the
substituted polynomial of some forgery is nonzero because the substitution of the embedded variable is
a degree-one polynomial in the challenge, and the root with `r·G = X` is the challenge. *Union bound*:
the probability of a case event is at most the degenerate-mask probability `1/p`, plus the 2-DL
advantage of the reduction, plus the probability of the event together with the degeneracy of the run.
The run of the reduction is the run of the game (the trace-level statement of
{uses "omuf_two_dl_reduction"}[]), the extraction succeeds off the degeneracy, and the mask is zero with
probability `1/p` independently of the view. Each case of {bpref "omuf_case_iii"}[] follows from the
degenerate probability of {uses "omuf_extraction_obligation"}[], carried as an extra term.
:::

:::proof "omuf_two_dl_extraction"
Soundness is the root argument above: a nonzero polynomial with the challenge as a root has it in its
list of roots, the first such root satisfying `r·G = X` is the challenge by injectivity of the
generator. The union bound covers the event by the three events of success, mask and degeneracy on the
support of the reduction's experiment and applies the union bound, with the experiment's events
read through the trace map.
:::

:::theorem "omuf_extraction_obligation" (lean := "KVAC.Schemes.MicroCMZ.OMUFTrace.substPoly, KVAC.Schemes.MicroCMZ.OMUFTrace.Degenerate, KVAC.Schemes.MicroCMZ.omufDegenerateProb, KVAC.Schemes.MicroCMZ.omufDegenerateProbU, KVAC.Schemes.MicroCMZ.omufDegenerateProbEta, KVAC.Schemes.MicroCMZ.omufDegenerateProbAll") (parent := "cmz_omuf") (tags := "milestone")
The extraction obligation of the Theorem 5.11 proof at `n = 1`, in the form the 2-DL reduction
needs. A run is *degenerate in a key variable* when every forgery polynomial vanishes identically in
it once the other variables are evaluated at the run's values, so that substituting the challenge
into the variable gives nothing to extract from. The paper's argument takes the probability that a
winning run with a nonzero monomial in the variable is degenerate in it to be `0`; that is false as
stated. The nonzero monomial of {uses "omuf_forgery_polynomial"}[] is a formal one, and its coefficient
can vanish at the run's key because the forger chooses its forgery after Verify answers that test the
key, or guesses a hidden value (issue #251): a forger with no queries that
guesses `g` and forges `(m, (H, X₀ + g·(Xᵣ + m·X₁)))` has the polynomial `(η − g)(xᵣ + m·x₁)` (`u·key − v`, Equation 22) and is
degenerate in `xᵣ` and `x₁` exactly when it wins by `g = η`; for `x₀`, guessing `h` and forging
`(m, (gen, h·X₀ + Xᵣ + m·X₁))` gives `(1 − h·η)·x₀`, degenerate when it wins by `h·η = 1`. Each wins
with probability about `1/(p − 1)`.
The Claims therefore carry their degenerate probability as an explicit term. Each bound is the
paper's plus a term that the paper's argument does not control. The terms are `omufDegenerateProbU`
for Claim 5.12 (no `u_j` that occurs leaves a nonzero polynomial), `omufDegenerateProbEta` for
Claim 5.13 (the run is degenerate in `η`) and `omufDegenerateProb` for Claim 5.14 (summed over the
three variables), and `omufDegenerateProbAll` is their sum, which the bounds of Theorem 5.11 carry.
Claim 5.14 is proved with its term. Claims 5.12 and 5.13 are admitted (`sorry`), so their bounds
are statements, not established results. A repair of the paper's argument bounds the terms or
changes the events, and the rest of {uses "omuf_two_dl_extraction"}[] is unaffected.
:::

:::proof "omuf_extraction_obligation"
Nothing to prove: a definition. The paper's argument for Claim 5.14 ({bpref "omuf_case_iii"}[], p. 47)
says "similar to the above", the hiding of the slope by the offset, which does not bear on the
coefficient.
:::

:::theorem "omuf_case_i" (lean := "KVAC.Schemes.MicroCMZ.omufDLReductionU, KVAC.Schemes.MicroCMZ.omuf_claim_5_12") (parent := "cmz_omuf") (tags := "paper, O24 Claim 5.12")
*O24 Claim 5.12.* In the `μCMZ_AT` one-more unforgeability proof at `n = 1`,
item (i) of the case split, the adversary wins and some forgery polynomial
has a nonzero monomial in some `u_j`, the event `CaseU` of
{uses "omuf_case_events"}[] over the trace of {uses "omuf_transcript"}[],
has probability at most `q · (1/p + Adv^dl)` for an algebraic adversary
making at most `q` Sign queries, the discrete-log advantage
({uses "hardness_assumptions"}[]) being that of the named reduction
`omufDLReductionU`, built from the adversary and the budget and declared
with a `sorry` body until the proof builds it. Stated `sorry`d, printed
constant, provisional until the proof of Claim 5.12 decides it.
:::

:::proof "omuf_case_i"
The reduction samples a position `ι ∈ [q]` uniformly, the guess that costs
the factor `q`, answers the `ι`-th issued Sign query with the challenge
embedded in `U_ι = a·G + b·X`, and at the end solves for the logarithm the
equation that a forgery polynomial with that monomial, of
{uses "omuf_forgery_polynomial"}[], gives at `u_ι`.
The paper's `1/p` is the degenerate mask, `b` being uniform and hidden by
`a` (p. 46). That the monomial's coefficient remains nonzero after the
evaluation of the other variables at the run's values is an obligation of the
proof phase,
recorded in the statement file.
:::

:::theorem "omuf_case_ii" (lean := "KVAC.Schemes.MicroCMZ.omufDLReductionEta, KVAC.Schemes.MicroCMZ.omuf_claim_5_13") (parent := "cmz_omuf") (tags := "paper, O24 Claim 5.13")
*O24 Claim 5.13.* In the `μCMZ_AT` one-more unforgeability proof at `n = 1`,
item (ii) of the case split, the adversary wins and some forgery polynomial
has a nonzero monomial in `η`, the event `CaseEta` of
{uses "omuf_case_events"}[] over the trace of {uses "omuf_transcript"}[],
has probability at most `1/p + Adv^dl` for every algebraic adversary, the
discrete-log advantage ({uses "hardness_assumptions"}[]) being that of the
named reduction `omufDLReductionEta`, built from the adversary alone,
declared with a `sorry` body until the proof builds it. Stated `sorry`d,
printed constant, provisional until the proof of Claim 5.13 decides it.
:::

:::proof "omuf_case_ii"
The reduction embeds the challenge in the crs, `H = a·G + b·X` with
`X₀ = x₀·H`, answers every query as the protocol prescribes, and solves the
equation that a forgery polynomial with that monomial, of
{uses "omuf_forgery_polynomial"}[], gives at `η`, the paper's `1/p` being the
degenerate mask (p. 47). No position is chosen, hence no factor `q` and no
budget hypothesis. The same obligation as for item (i) applies, and the
statement file's example, a forger that learns `x₀ + xᵣ` through Verify
queries, shows that it is not automatic.
:::

:::theorem "omuf_case_iii" (lean := "KVAC.Schemes.MicroCMZ.omuf_claim_5_14, KVAC.Schemes.MicroCMZ.omuf_claim_5_14_x0, KVAC.Schemes.MicroCMZ.omuf_claim_5_14_xr, KVAC.Schemes.MicroCMZ.omuf_claim_5_14_x1") (parent := "cmz_omuf") (tags := "paper, O24 Claim 5.14")
*O24 Claim 5.14.* In the `μCMZ_AT` one-more unforgeability proof at `n = 1`,
item (iii) of the case split, the adversary wins and some forgery
polynomial has a nonzero monomial in `x₀`, `xᵣ` or `x₁`, the event `CaseX`
of {uses "omuf_case_events"}[] over the trace of {uses "omuf_transcript"}[],
has probability at most `3(1/p + Adv^{2-dl})` plus the degenerate probability of the extraction
({uses "omuf_extraction_obligation"}[], which the paper does not mention) for every algebraic adversary,
the 2-DL advantage ({uses "hardness_assumptions"}[]) being that of the named
reduction `omufTwoDLReduction` the theorem cites, anchored on its `n = 1`
node. Proved from the three per-variable claims `x₀`, `xᵣ`, `x₁`, by the union bound and the mixture
identity of {uses "omuf_two_dl_reduction"}[]; each per-variable claim is proved with the degenerate
probability of {uses "omuf_extraction_obligation"}[] as an extra term. Printed constant, provisional
until the Track CMZ-OMUF constant audit.
:::

:::proof "omuf_case_iii"
Three near-identical embeddings give the factor `3`. For `x₀` the reduction
sets `X₀ = a·H + b·η·X`, answers Sign with the help of the first challenge
element and Verify with the help of the second, for the quadratic term, and
solves the equation that a forgery polynomial with that monomial, of
{uses "omuf_forgery_polynomial"}[], gives at `x₀`, the paper's `1/p` being
the degenerate mask. The `xᵣ` and `x₁` cases are "almost identical" (p. 47).
The extraction obligation as for item (i) applies, as an extra term.
The reduction is {uses "omuf_two_dl_reduction"}[], its run is the game's run by
{uses "omuf_two_dl_run_coupling"}[], the crs and key it presents have the game's law by
{uses "omuf_two_dl_key_law"}[], and its extraction is sound by
{uses "omuf_two_dl_extraction"}[].
:::
