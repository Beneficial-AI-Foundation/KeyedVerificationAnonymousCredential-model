/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Christiano Braga
-/
import KVAC.Core.NIZKP.Construction
import KVAC.Core.Hash
import VCVio.CryptoFoundations.SecExp
import VCVio.OracleComp.SimSemantics.Append
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Zero-knowledge for a non-interactive proof system (O24 §3.3)

The two-world zero-knowledge game of Orrù, *Revisiting Keyed-Verification
Anonymous Credentials*, IACR ePrint 2024/1552, §3.3, on an
`NIZKPSyntax (OracleComp (ZKRO H))`, following `AlgebraicMAC/Security.lean`.

O24 §3.3: a proof system is zero-knowledge if there is a simulator `Sim` such
that for every adversary A,

  Adv^zk = |Pr[b'=1 : crs ← S; b' ← A^Prove₀(crs)] − Pr[b'=1 : crs ← S; b' ← A^Prove₁(crs)]|

is negligible in λ, where Proveᵦ(x, w) checks (x, w) ∈ R and returns
ZKP.P(crs, x, w) when b = 0 and Sim(crs, x) when b = 1. Both A and `Sim` have
random-oracle access, and `Sim` may reprogram it.

The oracle answer type is `Option (Proof crs)`: a query outside the relation
answers `none` (the paper's implicit ⊥), identically in both worlds, so the
guard itself gives no distinguishing signal. The check needs the relation
decidable, supplied as a `DecidableRelation` argument to the games.

## The random oracle

The scheme is instantiated at the carrier `OracleComp (ZKRO H)`, so the honest
`setup`, `prove`, and `verify` may all read the random oracle `H` (a Fiat–Shamir
prover and verifier both query it). The random oracle enters through the
`HashSpec` interface (imported from `Core/Hash.lean`): a signature `Dom →ₒ Rng`
interpreted by VCV-io's `randomOracle` over a `QueryCache`. VCV-io calls this
implementation the *lazy* random oracle (`uniformSampleImpl.withCaching`): it
samples a fresh uniform answer on first query and caches it for consistency, in
contrast to the pre-seeded `eagerRandomOracle`. The honest computation is
interpreted through `zkROImpl` on the game's shared cache.

The simulator runs in `StateT (Dom →ₒ Rng).QueryCache ProbComp`, giving it read
and write access to the oracle cache — the reprogramming O24 grants it. The real
prover runs through `zkROImpl` on the same cache and so shares its answers.

## Layout

- `HashSpec` — the random-oracle / hash interface, imported from `Core/Hash.lean`.
- `ZKRO` / `zkROImpl` — unifSpec + the lazy random oracle `H.spec`.
- `NIZKPSyntax.DecidableRelation` — decidability of the relation family, for
  the `(x, w) ∈ R` guard of Proveᵦ.
- `ZKQuery` / `ZKProveSpec` — the `Prove` oracle.
- `ZKAdversary` — an `OracleComp`-valued program with `Prove` and RO access,
  returning a guess bit.
- `zkProveReal` / `zkProveSim` — the two `QueryImpl`s answering `Prove` with the
  real prover (world 0) and the simulator (world 1), both behind the
  `(x, w) ∈ R` guard.
- `zkGameReal` / `zkGameSim` — the experiments as `ProbComp Bool`.
- `ZKAdv` — the distinguishing advantage `boolDistAdvantage` between them.
- `runRO` — interpret a computation from a cache through `zkROImpl`. The lemma
  `runRO_liftM` says a lifted `ProbComp` computation leaves that cache unchanged.

A scheme is zero-knowledge if some `Sim` makes `ZKAdv` negligible in `secParam`
for every adversary, as §3.3 (p. 26) asks. Asking it for every PPT adversary
only is the computational specialization. The asymptotic / negligibility
statement is deferred, because it must be proved for a concrete scheme (μCMZ,
μBBS), and is not part of defining zero-knowledge.
-/

namespace KVAC.Core

open OracleComp OracleSpec

/-- Decidability of the crs-indexed relation family. The Proveᵦ oracle of O24
§3.3 checks `(x, w) ∈ R` before answering, so the games need the check
computable. -/
abbrev NIZKPSyntax.DecidableRelation {M : Type → Type} [Monad M]
    (zkp : NIZKPSyntax M) :=
  ∀ {secParam : Nat} (crs : zkp.Crs secParam) (x : zkp.Stmt crs)
    (w : zkp.Witness crs), Decidable (zkp.relation crs x w)

/-- The random-oracle side of the interface: uniform sampling plus a lazy random
oracle with signature `H.Dom →ₒ H.Rng`.

Formalizes the random oracle of O24 §3.3 ("both adversary and simulator have
access to a random oracle"). -/
abbrev ZKRO (H : HashSpec) : OracleSpec (ℕ ⊕ H.Dom) := unifSpec + H.spec

/-- Interpretation of `ZKRO`: uniform sampling by the lifted identity
implementation, the random oracle by the lazy `randomOracle`.

Operational semantics of the O24 §3.3 random oracle (lazy, consistent); machinery
realizing the oracle, not a distinct paper object. -/
def zkROImpl (H : HashSpec) :
    QueryImpl (ZKRO H) (StateT (H.spec.QueryCache) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (H.spec.QueryCache) ProbComp) + H.roImpl

/-- The `Prove` oracle for a fixed crs: `prove x w` requests a proof for the
witnessed instance `(x, w)`. -/
inductive ZKQuery (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    {secParam : Nat} (crs : zkp.Crs secParam) : Type where
  | prove : zkp.Stmt crs → zkp.Witness crs → ZKQuery H zkp crs

/-- The `OracleSpec` of the `Prove` oracle: `prove x w` answers with a proof, or
`none` (the paper's implicit ⊥) when `(x, w) ∉ R`.

Formalizes the Proveᵦ oracle of O24 §3.3, the oracle A calls in `A^Proveᵦ(crs)`. -/
def ZKProveSpec (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    {secParam : Nat} (crs : zkp.Crs secParam) : OracleSpec (ZKQuery H zkp crs)
  | .prove _ _ => Option (zkp.Proof crs)

/-- The full oracle interface a zero-knowledge adversary sees for a fixed crs:
the `Prove` oracle together with `ZKRO`.

Formalizes the oracle access of `A^Proveᵦ` in O24 §3.3: the Proveᵦ oracle and the
random oracle together. -/
abbrev ZKAdvSpec (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    {secParam : Nat} (crs : zkp.Crs secParam) :
    OracleSpec (ZKQuery H zkp crs ⊕ (ℕ ⊕ H.Dom)) :=
  ZKProveSpec H zkp crs + ZKRO H

/-- A zero-knowledge adversary: given the crs, it queries `Prove` and the random
oracle, and outputs a guess bit `b'`. -/
structure ZKAdversary (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H))) where
  run : {secParam : Nat} → (crs : zkp.Crs secParam) →
    OracleComp (ZKAdvSpec H zkp crs) Bool

/-- A simulator `Sim(crs, x)`: produces a proof from the statement alone, running
in the random-oracle state monad so it may inspect and reprogram the cache.

Formalizes Sim of O24 §3.3; the state monad realizes "the simulator can
explicitly re-program the random oracle". -/
abbrev ZKSimulator (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H))) : Type :=
  {secParam : Nat} → (crs : zkp.Crs secParam) → zkp.Stmt crs →
    StateT (H.spec.QueryCache) ProbComp (zkp.Proof crs)

/-- World 0: when `(x, w) ∈ R`, answer `Prove` with the real prover
`ZKP.P(crs, x, w)`, interpreted through `zkROImpl` on the shared random-oracle
cache; otherwise answer `none`.

Formalizes Prove₀ of O24 §3.3: Proveᵦ(x, w) checks (x, w) ∈ R and outputs
ZKP.P(crs, x, w) when b = 0. -/
def zkProveReal (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (decR : zkp.DecidableRelation) {secParam : Nat} (crs : zkp.Crs secParam) :
    QueryImpl (ZKProveSpec H zkp crs) (StateT (H.spec.QueryCache) ProbComp)
  | .prove x w =>
    letI := decR crs x w
    if zkp.relation crs x w then
      some <$> simulateQ (zkROImpl H) (zkp.prove crs x w)
    else pure none

/-- World 1: when `(x, w) ∈ R`, answer `Prove` with the simulator `Sim(crs, x)`,
ignoring the witness; otherwise answer `none`. The guard reads the witness, so
the two worlds reject exactly the same queries.

Formalizes Prove₁ of O24 §3.3: Proveᵦ(x, w) checks (x, w) ∈ R and outputs
Sim(crs, x) when b = 1. -/
def zkProveSim (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (decR : zkp.DecidableRelation) (sim : ZKSimulator H zkp) {secParam : Nat}
    (crs : zkp.Crs secParam) :
    QueryImpl (ZKProveSpec H zkp crs) (StateT (H.spec.QueryCache) ProbComp)
  | .prove x w =>
    letI := decR crs x w
    if zkp.relation crs x w then some <$> sim crs x else pure none

/-- Run adversary `A` against a given `Prove` implementation. The crs is drawn by
running `setup` through `zkROImpl` on a fresh cache, and the adversary continues
from that cache, so any oracle queries `setup` made persist.

Formalizes the experiment body of O24 §3.3: crs ← ZKP.S(1^λ); b' ← A^Proveᵦ(crs). -/
def zkRun (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H))) (A : ZKAdversary H zkp)
    (proveImpl : {secParam : Nat} → (crs : zkp.Crs secParam) →
      QueryImpl (ZKProveSpec H zkp crs) (StateT (H.spec.QueryCache) ProbComp))
    (secParam : Nat) : ProbComp Bool := do
  let (crs, cache) ← (simulateQ (zkROImpl H) (zkp.setup secParam)).run ∅
  (simulateQ (proveImpl crs + zkROImpl H) (A.run crs)).run' cache

/-- The real-world experiment (b = 0).

Formalizes the b = 0 world of O24 §3.3: crs ← S; b' ← A^Prove₀(crs). -/
def zkGameReal (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (decR : zkp.DecidableRelation) (A : ZKAdversary H zkp)
    (secParam : Nat) : ProbComp Bool :=
  zkRun H zkp A (fun crs => zkProveReal H zkp decR crs) secParam

/-- The simulated-world experiment (b = 1).

Formalizes the b = 1 world of O24 §3.3: crs ← S; b' ← A^Prove₁(crs). -/
def zkGameSim (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (decR : zkp.DecidableRelation) (A : ZKAdversary H zkp)
    (sim : ZKSimulator H zkp) (secParam : Nat) : ProbComp Bool :=
  zkRun H zkp A (fun crs => zkProveSim H zkp decR sim crs) secParam

/-- The zero-knowledge advantage of `A` with respect to simulator `sim`: the
distinguishing advantage between the real and simulated worlds. Zero-knowledge
holds if some `sim` makes this negligible in `secParam` for every `A`, and its
computational specialization asks it for every PPT `A`; the asymptotic statement
is deferred.

Formalizes Adv^zk_{ZKP,A}(λ) of O24 §3.3, the difference of the two worlds'
probabilities |Pr[b'=1 | b=0] − Pr[b'=1 | b=1]|.

An `abbrev`, like `UF_CMVAAdv` and `qdlAdv`, so it unfolds in downstream
reduction proofs. -/
noncomputable abbrev ZKAdv (H : HashSpec) (zkp : NIZKPSyntax (OracleComp (ZKRO H)))
    (decR : zkp.DecidableRelation) (A : ZKAdversary H zkp)
    (sim : ZKSimulator H zkp) (secParam : Nat) : ℝ :=
  ProbComp.boolDistAdvantage (zkGameReal H zkp decR A secParam)
    (zkGameSim H zkp decR A sim secParam)

/-- Run an oracle computation against the ZK random oracle, from the table
`cache`, and return its result together with the updated table. This is the one
place the `OracleComp (ZKRO H)` carrier is interpreted down to `ProbComp`, via
`zkROImpl`; `simulateQ` is a monad morphism, so the cache is threaded by the
`StateT` instance. The carrier reconciliation this belongs to is tracked in
issue #118. -/
def runRO {α : Type} (H : HashSpec) (cache : H.spec.QueryCache)
    (c : OracleComp (ZKRO H) α) : ProbComp (α × H.spec.QueryCache) :=
  (simulateQ (zkROImpl H) c).run cache

/-! ## Oracle-free computations under `runRO`

A `ProbComp` computation enters `OracleComp (ZKRO H)` through `liftM`, VCV-io's
`liftComp` along the sub-specification `unifSpec ⊂ₒ ZKRO H`. The lifted
computation never queries `H`. Run through `runRO` it returns the cache it was
given, and its outputs are those of the original computation. A scheme uses
this lift to reuse `ProbComp` algorithms inside a credential at the oracle
carrier, for instance the μCMZ base MAC's `setup` and `keygen` (issue #118). -/

/-- The implementation `zkROImpl` unfolds to VCV-io's forwarding handler for the
uniform-sampling oracle `unifSpec` summed with the lazy random oracle. -/
lemma zkROImpl_eq_unifFwd_add (H : HashSpec) :
    zkROImpl H = unifFwdImpl H.spec + H.roImpl := rfl

/-- **Lifted computations leave the cache alone.** Running a lifted `ProbComp`
computation from `cache` returns each output paired with the same `cache`. -/
lemma runRO_liftM {α : Type} (H : HashSpec) (cache : H.spec.QueryCache)
    (p : ProbComp α) :
    runRO H cache (liftM p) = (fun x => (x, cache)) <$> p := by
  rw [runRO]
  exact roSim.run_liftM H.roImpl p cache

/-- The support form of `runRO_liftM`. The pair `(a, c')` is a result of the
lifted run from `cache` iff `a` is a result of the original computation and
`c' = cache`. -/
lemma mem_support_runRO_liftM_iff {α : Type} (H : HashSpec) (cache : H.spec.QueryCache)
    (p : ProbComp α) (a : α) (c' : H.spec.QueryCache) :
    (a, c') ∈ support (runRO H cache (liftM p)) ↔ a ∈ support p ∧ c' = cache := by
  simp [runRO_liftM, support_map, Set.mem_image, eq_comm]

/-- The support of `runRO` on a bind. The pair `(b, c'')` is an outcome of `x >>= f` from the cache
`c` iff some outcome `(a, c')` of `x` from `c` has `(b, c'')` as an outcome of `f a` from `c'`. -/
lemma mem_support_runRO_bind {α β : Type} (H : HashSpec) (c : H.spec.QueryCache)
    (x : OracleComp (ZKRO H) α) (f : α → OracleComp (ZKRO H) β) (b : β)
    (c'' : H.spec.QueryCache) :
    (b, c'') ∈ support (runRO H c (x >>= f)) ↔
      ∃ a c', (a, c') ∈ support (runRO H c x) ∧ (b, c'') ∈ support (runRO H c' (f a)) := by
  simp only [runRO, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, Prod.exists]

/-- The support of `runRO` on `pure a` from the cache `c` is the single pair `(a, c)`. -/
lemma mem_support_runRO_pure {α : Type} (H : HashSpec) (c : H.spec.QueryCache) (a b : α)
    (c' : H.spec.QueryCache) :
    (b, c') ∈ support (runRO H c (pure a : OracleComp (ZKRO H) α)) ↔ b = a ∧ c' = c := by
  simp [runRO]

end KVAC.Core
