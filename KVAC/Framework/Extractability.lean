/-
Copyright 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Christiano Braga
-/
import KVAC.Framework.Syntax
import KVAC.Framework.Correctness
import KVAC.Core.NIZKP.Security
import VCVio.OracleComp.ProbComp
import VCVio.CryptoFoundations.Asymptotics.Security

/-!
# Extraction game for a keyed-verification credential (O24 §4.4, Definition 4.5)

The multi-user man-in-the-middle extraction game `EXT_{KVAC, Ext, A}(λ, n)` of
O24 Figure 8. The extractor `Ext = (Ext.I, Ext.P)` is an abstract parameter of
the game (Definition 4.5); its μCMZ instantiation from the ZKP extractors is
built in Theorem 5.10.
-/

namespace KVAC.Framework

open OracleComp OracleSpec KVAC.Core ENNReal

variable {M : Type → Type} [Monad M]

/-- The extractor `Ext = (Ext.I, Ext.P)` of O24 Definition 4.5, a parameter of
the extraction game rather than a scheme algorithm. Each component is a
probabilistic algorithm that recovers an attribute vector and returns `none` on
extraction failure (the paper's abort). Besides the arguments Figure 8 prints,
each component receives the random-oracle table as of the call, before the
server's own computation. The extractors of O24 §5.5 (p. 42) are those of the
proof systems, which for Schnorr proofs recover the statement "by looking at the
trace of random oracle queries". -/
structure Extractor (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H))) where
  /-- `Ext.I(sk, φ, μ)`: the attribute vector behind an issuance message `μ`,
  given the random-oracle table. The crs is implicit, inferred from `sk`, so this
  reads as the paper's signature. -/
  extI : {secParam n : Nat} → {crs : kvac.Crs secParam n} → H.spec.QueryCache →
    kvac.Sk crs → kvac.Pred crs → kvac.IssueMsg crs → ProbComp (Option (kvac.MsgVec crs))
  /-- `Ext.P(sk, φ, ρ)`: the attribute vector behind a presentation message `ρ`,
  given the random-oracle table. -/
  extP : {secParam n : Nat} → {crs : kvac.Crs secParam n} → H.spec.QueryCache →
    kvac.Sk crs → kvac.Pred crs → kvac.PresentMsg crs → ProbComp (Option (kvac.MsgVec crs))

/-! ## The four oracles of Figure 8 -/

/-- The oracle calls of the O24 Figure 8 extraction game, for a fixed crs.
`newUsr m` creates an honest user, `issue φ μ` is the server's issuance response
to a user message `μ`, `presentUsr i φ` is honest user `i`'s presentation, and
`present φ ρ` is the server's presentation check. -/
inductive EXTQuery (kvac : KVACSyntax M) {secParam n : Nat}
    (crs : kvac.Crs secParam n) : Type where
  | newUsr     : kvac.MsgVec crs → EXTQuery kvac crs
  | issue      : kvac.Pred crs → kvac.IssueMsg crs → EXTQuery kvac crs
  | presentUsr : Nat → kvac.Pred crs → EXTQuery kvac crs
  | present    : kvac.Pred crs → kvac.PresentMsg crs → EXTQuery kvac crs

/-- Answer types of the Figure 8 oracles: `newUsr` returns the new user index
`ctr`, `issue` the blinded credential or `⊥` (`Option`), `presentUsr` the
presentation message or `none` on an out-of-range index, `present` the accept
bit. -/
def EXTOracleSpec (kvac : KVACSyntax M) {secParam n : Nat}
    (crs : kvac.Crs secParam n) : OracleSpec (EXTQuery kvac crs)
  | .newUsr _       => Nat
  | .issue _ _      => Option (kvac.BlindCred crs)
  | .presentUsr _ _ => Option (kvac.PresentMsg crs)
  | .present _ _    => Bool

/-! ## The game state -/

/-- The game state carried through the O24 Figure 8 oracles for a fixed crs.
`qrs` is the list of attribute vectors extracted from accepted issuance queries
(the paper's `Qrs`), `pqrs` the honestly presented `(φ, ρ)` pairs (`PQrs`), and
`usrs` the honest users `(m, σ)` in creation order (`Usrs`). Figure 8 writes the
user counter update as `ctr := ctr + 1`; we read a `newUsr` query as returning
the index just written (this list's length at creation), the only reading under
which `usrs[i]` resolves to that user. Figure 8's `Issue`
abort is not a field here: the oracle implementation raises it as an exception in
the oracle monad (`ExceptT`), which the game counts as an adversary win. Generic
over the carrier `M`. -/
structure EXTState (kvac : KVACSyntax M) {secParam n : Nat}
    (crs : kvac.Crs secParam n) where
  /-- `Qrs`: attribute vectors extracted from accepted issuance queries. -/
  qrs : List (kvac.MsgVec crs)
  /-- `PQrs`: `(predicate, presentation)` pairs produced by honest users. -/
  pqrs : List (kvac.Pred crs × kvac.PresentMsg crs)
  /-- `Usrs`: honest users `(m, σ)`, indexed by creation order. -/
  usrs : List (kvac.MsgVec crs × kvac.Cred crs)

/-- The initial game state, all logs empty. -/
def EXTState.empty (kvac : KVACSyntax M) {secParam n : Nat}
    (crs : kvac.Crs secParam n) : EXTState kvac crs :=
  ⟨[], [], []⟩

/-! ## The oracle monad, the lifting into it and its state threading -/

/-- The monad the O24 Figure 8 oracles run in: the shared random-oracle cache and
the game state `EXTState` carried in one `StateT`, over `ExceptT Unit` (the
`Issue` abort, read as an adversary win) over `ProbComp`. -/
abbrev EXTComp (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    {secParam n : Nat} (crs : kvac.Crs secParam n) : Type → Type :=
  StateT (H.spec.QueryCache × EXTState kvac crs) (ExceptT Unit ProbComp)

/-- Lift a credential computation into the oracle monad: run it against the shared
random-oracle table via `runRO`, write the table back, leave the game state alone.

IMPORTANT. This is the single site of the cache threading the whole game depends
on. It projects the cache out of the state, runs the credential algorithm at the
`ProbComp` layer, and threads the updated cache back, so all four Figure 8 oracles
share one random-oracle table and a Fiat–Shamir credential's proofs stay
consistent. Get this threading wrong and the shared-oracle semantics break
silently. The carrier reconciliation that governs it is tracked in issue #118. -/
def liftRO {α : Type} (H : HashSpec) {kvac : KVACSyntax (OracleComp (ZKRO H))}
    {secParam n : Nat} {crs : kvac.Crs secParam n} (c : OracleComp (ZKRO H) α) :
    EXTComp H kvac crs α :=
  StateT.mk fun (cache, st) => do
    let (a, cache') ← runRO H cache c
    pure (a, (cache', st))

/-- Read the `EXTState` half of the game state, leaving the cache implicit. -/
def getEXTState (H : HashSpec) {kvac : KVACSyntax (OracleComp (ZKRO H))}
    {secParam n : Nat} {crs : kvac.Crs secParam n} :
    EXTComp H kvac crs (EXTState kvac crs) :=
  Prod.snd <$> get

/-- Update the `EXTState` half of the game state, leaving the cache untouched. -/
def modifyEXTState (H : HashSpec) {kvac : KVACSyntax (OracleComp (ZKRO H))}
    {secParam n : Nat} {crs : kvac.Crs secParam n}
    (f : EXTState kvac crs → EXTState kvac crs) : EXTComp H kvac crs Unit :=
  modify fun (cache, st) => (cache, f st)

/-! ## The oracle implementation -/

/-- The Figure 8 oracle implementation over the carrier `OracleComp (ZKRO H)`.
Each credential algorithm runs through `liftRO` on the shared table, so a
Fiat–Shamir credential's proofs share one random oracle. The `Issue` abort of
Figure 8 is `throw ()` in the `ExceptT Unit` layer, short-circuiting the run; the
game reads a thrown abort as an adversary win.

The `NewUsr` oracle keeps a `none` branch for honest-issuance failure. That branch
is never taken on the happy trace: `newUsr_mac_isSome` shows it is unreachable
under `CorrectRO`. The obligation is not discharged here — a definition carries no
proof — nor by `newUsr_mac_isSome` alone, which only states the fact given
`CorrectRO`. It is discharged at the game-reasoning site, the μCMZ extractability
proof (O24 Thm 5.2/5.10, issue #11), once the concrete μCMZ scheme
supplies `CorrectRO`. -/
def extOracleImpl (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    (ext : Extractor H kvac) {secParam n : Nat} (crs : kvac.Crs secParam n)
    (sk : kvac.Sk crs) (pp : kvac.Pp crs) :
    QueryImpl (EXTOracleSpec kvac crs) (EXTComp H kvac crs)
  -- Figure 8  Oracle NewUsr(m): σ ← KVAC.M(sk, m); Usrs[ctr] := (m, σ);
  -- return (ctr := ctr + 1). Runs the honest MAC `kvac.mac`; on a credential it
  -- appends (m, σ) to `usrs` and answers with the pre-append length (the new
  -- user's index).
  -- The `none` branch below is the honest-issuance failure. For a correct scheme
  -- it never fires. Issuance under the exact-attribute predicate `φ_m` always
  -- yields `some` (`CorrectRO` specialised at `φ = φ_m` via `holds_exactPred`),
  -- so `usrs` always grows and the counter matches the paper's unconditional
  -- `ctr := ctr + 1`. `CorrectRO` states correctness at the `OracleComp (ZKRO H)`
  -- carrier (issue #118); `newUsr_mac_isSome` below proves the `none` case
  -- unreachable from any cache the game state holds at the call, which is at
  -- least the keygen cache.
  | .newUsr m => do
      match ← liftRO H (kvac.mac crs sk pp m) with
      | none   => return (← getEXTState H).usrs.length
      | some σ =>
        let i := (← getEXTState H).usrs.length
        modifyEXTState H fun st => { st with usrs := st.usrs ++ [(m, σ)] }
        return i
  -- Figure 8  Oracle Issue(φ, µ): σ' ← KVAC.I.Srv(sk, φ, µ); if σ' = ⊥ return ⊥;
  -- m := Ext.I(sk, φ, µ); if φ(m) = 0 abort; Qrs := Qrs ∪ {m}; return σ'. On ⊥
  -- it answers `none`; otherwise it runs the extractor `Ext.I` on the table as
  -- of the call, aborts with `throw ()` if extraction fails or `φ(m) = 0` (the
  -- game counts it a win), else records `m` in `qrs` and answers with σ'.
  | .issue φ μ => do
      let (cache, _) ← get
      match ← liftRO H (kvac.issueSrv crs sk φ μ) with
      | none    => return none
      | some σ' =>
        match ← ext.extI cache sk φ μ with
        | none   => throw ()
        | some m =>
          if kvac.holds crs φ m then
            modifyEXTState H fun st => { st with qrs := st.qrs ++ [m] }
            return some σ'
          else throw ()
  -- Figure 8  Oracle PresentUsr(i, φ): (m, σ) := Usrs[i];
  -- ρ ← KVAC.P.Usr(pp, m, σ, φ); PQrs := PQrs ∪ {(φ, ρ)}; return ρ. An
  -- out-of-range index answers `none`; otherwise it runs the honest presentation,
  -- records `(φ, ρ)` in `pqrs`, and answers with ρ.
  | .presentUsr i φ => do
      match (← getEXTState H).usrs[i]? with
      | none        => return none
      | some (m, σ) =>
        let ρ ← liftRO H (kvac.presentUsr crs pp m σ φ)
        modifyEXTState H fun st => { st with pqrs := st.pqrs ++ [(φ, ρ)] }
        return some ρ
  -- Figure 8  Oracle Present(φ, ρ): return KVAC.P.Srv(sk, φ, ρ). Runs the server
  -- presentation check and answers with the accept bit; records nothing.
  | .present φ ρ => liftRO H (kvac.presentSrv crs sk φ ρ)

/-! ## The adversary -/

/-- The full oracle interface an extraction adversary sees for a fixed crs: the
four Figure 8 oracles together with the random oracle `ZKRO H`.

Formalizes the oracle access of `A^{Issue, Present, NewUsr, PresentUsr}` in O24
Figure 8. The random oracle is included because the issuance and presentation
messages the adversary submits embed Fiat–Shamir proofs, so it queries the same
`H` the honest oracles use; the game runs both halves on one shared table. -/
abbrev EXTAdvSpec (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    {secParam n : Nat} (crs : kvac.Crs secParam n) :
    OracleSpec (EXTQuery kvac crs ⊕ (ℕ ⊕ H.Dom)) :=
  EXTOracleSpec kvac crs + ZKRO H

/-- An extraction adversary (O24 Figure 8): given the public parameters `pp`, it
queries the four extraction oracles and the random oracle, and outputs the
challenge `(φ*, ρ*)`, a predicate and a presentation message. The crs is passed
alongside `pp`, matching `UFAdversary`; the paper infers it from `pp`. -/
structure EXTAdversary (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H))) where
  run : {secParam n : Nat} → (crs : kvac.Crs secParam n) → kvac.Pp crs →
    OracleComp (EXTAdvSpec H kvac crs) (kvac.Pred crs × kvac.PresentMsg crs)

/-! ## The game -/

/-- The random-oracle handler over the game's combined state. The adversary's
direct `ZKRO H` queries must hit the same table the honest oracles use, so this
runs `zkROImpl H` on the `cache` component of the shared `(cache × EXTState)`
state, leaving the game state and the `ExceptT` abort transformer untouched. It is
the `ZKRO H` half of the game's `QueryImpl`, added to `extOracleImpl`. -/
def extROImpl (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    {secParam n : Nat} (crs : kvac.Crs secParam n) :
    QueryImpl (ZKRO H)
      (StateT (H.spec.QueryCache × EXTState kvac crs) (ExceptT Unit ProbComp)) :=
  fun q => StateT.mk fun (cache, st) => do
    let (a, cache') ← (zkROImpl H q).run cache
    pure (a, (cache', st))

/-- The O24 Figure 8 extraction game `EXT_{KVAC, Ext, A}(λ, n)` as a `ProbComp Bool`.

Samples `crs` and `(sk, pp)` against a fresh random-oracle table, then runs the
adversary through the four extraction oracles (`extOracleImpl`) and the shared
random oracle (`extROImpl`), carrying one table across both halves. A Figure 8
`Issue` abort surfaces as `Except.error` and is an adversary win. Otherwise the
challenge `(φ*, ρ*)` wins when the presentation verifies, `(φ*, ρ*)` was not an
honest presentation (`∉ PQrs`), and the extracted `m* := Ext.P(sk, φ*, ρ*)` was
never issued (`∉ Qrs`) or fails `φ*`. A failed `Ext.P` (its `none`) counts as the
last disjunct, matching the abort convention for `Ext.I`. -/
def EXTGame (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    (ext : Extractor H kvac) (A : EXTAdversary H kvac) (secParam n : Nat) :
    ProbComp Bool := do
  let (crs, cache₁) ← runRO H ∅ (kvac.setup secParam n)
  let ((sk, pp), cache₂) ← runRO H cache₁ (kvac.keygen crs)
  -- `oracles` is the superscript `^{Issue, Present, NewUsr, PresentUsr}`, the four
  -- extraction oracles and the shared random oracle answering the adversary's queries
  -- over one table, run from the post-keygen cache and the empty game state.
  let oracles := extOracleImpl H kvac ext crs sk pp + extROImpl H kvac crs
  -- (φ*, ρ*) ← A^{Issue, Present, NewUsr, PresentUsr}(pp)
  let challenge := simulateQ oracles (A.run crs pp)
  match ← (challenge.run (cache₂, EXTState.empty kvac crs)).run with
  | .error () => pure true                                    -- Figure 8 `Issue` abort ⇒ win
  | .ok ((φStar, ρStar), cache₃, st) => do
      let (accepts, _) ← runRO H cache₃ (kvac.presentSrv crs sk φStar ρStar)
      let notHonest := decide ((φStar, ρStar) ∉ st.pqrs)
      -- `Ext.P` is `Option`-valued, unlike Figure 8's total `m* := Ext.P(sk, φ*, ρ*)`.
      -- A `none` is an extraction failure: the extractor could not open a presentation
      -- that nonetheless verifies. We read it as satisfying the last disjunct
      -- `(m* ∉ Qrs ∨ φ*(m*) = 0)`, an adversary win, on the same footing as the `Ext.I`
      -- abort in `Issue`. A verifying presentation the extractor cannot open is the
      -- strongest form of the winning event. The extractor runs on the table as of
      -- the end of the adversary's run, before `presentSrv`, as `ksndGame` does.
      let mStar? ← ext.extP cache₃ sk φStar ρStar
      let freshOrUnsat :=
        match mStar? with
        | none       => true
        | some mStar => decide (mStar ∉ st.qrs) || !kvac.holds crs φStar mStar
      pure (accepts && notHonest && freshOrUnsat)

/-- The extraction advantage of `A` with respect to extractor `ext`: the
probability that `EXTGame` returns `true`. This is `Adv^ext_{KVAC,Ext,A}` of O24
Definition 4.5, the quantity `Extractable` asks to be negligible. An `abbrev`, so
it unfolds in the Theorem 5.2 reduction. -/
noncomputable abbrev EXTAdv (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    (ext : Extractor H kvac) (A : EXTAdversary H kvac) (secParam n : Nat) : ℝ≥0∞ :=
  Pr[= true | EXTGame H kvac ext A secParam n]

/-! ## Extractability (O24 Definition 4.5) -/

/-- The extraction game as an asymptotic `SecurityGame` for a fixed attribute
count `n` and extractor `ext`: the advantage `Adv^ext` as a function of the
adversary and the security parameter. -/
noncomputable def extSecurityGame (H : HashSpec)
    (kvac : KVACSyntax (OracleComp (ZKRO H))) (ext : Extractor H kvac) (n : Nat) :
    SecurityGame (EXTAdversary H kvac) where
  advantage A secParam := EXTAdv H kvac ext A secParam n

/-- Extractability, O24 Definition 4.5: there is an extractor `Ext = (Ext.I, Ext.P)`
such that the extraction game is secure against the efficient adversaries, that is,
`Adv^ext_{KVAC,Ext,A}` is negligible in the security parameter for every p.p.t. `A`.

Unfolding `SecurityGame.secureAgainst`, this reads

  `∃ ext, ∀ A, isPPT A → negligible (fun secParam => EXTAdv H kvac ext A secParam n)`,

which matches the paper's quantifier structure. `∃ ext` is "there exists
`Ext = (Ext.I, Ext.P)`", the `∀ A` is "for any adversary `A`", the `isPPT A →`
guard renders the adjective "p.p.t." (a restricted quantifier, since there is no
type of efficient adversaries to range over), and `negligible (… EXTAdv …)` is
"`Adv^ext` is negligible in λ".

The efficiency predicate `isPPT` is an abstract parameter, exactly as VCVio's
`SecurityGame.secureAgainst` leaves it, because this development fixes no concrete
efficiency notion, that is, no probabilistic-polynomial-time bound (such as a
`PolyQueries` query-count bound), on `OracleComp` adversaries. Taking it as a
parameter renders the paper's "for any p.p.t. A" faithfully, and a concrete
instantiation supplies the efficiency notion. -/
def Extractable (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    (isPPT : EXTAdversary H kvac → Prop) (n : Nat) : Prop :=
  ∃ ext : Extractor H kvac, (extSecurityGame H kvac ext n).secureAgainst isPPT

/-! ## The `n ≤ poly(λ)` side condition (O24 Definition 4.5) -/

/-- The attribute count `n(λ)`, taken as a function of the security parameter `λ`,
is polynomially bounded: `n λ ≤ c · λ^d + c` for some constants `c, d`. This makes
O24's side condition `n ≤ poly(λ)` an explicit predicate, rather than leaving `n` a
free `Nat` independent of `λ`. -/
def PolyBounded (n : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ lam : ℕ, n lam ≤ c * lam ^ d + c

/-- A constant function is polynomially bounded. -/
theorem PolyBounded.const (k : ℕ) : PolyBounded (fun _ => k) :=
  ⟨k, 0, fun _ => by rw [pow_zero, Nat.mul_one]; exact Nat.le_add_left k k⟩

/-- If `a` and `b` are polynomially bounded, then so is their sum `fun lam => a lam + b lam`. -/
theorem PolyBounded.add {a b : ℕ → ℕ} (ha : PolyBounded a) (hb : PolyBounded b) :
    PolyBounded (fun lam => a lam + b lam) := by
  obtain ⟨c₁, d₁, h₁⟩ := ha
  obtain ⟨c₂, d₂, h₂⟩ := hb
  refine ⟨2 * (c₁ + c₂), max d₁ d₂, fun lam => ?_⟩
  have hp : ∀ d, d ≤ max d₁ d₂ → lam ^ d ≤ lam ^ max d₁ d₂ + 1 := fun d hd => by
    rcases Nat.eq_zero_or_pos lam with rfl | hl
    · rcases d with _ | d <;> simp
    · exact (Nat.pow_le_pow_right hl hd).trans (Nat.le_succ _)
  have e₁ := Nat.mul_le_mul_left c₁ (hp d₁ (le_max_left _ _))
  have e₂ := Nat.mul_le_mul_left c₂ (hp d₂ (le_max_right _ _))
  beta_reduce
  nlinarith [h₁ lam, h₂ lam, Nat.zero_le ((c₁ + c₂) * lam ^ max d₁ d₂)]

/-- If `a` and `b` are polynomially bounded, then so is their product
`fun lam => a lam * b lam`. -/
theorem PolyBounded.mul {a b : ℕ → ℕ} (ha : PolyBounded a) (hb : PolyBounded b) :
    PolyBounded (fun lam => a lam * b lam) := by
  obtain ⟨c₁, d₁, h₁⟩ := ha
  obtain ⟨c₂, d₂, h₂⟩ := hb
  refine ⟨4 * c₁ * c₂, d₁ + d₂, fun lam => ?_⟩
  have hp : ∀ d, d ≤ d₁ + d₂ → lam ^ d ≤ lam ^ (d₁ + d₂) + 1 := fun d hd => by
    rcases Nat.eq_zero_or_pos lam with rfl | hl
    · rcases d with _ | d <;> simp
    · exact (Nat.pow_le_pow_right hl hd).trans (Nat.le_succ _)
  have e₁ := hp d₁ (Nat.le_add_right _ _)
  have e₂ := hp d₂ (Nat.le_add_left _ _)
  calc a lam * b lam ≤ (c₁ * lam ^ d₁ + c₁) * (c₂ * lam ^ d₂ + c₂) :=
        Nat.mul_le_mul (h₁ lam) (h₂ lam)
    _ = c₁ * c₂ * (lam ^ (d₁ + d₂) + lam ^ d₁ + lam ^ d₂ + 1) := by ring
    _ ≤ c₁ * c₂ * (4 * lam ^ (d₁ + d₂) + 4) := Nat.mul_le_mul_left _ (by omega)
    _ = 4 * c₁ * c₂ * lam ^ (d₁ + d₂) + 4 * c₁ * c₂ := by ring

/-- If `b` is polynomially bounded and `a lam ≤ b lam` for every `lam`, then `a` is
polynomially bounded. -/
theorem PolyBounded.mono {a b : ℕ → ℕ} (hb : PolyBounded b) (h : ∀ lam, a lam ≤ b lam) :
    PolyBounded a :=
  let ⟨c, d, hb'⟩ := hb
  ⟨c, d, fun lam => (h lam).trans (hb' lam)⟩

/-- Asymptotic extractability with O24's `n ≤ poly(λ)` side condition made a proof
obligation. Here the attribute count `n(λ)` is a function of the security parameter;
for every polynomially-bounded `n` there is an extractor making the extraction game,
run at attribute count `n secParam` for each `secParam`, secure against the efficient
adversaries. A proof of `ExtractablePoly` takes an arbitrary `n` and assumes
`PolyBounded n`. Applying it to a particular attribute-count family requires a proof
of that family's polynomial bound. `Extractable` above is the fixed-`n` slice; this
ties `n` to `λ` as the paper does.

No declaration asserts `ExtractablePoly` for an abstract scheme. A theorem stating
it for every `kvac` and every `isPPT` with no premises (the former
`extractablePoly_obligation`, removed under issue #177) is false, since a scheme whose
server check accepts every presentation lets an adversary with no oracle query win
with probability one for every extractor. The clause "μCMZ is extractable" of O24
Theorem 5.10 is `ExtractablePoly` at the μCMZ instance under the negligibility of the
terms of its bound. Its unforgeability term is bounded by Theorem 5.1, whose bound
carries the constant `3/p` (p. 35). At the fixed group of the instance `p` does not
grow with `λ`, so that constant stays positive, the bound cannot establish
negligibility, and the paper's asymptotic argument needs the λ-indexed group family
of issue #148.
Theorem 5.10's inequality is stated at fixed parameters (`docs/DESIGN_ALTERNATIVES.md`,
*No obligation theorem for `ExtractablePoly`*). -/
def ExtractablePoly (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    (isPPT : EXTAdversary H kvac → Prop) : Prop :=
  ∀ n : ℕ → ℕ, PolyBounded n →
    ∃ ext : Extractor H kvac,
      (SecurityGame.mk (fun A secParam => EXTAdv H kvac ext A secParam (n secParam))
        : SecurityGame (EXTAdversary H kvac)).secureAgainst isPPT

/-! ## Cache transport for `runRO`

`runRO H c k` interprets `k` through `zkROImpl H`, whose uniform-sampling oracle never
touches the cache and whose hash oracle is VCV-io's lazy `randomOracle`. The lemmas below expose the
support of one step of each oracle and combine them into the cache transport
`runRO_support_of_le`: a run from a cache `c` replays, query by query, from any smaller
cache `c₁ ≤ c`. -/

/-- The uniform-sampling oracle of `zkROImpl` answers with a uniform sample and leaves the cache
as it found it: one step from `c` is a pair `(u, c)`, for every `u`. -/
lemma support_zkROImpl_inl_run (H : HashSpec) (n : ℕ) (c : H.spec.QueryCache) :
    support ((zkROImpl H (Sum.inl n)).run c) = Set.range (fun u => (u, c)) := by
  simp only [add_apply_inl, zkROImpl, QueryImpl.ofLift_eq_id', QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply, StateT.run_monadLift, monadLift_self,
    bind_pure_comp, support_map, support_liftM, OracleQuery.input_query, OracleQuery.cont_query,
    Set.range_id, Set.image_univ]

/-- The hash oracle `H.roImpl` on a cached point answers from the cache and leaves it
unchanged. -/
lemma roImpl_run_some (H : HashSpec) {d : H.Dom} {c : H.spec.QueryCache} {u : H.spec.Range d}
    (hc : c d = some u) : (H.roImpl d).run c = pure (u, c) :=
  QueryImpl.withCaching_run_some _ hc

/-- The hash oracle `H.roImpl` on a fresh point samples the answer uniformly and records
it. -/
lemma roImpl_run_none (H : HashSpec) {d : H.Dom} {c : H.spec.QueryCache} (hc : c d = none) :
    (H.roImpl d).run c = (fun u => (u, c.cacheQuery d u)) <$> ($ᵗ H.spec.Range d) :=
  QueryImpl.withCaching_run_none _ hc

/-- **One-step cache transport for the hash oracle.** A step of `H.roImpl` from `c` that
answers `u` and ends at `c'` can be replayed from any `c₁ ≤ c`, answering the same `u` and
ending at some `c₁' ≤ c'`. A point cached in `c₁` answers identically on both sides. A
point cached only in `c` is a fresh sample on the `c₁` side that may return the value `c`
records. A point cached in neither is the same fresh sample on both sides. -/
lemma roImpl_step_of_le (H : HashSpec) (d : H.Dom) {c₁ c : H.spec.QueryCache} (h : c₁ ≤ c)
    {u : H.spec.Range d} {c' : H.spec.QueryCache}
    (hu : (u, c') ∈ support ((H.roImpl d).run c)) :
    ∃ c₁', c₁' ≤ c' ∧ (u, c₁') ∈ support ((H.roImpl d).run c₁) := by
  rcases hcd : c d with _ | u₀
  · -- Cached in neither: the same fresh sample on both sides.
    have hc₁d : c₁ d = none := by
      rcases hc₁ : c₁ d with _ | v
      · rfl
      · exact absurd (h hc₁) (by rw [hcd]; exact (Option.some_ne_none v).symm)
    rw [roImpl_run_none H hcd, support_map, support_uniformSample, Set.image_univ] at hu
    obtain ⟨v, hv⟩ := hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
    refine ⟨c₁.cacheQuery d v, QueryCache.cacheQuery_mono h d v, ?_⟩
    rw [roImpl_run_none H hc₁d, support_map, support_uniformSample, Set.image_univ]
    exact ⟨v, rfl⟩
  · -- Cached in `c`: the step from `c` answers `u₀` and leaves the cache alone.
    rw [roImpl_run_some H hcd, support_pure, Set.mem_singleton_iff] at hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
    rcases hc₁d : c₁ d with _ | u₁
    · -- Cached only in `c`: sample the recorded value `u` on the `c₁` side.
      refine ⟨c₁.cacheQuery d u, ?_, ?_⟩
      · intro t' v ht'
        by_cases het : t' = d
        · subst het
          rw [QueryCache.cacheQuery_self] at ht'
          rw [← ht']
          exact hcd
        · rw [QueryCache.cacheQuery_of_ne _ _ het] at ht'
          exact h ht'
      · rw [roImpl_run_none H hc₁d, support_map, support_uniformSample, Set.image_univ]
        exact ⟨u, rfl⟩
    · -- Cached in both: `c₁ ≤ c` forces the same value.
      have hu₁ : u₁ = u := by
        have h' := h hc₁d
        rw [hcd] at h'
        exact (Option.some.inj h').symm
      subst hu₁
      refine ⟨c₁, h, ?_⟩
      rw [roImpl_run_some H hc₁d, support_pure]
      exact Set.mem_singleton _

/-- **One-step cache transport for `zkROImpl`.** A step of the random-oracle handler from
`c` that answers `u` and ends at `c'` can be replayed from any `c₁ ≤ c`, answering the same
`u` and ending at some `c₁' ≤ c'`. The uniform-sampling oracle ignores the cache; the hash-oracle
case is `roImpl_step_of_le`. -/
lemma zkROImpl_step_of_le (H : HashSpec) (t : ℕ ⊕ H.Dom) {c₁ c : H.spec.QueryCache}
    (h : c₁ ≤ c) {u : (ZKRO H).Range t} {c' : H.spec.QueryCache}
    (hu : (u, c') ∈ support ((zkROImpl H t).run c)) :
    ∃ c₁', c₁' ≤ c' ∧ (u, c₁') ∈ support ((zkROImpl H t).run c₁) := by
  rcases t with n | d
  · -- Uniform-sampling oracle: the cache is untouched on both sides.
    rw [support_zkROImpl_inl_run] at hu
    obtain ⟨v, hv⟩ := hu
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
    refine ⟨c₁, h, ?_⟩
    rw [support_zkROImpl_inl_run]
    exact ⟨v, rfl⟩
  · -- Hash oracle: `zkROImpl H (Sum.inr d)` is `H.roImpl d` by definition.
    exact roImpl_step_of_le H d h hu

/-- **Cache transport for `runRO`.** Any result a computation can produce when run
from a cache `c` was already possible from a smaller cache `c₁ ≤ c`, for some final
cache. The lazily sampled random oracle started from `c₁` can sample exactly the
answers `c` records, so a run from `c₁` replays the run from `c` query by query.
A hash query cached in `c₁` answers identically on both sides. One cached only in
`c` is a fresh sample on the `c₁` side that may return the cached value. One cached
in neither is the same fresh sample on both sides.

The proof is an induction on `k`, generalised over the pair `c₁ ≤ c`. Each query is
transported by `zkROImpl_step_of_le`, which re-establishes the order for the
continuation. -/
theorem runRO_support_of_le {α : Type} (H : HashSpec) {c₁ c : H.spec.QueryCache}
    (h : c₁ ≤ c) (k : OracleComp (ZKRO H) α) {a : α} {c'' : H.spec.QueryCache}
    (hm : (a, c'') ∈ support (runRO H c k)) :
    ∃ c', (a, c') ∈ support (runRO H c₁ k) := by
  induction k using OracleComp.inductionOn generalizing c₁ c c'' with
  | pure x =>
    simp only [runRO, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨c₁, by
      simp only [runRO, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]⟩
  | query_bind t k ih =>
    -- One query, then the rest: the handler steps from the cache, and the continuation
    -- runs from the cache the step leaves behind.
    have hrun : ∀ c₀ : H.spec.QueryCache, runRO H c₀ (liftM (OracleSpec.query t) >>= k) =
        (zkROImpl H t).run c₀ >>= fun p => runRO H p.2 (k p.1) := by
      intro c₀
      simp only [runRO, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [hrun, support_bind, Set.mem_iUnion₂] at hm
    obtain ⟨⟨u, cmid⟩, hu, hm⟩ := hm
    obtain ⟨cmid₁, hle, hu₁⟩ := zkROImpl_step_of_le H t h hu
    obtain ⟨c', hc'⟩ := ih u hle hm
    refine ⟨c', ?_⟩
    rw [hrun, support_bind, Set.mem_iUnion₂]
    exact ⟨(u, cmid₁), hu₁, hc'⟩

/-! ## Honest issuance for `NewUsr` oracle never fails -/

/-- Under `CorrectRO`, honest issuance for the `NewUsr` oracle never fails. Every
result of `kvac.mac` run from any cache `c` at least as large as the keygen cache
`c₁` is `some`. The game's `NewUsr` oracle runs `kvac.mac` through `liftRO` from the
cache the game state holds, which the adversary may have enlarged through direct
oracle queries and the other three oracles, so `c₁ ≤ c` is exactly the situation
at the call site. Hence the `none` branch of `extOracleImpl`'s `newUsr` is
unreachable and the counter always advances, as in O24 Figure 8's unconditional
`ctr := ctr + 1`.

The proof transports the run from `c` back to `c₁` with `runRO_support_of_le`,
rewrites `kvac.mac` to `kvac.issue … (exactPred m)`, specialises `CorrectRO` at
`φ = φ' = exactPred m` using `holds_exactPred`, and reads `σ?.isSome` off the
`∃ σ, σ? = some σ` in its `CorrectOutcome` conclusion. -/
lemma newUsr_mac_isSome (H : HashSpec) (kvac : KVACSyntax (OracleComp (ZKRO H)))
    (hcorr : CorrectRO H kvac)
    {secParam n : Nat} (hn : 0 < n)
    {crs : kvac.Crs secParam n} {c₀ : H.spec.QueryCache}
    (hsetup : (crs, c₀) ∈ support (runRO H ∅ (kvac.setup secParam n)))
    {sk : kvac.Sk crs} {pp : kvac.Pp crs} {c₁ : H.spec.QueryCache}
    (hkeys : ((sk, pp), c₁) ∈ support (runRO H c₀ (kvac.keygen crs)))
    {c : H.spec.QueryCache} (hc : c₁ ≤ c)
    {m : kvac.MsgVec crs} {c₂ : H.spec.QueryCache} {σ? : Option (kvac.Cred crs)}
    (hmac : (σ?, c₂) ∈ support (runRO H c (kvac.mac crs sk pp m))) :
    σ?.isSome := by
  -- Transport the run from `c` back to the keygen cache `c₁`.
  obtain ⟨c₂', hmac₁⟩ := runRO_support_of_le H hc _ hmac
  -- `φ_m` holds on `m`, the premise `CorrectRO` needs for `φ = φ' = exactPred m`.
  have hφ : kvac.holds crs (kvac.exactPred crs m) m = true :=
    (kvac.holds_exactPred crs m m).mpr rfl
  -- `kvac.mac … = kvac.issue … (exactPred m)`, so `hmac₁` is an issuance outcome.
  have hmac' : (σ?, c₂') ∈
      support (runRO H c₁ (kvac.issue crs sk pp m (kvac.exactPred crs m))) := by
    simpa only [KVACSyntax.mac] using hmac₁
  -- Specialise `CorrectRO` at this run and `φ = φ' = exactPred m`.
  have hout := hcorr secParam n hn crs c₀ hsetup (sk, pp) c₁ hkeys m
    (kvac.exactPred crs m) (kvac.exactPred crs m) hφ hφ
  obtain ⟨σ, hσ, _⟩ := hout σ? c₂' hmac'
  simp only [hσ, Option.isSome_some]

end KVAC.Framework
