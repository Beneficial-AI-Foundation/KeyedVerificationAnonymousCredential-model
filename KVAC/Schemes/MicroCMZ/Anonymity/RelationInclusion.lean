/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity
import KVAC.Schemes.MicroCMZ.Anonymity.Cost

/-!
# Zero knowledge for a larger relation

Theorem 5.8 (§5.4, p. 40) is printed for "a proof system for the relation `R ⊇ R_cmz`".
`μCMZ_anonymity` and the statements over the security parameter take the zero-knowledge
advantages of `ZKP_cmz.iu` and `ZKP_cmz.p` for `R_cmz.iu` and `R_cmz.p` exactly, the
relations of the views `riuNIZKP` and `rpNIZKP`. This file shows that the exact relations
lose nothing for these two systems.

Let `rel` and `rel'` be relations with `rel ⊆ rel'`, and let one prover and one verifier be
a proof system for both. The relation enters the zero-knowledge game of §3.3 (p. 26) in one
place: the `Prove` oracle answers a query `(x, w)` when the relation holds and answers
`none` otherwise. An adversary `A` for `rel` becomes the adversary `guardAdv A` for `rel'`
that tests `rel` before each `Prove` query and answers `none` itself when the test fails.
`zkAdv_guardAdv`: with one simulator on both sides, the advantage of `A` for `rel` is the
advantage of `guardAdv A` for `rel'`. `zkAdv_riuNIZKP_eq` and `zkAdv_rpNIZKP_eq` are the
instances for `R_cmz.iu` and `R_cmz.p` at a fixed crs.

So a caller that holds a proof system zero-knowledge for some `R ⊇ R_cmz.iu`, against a set
of adversaries that contains `guardAdv A` for every `A` of interest, has the advantage that
`μCMZ_anonymity` asks for. `guardAdv A` issues at most the `Prove` queries and exactly the
random-oracle queries of `A`, and tests the smaller relation once per `Prove` query
(`guardAdv_isQueryBoundP`: the `Prove` budget and the hash budget of `A` are budgets of
`guardAdv A`). The statements over the security parameter state their premises for classes
of adversary families. A class of `EffIu` or `EffP` form asks a polynomially bounded running
time, a supplied number, and polynomially bounded budgets. The budgets pass to the guarded
family by `guardAdv_isQueryBoundP`; that the running time of the guarded family is
polynomially bounded is the caller's to show, as for every supplied running time.

Nothing of this kind holds for `ZKP_cmz.is`. Knowledge soundness for a relation
`R ⊋ R_cmz.is` gives a witness of `R`, and the simulator of Theorem 5.8 needs a witness of
`R_cmz.is` (departure 4 of `KVAC/Schemes/MicroCMZ/Anonymity.lean`).
-/

open OracleComp OracleSpec KVAC.Core KVAC.Framework

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

namespace ProofSystemFor

variable {HS : HashSpec} {Crs Stmt Witness : Type}
  (π : ProofSystemFor (OracleComp (ZKRO HS)) Crs Stmt Witness)
  (setup : ℕ → OracleComp (ZKRO HS) Crs) (rel rel' : Crs → Stmt → Witness → Prop)

/-- The handler of `guardAdv`. A `Prove` query `(x, w)` goes to the `Prove` oracle of the
relation `rel'` when `rel` holds of it, and is answered `none` otherwise. A random-oracle
query is forwarded. -/
def guardImpl (dec : (π.toNIZKPSyntax setup rel).DecidableRelation) {secParam : ℕ}
    (crs : (π.toNIZKPSyntax setup rel).Crs secParam) :
    QueryImpl (ZKAdvSpec HS (π.toNIZKPSyntax setup rel) crs)
      (OracleComp (ZKAdvSpec HS (π.toNIZKPSyntax setup rel') (secParam := secParam) crs))
  | .inl (.prove x w) =>
      letI := dec crs x w
      if (π.toNIZKPSyntax setup rel).relation crs x w then
        liftM ((ZKAdvSpec HS (π.toNIZKPSyntax setup rel') (secParam := secParam) crs).query
          (.inl (.prove x w)))
      else pure none
  | .inr q =>
      liftM ((ZKAdvSpec HS (π.toNIZKPSyntax setup rel') (secParam := secParam) crs).query
        (.inr q))

/-- A zero-knowledge adversary for the relation `rel` as an adversary for the relation
`rel'`: it runs `A` and tests `rel` before each `Prove` query (`guardImpl`). -/
def guardAdv (dec : (π.toNIZKPSyntax setup rel).DecidableRelation)
    (A : ZKAdversary HS (π.toNIZKPSyntax setup rel)) :
    ZKAdversary HS (π.toNIZKPSyntax setup rel') where
  run := fun {secParam} crs =>
    simulateQ (π.guardImpl setup rel rel' dec (secParam := secParam) crs) (A.run crs)

/-- Let `impl` and `impl'` be implementations of the `Prove` oracles of `rel` and of `rel'`.
Suppose that they agree at every query that satisfies `rel` (`hpos`) and that `impl` answers
`none` at every other query (`hneg`). Then the run of `guardAdv A` with `impl'` is the run
of `A` with `impl`. -/
private theorem zkRun_guardAdv (dec : (π.toNIZKPSyntax setup rel).DecidableRelation)
    (A : ZKAdversary HS (π.toNIZKPSyntax setup rel))
    (impl : {secParam : ℕ} → (crs : (π.toNIZKPSyntax setup rel).Crs secParam) →
      QueryImpl (ZKProveSpec HS (π.toNIZKPSyntax setup rel) crs) (StateT HS.Cache ProbComp))
    (impl' : {secParam : ℕ} → (crs : (π.toNIZKPSyntax setup rel').Crs secParam) →
      QueryImpl (ZKProveSpec HS (π.toNIZKPSyntax setup rel') crs) (StateT HS.Cache ProbComp))
    (hpos : ∀ {secParam : ℕ} (crs : Crs) (x : Stmt) (w : Witness), rel crs x w →
      impl' (secParam := secParam) crs (.prove x w) = impl (secParam := secParam) crs (.prove x w))
    (hneg : ∀ {secParam : ℕ} (crs : Crs) (x : Stmt) (w : Witness), ¬ rel crs x w →
      impl (secParam := secParam) crs (.prove x w) = pure none)
    (secParam : ℕ) :
    zkRun HS (π.toNIZKPSyntax setup rel') (π.guardAdv setup rel rel' dec A) impl' secParam =
      zkRun HS (π.toNIZKPSyntax setup rel) A impl secParam := by
  unfold zkRun
  refine bind_congr fun p => ?_
  rcases p with ⟨crs, c⟩
  dsimp only [guardAdv]
  rw [← QueryImpl.simulateQ_compose]
  congr 2
  funext q
  rcases q with ⟨x, w⟩ | q
  · by_cases h : rel crs x w
    · have e : π.guardImpl setup rel rel' dec crs (.inl (.prove x w)) =
          liftM ((ZKAdvSpec HS (π.toNIZKPSyntax setup rel') (secParam := secParam) crs).query
            (.inl (.prove x w))) := if_pos h
      rw [QueryImpl.apply_compose, e]
      exact (simulateQ_spec_query _ _).trans (hpos crs x w h)
    · have e : π.guardImpl setup rel rel' dec crs (.inl (.prove x w)) = pure none := if_neg h
      rw [QueryImpl.apply_compose, e]
      exact (hneg crs x w h).symm
  · have e : π.guardImpl setup rel rel' dec crs (.inr q) =
        liftM ((ZKAdvSpec HS (π.toNIZKPSyntax setup rel') (secParam := secParam) crs).query
          (.inr q)) := rfl
    rw [QueryImpl.apply_compose, e]
    exact simulateQ_spec_query _ _

/-- **Zero knowledge passes from a relation to every relation that it contains.** Let
`rel ⊆ rel'` (`hsub`) and let `π` with the setup `setup` be a proof system for both. For
every adversary `A` for `rel` and every simulator `sim`, the zero-knowledge advantage of `A`
for `rel` is the zero-knowledge advantage of `guardAdv A` for `rel'`, with the same
simulator. The two real games have one distribution, and so do the two simulated games. -/
theorem zkAdv_guardAdv (hsub : ∀ crs x w, rel crs x w → rel' crs x w)
    (dec : (π.toNIZKPSyntax setup rel).DecidableRelation)
    (dec' : (π.toNIZKPSyntax setup rel').DecidableRelation)
    (A : ZKAdversary HS (π.toNIZKPSyntax setup rel))
    (sim : {_ : ℕ} → Crs → Stmt → StateT HS.Cache ProbComp π.Proof) (secParam : ℕ) :
    ZKAdv HS (π.toNIZKPSyntax setup rel) dec A
        (fun {secParam} crs x => @sim secParam crs x) secParam =
      ZKAdv HS (π.toNIZKPSyntax setup rel') dec' (π.guardAdv setup rel rel' dec A)
        (fun {secParam} crs x => @sim secParam crs x) secParam := by
  have hreal := π.zkRun_guardAdv setup rel rel' dec A
    (fun crs => zkProveReal HS (π.toNIZKPSyntax setup rel) dec crs)
    (fun crs => zkProveReal HS (π.toNIZKPSyntax setup rel') dec' crs)
    (fun crs x w h => (if_pos (hsub crs x w h)).trans (if_pos h).symm)
    (fun crs x w h => if_neg h) secParam
  have hsim := π.zkRun_guardAdv setup rel rel' dec A
    (fun crs => zkProveSim HS (π.toNIZKPSyntax setup rel) dec
      (fun {secParam} crs x => @sim secParam crs x) crs)
    (fun crs => zkProveSim HS (π.toNIZKPSyntax setup rel') dec'
      (fun {secParam} crs x => @sim secParam crs x) crs)
    (fun crs x w h => (if_pos (hsub crs x w h)).trans (if_pos h).symm)
    (fun crs x w h => if_neg h) secParam
  unfold ZKAdv zkGameReal zkGameSim
  rw [hreal, hsim]

/-- `guardAdv A` makes at most as many queries of a kind as `A` makes. Let `q` be a kind of
query of `A` and `q'` a kind of query of `guardAdv A`, which agree on the queries that
`guardAdv` forwards: a `Prove` query of kind `q'` is of kind `q` (`hprove`), and so is a
random-oracle query (`hro`). If `A` makes at most `k` queries of kind `q`, then `guardAdv A`
makes at most `k` queries of kind `q'`: it forwards each query of `A` at most once, and
answers a `Prove` query that fails `rel` itself. -/
private theorem guardAdv_isQueryBoundP_of (dec : (π.toNIZKPSyntax setup rel).DecidableRelation)
    (A : ZKAdversary HS (π.toNIZKPSyntax setup rel)) (secParam : ℕ)
    (crs : (π.toNIZKPSyntax setup rel).Crs secParam)
    {q : ZKQuery HS (π.toNIZKPSyntax setup rel) (secParam := secParam) crs ⊕ (ℕ ⊕ HS.Dom) →
      Prop} [DecidablePred q]
    {q' : ZKQuery HS (π.toNIZKPSyntax setup rel') (secParam := secParam) crs ⊕ (ℕ ⊕ HS.Dom) →
      Prop} [DecidablePred q']
    (hprove : ∀ x w, q' (.inl (.prove x w)) → q (.inl (.prove x w)))
    (hro : ∀ t, q' (.inr t) → q (.inr t)) {k : ℕ}
    (hA : IsQueryBoundP (A.run (secParam := secParam) crs) q k) :
    IsQueryBoundP ((π.guardAdv setup rel rel' dec A).run (secParam := secParam) crs) q' k := by
  have h := IsQueryBoundP.simulateQ_run_StateT_of_step (q := q') hA
    (impl := QueryImpl.liftTarget
      (StateT PUnit
        (OracleComp (ZKAdvSpec HS (π.toNIZKPSyntax setup rel') (secParam := secParam) crs)))
      (π.guardImpl setup rel rel' dec crs)) ?_ PUnit.unit
  · rwa [simulateQ_liftTarget, OracleComp.liftM_run_StateT, bind_pure_comp,
      isQueryBoundP_map_iff] at h
  · intro t s
    rw [QueryImpl.liftTarget_apply, OracleComp.liftM_run_StateT, bind_pure_comp,
      isQueryBoundP_map_iff]
    rcases t with ⟨x, w⟩ | t
    · by_cases hr : rel crs x w
      · have e : π.guardImpl setup rel rel' dec crs (.inl (.prove x w)) =
            liftM ((ZKAdvSpec HS (π.toNIZKPSyntax setup rel') (secParam := secParam) crs).query
              (.inl (.prove x w))) := if_pos hr
        rw [e]
        refine (isQueryBoundP_query_iff _ _ _).2 fun ht => ?_
        rw [if_pos (hprove x w ht)]
        exact Nat.one_pos
      · have e : π.guardImpl setup rel rel' dec crs (.inl (.prove x w)) = pure none := if_neg hr
        rw [e]
        exact isQueryBoundP_pure _ _ _
    · refine (isQueryBoundP_query_iff _ _ _).2 fun ht => ?_
      rw [if_pos (hro t ht)]
      exact Nat.one_pos

/-- **The budgets of `guardAdv A`.** If `A` makes at most `kP` `Prove` queries and at most
`kH` hash queries at the crs `crs`, then so does `guardAdv A`: it forwards a `Prove` query
of `A` when `rel` holds of it and answers it `none` otherwise, and it forwards every
random-oracle query. Coin queries are not counted. -/
theorem guardAdv_isQueryBoundP (dec : (π.toNIZKPSyntax setup rel).DecidableRelation)
    (A : ZKAdversary HS (π.toNIZKPSyntax setup rel)) (secParam : ℕ)
    (crs : (π.toNIZKPSyntax setup rel).Crs secParam) {kP kH : ℕ}
    (hP : IsQueryBoundP (A.run (secParam := secParam) crs) isOwn kP)
    (hH : IsQueryBoundP (A.run (secParam := secParam) crs) isHashIn kH) :
    IsQueryBoundP ((π.guardAdv setup rel rel' dec A).run (secParam := secParam) crs) isOwn kP ∧
      IsQueryBoundP ((π.guardAdv setup rel rel' dec A).run (secParam := secParam) crs)
        isHashIn kH :=
  ⟨π.guardAdv_isQueryBoundP_of setup rel rel' dec A secParam crs (fun _ _ h => h)
      (fun _ h => nomatch h) hP,
    π.guardAdv_isQueryBoundP_of setup rel rel' dec A secParam crs (fun _ _ h => nomatch h)
      (fun _ h => h) hH⟩

end ProofSystemFor

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]
variable (HS : HashSpec) (gen : G)

/-- **`ZKP_cmz.iu` for a relation `R ⊇ R_cmz.iu`.** Let `R` contain `R_cmz.iu` (Eq. 9) at
every crs (`hR`). At the crs `H`, the zero-knowledge advantage of `A` against the view
`riuNIZKP`, the advantage of `μCMZ_anonymity`, is the zero-knowledge advantage of
`guardAdv A` against the same prover for the relation `R`, with the same simulator. -/
theorem zkAdv_riuNIZKP_eq {n : ℕ} (H : G) (π : RiuProofSystem HS G F n)
    (R : G → RiuStmt G F n → RiuWitness F n → Prop)
    (hR : ∀ H x w, riuRel gen x w = true → R H x w)
    (decR : (π.toNIZKPSyntax (fun _ => pure H) R).DecidableRelation)
    (sim : RiuSimulator HS π) (A : ZKAdversary HS (riuNIZKP HS gen H π)) (secParam : ℕ) :
    ZKAdv HS (riuNIZKP HS gen H π) (riuDecRel HS gen H π) A (riuSimToZK HS gen H π sim)
        secParam =
      ZKAdv HS (π.toNIZKPSyntax (fun _ => pure H) R) decR
        (π.guardAdv (fun _ => pure H) (fun _ x w => riuRel gen x w = true) R
          (riuDecRel HS gen H π) A)
        (fun {_} crs x => sim crs x) secParam :=
  π.zkAdv_guardAdv (fun _ => pure H) (fun _ x w => riuRel gen x w = true) R hR
    (riuDecRel HS gen H π) decR A (fun {_} crs x => sim crs x) secParam

/-- **`ZKP_cmz.p` for a relation `R ⊇ R_cmz.p`.** Let `R` contain `R_cmz.p` (Eq. 11) at every
crs (`hR`). At the crs `H`, the zero-knowledge advantage of `A` against the view
`rpNIZKP`, the advantage of `μCMZ_anonymity`, is the zero-knowledge advantage of
`guardAdv A` against the same prover for the relation `R`, with the same simulator. -/
theorem zkAdv_rpNIZKP_eq {n : ℕ} (H : G) (π : RpProofSystem HS G F n)
    (R : G → RpStmt G F n → RpWitness F n → Prop)
    (hR : ∀ H x w, rpRel gen H x w = true → R H x w)
    (decR : (π.toNIZKPSyntax (fun _ => pure H) R).DecidableRelation)
    (sim : RpSimulator HS π) (A : ZKAdversary HS (rpNIZKP HS gen H π)) (secParam : ℕ) :
    ZKAdv HS (rpNIZKP HS gen H π) (rpDecRel HS gen H π) A (rpSimToZK HS gen H π sim)
        secParam =
      ZKAdv HS (π.toNIZKPSyntax (fun _ => pure H) R) decR
        (π.guardAdv (fun _ => pure H) (fun H' x w => rpRel gen H' x w = true) R
          (rpDecRel HS gen H π) A)
        (fun {_} crs x => sim crs x) secParam :=
  π.zkAdv_guardAdv (fun _ => pure H) (fun H' x w => rpRel gen H' x w = true) R hR
    (rpDecRel HS gen H π) decR A (fun {_} crs x => sim crs x) secParam

end KVAC.Schemes.MicroCMZ
