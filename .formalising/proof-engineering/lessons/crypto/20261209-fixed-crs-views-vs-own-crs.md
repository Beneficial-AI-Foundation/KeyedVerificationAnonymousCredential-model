---
id: pe-20261209-000000-fixed-crs-views-vs-own-crs
track: crypto
kind: modeling-decision
scope: topic Theorem58 (μCMZ anonymity); any pointwise bound by proof-system game advantages at a fixed crs
status: provisional
source_command: fvs:crypto-plan
created: 2026-12-09
updated: 2026-12-09
superseded_by: ""
---

# Compare the crs model of each proof system, not only its relation, when a statement fixes the crs

## Lesson

A proof-system view whose setup returns the scheme's crs (`fun _ => pure H`) formalizes proof
systems with no crs of their own. A written, corrected statement may instead grant each proof
system its own crs, and may describe the code as sampling it. The two differ in generality, and
the general form needs a convention for where that own crs is sampled in the pointwise experiment.
An audit of such a statement should check the crs model of every proof system, not only its
relation.

## Applicability

Crypto track. Statements that bound an advantage at one instance (fixed crs `H`) by advantages
of zero-knowledge or knowledge-soundness games, as `μCMZ_anonymity` does.

## Evidence

- Oana's corrected statement of O24 Theorem 5.8: hypothesis 1 and convention 4
  (`fv-plans/Theorem58/sources/oana-THEOREM58-latex.md` L35, L107, L112).
- Lean views: `KVAC/Schemes/MicroCMZ/Anonymity.lean:181–193`;
  `KVAC/Schemes/MicroCMZ/ProofSystems.lean:43–52, 81–92` at bf095ab.
- Paper: O24 Definition 4.4 and §3.3 (ePrint 2024/1552).
- Status provisional: raised as finding P1 by the n1 planner; no adversarial eval or human ruling
  has validated it yet.

## Boundaries and Failure Modes

Does not apply when the paper's proof systems genuinely share the scheme's crs. Whether the
mismatch matters for Theorem 5.8 is a modelling decision for the project owner, not settled here.

## Reuse Checklist

- [ ] Target and assumptions match.
- [ ] Evidence is still current.
- [ ] Primary source or Lean result has not changed.

## Related Lessons

None yet.
