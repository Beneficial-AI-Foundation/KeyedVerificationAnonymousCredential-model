# What a machine-checked proof found in a cryptography paper

*The KVAC team, Beneficial AI Foundation. Draft of 22 December 2026.*

## The project

Cryptography papers back their claims with security proofs, and people check those proofs by reading them. Even a careful reader can miss a mistake. So what turns up when a machine does the checking?

The KVAC project gives one answer. The team is formalizing in Lean 4 the keyed-verification anonymous credentials of Michele Orrù's paper, *Revisiting Keyed-Verification Anonymous Credentials* ([IACR ePrint 2024/1552](https://eprint.iacr.org/2024/1552)), together with their security proofs. An anonymous credential lets a person prove something about themselves without revealing who they are. Lean is a proof assistant, a program that accepts a proof only after it has checked every step.

Along the way, the team recorded each place where the formalization departs from the paper. A single report now holds that record, [Findings and lessons](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/blob/main/docs/findings/FINDINGS_AND_LESSONS.md). Here is the short version.

## What the project found

The report lists 31 findings about the paper. Some concern security bounds that miss a term, carry a term the proof never accounts for, or come with no derivation. Some are typos in equations or cross-references. In places, the scheme in a figure is not the scheme the proof analyzes. Summary theorems disagree in three places with the theorems the paper proves, and the printed proofs lack two steps.

Only three findings change an algorithm of the scheme, so an implementation has to follow them. The rest concern only the proof of a security theorem.

The finding with the largest consequence is one of those three. The paper's text calls a certain random value a generator, which is never zero. The figure of the scheme draws that value from the whole group, zero included. A draw of zero is rare, yet it makes the paper's anonymity theorem false as stated. The formalization draws the value from the nonzero elements instead.

The typos are the paper's own, and they show what a machine check adds. A reader who knows what an equation should say tends to read it that way, so a misprint goes unnoticed. Lean uses the equation exactly as printed. Most of the typos change no result, yet each of those stopped a proof until someone found it.

Papers also change between versions. A summary theorem still prints a bound from the October 2024 version, although a later revision rewrote the underlying proof with a new bound.

Not every entry reports a mistake. In places the paper says less than a proof assistant needs, so the team had to decide. The report records each of those decisions too.

## Where things stand

The team has proved some of the security results in Lean, with hypotheses or extra terms that the printed statements do not have. Other results have Lean statements with parts of their proofs still open, and a few have no Lean statement yet. The report gives the status theorem by theorem.

## What the team learned

The report also draws lessons. Here are three.

**Ask "what if it is zero?"** The question gave three findings about the scheme, including the one about the anonymity theorem. A colleague put it to the implementations, where it gave three findings in the code.

**Write the proof out in full first.** The written proofs of a lemma and its two claims yielded seven findings.

**Derive summaries from the proved theorems.** A summary theorem should come from the theorems the paper proves, with the paper's version history in hand.

## Working with AI assistants

The team used AI assistants as reviewers and as coding assistants, and their claims needed checking at the source. A track of the project ran two machine reviewers, each blind to the other, and rejected about a third of their claims. The report's advice is to treat an assistant's draft as a lead, not a finding, and to post only what a person has verified.

Assistants also copy from one another. Terms with no basis in the paper or in the literature entered the documentation through one assistant, and others copied them from file to file. For an assistant, the report says, the paper and the written proofs are the source of truth. The code base is not.

## Want the details?

The full report gives the source of every finding and names the Lean code that carries the corrections. Read it at [FINDINGS_AND_LESSONS.md](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/blob/main/docs/findings/FINDINGS_AND_LESSONS.md).
