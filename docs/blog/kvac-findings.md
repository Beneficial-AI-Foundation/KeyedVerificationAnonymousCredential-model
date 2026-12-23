# What a machine-checked proof found in a cryptography paper

*The KVAC team, Beneficial AI Foundation. Draft of 22 December 2026.*

## The project

Cryptography papers back their claims with security proofs, and people check those proofs manually. Even a careful reader can miss a mistake. So what turns up when a machine does the checking?

The KVAC project gives one answer. Our team has formalized in Lean 4 most of the keyed-verification anonymous credentials from Michele Orrù's paper, *Revisiting Keyed-Verification Anonymous Credentials* ([IACR ePrint 2024/1552](https://eprint.iacr.org/2024/1552)), together with their security proofs. An anonymous credential lets someone prove a statement about themselves without revealing who they are. Lean is a proof assistant: a program that accepts a proof only after checking every step.

Along the way, we recorded every place where the formalization departs from the paper. A single report, [Findings and lessons](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/blob/main/docs/findings/FINDINGS_AND_LESSONS.md), now holds that record. Here is the short version.

## What the project found

The report lists 31 findings about the paper. They include security bounds that miss a term, carry a term the proof never accounts for, give a constant without derivation, or state an equality or probability the wrong way around. Others are typos in equations and cross-references, mismatches between a scheme's figure and what a proof or simulator actually uses, three places where summary theorems disagree with the theorems the paper proves, and two steps missing from the printed proofs.

Only three findings change an algorithm of the scheme, so an implementation has to follow them. The rest affect only the security proofs.

The finding with the largest consequence is one of those three. The paper's text describes a certain random value as a generator, which is never zero, but the figure draws it from the whole group, zero included. Drawing zero is rare (probability 1/*p*), yet it makes the paper's anonymity theorem false as stated. The formalization draws the value from the nonzero elements instead. A corrected statement of the theorem, with a complete written proof, now exists, and Lean proves the corrected theorem.

The typos are the paper's own, and they illustrate what a formalization catches. A reader who knows what an equation is supposed to say tends to read it that way, so a misprint slips past. Lean takes the equation literally. Most of the typos do not change any theorem statement, yet they blocked our proofs until someone spotted them—and the rest were caught during review or while writing the proofs out in full before Lean reached them.

Papers also drift between versions. A summary theorem still prints a bound from the October 2024 version, even though a later revision rewrote the underlying proof with a different bound.

Not every entry reports a mistake. Where the paper leaves something underspecified for a proof assistant, the team had to make a choice. The report documents those design decisions as well.

## Where things stand

Some security results are now proved in Lean, with hypotheses or extra terms that do not appear in the printed statements. Other results have Lean statements with parts of their proofs still open, and a few do not yet have a Lean statement. The report gives the status theorem by theorem.

## What the team learned

The report also distills several lessons. Here are three.

**Ask "what if it is zero?"** That single question turned up three findings across the scheme and its simulator, including the one that breaks the anonymity theorem as stated. When a colleague, prompted by that finding, asked the same question of the implementations, it turned up three findings in the code.

**Write the proof out in full first.** Writing out the proofs of one lemma and its two claims uncovered seven findings before formalization finished. The same method carried the anonymity theorem: a corrected statement with a complete written proof came first ([docs/theorem58](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/tree/main/docs/theorem58)), and the Lean proof follows it.

**Derive summaries from the proved theorems.** A summary theorem should be derived directly from the theorems the paper proves, with the paper's version history in hand.

## Working with AI assistants

We used AI assistants as reviewers and coding assistants, and their output always had to be checked against the source. On one track, two machine reviewers worked blind to each other, and we rejected about a third of their claims. Treat an assistant's draft as a lead, not a finding, and publish only what a person has verified.

Assistants also propagate each other's phrasing. Terms with no basis in the paper or the literature entered the documentation through one assistant and were copied from file to file by others. For an assistant, the paper and the written proofs are the source of truth—the code base is not.

## Want the details?

The full report links each finding to its source and names the Lean declarations that carry the corrections. Read it at [FINDINGS_AND_LESSONS.md](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/blob/main/docs/findings/FINDINGS_AND_LESSONS.md).
