# Decisions annex — Theorem 5.8

Decisions taken for the proof of O24 Theorem 5.8 in `THEOREM58-latex.md`, with their reasons. Page and equation numbers refer to ePrint 2024/1552, version of 27 March 2026. "`main`" means the KVAC repository's `main` at commit `83f3a00` (7 November 2026).

## D1 — The relation

**Printed.** "If $\mathsf{ZKP}$ is a proof system for the relation $\mathsf{R} \supseteq \mathsf{R}_{\mathrm{cmz}}$" (Theorem 5.8, p. 40), where $\mathsf{R}_{\mathrm{cmz}} := \mathsf{R}_{cmz.iu} \cup \mathsf{R}_{cmz.is} \cup \mathsf{R}_{cmz.p}$ (p. 35).

**What the proof uses.** In $\mathsf{H}_3$ and in $\mathsf{Sim.I}$, the extractor of $\mathsf{ZKP}_{cmz.is}$ is run on the statement $(X_0, C'', U', V')$ and the proof $\pi_{is}$, and the witness $(x_0, u)$ it returns is required to satisfy the three equations of $\mathsf{R}_{cmz.is}$ (Eq. 10): $X_0 = x_0 H$, $U' = uG$, $V' = x_0 U' + u C''$. $\mathsf{H}_4$ replaces the real user's credential $V = r(V' - sU')$ by the one computed from $(x_0, u)$; showing that the two are the same group element substitutes $V' = x_0 U' + u C''$, the third equation. $\mathsf{H}_5$ then uses only the credential computed from $(x_0, u)$.

**Why the printed hypothesis does not give it.** Knowledge soundness of a proof system for a relation $\mathsf{R}$ guarantees, except with probability $\mathrm{Adv}^{\mathrm{ksnd}}$, that the extracted witness satisfies the equations of $\mathsf{R}$. The hypothesis $\mathsf{R} \supseteq \mathsf{R}_{\mathrm{cmz}}$ admits a relation $\mathsf{R}$ containing pairs $((X_0, C'', U', V'), (x_0, u))$ in which $V' \ne x_0 U' + u C''$; knowledge soundness for such an $\mathsf{R}$ only promises a witness in $\mathsf{R}$, so $\mathsf{Ext}_{is}$ may return such a pair, and $\mathsf{H}_4$'s computation of the credential, which needs $V' = x_0 U' + u C''$, fails.

**Correction.** Replace the hypothesis by: $\mathsf{ZKP}_{cmz.iu}$, $\mathsf{ZKP}_{cmz.is}$, $\mathsf{ZKP}_{cmz.p}$ are proof systems for the relations $\mathsf{R}_{cmz.iu}$, $\mathsf{R}_{cmz.is}$, $\mathsf{R}_{cmz.p}$ of Eqs. 9–11 exactly. The proof of Theorem 5.8 uses the exactness of $\mathsf{R}_{cmz.is}$ only; Theorem 5.10, printed with the same hypothesis (p. 42), extracts from $\pi_{iu}$ and $\pi_p$ and uses the exactness of $\mathsf{R}_{cmz.iu}$ and $\mathsf{R}_{cmz.p}$.

**Decision.** State the theorem with the exact relations. This is what `μCMZ_anonymity` on `main` does. Issue #272 (Christiano, 2 November 2026; open as of 6 December 2026) proposes the reverse — restating it for $\mathsf{R} \supseteq \mathsf{R}_{\mathrm{cmz}}$ — and should be declined for the reason above.

## D2 — The extractor

**Printed.** §3.3 (p. 26): a proof system is knowledge-sound if there is an extractor $\mathsf{Ext}$ "that takes as input the random coins and the code of the p.p.t. adversary A". Definition 4.4 (p. 30): "there exists a simulator Sim = (Sim.I, Sim.P) such that, for all crs …, adversaries A, D, …". Proof of Theorem 5.8 (p. 40): $\mathsf{Sim.I}$ "invokes the extractor" of $\mathsf{ZKP}_{cmz.is}$.

**What the proof uses.** $\mathsf{Sim.I}$, after receiving $(U', V', \pi_{is})$ from $\mathsf{A}$, obtains $(x_0, u)$ by running the extractor of $\mathsf{ZKP}_{cmz.is}$ on the statement $(X_0, C'', U', V')$ and the proof $\pi_{is}$. $\mathsf{H}_3$ does the same inside the hybrid.

**Why the printed hypothesis does not give it.** In Definition 4.4, $\mathsf{Sim}$ is quantified before $\mathsf{A}$: $\mathsf{Sim.I}$ is one fixed algorithm, the same for every $\mathsf{A}$, and receives neither $\mathsf{A}$'s code nor $\mathsf{A}$'s coins. It therefore cannot run the extractor of §3.3, whose inputs are exactly those. What $\mathsf{Sim.I}$ has is the crs $H$, the public parameters, its own messages, $\mathsf{A}$'s reply $(U', V', \pi_{is})$, and the random-oracle queries of the run, which $\mathsf{Sim}$ observes since it controls the oracle (convention 3). The extractor $\mathsf{Sim.I}$ runs must be a function of these alone.

**Correction.** Add the hypothesis: $\mathsf{ZKP}_{cmz.is}$ has a straight-line extractor $\mathsf{Ext}_{is}$ — an algorithm that takes the crs $H$, a statement, a proof and the transcript of the random-oracle queries in its region of $H_p$ (D3), and outputs a witness or $\bot$ — and knowledge soundness of $\mathsf{ZKP}_{cmz.is}$ is taken with respect to $\mathsf{Ext}_{is}$: $\mathrm{Adv}^{\mathrm{ksnd}}_{\mathsf{ZKP}_{cmz.is}, \mathsf{Ext}_{is}, \mathsf{A}''}(\lambda)$ is the probability that $\mathsf{A}''$'s $\pi_{is}$ verifies and $\mathsf{Ext}_{is}$'s output does not satisfy Eq. 10. $\mathsf{Sim.I}$ and $\mathsf{H}_3$ run $\mathsf{Ext}_{is}$. The paper's own instantiation satisfies the hypothesis: §9 (p. 77) builds a straight-line extractor for Σ-protocols in the algebraic group model.

**Decision.** Adopt the hypothesis. It is a hypothesis of Theorem 5.8, forced by the quantifier order of Definition 4.4. On `main` it is the argument `extIs : RisExtractor` of `μCMZ_anonymity`, with the $\mathrm{Adv}^{\mathrm{ksnd}}$ term taken with respect to it; no change to `main` is needed.

## D3 — The random oracle

**Printed.** p. 24: "we will use two random oracles: H_p, with image over the field Z_p, and H_G"; the domain of $H_p$ is "the set of strings of arbitrary length" (p. 24), and the paper gives no domain separation between the three proof systems. Remark 5.9 (p. 42) says that extracting in the presence of simulated proofs of another type is "generally achieved … by making sure that different proof types are with respect to different setup strings (or random oracles)", for the mirror case of Theorem 5.10 and without proof. The proof of Theorem 5.8 does not mention the random oracle.

**What the proof uses.** The simulator of each proof system programs $H_p$ at the points its proof system queries (§3.3, p. 26); $\mathsf{Ext}_{is}$ reads the transcript of $H_p$ (D2). The two reductions bounding $\mathsf{H}_2$ and $\mathsf{H}_3$ are adversaries in a §3.3 game whose challenger controls $H_p$, and each must itself run a simulator that programs $H_p$:

- in $\mathsf{H}_2$, $\mathsf{D}'$ is the adversary in the zero-knowledge game of $\mathsf{ZKP}_{cmz.p}$ and runs $\mathsf{Sim}_{iu}$;
- in $\mathsf{H}_3$, $\mathsf{A}''$ is the adversary in the knowledge-soundness game of $\mathsf{ZKP}_{cmz.is}$ and runs $\mathsf{Sim}_{iu}$; the challenger runs $\mathsf{Ext}_{is}$ on its transcript.

$\mathsf{A}'$ ($\mathsf{H}_1$) runs no simulator but likewise divides the queries between itself and its challenger. An adversary cannot program the challenger's oracle.

**Why the printed hypothesis does not give it.** With the three proof systems querying $H_p$ on one domain, the points $\mathsf{Sim}_{iu}$ programs are points the challenger controls; the constructions given in $\mathsf{H}_2$ and $\mathsf{H}_3$ do not go through, and the bounds $|p_1 - p_2| \le \mathrm{Adv}^{\mathrm{zk}}$ and $|p_2 - p_3| \le \mathrm{Adv}^{\mathrm{ksnd}}$ are not established.

**Correction.** Add the hypothesis: the domain of $H_p$ is partitioned into three disjoint regions, one per proof system, and the prover, verifier, simulator and extractor of each proof system query, program or read $H_p$ only in its own region. Consequences:

- *In $\mathsf{H}_1$:* $\mathsf{A}'$ forwards the queries in the region of $\mathsf{ZKP}_{cmz.iu}$ to its challenger and answers the queries in the regions of $\mathsf{ZKP}_{cmz.is}$ and $\mathsf{ZKP}_{cmz.p}$ itself by lazy sampling; it programs nothing.
- *In $\mathsf{H}_2$:* $\mathsf{D}'$ answers the queries in the regions of $\mathsf{ZKP}_{cmz.iu}$ and $\mathsf{ZKP}_{cmz.is}$ itself, programming the first through $\mathsf{Sim}_{iu}$, and forwards the queries in the region of $\mathsf{ZKP}_{cmz.p}$ to its challenger.
- *In $\mathsf{H}_3$:* $\mathsf{A}''$ answers the queries in the regions of $\mathsf{ZKP}_{cmz.iu}$ and $\mathsf{ZKP}_{cmz.p}$ itself, programming the first through $\mathsf{Sim}_{iu}$, and forwards the queries in the region of $\mathsf{ZKP}_{cmz.is}$ to its challenger.
- *In the simulated experiment:* $\mathsf{Sim.I}$ programs the region of $\mathsf{ZKP}_{cmz.iu}$ through $\mathsf{Sim}_{iu}$ and reads the region of $\mathsf{ZKP}_{cmz.is}$ through $\mathsf{Ext}_{is}$; $\mathsf{Sim.P}$ programs the region of $\mathsf{ZKP}_{cmz.p}$ through $\mathsf{Sim}_p$.
- *Separations used:* $\mathsf{ZKP}_{cmz.iu}$ from $\mathsf{ZKP}_{cmz.p}$ ($\mathsf{H}_2$) and $\mathsf{ZKP}_{cmz.iu}$ from $\mathsf{ZKP}_{cmz.is}$ ($\mathsf{H}_3$, and $\mathsf{Sim.I}$ in the simulated experiment). The third, $\mathsf{ZKP}_{cmz.is}$ from $\mathsf{ZKP}_{cmz.p}$, is kept for uniformity with Theorem 5.10, whose mirror case uses it.
- *Equivalent formulation:* three independent random oracles, one per proof system. The regions are the formulation used here.

**Decision.** One random oracle $H_p$ with three pairwise disjoint regions. This is a hypothesis on the instantiation of Figure 9's proof systems, recorded as hypothesis 3 of the statement and in convention 3, and it is what `μCMZ_anonymity` on `main` assumes: the regions `Piu`, `Pis`, `Pp` with the confinement and pairwise-disjointness hypotheses.
