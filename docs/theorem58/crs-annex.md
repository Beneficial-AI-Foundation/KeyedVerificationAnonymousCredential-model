# CRS annex — the credential crs $(\Gamma, H)$ and the proof-system crs

Companion to THEOREM58-latex.md (convention 4) and decisions-annex.md. It records how the fixed credential crs $(\Gamma, H)$ of Definition 4.4 is reconciled with the proof-system crs that the §3.3 games sample, and why the order of quantifiers is not in conflict.

## What §3.3 defines

§3.3 (pp. 25–26) defines zero knowledge and knowledge soundness for *a proof system for a relation* $\mathsf{R}$. Its games begin with $\mathrm{crs} \leftarrow \mathsf{ZKP.S}(1^\lambda)$: the proof system's setup samples its proof-system crs. §3.3 says nothing about $H$; it has no $H$. $H$ enters only because two of the three relations of $\mu\mathsf{CMZ}$, Eqs. 10 and 11, mention it.

Two things are called crs. Figure 9's setup returns the credential crs $(\Gamma, H)$ of $\mu\mathsf{CMZ}$ itself, over which Definition 4.4 quantifies; §3.3 gives each proof system a crs of its own, output by its setup. Below, "credential crs" and "proof-system crs" keep them apart.

## Two readings

There are two ways to read "$\mathsf{ZKP}_{cmz.is}$ is a proof system for $\mathsf{R}_{cmz.is}$":

- (α) $H$ is part of what $\mathsf{ZKP.S}$ samples. Then the probabilities defining $\mathrm{Adv}^{\mathrm{zk}}$ and $\mathrm{Adv}^{\mathrm{ksnd}}$ include the sampling of $H$, and the resulting advantages do not in general establish the bound that Definition 4.4 requires at each fixed $H$ separately: a large advantage at one $H$ can be hidden by small advantages at the others (convention 4, third paragraph). Under (α) the theorem would not follow from its hypotheses.
- (β) $H$ is a parameter of the relation: for each $H \in \mathbb{G}^{\times}$ there is a relation $\mathsf{R}^{H}_{cmz.is}$, and $\mathsf{ZKP}_{cmz.is}$ is a proof system for it; $\mathsf{ZKP.S}$ samples only the proof-system crs (empty for the paper's Fiat–Shamir protocol, §9). That proof-system crs is sampled once the credential crs $(\Gamma, H)$ is fixed; it may depend on the credential crs $(\Gamma, H)$ and on nothing else. The §3.3 games are then the §3.3 games of *that* proof system, verbatim — nothing in §3.3 is altered by this reading of $H$ (D2's straight-line extractor is a separate hypothesis), it is simply instantiated with a family of relations indexed by $H$, exactly as it would be instantiated with any other relation.

The proof takes (β): hypothesis 1 ("at the credential crs $(\Gamma, H)$"), convention 4's first bullet, and the where-clause of the statement.

## Order of quantifiers under (β)

Under (β) the quantifiers are: for every $H$, the §3.3 game is played; its setup samples the proof-system crs, then the adversary plays. $H$ is fixed before the game starts, in the same position as the relation itself. This contradicts nothing in §3.3, because §3.3 quantifies over "the proof system", and the proof system at $H$ is one proof system.

Where (β) is used inside the games: $\mathrm{Prove}_b$ checks membership in $\mathsf{R}$ at this $H$ (the constructions of $\mathsf{A}'$ and $\mathsf{D}'$), $\mathsf{Sim}_{iu}$ and $\mathsf{Sim}_p$ simulate at this $H$, $\mathsf{Ext}_{is}$ extracts at this $H$ and is given the credential crs $(\Gamma, H)$ and the proof-system crs of $\mathsf{ZKP}_{cmz.is}$ (hypothesis 2); all these are consistent with the relation being fixed at $H$.

## What is certain and what is a convention

Certain: the formulation (β) is consistent with §3.3 as the paper states it, with no change to §3.3's games or their quantifier order on account of $H$, and it is the only one of the two readings under which the printed inequality follows.

Not claimed: that the paper *intended* (β). The paper is silent on whether $H$ is fixed before the §3.3 games or sampled inside them (convention 4, first paragraph), which is why (β) is recorded as a convention and not as a reading of the text.

## The Lean on `main` (83f3a00)

The Lean does (β) literally: `riuNIZKP H π`, `risNIZKP H π`, `rpNIZKP H π` (KVAC/Schemes/MicroCMZ/Anonymity.lean ll. 181–193) are proof systems at a fixed $H$, and their `setup := fun _ => pure H` returns $H$ deterministically — the §3.3 games at that $H$ with an empty proof-system crs. The module docstring records this as its departure 5 (ll. 125–135): the views return the $H$ of the statement from setup, so the three advantages of the bound are taken at the $H$ of the anonymity game.

Under (β) each proof system works with two crs: the fixed credential crs $(\Gamma, H)$, and its own proof-system crs, sampled by its setup and given to all parties (convention 4). $\mathsf{Ext}_{is}$ is a component of $\mathsf{ZKP}_{cmz.is}$, so in the general case it receives both. For the paper's Fiat–Shamir protocol (§9), the proof-system crs is empty and the credential crs $(\Gamma, H)$ is its entire crs input.
