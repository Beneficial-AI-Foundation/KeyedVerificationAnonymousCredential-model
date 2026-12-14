# What Lean 4 Found When Formalizing Keyed-Verification Anonymous Credentials

*By the KVAC Team (Christiano Braga, Jin Xing Lim, Semar Augusto, Marco Stronati, Oana Ciobotaru, Callum Bannister)*

Formalizing a cryptography paper in a proof assistant is an unforgiving referee. While formalizing Michele Orrù's [*Revisiting Keyed-Verification Anonymous Credentials*](https://eprint.iacr.org/2024/1552) (ePrint 2024/1552, 27 March 2026) in Lean 4—covering the **μCMZ** credential and **μCMZ_AT** anonymous token schemes—we catalogued **30 concrete discrepancies** between the printed text and what its arguments require.

None breaks the core construction asymptotically once a few sampling fixes are applied. Most live in proofs and concrete bounds rather than the protocol itself. Still, **three findings change an algorithm of the scheme**, one makes the anonymity theorem false as stated, and several expose real proof gaps. Here are the main adjustments needed.

---

## 1. Scheme-Level Fixes Implementations Must Follow

Three issues came from asking one question of every sampled value: *"What if it is zero?"*

- **Sampling `H` from the whole group breaks anonymity (A3.3).** Section 2.1.1 introduces `G` and `H` as *generators*, yet Figure 9's `Setup` draws `H ←$ 𝔾`, allowing `H = 0` with probability `1/p`. Because Definition 4.4 quantifies anonymity *pointwise* over every `crs`, `H = 0` collapses `C_V := V' + r'H` to `V'`, letting a distinguisher holding `sk` win with advantage above `1 − 4/p` against *any* simulator. **Fix:** sample `H ←$ 𝔾^×`; no simulator rescues Theorem 5.8 without it.
- **Zero draws break strict correctness (A3.2, A3.6).** Figure 9 draws the MAC tag `U ←$ 𝔾` and three issuance/presentation scalars (`u` and two rerandomizers `r`) from `ℤ_p`, though the verifier rejects `U = 0` and `U' = 0`. Honest MACs fail with probability `1/p` (violating Definition 3.1 and Eq. 1), and honest credential runs fail with probability `1 − (1 − 1/p)^3` (contradicting §5.1). **Fix:** draw `U ←$ 𝔾^×` and the three scalars from `ℤ_p^×`.

---

## 2. The Scheme in the Figure Is Not the Scheme in the Proof

For `μCMZ_AT`, Figure 9 boxes only the user proof `π_iu` as removed, and Theorem 5.3 keeps the issuer proof `π_is` (used by the anonymity simulator). Yet Theorem 5.11's proof (p. 44) answers `Sign` with bare `(U', V')` and carries no zero-knowledge term—analyzing a core with **neither** proof (**A3.1**).

**Fix:** keep `π_is` in `μCMZ_AT`, state Theorem 5.11 for the `π_is`-free core, and bridge back via a simulation hybrid costing one `Adv^zk_cmz.is` term (verifying simulated proofs keep the forger algebraic). *(Reported to the author in August 2026.)*

---

## 3. Gaps in the Security Bounds and Reductions

### Degenerate extraction in one-more unforgeability (A1.4, A1.7, A1.8)
Claims 5.12–5.14 split forgery polynomials by variable (`u_ι`, `η`, or `x₀, xᵣ, x₁`) and claim the substituted polynomial is nonzero *"with high probability."* Yet **a nonzero monomial's coefficient can vanish identically on every winning run**:

- In **Claim 5.14 (A1.7)**, a forger using `Q` `Verify` queries to guess `η` (or `η⁻¹`) wins with probability `(Q + 1)/p` (aborting if `Xᵣ + X₁ = 0`), while `(η − g)(xᵣ + x₁)` vanishes in the embedded key variable on every win. The named 2-DL reduction falls back to `0`, so the printed bound `3(1/p + Adv^2-dl)` evaluates to `6/p` and **fails from `Q = 6`** (prime `p > 7`).
- Analogous hand-computed forgers refute extraction in **Claim 5.13 (A1.4)** (testing `x₀ + xᵣ` via `Verify`) and **Claim 5.12 (A1.8)** (guessing `x₁` against `X₁`).

Asymptotically `(Q + 1)/p` is negligible, and each specific forger is caught by another case—but the proof never bounds degenerate extraction in general. **Fix:** bound the degenerate events explicitly or redesign the case split.

### Missing and unjustified terms in UF-CMVA (A1.1–A1.3, A1.5–A1.6)
Naming each reduction in Theorem 5.1 and Lemmas 5.4–5.5 exposed five bound issues:
- Lemma 5.4 asserts `1/p` non-vanishing without derivation where degree 3 gives **`3/p`** via Schwartz–Zippel (**A1.1**), and prints an **`Adv^dl`** term with no DL reduction behind it (**A1.2**).
- Theorem 5.1 drops **`Adv^gap-dl`** from Lemma 5.5's collision branch (**A1.3**), giving a formal bound of `Adv^3-dl + Adv^gap-dl + 5/p` (not `Adv^3-dl + Adv^dl + 3/p`).
- Lemmas 5.4–5.5 write `=` instead of `≤` (**A1.5**), and Claims 5.6–5.7 write `1/p` where the event has probability `1 − 1/p` (**A1.6**).

### Missing simulator and reduction steps (A3.4–A3.5, A5.1–A5.2, A6.3)
- **Theorem 5.8's `Sim.P`** omits `xᵣU'` from `Z` (**A3.5**) and draws `U' ←$ 𝔾` while Hybrid H5 claims perfect indistinguishability from `rU ∈ 𝔾^×` (**A3.4**); sampling `u' ←$ ℤ_p^×`, setting `U' := u'G`, and adding `u'Xᵣ` fixes both.
- **Claim 5.6's simulated `Verify`** omits `U ≠ 0` (**A5.1**), accepting `(m, (0, 0))` where the real oracle rejects.
- **Claim 5.7** translates messages from `n` attributes to `1` in the AGM, but omits translating **algebraic representations** (**A5.2**).
- **Theorem 5.10** leaves two points to tighten: its printed bound fails in the full multi-user Figure 8 game under malleable proofs (the proof covers only the single-user setting), and recovering `Z` from the RO trace omits a `(q_P + 1)/p` fresh-challenge term.

---

## 4. Overview Drift and Algebraic Slips

Early summary theorems drifted across ePrint revisions (October 2024, February 2025, March 2026):
- **Theorem 1** prints `Adv^simex` where **Theorem 5.8** prints `Adv^ksnd` (**A4.1**), relying on Remark 5.9's unproven Schnorr-only argument despite Theorem 5.8's generic statement.
- **Theorem 5.3** charges `Adv^zk_cmz.iu` to `μCMZ_AT` though it never sends `π_iu` (**A4.2**), and retains October 2024's one-more bound after February 2025 rewrote Theorem 5.11; Theorem 1 drops Theorem 5.11's `Adv^gap-dl` and `(q + 6)/p` terms (**A4.3**).

Finally, **11 algebraic and cross-reference typos (A2.1–A2.11)**—dropped factors and a missing `X''` in Eqs. 13–14, a sign flip and misplaced inverse in Claim 5.6, omitted `Xᵣ` in Claims 5.6–5.7, a wrong subscript in Hybrid H2, and Lemmas 5.4–5.5 crediting `Help` to Theorem 5.11 instead of 5.10—surfaced immediately when Lean refused to couple the games.

---

## Status

Our formalization is ongoing: Claim 5.14 is proved with its degenerate-event term, the `n = 1` bound of Theorem 5.11 is proved from Claims 5.12–5.14, and Lemma 5.4 is assembled over two admitted lemmas; the remaining security theorems are stated with `sorry` while proofs close. Full details live in [`docs/findings/FINDINGS_AND_LESSONS.md`](https://github.com/Beneficial-AI-Foundation/KeyedVerificationAnonymousCredential-model/blob/main/docs/findings/FINDINGS_AND_LESSONS.md).
