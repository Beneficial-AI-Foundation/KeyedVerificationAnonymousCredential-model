/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Semar Augusto
-/
import KVAC.Schemes.MicroCMZ.Anonymity

/-!
# Algebra of the last hybrids of Theorem 5.8

The proof of Theorem 5.8 (O24 §5.4, p. 41) ends with the hybrids H4 and H5. They replace the
commitment `C'` and the presentation elements by uniform ones, at no cost. In H4 the user
computes the credential from the witness `(x₀, u)` that the extractor returns in H3. This
file holds the facts about the scalars `F` and the group `G` on which these hybrids rest, and
one fact about distributions of `ProbComp` programs. No statement here mentions a game.

- `smul_bijective_of_ne_zero`. For `g ≠ 0`, the map `a ↦ a • g` is a bijection from `F` to
  `G`.
- `x0_pin`. For `H ≠ 0`, the scalar `x₀` with `X₀ = x₀ • H` is unique. So the `x₀` that the
  extractor returns is the key's.
- `extract_unblind_eq`. For a witness of `R_cmz.is` for the statement
  `(X₀, C' + Xᵣ, U', V')`, the unblinded pair `(U', V' - s • U')` satisfies the MAC equation
  of the key.
- `pedersen_bij`. For `gen ≠ 0`, the commitment map `s ↦ Σᵢ mᵢ • Xᵢ + s • gen` is a
  bijection from `F` to `G`. So the commitment of a uniform `s` is uniform.
- `evalDist_bind_uniform_bijective`. A uniform sample sent through a bijection and given to
  a continuation has the distribution of a uniform sample of the target type given to it.
-/

open OracleComp OracleSpec

set_option autoImplicit false

namespace KVAC.Schemes.MicroCMZ

open KVAC.Core

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
variable {G : Type} [DecidableEq G] [SampleableGroup F G]

/-- For every `g ≠ 0`, the map `a ↦ a • g` from the scalars `F` to the group `G` is a
bijection. -/
theorem smul_bijective_of_ne_zero (g : G) (hg : g ≠ 0) :
    Function.Bijective (fun a : F => a • g) := by
  refine ⟨smul_left_injective F hg, fun h => ?_⟩
  have htop : AddSubgroup.zmultiples g = ⊤ :=
    (IsSimpleAddGroup.eq_bot_or_eq_top_of_normal (AddSubgroup.zmultiples g)
      inferInstance).resolve_left (by simpa using hg)
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (htop ▸ AddSubgroup.mem_top h)
  exact ⟨(k : F), by simpa [Int.cast_smul_eq_zsmul] using hk⟩

/-- Let `H ≠ 0`. If `x₀ • H = x₀' • H`, then `x₀ = x₀'`. In hybrid H3 of Theorem 5.8
(O24 §5.4, p. 41) the extractor returns a scalar `x₀'` with `X₀ = x₀' • H`, and the key has
`X₀ = x₀ • H`. So the extracted scalar is the key's `x₀`. -/
theorem x0_pin (H : G) (hH : H ≠ 0) (x₀ x₀' : F) (h : x₀ • H = x₀' • H) : x₀ = x₀' :=
  smul_left_injective F hH h

/-- The unblinding identity of hybrid H4 of Theorem 5.8 (O24 §5.4, p. 41). Let `H ≠ 0`. Let
`sk = (x₀, xᵣ, x)` be a key with the public parameters `pp = (x₀ • H, xᵣ • gen, (xᵢ • gen)ᵢ)`,
the ones that `keygen H gen` returns with `sk` (`mem_support_keygen`). Let
`C' = Σᵢ mᵢ • Xᵢ + s • gen` be the user's commitment to `m`, and let `w` be a witness of
`R_cmz.is` for the statement `(X₀, C' + Xᵣ, U', V')`. Then
`V' - s • U' = (x₀ + xᵣ + Σᵢ xᵢ * mᵢ) • U'`. So the unblinded pair `(U', V' - s • U')`
satisfies the MAC equation of `verify` for `sk` and `m`. The first component of `w` is not
assumed to be `x₀`: it equals `x₀` by `x0_pin`. -/
theorem extract_unblind_eq {n : ℕ} (gen H : G) (hH : H ≠ 0) (sk : Key F n) (pp : Params G n)
    (hpp : pp = (sk.1 • H, sk.2.1 • gen, fun i => sk.2.2 i • gen)) (m : Fin n → F) (s : F)
    (U' V' : G) (w : RisWitness F)
    (hw : risRel gen H (pp.1, ((∑ i, m i • pp.2.2 i) + s • gen) + pp.2.1, U', V') w = true) :
    V' - s • U' = (sk.1 + sk.2.1 + ∑ i, sk.2.2 i * m i) • U' := by
  obtain ⟨x₀', u⟩ := w
  obtain ⟨x₀, xᵣ, x⟩ := sk
  subst hpp
  obtain ⟨hU, hX, hV⟩ := of_decide_eq_true hw
  have hx : x₀ = x₀' := x0_pin H hH x₀ x₀' hX
  subst hx hU hV
  have hsum : (∑ i, m i • (x i • gen)) = (∑ i, x i * m i) • gen := by
    simp only [Finset.sum_smul, smul_smul, mul_comm]
  dsimp only
  rw [hsum]
  module

/-- Let `gen ≠ 0`. For every attribute vector `m` and all bases `X`, the commitment map
`s ↦ Σᵢ mᵢ • Xᵢ + s • gen` is a bijection from the scalars `F` to the group `G`. So the
commitment `C'` of a uniform `s` is uniform in `G`, as is the `C'` that the simulator of
Theorem 5.8 samples (O24 §5.4, p. 41, hybrid H4). -/
theorem pedersen_bij {n : ℕ} (gen : G) (hgen : gen ≠ 0) (X : Fin n → G) (m : Fin n → F) :
    Function.Bijective fun s : F => (∑ i, m i • X i) + s • gen :=
  (AddGroup.addLeft_bijective (∑ i, m i • X i)).comp (smul_bijective_of_ne_zero gen hgen)

/-- Let `α` and `β` be two types with uniform sampling, `α` finite. Let `f : α → β` be a
bijection and `k` a continuation. A uniform sample of `α` sent through `f` and given to `k`
has the distribution of a uniform sample of `β` given to `k`. It is VCVio's
`probOutput_bind_bijective_uniform_cross` as an equality of distributions. -/
theorem evalDist_bind_uniform_bijective {α β γ : Type} [SampleableType α] [SampleableType β]
    [Finite α] (f : α → β) (hf : Function.Bijective f) (k : β → ProbComp γ) :
    𝒟[($ᵗ α : ProbComp α) >>= fun a => k (f a)] = 𝒟[($ᵗ β : ProbComp β) >>= k] := by
  have h := probOutput_bind_bijective_uniform_cross (α := α) f hf k
  exact evalDist_ext h

end KVAC.Schemes.MicroCMZ
