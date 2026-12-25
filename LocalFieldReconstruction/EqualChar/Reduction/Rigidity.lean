module

public import LocalFieldReconstruction.AbsoluteGaloisGroup.ArtinSchreierExtension
public import LocalFieldReconstruction.LaurentSeries.ArtinSchreierRigidity
public import LocalFieldReconstruction.Basic
public import LocalFieldReconstruction.LocalField.CohenStructure

/-!
# Field isomorphisms inducing the same map of maximal pro-`p` quotients

Let `K₀`, `K₁` be fields of characteristic `p`, with `K₁` a local field. Two field isomorphisms
`f f' : K₀ ≃+* K₁`, extended to isomorphisms `θ`, `θ'` of algebraic closures, that induce the same
isomorphism of maximal pro-`p` quotients `ProPQuotient K₀ p ≃ ProPQuotient K₁ p` are equal, unless
`p = 2` and the residue field of `K₁` is `𝔽₂`: the uniqueness that lets the isomorphisms of the
pro-`p` theorem for the finite extensions of `K₀` be glued into one for the absolute Galois group
([Abrashkin 2010, p.2][Abrashkin2010]).

The proof reads off the extensions of degree `p`. For `x ∈ K₀` and a root `y` of `Y ^ p - Y - x`,
every `σ` over `K₀` moves `y` by an element `n` of the prime field, and the conjugates of `σ` by `θ`
and `θ'` move `θ y` and `θ' y` by the same `n`. They agree up to the kernel of the maximal pro-`p`
quotient of `K₁`, which fixes every root of an Artin–Schreier polynomial over `K₁`, since the
automorphisms fixing one form an open normal subgroup with quotient of exponent `p`. So `θ y - θ' y`
is fixed by the whole absolute Galois group of `K₁`, and lies in `K₁`, being separable; hence
`f x - f' x` lies in `℘(K₁) = {a ^ p - a}`. The automorphism `f'⁻¹ ∘ f` of `K₁` then moves every
element by an element of `℘(K₁)`, so it is the identity by Artin–Schreier rigidity
(`LocalFieldReconstruction.LaurentSeries.ArtinSchreierRigidity`), carried to `K₁` through a Laurent
series presentation (`LocalFieldReconstruction.LocalField.CohenStructure`). The facts on
Artin–Schreier extensions this uses are in
`LocalFieldReconstruction.AbsoluteGaloisGroup.ArtinSchreierExtension`.

## Main statements

* `LocalFieldReconstruction.eq_refl_of_forall_exists_pow_sub_vle`: Artin–Schreier rigidity for a
  local field of characteristic `p`.
* `LocalFieldReconstruction.eq_of_mk_conjugate_eq`: the uniqueness.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
-/

@[expose] public section

open ValuativeRel IsLocalRing HahnSeries WithZero
open scoped LaurentSeries

namespace LocalFieldReconstruction

section LocalField

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]

/-- **Artin–Schreier rigidity** for a local field `L` of characteristic `p`: an automorphism `ε`
of `L` such that each `ε x - x` lies in `℘(L) = {y ^ p - y}` up to an element of valuation at
most that of a fixed `c ≠ 0` is the identity, unless `p = 2` and the residue field is `𝔽₂`. -/
theorem eq_refl_of_forall_exists_pow_sub_vle (hk : p ≠ 2 ∨ 2 < Nat.card 𝓀[L])
    (ε : L ≃+* L) {c : L} (hc : c ≠ 0)
    (hε : ∀ x : L, ∃ y : L, ε x - x - (y ^ p - y) ≤ᵥ c) : ε = RingEquiv.refl L := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  set e := laurentSeriesEquiv p hπ
  set ε' : 𝓀[L]⸨X⸩ ≃+* 𝓀[L]⸨X⸩ := (e.trans ε).trans e.symm
  have hc' : e.symm c ≠ 0 := by simpa using hc
  have key : ε' = RingEquiv.refl _ := by
    refine eq_refl_of_forall_exists_pow_sub p ε' hk (e.symm c).order fun x ↦ ?_
    obtain ⟨y, hy⟩ := hε (e x)
    refine ⟨e.symm y, fun j hj ↦ ?_⟩
    have hle := (vle_map_iff e.symm _ _).mpr hy
    rw [(Valued.v : Valuation 𝓀[L]⸨X⸩ ℤᵐ⁰).vle_iff_le,
      TauCeti.LaurentSeries.valuation_eq_exp_neg_order hc',
      LaurentSeries.valuation_le_iff_coeff_lt_eq_zero] at hle
    have := hle j hj
    simpa [ε', map_sub, map_pow, sub_eq_zero] using this
  ext x
  have := congrArg (fun φ : 𝓀[L]⸨X⸩ ≃+* 𝓀[L]⸨X⸩ ↦ e (φ (e.symm x))) key
  simpa [ε'] using this

end LocalField

section Uniqueness

open Polynomial

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]

/-- `conjugate hθ σ` acts as `θ.symm`, then `σ`, then `θ`. -/
theorem galoisAut_conjugate_apply {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (σ : Field.absoluteGaloisGroup K₀) (y : AlgebraicClosure K₁) :
    galoisAut (conjugate hθ σ) y = θ (galoisAut σ (θ.symm y)) :=
  rfl

/-- Every element of the absolute Galois group of `K₁` is a conjugate by `θ`. -/
theorem exists_conjugate_eq {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (τ : Field.absoluteGaloisGroup K₁) : ∃ σ, conjugate hθ σ = τ := by
  refine ⟨AlgEquiv.ofCommutes (e := (θ.trans (galoisAut τ).toRingEquiv).trans θ.symm)
    fun a ↦ ?_, ?_⟩
  · simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv, hθ, AlgEquiv.commutes]
    rw [← hθ, RingEquiv.symm_apply_apply]
  · apply AlgEquiv.ext
    intro y
    change θ (θ.symm (galoisAut τ (θ (θ.symm y)))) = galoisAut τ y
    rw [RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

variable (p : ℕ) [hp : Fact p.Prime] [CharP K₀ p] [CharP K₁ p]

include p in
/-- Two field isomorphisms `f`, `f'`, extended to the algebraic closures by `θ`, `θ'`, induce the
same isomorphism of maximal pro-`p` quotients only when every `f x - f' x` is an Artin–Schreier
value `a ^ p - a`. -/
theorem exists_pow_sub_eq_of_mk_conjugate_eq {f f' : K₀ ≃+* K₁}
    {θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a))
    (h : ∀ σ, (QuotientGroup.mk (conjugate hθ σ) : ProPQuotient K₁ p) =
      QuotientGroup.mk (conjugate hθ' σ))
    (x : K₀) : ∃ a : K₁, f x - f' x = a ^ p - a := by
  obtain ⟨y, hy⟩ : ∃ y : AlgebraicClosure K₀, y ^ p - y = algebraMap K₀ _ x := by
    have hdeg : (X ^ p - X - Polynomial.C (algebraMap K₀ (AlgebraicClosure K₀) x)).degree ≠ 0 := by
      refine degree_ne_of_natDegree_ne ?_
      rw [natDegree_sub_C, natDegree_X_pow_sub_X hp.out.one_lt]
      exact hp.out.ne_zero
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨y, sub_eq_zero.mp ?_⟩
    simpa using hy
  set y₁ := θ' y
  set y₂ := θ y
  have hy₁ : y₁ ^ p - y₁ = algebraMap K₁ _ (f' x) := by
    rw [← hθ', ← hy, map_sub, map_pow]
  have hy₂ : y₂ ^ p - y₂ = algebraMap K₁ _ (f x) := by
    rw [← hθ, ← hy, map_sub, map_pow]
  have hfix : ∀ τ : Field.absoluteGaloisGroup K₁, galoisAut τ (y₂ - y₁) = y₂ - y₁ := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_conjugate_eq hθ' τ
    obtain ⟨n, hn⟩ := exists_natCast_eq_sub_of_pow_sub_self p hy (galoisAut σ)
    have h1 : galoisAut (conjugate hθ' σ) y₁ = y₁ + n := by
      rw [galoisAut_conjugate_apply, RingEquiv.symm_apply_apply, eq_add_of_sub_eq hn, map_add,
        map_natCast, add_comm]
    have h2 : galoisAut (conjugate hθ σ) y₂ = y₂ + n := by
      rw [galoisAut_conjugate_apply, RingEquiv.symm_apply_apply, eq_add_of_sub_eq hn, map_add,
        map_natCast, add_comm]
    have hκ : (conjugate hθ σ)⁻¹ * conjugate hθ' σ ∈ proPKernel K₁ p :=
      QuotientGroup.eq.mp (h σ)
    have h3 := galoisAut_apply_of_mem_proPKernel p hy₂ hκ
    have h4 : galoisAut (conjugate hθ' σ) y₂ = y₂ + n := by
      have hc : conjugate hθ' σ = conjugate hθ σ * ((conjugate hθ σ)⁻¹ * conjugate hθ' σ) := by
        group
      rw [hc]
      change galoisAut (conjugate hθ σ)
        (galoisAut ((conjugate hθ σ)⁻¹ * conjugate hθ' σ) y₂) = _
      rw [h3, h2]
    rw [map_sub, h4, h1]
    ring
  have hsep : y₂ - y₁ ∈ separableClosure K₁ (AlgebraicClosure K₁) :=
    sub_mem (mem_separableClosure_of_pow_sub_self p hy₂)
      (mem_separableClosure_of_pow_sub_self p hy₁)
  obtain ⟨a, ha⟩ := mem_range_of_forall_galoisAut_apply_eq hsep hfix
  refine ⟨a, (algebraMap K₁ (AlgebraicClosure K₁)).injective ?_⟩
  rw [map_sub, map_sub, map_pow, ha, ← hy₂, ← hy₁, sub_pow_char]
  ring

variable [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

include p in
/-- **Uniqueness**: two field isomorphisms `f`, `f'` from `K₀` to a local field `K₁` of
characteristic `p` that, extended to the algebraic closures, induce the same isomorphism of maximal
pro-`p` quotients are equal, unless `p = 2` and the residue field of `K₁` is `𝔽₂`
([Abrashkin 2010, p.2][Abrashkin2010]). -/
theorem eq_of_mk_conjugate_eq (hk : p ≠ 2 ∨ 2 < Nat.card 𝓀[K₁]) {f f' : K₀ ≃+* K₁}
    {θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a))
    (h : ∀ σ, (QuotientGroup.mk (conjugate hθ σ) : ProPQuotient K₁ p) =
      QuotientGroup.mk (conjugate hθ' σ)) :
    f = f' := by
  set ε : K₁ ≃+* K₁ := f'.symm.trans f
  have hε : ε = RingEquiv.refl K₁ := by
    refine eq_refl_of_forall_exists_pow_sub_vle p hk ε one_ne_zero fun x ↦ ?_
    obtain ⟨a, ha⟩ := exists_pow_sub_eq_of_mk_conjugate_eq p hθ hθ' h (f'.symm x)
    rw [RingEquiv.apply_symm_apply] at ha
    refine ⟨a, ?_⟩
    have : ε x - x - (a ^ p - a) = 0 := by
      simp only [ε, RingEquiv.trans_apply]
      rw [ha, sub_self]
    rw [this]
    exact zero_vle _
  ext x
  have := congrArg (fun φ : K₁ ≃+* K₁ ↦ φ (f' x)) hε
  simpa [ε] using this

end Uniqueness

end LocalFieldReconstruction
