module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import LocalFieldReconstruction.LocalField.PadicStructure

/-!
# Valuations of a `p`-adic field read in `ℂ_[p]`

Let `K` be a nonarchimedean local field finite over `ℚ_[p]`. Composing the isomorphism
`LocalFieldReconstruction.algebraicClosurePadicEquiv K p` of `AlgebraicClosure K` onto
`PadicAlgCl p` with the inclusion into `ℂ_[p]` embeds `AlgebraicClosure K` in `ℂ_[p]`
(`LocalFieldReconstruction.padicComplexEmbedding K p`, written `ι` below). On every algebraic
extension `M` of `K` embedded in `AlgebraicClosure K`, `x ↦ ‖ι x‖` defines the valuation of `M`
up to equivalence, by the uniqueness of the extension of the valuation of `K`
(`TauCeti.algebraicExtensionValuation_isEquiv`); on `K` it extends the valuation of `ℚ_[p]`,
hence is equivalent to that of `K` by the same uniqueness.

The norm of a finite Galois extension `M'` of `M` is likewise expressed in `AlgebraicClosure K`, as
a product of conjugates.

## Main definitions

* `LocalFieldReconstruction.padicComplexEmbedding K p`: the embedding of `AlgebraicClosure K` in
  `ℂ_[p]`.

## Main statements

* `LocalFieldReconstruction.valuation_le_valuation_iff_norm_le`: for an algebraic extension `M`
  of `K` with an embedding `g` into `AlgebraicClosure K`, `valuation M a ≤ valuation M b` if and
  only if `‖ι (g a)‖ ≤ ‖ι (g b)‖`.
* `LocalFieldReconstruction.coe_algebraNorm_eq_prod`: the norm of a finite Galois extension of
  intermediate fields of `AlgebraicClosure K` is the product of the conjugates.
-/

@[expose] public section

open ValuativeRel TauCeti

namespace LocalFieldReconstruction

section Embedding

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [TauCeti.FinitePadicExtension K p]

/-- The embedding of `AlgebraicClosure K` in `ℂ_[p]`, through the isomorphism
`LocalFieldReconstruction.algebraicClosurePadicEquiv K p` onto `PadicAlgCl p`. -/
noncomputable def padicComplexEmbedding : AlgebraicClosure K →ₐ[ℚ_[p]] ℂ_[p] :=
  (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp
    (algebraicClosurePadicEquiv K p).toAlgHom

variable {K p}

/-- `LocalFieldReconstruction.padicComplexEmbedding K p` is
`LocalFieldReconstruction.algebraicClosurePadicEquiv K p` followed by the inclusion. -/
theorem padicComplexEmbedding_apply (x : AlgebraicClosure K) :
    padicComplexEmbedding K p x = (algebraicClosurePadicEquiv K p x : ℂ_[p]) :=
  rfl

/-- The norm of `LocalFieldReconstruction.padicComplexEmbedding K p x` in `ℂ_[p]` is that of its
image in `PadicAlgCl p`. -/
theorem norm_padicComplexEmbedding (x : AlgebraicClosure K) :
    ‖padicComplexEmbedding K p x‖ = ‖algebraicClosurePadicEquiv K p x‖ :=
  PadicComplex.norm_extends p _

/-- On `K`, the norm through `LocalFieldReconstruction.padicComplexEmbedding K p` defines the
valuation of `K`: it extends the valuation of `ℚ_[p]`, and so does `valuation K`. -/
theorem norm_padicComplexEmbedding_algebraMap_le_iff (a b : K) :
    ‖padicComplexEmbedding K p (algebraMap K (AlgebraicClosure K) a)‖ ≤
        ‖padicComplexEmbedding K p (algebraMap K (AlgebraicClosure K) b)‖ ↔
      valuation K a ≤ valuation K b := by
  -- the valuation `x ↦ ‖ι x‖` of `K` extends that of `ℚ_[p]`, hence is equivalent to `valuation K`
  let w : Valuation K NNReal := (Valued.v : Valuation (PadicAlgCl p) NNReal).comap
    ((algebraicClosurePadicEquiv K p).toRingHom.comp (algebraMap K (AlgebraicClosure K)))
  have hw (x : K) :
      (w x : ℝ) = ‖padicComplexEmbedding K p (algebraMap K (AlgebraicClosure K) x)‖ := by
    rw [norm_padicComplexEmbedding]
    rfl
  have hc (c : ℚ_[p]) : w (algebraMap ℚ_[p] K c) = ‖c‖₊ := by
    change Valued.v (algebraicClosurePadicEquiv K p
      (algebraMap K (AlgebraicClosure K) (algebraMap ℚ_[p] K c))) = _
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, PadicAlgCl.valuation_def]
    exact NNReal.eq (PadicAlgCl.norm_extends p c)
  have h₂ : (w.comap (algebraMap ℚ_[p] K)).IsEquiv (valuation ℚ_[p]) := by
    intro c c'
    change w (algebraMap ℚ_[p] K c) ≤ w (algebraMap ℚ_[p] K c') ↔ _
    rw [hc, hc, Padic.valuation_le_valuation_iff_norm_le]
    exact NNReal.coe_le_coe
  have h₁ : ((valuation K).comap (algebraMap ℚ_[p] K)).IsEquiv (valuation ℚ_[p]) :=
    ValuativeRel.isEquiv _ _
  rw [← hw, ← hw, NNReal.coe_le_coe]
  exact algebraicExtensionValuation_isEquiv h₂ h₁ a b

/-- On an algebraic extension `M` of `K` embedded in `AlgebraicClosure K` by `g`, the norm through
`LocalFieldReconstruction.padicComplexEmbedding K p` defines the valuation of `M`: both extend the
valuation of `K`. -/
theorem valuation_le_valuation_iff_norm_le {M : Type*} [Field M] [Algebra K M]
    [Algebra.IsAlgebraic K M] [ValuativeRel M] [ValuativeExtension K M]
    (g : M →ₐ[K] AlgebraicClosure K) (a b : M) :
    valuation M a ≤ valuation M b ↔
      ‖padicComplexEmbedding K p (g a)‖ ≤ ‖padicComplexEmbedding K p (g b)‖ := by
  let w : Valuation M NNReal := (Valued.v : Valuation (PadicAlgCl p) NNReal).comap
    ((algebraicClosurePadicEquiv K p).toRingHom.comp g.toRingHom)
  have hw (x : M) : (w x : ℝ) = ‖padicComplexEmbedding K p (g x)‖ := by
    rw [norm_padicComplexEmbedding]
    rfl
  have h₂ : (w.comap (algebraMap K M)).IsEquiv (valuation K) := by
    intro c c'
    change w (algebraMap K M c) ≤ w (algebraMap K M c') ↔ _
    rw [← NNReal.coe_le_coe, hw, hw, AlgHom.commutes, AlgHom.commutes]
    exact norm_padicComplexEmbedding_algebraMap_le_iff c c'
  have h₁ : ((valuation M).comap (algebraMap K M)).IsEquiv (valuation K) :=
    ValuativeRel.isEquiv _ _
  rw [← hw, ← hw, NNReal.coe_le_coe]
  exact algebraicExtensionValuation_isEquiv h₁ h₂ a b

/-- The strict form of `LocalFieldReconstruction.valuation_le_valuation_iff_norm_le`. -/
theorem valuation_lt_valuation_iff_norm_lt {M : Type*} [Field M] [Algebra K M]
    [Algebra.IsAlgebraic K M] [ValuativeRel M] [ValuativeExtension K M]
    (g : M →ₐ[K] AlgebraicClosure K) (a b : M) :
    valuation M a < valuation M b ↔
      ‖padicComplexEmbedding K p (g a)‖ < ‖padicComplexEmbedding K p (g b)‖ := by
  rw [← not_le, ← not_le, valuation_le_valuation_iff_norm_le (p := p) g]

/-- The integers of an algebraic extension `M` of `K` embedded in `AlgebraicClosure K` by `g` are
the elements whose image under `LocalFieldReconstruction.padicComplexEmbedding K p` has norm at
most `1`. -/
theorem valuation_le_one_iff_norm_le_one {M : Type*} [Field M] [Algebra K M]
    [Algebra.IsAlgebraic K M] [ValuativeRel M] [ValuativeExtension K M]
    (g : M →ₐ[K] AlgebraicClosure K) (a : M) :
    valuation M a ≤ 1 ↔ ‖padicComplexEmbedding K p (g a)‖ ≤ 1 := by
  simpa using valuation_le_valuation_iff_norm_le (p := p) g a 1

end Embedding

section Conjugates

variable {K : Type*} [Field K] {M M' : IntermediateField K (AlgebraicClosure K)} [Algebra M M']
  [IsScalarTower M M' (AlgebraicClosure K)] [FiniteDimensional M M'] [IsGalois M M']

/-- The norm of a finite Galois extension `M'` of `M`, intermediate fields of
`AlgebraicClosure K`, is the product of the conjugates in `AlgebraicClosure K`. -/
theorem coe_algebraNorm_eq_prod (y : M') :
    ((Algebra.norm M y : M) : AlgebraicClosure K) =
      ∏ τ : M' ≃ₐ[M] M', ((τ y : M') : AlgebraicClosure K) := by
  have h := congrArg (algebraMap M' (AlgebraicClosure K)) (Algebra.norm_eq_prod_automorphisms M y)
  rw [← IsScalarTower.algebraMap_apply, map_prod] at h
  exact h

end Conjugates

end LocalFieldReconstruction
