module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Padic
public import LocalFieldReconstruction.LocalField.PadicStructure.Norm
public import LocalFieldReconstruction.MixedChar.Tower.Layer

/-!
# A layer of the composita of an upper tower read in `ℂ_[p]`

Let `K` be a nonarchimedean local field finite over `ℚ_[p]`, with `AlgebraicClosure K` embedded in
`ℂ_[p]` by `LocalFieldReconstruction.padicComplexEmbedding K p`. This file translates the estimates
on a layer `M'` over `M` of the composita of an upper tower
(`LocalFieldReconstruction.MixedChar.IsUpperTower.valuation_sub_pow_lt` and
`LocalFieldReconstruction.MixedChar.IsUpperTower.exists_valuation_norm_sub_le`) into inequalities
between norms in `ℂ_[p]`, where the fields of the tower all live together.

## Main statements

* `LocalFieldReconstruction.MixedChar.IsUpperTower.norm_padicComplexEmbedding_galoisAut_sub_pow_lt`:
  (E1) in `ℂ_[p]`, for an element of the absolute Galois group fixing `M`.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.exists_norm_padicComplexEmbedding_norm_sub_le`:
  (E2) in `ℂ_[p]`.
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction.MixedChar

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension K p]
  {d : ℕ} {H : ℕ → Subgroup (Field.absoluteGaloisGroup K)}
  {U : Subgroup (Field.absoluteGaloisGroup K)} {b n : ℕ}
  {M M' : IntermediateField K (AlgebraicClosure K)}
  [FiniteDimensional K M] [IsGalois K M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [ValuativeExtension K M]
  [FiniteDimensional K M'] [IsGalois K M'] [ValuativeRel M'] [TopologicalSpace M']
  [IsNonarchimedeanLocalField M'] [ValuativeExtension K M']
  [Algebra M M'] [IsScalarTower K M M'] [IsScalarTower M M' (AlgebraicClosure K)]

/-- (E1) in `ℂ_[p]`: an automorphism `τ` of `M'` over `M` moves an element `y` of `M'` of norm at
most `1` by less than `‖π‖ ^ (1 / d)` for a uniformizer `π` of `K`
(`LocalFieldReconstruction.MixedChar.IsUpperTower.valuation_sub_pow_lt`). -/
theorem IsUpperTower.norm_padicComplexEmbedding_sub_pow_lt
    (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      TauCeti.localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1))
    {π : 𝒪[K]} (hπ : Irreducible π) (τ : M' ≃ₐ[M] M') {y : M'}
    (hy : ‖padicComplexEmbedding K p y‖ ≤ 1) :
    ‖padicComplexEmbedding K p ((τ y : AlgebraicClosure K) - y)‖ ^ d <
      ‖padicComplexEmbedding K p (algebraMap K (AlgebraicClosure K) π)‖ := by
  have : CharZero K := TauCeti.FinitePadicExtension.charZero K p
  have hy' := (valuation_le_one_iff_norm_le_one (p := p) M'.val y).2 hy
  have h := hH.valuation_sub_pow_lt hb hn hM hM' hπ τ hy'
  rw [valuation_lt_valuation_iff_norm_lt (p := p) M'.val, map_pow, map_sub, map_pow, norm_pow,
    AlgHom.commutes] at h
  exact h

/-- (E2) in `ℂ_[p]`: an element `z` of `M` of norm at most `1` is the norm of an element of `M'` of
norm at most `1` up to an error of norm at most that of a uniformizer `π` of `K`
(`LocalFieldReconstruction.MixedChar.IsUpperTower.exists_valuation_norm_sub_le`). -/
theorem IsUpperTower.exists_norm_padicComplexEmbedding_norm_sub_le
    (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      TauCeti.localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1))
    {π : 𝒪[K]} (hπ : Irreducible π) {z : M} (hz : ‖padicComplexEmbedding K p z‖ ≤ 1) :
    ∃ y : M', ‖padicComplexEmbedding K p y‖ ≤ 1 ∧
      ‖padicComplexEmbedding K p (((Algebra.norm M y : M) : AlgebraicClosure K) - z)‖ ≤
        ‖padicComplexEmbedding K p (algebraMap K (AlgebraicClosure K) π)‖ := by
  have hz' := (valuation_le_one_iff_norm_le_one (p := p) M.val z).2 hz
  obtain ⟨y, hy, h⟩ := hH.exists_valuation_norm_sub_le hb hn hM hM' hπ hz'
  refine ⟨y, (valuation_le_one_iff_norm_le_one (p := p) M'.val y).1 hy, ?_⟩
  rw [valuation_le_valuation_iff_norm_le (p := p) M.val, map_sub, AlgHom.commutes] at h
  exact h

/-- (E1) in `ℂ_[p]`, for the absolute Galois group: an element `σ` of `U ⊓ H n` moves an element `y`
of `M'` of norm at most `1` by less than `‖π‖ ^ (1 / d)` for a uniformizer `π` of `K`, since `σ`
restricts to an automorphism of `M'` over `M`. -/
theorem IsUpperTower.norm_padicComplexEmbedding_galoisAut_sub_pow_lt
    (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      TauCeti.localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1))
    {π : 𝒪[K]} (hπ : Irreducible π) {σ : Field.absoluteGaloisGroup K} (hσ : σ ∈ U ⊓ H n)
    {y : AlgebraicClosure K} (hyM' : y ∈ M') (hy : ‖padicComplexEmbedding K p y‖ ≤ 1) :
    ‖padicComplexEmbedding K p (galoisAut σ y - y)‖ ^ d <
      ‖padicComplexEmbedding K p (algebraMap K (AlgebraicClosure K) π)‖ := by
  -- `σ` restricts to an automorphism `τ` of `M'` over `M`
  have hσM : ∀ x ∈ M, galoisAut σ x = x :=
    (IntermediateField.mem_fixingSubgroup_iff M σ).1 (hM ▸ hσ)
  have hcoe (x : M) : ((algebraMap M M' x : M') : AlgebraicClosure K) = x :=
    (IsScalarTower.algebraMap_apply M M' (AlgebraicClosure K) x).symm
  let τ : M' ≃ₐ[M] M' := AlgEquiv.ofCommutes
    (e := ((galoisAut σ).restrictNormal M').toRingEquiv) fun x ↦ Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes (galoisAut σ) M' _).trans <|
        (congrArg (galoisAut σ) (hcoe x)).trans ((hσM x x.property).trans (hcoe x).symm)
  have hτ : ((τ ⟨y, hyM'⟩ : M') : AlgebraicClosure K) = galoisAut σ y :=
    AlgEquiv.restrictNormal_commutes (galoisAut σ) M' ⟨y, hyM'⟩
  have h := hH.norm_padicComplexEmbedding_sub_pow_lt hb hn hM hM' hπ τ (y := ⟨y, hyM'⟩) hy
  rwa [hτ] at h

end LocalFieldReconstruction.MixedChar
