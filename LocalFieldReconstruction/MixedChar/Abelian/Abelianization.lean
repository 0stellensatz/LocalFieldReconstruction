module

public import Mathlib
public import TauCeti.NumberTheory.ClassFieldTheory.Local.UnitFiltration
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.ArtinMap
public import TauCeti.Topology.Algebra.Group.Profinite.Completion
public import LocalFieldReconstruction.Basic
public import LocalFieldReconstruction.Ramification.HasseArf

/-!
# Filtered isomorphisms of abelianizations from isomorphisms of unit groups

For a local field `K` of characteristic `0`, the absolute local Artin map extends to an isomorphism
from the profinite completion of `Kˣ` onto the topological abelianization of the absolute Galois
group (`TauCeti.ClassFieldTheory.profiniteCompletionArtinEquiv`). So an isomorphism
`ψ : K₀ˣ ≃* K₁ˣ` of groups, with no topology asked, induces an isomorphism of abelianizations
`LocalFieldReconstruction.MixedChar.abelianizationCongr ψ` that carries the Artin symbol of `x` to
the Artin symbol of `ψ x`.

The Artin map carries the unit group `U(K,n)` onto the image of the upper ramification group
`G_K^n` (`TauCeti.ClassFieldTheory.map_artinMap_unitFiltration_eq_upper`), and by Hasse–Arf the
image of `G_K^v` is that of `G_K^⌈v⌉`
(`LocalFieldReconstruction.map_localAbsoluteUpperRamificationGroup_eq_natCast`).
So when `ψ` carries `U(K₀,n)` onto `U(K₁,n)` for every `n`, the isomorphism of abelianizations
carries the image of `G_{K₀}^v` onto the image of `G_{K₁}^v` for every `v ≥ 0`: it is a filtered
isomorphism of the quotients `LocalFieldReconstruction.SolvableQuotient K 1`.

## Main definitions

* `LocalFieldReconstruction.MixedChar.abelianizationMap`: the continuous homomorphism of
  abelianizations induced by a homomorphism `K₀ˣ →* K₁ˣ`.
* `LocalFieldReconstruction.MixedChar.abelianizationCongr`: the isomorphism of abelianizations
  induced by an isomorphism `K₀ˣ ≃* K₁ˣ`.

## Main statements

* `LocalFieldReconstruction.MixedChar.abelianizationMap_artinMap`: the induced homomorphism carries
  the Artin symbol of `x` to that of `ψ x`.
* `LocalFieldReconstruction.MixedChar.exists_solvableQuotient_one_isFiltered`: an isomorphism of
  unit groups respecting the unit filtrations gives a filtered isomorphism
  `SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1`.
-/

@[expose] public section

open TauCeti TauCeti.ClassFieldTheory TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction.MixedChar

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [CharZero K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁]

/-- The Artin symbol of `x` is the image of `x` in the profinite completion of `K₀ˣ` under the
reciprocity isomorphism. -/
theorem artinMap_eq_profiniteCompletionArtinEquiv_etaFn (x : K₀ˣ) :
    artinMap K₀ x =
      profiniteCompletionArtinEquiv K₀ (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of K₀ˣ) x) :=
  by rw [profiniteCompletionArtinEquiv_apply, profiniteCompletionArtinMap_etaFn]

/-- Two continuous homomorphisms from the abelianization of `G_{K₀}` to a Hausdorff topological
monoid agree if they agree on the Artin symbols. -/
theorem continuousMonoidHom_ext_artinMap {Q : Type*} [Monoid Q] [TopologicalSpace Q] [T2Space Q]
    {f g : Field.absoluteGaloisGroupAbelianization K₀ →ₜ* Q}
    (h : ∀ x : K₀ˣ, f (artinMap K₀ x) = g (artinMap K₀ x)) : f = g := by
  have hc : f.comp (profiniteCompletionArtinEquiv K₀).toContinuousMonoidHom =
      g.comp (profiniteCompletionArtinEquiv K₀).toContinuousMonoidHom :=
    ProfiniteCompletion.continuousMonoidHom_ext _ fun x ↦ by
      have hx := h x
      rw [artinMap_eq_profiniteCompletionArtinEquiv_etaFn] at hx
      exact hx
  refine DFunLike.ext _ _ fun y ↦ ?_
  obtain ⟨c, rfl⟩ := (profiniteCompletionArtinEquiv K₀).surjective y
  exact DFunLike.congr_fun hc c

/-- The continuous homomorphism of abelianizations induced by a homomorphism `ψ : K₀ˣ →* K₁ˣ`
through the reciprocity isomorphism of `K₀`. -/
noncomputable def abelianizationMap (ψ : K₀ˣ →* K₁ˣ) :
    Field.absoluteGaloisGroupAbelianization K₀ →ₜ* Field.absoluteGaloisGroupAbelianization K₁ :=
  ((ProfiniteCompletion.continuousMonoidHomEquiv K₀ˣ _).symm ((artinMap K₁).comp ψ)).comp
    (profiniteCompletionArtinEquiv K₀).symm.toContinuousMonoidHom

/-- `abelianizationMap ψ` carries the Artin symbol of `x` to that of `ψ x`. -/
theorem abelianizationMap_artinMap (ψ : K₀ˣ →* K₁ˣ) (x : K₀ˣ) :
    abelianizationMap ψ (artinMap K₀ x) = artinMap K₁ (ψ x) := by
  rw [artinMap_eq_profiniteCompletionArtinEquiv_etaFn, abelianizationMap,
    ContinuousMonoidHom.comp_toFun]
  exact (congrArg _ ((profiniteCompletionArtinEquiv K₀).symm_apply_apply _)).trans
    (ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn _ _ _ x)

/-- `abelianizationMap ψ` carries the image of a subgroup `H` of `K₀ˣ` under the Artin map onto
the image of `H.map ψ`. -/
theorem map_abelianizationMap_map_artinMap (ψ : K₀ˣ →* K₁ˣ) (H : Subgroup K₀ˣ) :
    (H.map (artinMap K₀)).map (abelianizationMap ψ : _ →* _) = (H.map ψ).map (artinMap K₁) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  exact congrArg H.map (MonoidHom.ext fun x ↦ abelianizationMap_artinMap ψ x)

variable [CharZero K₁]

/-- The isomorphism of the abelianizations of the absolute Galois groups induced by an isomorphism
`ψ : K₀ˣ ≃* K₁ˣ` through the reciprocity isomorphisms. It carries the Artin symbol of `x` to that
of `ψ x` (`LocalFieldReconstruction.MixedChar.abelianizationMap_artinMap`). -/
noncomputable def abelianizationCongr (ψ : K₀ˣ ≃* K₁ˣ) :
    Field.absoluteGaloisGroupAbelianization K₀ ≃ₜ* Field.absoluteGaloisGroupAbelianization K₁ where
  toFun := abelianizationMap (ψ : K₀ˣ →* K₁ˣ)
  invFun := abelianizationMap (ψ.symm : K₁ˣ →* K₀ˣ)
  left_inv y := by
    have h : (abelianizationMap (ψ.symm : K₁ˣ →* K₀ˣ)).comp (abelianizationMap (ψ : K₀ˣ →* K₁ˣ)) =
        ContinuousMonoidHom.id _ :=
      continuousMonoidHom_ext_artinMap fun x ↦ by
        rw [ContinuousMonoidHom.comp_toFun, abelianizationMap_artinMap, abelianizationMap_artinMap]
        simp
    exact DFunLike.congr_fun h y
  right_inv y := by
    have h : (abelianizationMap (ψ : K₀ˣ →* K₁ˣ)).comp (abelianizationMap (ψ.symm : K₁ˣ →* K₀ˣ)) =
        ContinuousMonoidHom.id _ :=
      continuousMonoidHom_ext_artinMap fun x ↦ by
        rw [ContinuousMonoidHom.comp_toFun, abelianizationMap_artinMap, abelianizationMap_artinMap]
        simp
    exact DFunLike.congr_fun h y
  map_mul' := map_mul _
  continuous_toFun := (abelianizationMap _).continuous
  continuous_invFun := (abelianizationMap _).continuous

/-- `abelianizationCongr ψ` is `abelianizationMap ψ`. -/
theorem coe_abelianizationCongr (ψ : K₀ˣ ≃* K₁ˣ) :
    (abelianizationCongr ψ : Field.absoluteGaloisGroupAbelianization K₀ →*
        Field.absoluteGaloisGroupAbelianization K₁) =
      (abelianizationMap (ψ : K₀ˣ →* K₁ˣ) : _ →* _) :=
  rfl

/-- When `ψ : K₀ˣ ≃* K₁ˣ` carries `U(K₀,n)` onto `U(K₁,n)` for every `n`, `abelianizationCongr ψ`
carries the image of `G_{K₀}^v` in the abelianization onto the image of `G_{K₁}^v`, for every
`v ≥ 0`. -/
theorem map_abelianizationCongr_localAbsoluteUpperRamificationGroup (ψ : K₀ˣ ≃* K₁ˣ)
    (hψ : ∀ n : ℕ, (unitFiltration K₀ n).map (ψ : K₀ˣ →* K₁ˣ) = unitFiltration K₁ n)
    {v : RamificationIndexDomain} (hv : 0 ≤ (v : ℝ)) :
    ((localAbsoluteUpperRamificationGroup K₀ v).map
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K₀)).topologicalClosure)).map
        (abelianizationCongr ψ : Field.absoluteGaloisGroupAbelianization K₀ →*
          Field.absoluteGaloisGroupAbelianization K₁) =
      (localAbsoluteUpperRamificationGroup K₁ v).map
        (QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup K₁)).topologicalClosure) := by
  have h₁ : (⌈(v : ℝ)⌉₊ : ℝ) - 1 < v := by
    have := Nat.ceil_lt_add_one hv
    linarith
  have h₂ : (v : ℝ) ≤ ⌈(v : ℝ)⌉₊ := Nat.le_ceil _
  rw [map_localAbsoluteUpperRamificationGroup_eq_natCast K₀ h₁ h₂,
    map_localAbsoluteUpperRamificationGroup_eq_natCast K₁ h₁ h₂,
    ← map_artinMap_unitFiltration_eq_upper, ← map_artinMap_unitFiltration_eq_upper,
    coe_abelianizationCongr, map_abelianizationMap_map_artinMap, hψ]

/-- An isomorphism `K₀ˣ ≃* K₁ˣ` carrying `U(K₀,n)` onto `U(K₁,n)` for every `n` gives an
isomorphism `SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1` carrying
`solvableFiltration K₀ 1 v` onto `solvableFiltration K₁ 1 v` for every `v ≥ 0`. -/
theorem exists_solvableQuotient_one_isFiltered (ψ : K₀ˣ ≃* K₁ˣ)
    (hψ : ∀ n : ℕ, (unitFiltration K₀ n).map (ψ : K₀ˣ →* K₁ˣ) = unitFiltration K₁ n) :
    ∃ α : SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1,
      ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
        (solvableFiltration K₀ 1 v).map (α : SolvableQuotient K₀ 1 →* SolvableQuotient K₁ 1) =
          solvableFiltration K₁ 1 v :=
  -- `SolvableQuotient K 1` is the topological abelianization by definition, since the first
  -- derived subgroup is the commutator subgroup.
  ⟨abelianizationCongr ψ, fun _ hv ↦
    map_abelianizationCongr_localAbsoluteUpperRamificationGroup ψ hψ hv⟩

end LocalFieldReconstruction.MixedChar
