module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ProP.InertiaConditionC

/-!
# Restriction of the field isomorphisms and their commutation with inertia

Let `E` be a nonarchimedean local field of characteristic `p`, `g` an automorphism of
`ProPQuotient E p` that maps the filtration `proPFiltration E p` onto itself at every positive
index, and `K ≤ L` finite Galois extensions of `E` inside `maximalPExtension E p`. This file proves
Abrashkin's Prop. 6.1 for the field isomorphisms `LocalFieldReconstruction.muField` of `K` onto
`proPCorrespondingField g K` and of `L` onto `proPCorrespondingField g L`: the isomorphism of `L`
restricts to that of `K`, whatever the residue data and uniformizers they are built from, and it
intertwines an element `σ` of the inertia subgroup of the absolute Galois group of `E` with any `σ'`
whose class is the image under `g` of that of `σ` ([Abrashkin 2010, Prop. 6.1][Abrashkin2010]). The
field corresponding to `E` itself is `E`.

## Main statements

* `LocalFieldReconstruction.proPCorrespondingField_bot`: the field corresponding to the bottom
  intermediate field is the bottom intermediate field.
* `LocalFieldReconstruction.subst_coordinateInf_eq`: the restriction in coordinates, the
  substitution of the coordinate of `L` into the chart of `K` in `L` is that of the twisted chart
  into the coordinate of `K`.
* `LocalFieldReconstruction.coe_muField_restrict`: `muField` of `L` restricts to `muField` of `K`.
* `LocalFieldReconstruction.inertiaCoord_mul_coordinateInf`: the commutation with inertia in
  coordinates.
* `LocalFieldReconstruction.muField_galoisAut_of_le` and
  `LocalFieldReconstruction.muField_galoisAut`: `muField` of `L` intertwines `σ` and `σ'`.

## Implementation notes

* The paper proves the restriction through its Prop. 3.5 applied to a field $K''$, the image of the
  field corresponding to `K` under a power of the Frobenius of `proPCorrespondingField g L`. Here
  that field is not constructed: its chart is `LocalFieldReconstruction.twistedChartInf`, and the
  power of the Frobenius is accounted for by `LocalFieldReconstruction.twistAut_eq`, the equality of
  the twists of `K` and of `L`. The isomorphisms are then compared on Laurent series, through the
  charts, the substitutions and the Frobenius twists of the coefficients, and the comparison is read
  over `maximalPExtensionConstantField E p`, where the coefficient fields of `K` and of `L` meet.
* The commutation with inertia is proved for any `K` that the element `σ` fixes, as the paper states
  it, and then for `K` the bottom intermediate field, with the structures of a local field that Tau
  Ceti puts on a finite intermediate field.
* The inertia group of `L` over `K` is written, as in
  `LocalFieldReconstruction.EqualChar.ProP.InertiaConditionC`, through a local macro for
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0` with the algebra structure of the
  inclusion.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel
open scoped PowerSeries LaurentSeries

namespace LocalFieldReconstruction

/-! ## The field corresponding to the base field -/

section Bot

variable (E : Type*) [Field E] (p : ℕ) (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)

/-- The field corresponding under `g` to the bottom intermediate field `E` of `AlgebraicClosure E`
is the bottom intermediate field: its fixing subgroup is the whole absolute Galois group, and an
element of the separable closure fixed by every automorphism lies in `E`. The paper uses this when
it notes, after its Prop. 6.1, that the limit of its field isomorphisms maps `E` onto the field
corresponding to `E` ([Abrashkin 2010, §6, p.47][Abrashkin2010]). -/
theorem proPCorrespondingField_bot :
    proPCorrespondingField g (⊥ : IntermediateField E (AlgebraicClosure E)) = ⊥ := by
  have h1 : proPFixingSubgroup (⊥ : IntermediateField E (AlgebraicClosure E)) p = ⊤ := by
    refine Subgroup.comap_injective (QuotientGroup.mk'_surjective (proPKernel E p)) ?_
    rw [comap_mk_proPFixingSubgroup bot_le, Subgroup.comap_top]
    exact IntermediateField.fixingSubgroup_bot
  have h2 :
      ((proPCorrespondingField g (⊥ : IntermediateField E (AlgebraicClosure E))).fixingSubgroup :
        Subgroup (Field.absoluteGaloisGroup E)) = ⊤ := by
    rw [fixingSubgroup_proPCorrespondingField, h1, Subgroup.map_top_of_surjective _ g.surjective,
      Subgroup.comap_top]
    rfl
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  obtain ⟨a, ha⟩ := mem_range_of_forall_galoisAut_apply_eq
    (maximalPExtension_le_separableClosure E p (proPCorrespondingField_le_maximalPExtension g _ hx))
    fun σ ↦ (IntermediateField.mem_fixingSubgroup_iff _ σ).1
      (by rw [h2]; exact Subgroup.mem_top σ) x hx
  exact IntermediateField.mem_bot.2 ⟨a, ha⟩

end Bot

/-! ## Substitutions and changes of coefficients -/

section Series

variable {k₁ k₂ k₃ κ : Type*} [Field k₁] [Field k₂] [Field k₃] [Field κ]

private theorem laurentSeriesCongr_eq_mapRingHom (e : k₁ ≃+* k₂) (f : LaurentSeries k₁) :
    laurentSeriesCongr e f = HahnSeries.mapRingHom (e : k₁ →+* k₂) f :=
  rfl

private theorem mapRingHom_mapRingHom (γ : k₁ →+* k₂) (δ : k₂ →+* k₃) (f : LaurentSeries k₁) :
    HahnSeries.mapRingHom δ (HahnSeries.mapRingHom γ f) = HahnSeries.mapRingHom (δ.comp γ) f := by
  ext n
  rw [HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom, HahnSeries.coeff_mapRingHom]
  rfl

private theorem map_map_eq (γ : k₁ →+* k₂) (δ : k₂ →+* k₃) (f : k₁⟦X⟧) :
    PowerSeries.map δ (PowerSeries.map γ f) = PowerSeries.map (δ.comp γ) f :=
  rfl

private theorem map_subst_of_constantCoeff (γ : k₁ →+* k₂) {a : k₁⟦X⟧}
    (ha : PowerSeries.constantCoeff a = 0) (f : k₁⟦X⟧) :
    PowerSeries.map γ (f.subst a) = (PowerSeries.map γ f).subst (PowerSeries.map γ a) :=
  PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' ha) f

private theorem constantCoeff_map_eq_zero (γ : k₁ →+* k₂) {φ : k₁⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) :
    PowerSeries.constantCoeff (PowerSeries.map γ φ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ, map_zero]

private theorem mapRingHom_substAlgHom_map (γ : k₁ →+* k₂) {φ : k₁⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) (f : k₁⸨X⸩) :
    HahnSeries.mapRingHom γ (TauCeti.LaurentSeries.substAlgHom hφ hφ₀ f) =
      TauCeti.LaurentSeries.substAlgHom (constantCoeff_map_eq_zero γ hφ)
        ((PowerSeries.map_eq_zero φ γ).not.2 hφ₀) (HahnSeries.mapRingHom γ f) :=
  TauCeti.LaurentSeries.mapRingHom_substAlgHom hφ hφ₀ γ _ _ rfl f

private theorem substAlgHom_mapRingHom_congr {φ ψ : k₂⟦X⟧} (h : φ = ψ)
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) (hψ : PowerSeries.constantCoeff ψ = 0)
    (hψ₀ : ψ ≠ 0) {γ δ : k₁ →+* k₂} (hγ : γ = δ) (f : k₁⸨X⸩) :
    TauCeti.LaurentSeries.substAlgHom hφ hφ₀ (HahnSeries.mapRingHom γ f) =
      TauCeti.LaurentSeries.substAlgHom hψ hψ₀ (HahnSeries.mapRingHom δ f) := by
  subst h hγ
  rfl

/-- The comparison of the coefficient maps in the restriction: if `j'` is compatible with the
inclusions `ι₁`, `ι₃` into `κ`, and the inverse twists `σ₁`, `σ₃` both act as the inverse of `T` in
`κ`, then `j'` intertwines them. -/
private theorem comp_symm_eq_comp_symm (j' : k₁ →+* k₃) (ι₁ : k₁ →+* κ) (ι₃ : k₃ →+* κ)
    (hj : ι₃.comp j' = ι₁) (σ₁ : k₁ ≃+* k₁) (σ₃ : k₃ ≃+* k₃) (T : κ ≃+* κ)
    (hσ₁ : ι₁.comp (σ₁.symm : k₁ →+* k₁) = (T.symm : κ →+* κ).comp ι₁)
    (hσ₃ : ι₃.comp (σ₃.symm : k₃ →+* k₃) = (T.symm : κ →+* κ).comp ι₃) :
    (σ₃.symm : k₃ →+* k₃).comp j' = j'.comp (σ₁.symm : k₁ →+* k₁) := by
  refine RingHom.ext fun c ↦ ι₃.injective ?_
  have h1 := RingHom.congr_fun hσ₃ (j' c)
  have h2 := RingHom.congr_fun hσ₁ c
  have h3 := RingHom.congr_fun hj c
  have h4 := RingHom.congr_fun hj ((σ₁.symm : k₁ →+* k₁) c)
  simp only [RingHom.comp_apply] at h1 h2 h3 h4 ⊢
  rw [h1, h3, ← h2, h4]

/-- The comparison of the series in the restriction, read over `κ` through the inclusions: the
equality `h` over `κ` gives the equality over `k₃` of the series that the two sides of the
restriction substitute. -/
private theorem map_symm_subst_eq (j : k₁ →+* k₂) (e : k₂ ≃+* k₃) (ι₁ : k₁ →+* κ)
    (ι₂ : k₂ →+* κ) (ι₃ : k₃ →+* κ) (hι₂ : ι₃.comp (e : k₂ →+* k₃) = ι₂) (hj : ι₂.comp j = ι₁)
    (σ₁ : k₁ ≃+* k₁) (σ₃ : k₃ ≃+* k₃) (T : κ ≃+* κ)
    (hσ₁ : ι₁.comp (σ₁.symm : k₁ →+* k₁) = (T.symm : κ →+* κ).comp ι₁)
    (hσ₃ : ι₃.comp (σ₃.symm : k₃ →+* k₃) = (T.symm : κ →+* κ).comp ι₃) {θ θ' : k₂⟦X⟧}
    (hθ' : PowerSeries.constantCoeff θ' = 0) (ψ₁ : TauCeti.FormalCoordinate k₁)
    (ψ₃ : TauCeti.FormalCoordinate k₃)
    (h : (PowerSeries.map ι₂ θ).subst (TauCeti.FormalCoordinate.map ι₃ ψ₃).toPowerSeries =
      (TauCeti.FormalCoordinate.map ι₁ ψ₁).toPowerSeries.subst
        (PowerSeries.map (T : κ →+* κ) (PowerSeries.map ι₂ θ'))) :
    PowerSeries.map (σ₃.symm : k₃ →+* k₃)
        ((PowerSeries.map (e : k₂ →+* k₃) θ).subst ψ₃.toPowerSeries) =
      PowerSeries.map (e : k₂ →+* k₃)
        ((PowerSeries.map j (PowerSeries.map (σ₁.symm : k₁ →+* k₁) ψ₁.toPowerSeries)).subst
          θ') := by
  apply PowerSeries.map_injective ι₃ ι₃.injective
  have hl : PowerSeries.map ι₃ (PowerSeries.map (σ₃.symm : k₃ →+* k₃)
      ((PowerSeries.map (e : k₂ →+* k₃) θ).subst ψ₃.toPowerSeries)) =
      PowerSeries.map (T.symm : κ →+* κ)
        ((PowerSeries.map ι₂ θ).subst (TauCeti.FormalCoordinate.map ι₃ ψ₃).toPowerSeries) := by
    rw [map_map_eq, hσ₃, ← map_map_eq,
      map_subst_of_constantCoeff ι₃ ψ₃.constantCoeff_toPowerSeries, map_map_eq, hι₂,
      TauCeti.FormalCoordinate.toPowerSeries_map]
  have hr : PowerSeries.map ι₃ (PowerSeries.map (e : k₂ →+* k₃)
      ((PowerSeries.map j (PowerSeries.map (σ₁.symm : k₁ →+* k₁) ψ₁.toPowerSeries)).subst θ')) =
      (TauCeti.FormalCoordinate.map (T.symm : κ →+* κ)
        (TauCeti.FormalCoordinate.map ι₁ ψ₁)).toPowerSeries.subst (PowerSeries.map ι₂ θ') := by
    rw [map_map_eq, hι₂, map_subst_of_constantCoeff ι₂ hθ', map_map_eq, map_map_eq, hj, hσ₁]
    simp only [TauCeti.FormalCoordinate.toPowerSeries_map, map_map_eq]
  have hTT : (T.symm : κ →+* κ).comp (T : κ →+* κ) = RingHom.id κ :=
    RingHom.ext fun x ↦ T.symm_apply_apply x
  rw [hl, hr, h, map_subst_of_constantCoeff (T.symm : κ →+* κ)
    (constantCoeff_map_eq_zero _ (constantCoeff_map_eq_zero _ hθ')), map_map_eq, hTT,
    PowerSeries.map_id]
  simp only [TauCeti.FormalCoordinate.toPowerSeries_map, id]

/-- The restriction on Laurent series: the left side is the substitution of `θ` after the inclusion
`j` of the coefficients, followed by the change of coefficients `e`, the substitution of `ψ₃` and
the inverse twist `σ₃`; the right side is the substitution of `ψ₁` and the inverse twist `σ₁`,
followed by the inclusion `j`, the substitution of `θ'` and `e`. They agree when the coefficient
maps and the substituted series do. -/
private theorem laurentSeriesCongr_restrict (j : k₁ →+* k₂) (e : k₂ ≃+* k₃) (σ₁ : k₁ ≃+* k₁)
    (σ₃ : k₃ ≃+* k₃) {θ θ' : k₂⟦X⟧} (hθ : PowerSeries.constantCoeff θ = 0) (hθ₀ : θ ≠ 0)
    (hθ' : PowerSeries.constantCoeff θ' = 0) (hθ₀' : θ' ≠ 0) (ψ₁ : TauCeti.FormalCoordinate k₁)
    (ψ₃ : TauCeti.FormalCoordinate k₃)
    (hγ : (σ₃.symm : k₃ →+* k₃).comp ((e : k₂ →+* k₃).comp j) =
      ((e : k₂ →+* k₃).comp j).comp (σ₁.symm : k₁ →+* k₁))
    (hs : PowerSeries.map (σ₃.symm : k₃ →+* k₃)
        ((PowerSeries.map (e : k₂ →+* k₃) θ).subst ψ₃.toPowerSeries) =
      PowerSeries.map (e : k₂ →+* k₃)
        ((PowerSeries.map j (PowerSeries.map (σ₁.symm : k₁ →+* k₁) ψ₁.toPowerSeries)).subst θ'))
    (z : k₁⸨X⸩) :
    (laurentSeriesCongr σ₃).symm (TauCeti.LaurentSeries.substAlgEquiv ψ₃
        (laurentSeriesCongr e (TauCeti.LaurentSeries.substAlgHom hθ hθ₀
          (HahnSeries.mapRingHom j z)))) =
      laurentSeriesCongr e (TauCeti.LaurentSeries.substAlgHom hθ' hθ₀'
        (HahnSeries.mapRingHom j ((laurentSeriesCongr σ₁).symm
          (TauCeti.LaurentSeries.substAlgEquiv ψ₁ z)))) := by
  have hs' : (PowerSeries.map (σ₃.symm : k₃ →+* k₃) (PowerSeries.map (e : k₂ →+* k₃) θ)).subst
      (PowerSeries.map (σ₃.symm : k₃ →+* k₃) ψ₃.toPowerSeries) =
      (PowerSeries.map (e : k₂ →+* k₃)
        (PowerSeries.map j (PowerSeries.map (σ₁.symm : k₁ →+* k₁) ψ₁.toPowerSeries))).subst
        (PowerSeries.map (e : k₂ →+* k₃) θ') := by
    rw [← map_subst_of_constantCoeff _ ψ₃.constantCoeff_toPowerSeries,
      ← map_subst_of_constantCoeff _ hθ', hs]
  simp only [laurentSeriesCongr_symm, laurentSeriesCongr_eq_mapRingHom,
    TauCeti.LaurentSeries.coe_substAlgEquiv, mapRingHom_substAlgHom_map, mapRingHom_mapRingHom]
  refine (TauCeti.LaurentSeries.substAlgHom_comp_substAlgHom_apply _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (TauCeti.LaurentSeries.substAlgHom_comp_substAlgHom_apply _ _ _ _ _).symm
  exact substAlgHom_mapRingHom_congr hs' _ _ _ _ hγ z

/-- The commutation with inertia, read over `κ` through the inclusion `ι`: when the twist `σ` acts
as `T` in `κ`, the equality `h` over `κ` gives the equality over `k`. -/
private theorem mul_map_eq_of_map (ι : k₁ →+* κ) (σ : k₁ ≃+* k₁) (T : κ ≃+* κ)
    (hσ : ι.comp (σ : k₁ →+* k₁) = (T : κ →+* κ).comp ι) {ρ ψ ρ' : TauCeti.FormalCoordinate k₁}
    (h : TauCeti.FormalCoordinate.map ι ρ * TauCeti.FormalCoordinate.map ι ψ =
      TauCeti.FormalCoordinate.map ι ψ *
        TauCeti.FormalCoordinate.map (T : κ →+* κ) (TauCeti.FormalCoordinate.map ι ρ')) :
    ρ * ψ = ψ * TauCeti.FormalCoordinate.map (σ : k₁ →+* k₁) ρ' := by
  have h' : TauCeti.FormalCoordinate.map ι (ρ * ψ) =
      TauCeti.FormalCoordinate.map ι (ψ * TauCeti.FormalCoordinate.map (σ : k₁ →+* k₁) ρ') := by
    rw [map_mul, map_mul, ← TauCeti.FormalCoordinate.map_comp, hσ,
      TauCeti.FormalCoordinate.map_comp]
    exact h
  exact TauCeti.FormalCoordinate.ext (PowerSeries.map_injective ι ι.injective (by
    simpa only [TauCeti.FormalCoordinate.toPowerSeries_map] using
      congrArg TauCeti.FormalCoordinate.toPowerSeries h'))

/-- The commutation with inertia on Laurent series, from that of the coordinates. -/
private theorem laurentSeriesCongr_substAlgEquiv_comm (σ : k₁ ≃+* k₁)
    {ρ ψ ρ' : TauCeti.FormalCoordinate k₁}
    (h : ρ * ψ = ψ * TauCeti.FormalCoordinate.map (σ : k₁ →+* k₁) ρ') (z : k₁⸨X⸩) :
    (laurentSeriesCongr σ).symm (TauCeti.LaurentSeries.substAlgEquiv ψ
        (TauCeti.LaurentSeries.substAlgEquiv ρ z)) =
      TauCeti.LaurentSeries.substAlgEquiv ρ' ((laurentSeriesCongr σ).symm
        (TauCeti.LaurentSeries.substAlgEquiv ψ z)) := by
  have hρ' : ρ' = TauCeti.FormalCoordinate.map (σ.symm : k₁ →+* k₁)
      (TauCeti.FormalCoordinate.map (σ : k₁ →+* k₁) ρ') := by
    rw [← TauCeti.FormalCoordinate.map_comp]
    have hσσ : (σ.symm : k₁ →+* k₁).comp (σ : k₁ →+* k₁) = RingHom.id k₁ :=
      RingHom.ext fun x ↦ σ.symm_apply_apply x
    rw [hσσ, TauCeti.FormalCoordinate.map_id, MonoidHom.id_apply]
  rw [laurentSeriesCongr_symm, laurentSeriesCongr_eq_mapRingHom, laurentSeriesCongr_eq_mapRingHom,
    ← AlgEquiv.mul_apply, ← TauCeti.LaurentSeries.substAlgEquiv_mul, h]
  conv_rhs => rw [hρ', ← TauCeti.LaurentSeries.mapRingHom_substAlgEquiv]
  rw [TauCeti.LaurentSeries.substAlgEquiv_mul, AlgEquiv.mul_apply]

end Series

/-! ## The twist on the constants of the level `0` -/

section Twist

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
  (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) = proPFiltration E p v)
  {K : IntermediateField E (AlgebraicClosure E)} [FiniteDimensional E K] [IsGalois E K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [ValuativeRel (proPCorrespondingField g K)] [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)]
  [ValuativeExtension E (proPCorrespondingField g K)] (hK : K ≤ maximalPExtension E p)
  {N0 : ℕ} (hN : Nat.card 𝓀[K] = p ^ N0) [NeZero N0] {π : 𝒪[K]} (hπ : Irreducible π)
  {π' : 𝒪[proPCorrespondingField g K]} (hπ' : Irreducible π')

/-- The power of the Frobenius of the constants of the level `0` that `muField` inverts acts on them
as `twistAut`. -/
private theorem inclusion_comp_iterateFrobeniusEquiv :
    (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN 0)).comp
        ((iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) p
          (twistIndex E p g hg K hK hN hπ hπ' 0).val :
            powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0) ≃+*
              powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) :
          powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0) →+*
            powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) =
      ((twistAut E p g hg K hK hN hπ hπ' :
          maximalPExtensionConstantField E p ≃+* maximalPExtensionConstantField E p) :
          maximalPExtensionConstantField E p →+* maximalPExtensionConstantField E p).comp
        (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN 0)) :=
  RingHom.ext fun c ↦ Subtype.ext <| (SubmonoidClass.coe_pow c _).trans
    (twistAut_apply_of_mem E p g hg K hK hN hπ hπ' 0
      (x := Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN 0) c)
      c.property).symm

/-- The inverse of that power of the Frobenius acts on the constants of the level `0` as the inverse
of `twistAut`. -/
private theorem inclusion_comp_iterateFrobeniusEquiv_symm :
    (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN 0)).comp
        ((iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) p
          (twistIndex E p g hg K hK hN hπ hπ' 0).val).symm :
          powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0) →+*
            powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) =
      ((twistAut E p g hg K hK hN hπ hπ').symm :
          maximalPExtensionConstantField E p →+* maximalPExtensionConstantField E p).comp
        (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField K p hK hN 0)) := by
  refine RingHom.ext fun c ↦ ?_
  have h := RingHom.congr_fun (inclusion_comp_iterateFrobeniusEquiv E p g hg hK hN hπ hπ')
    ((iterateFrobeniusEquiv (powFixedSubfield (AlgebraicClosure E) p (N0 * p ^ 0)) p
      (twistIndex E p g hg K hK hN hπ hπ' 0).val).symm c)
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.apply_symm_apply] at h ⊢
  rw [h, RingEquiv.symm_apply_apply]

end Twist

/-! ## Inertia in the chart of the level `0` -/

/-- The inertia group of `L` over `K`, for `K ≤ L` (`h`), with the algebra structure of the
inclusion. -/
local macro "𝕀[" K:term ", " L:term ", " h:term "]" : term =>
  `((letI := (IntermediateField.inclusion $h).toRingHom.toAlgebra
    haveI := valuativeExtension_inclusion $h
    haveI := moduleFinite_inclusion $h
    TauCeti.LocalFieldsRamification.lowerRamificationGroup $K $L 0))

section Inertia

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {p : ℕ} [hp : Fact p.Prime] [CharP E p]
  {K L : IntermediateField E (AlgebraicClosure E)} [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [FiniteDimensional E L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension E L] (hKL : K ≤ L) {M0 : ℕ} (hM : Nat.card 𝓀[L] = p ^ M0) [NeZero M0]
  {ϖ : 𝒪[L]} (hϖ : Irreducible ϖ)

/-- An element `τ` of the inertia group, read in the chart of `L` of exponent `M0 * p ^ 0`, is the
substitution of `inertiaCoord₀ hKL hM hϖ τ`. -/
private theorem inertia_constantsChart₀ (τ : 𝕀[K, L, hKL])
    (z : LaurentSeries (powFixedSubfield (AlgebraicClosure E) p (M0 * p ^ 0))) :
    τ.val (constantsChart L.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hM) hϖ z) =
      constantsChart L.val.toRingHom (natCard_residueField_eq_pow_mul_pow_zero hM) hϖ
        (TauCeti.LaurentSeries.substAlgEquiv (inertiaCoord₀ hKL hM hϖ τ) z) := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have h₀ : M0 = M0 * p ^ 0 := by rw [pow_zero, mul_one]
  obtain ⟨w, rfl⟩ := (laurentSeriesCongr (RingEquiv.subfieldCongr
    (congrArg (powFixedSubfield (AlgebraicClosure E) p) h₀))).surjective z
  have hτ := DFunLike.congr_fun (chart_inertiaCoord hKL hM hϖ τ) w
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq,
    AlgEquiv.coe_toRingEquiv] at hτ
  rw [constantsChart_congr_exponent L.val.toRingHom h₀ hM _ hϖ w, hτ, AlgEquiv.coe_toRingEquiv,
    ← constantsChart_congr_exponent L.val.toRingHom h₀ hM _ hϖ, laurentSeriesCongr_eq_mapRingHom,
    laurentSeriesCongr_eq_mapRingHom, TauCeti.LaurentSeries.mapRingHom_substAlgEquiv]
  exact congrArg (fun f ↦ constantsChart L.val.toRingHom
    (natCard_residueField_eq_pow_mul_pow_zero hM) hϖ
      (TauCeti.LaurentSeries.substAlgEquiv (TauCeti.FormalCoordinate.map f _) _))
    (RingHom.ext fun _ ↦ rfl)

end Inertia

/-! ## The restriction and the commutation with inertia -/

section Tower

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
  (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) = proPFiltration E p v)
  {K L : IntermediateField E (AlgebraicClosure E)} [FiniteDimensional E K] [IsGalois E K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E K]
  [ValuativeRel (proPCorrespondingField g K)] [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)]
  [ValuativeExtension E (proPCorrespondingField g K)]
  [FiniteDimensional E L] [IsGalois E L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension E L]
  [ValuativeRel (proPCorrespondingField g L)] [TopologicalSpace (proPCorrespondingField g L)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g L)]
  [ValuativeExtension E (proPCorrespondingField g L)]
  (hK : K ≤ maximalPExtension E p) (hL : L ≤ maximalPExtension E p) (hKL : K ≤ L) {N0 M0 : ℕ}
  (hN : Nat.card 𝓀[K] = p ^ N0) (hM : Nat.card 𝓀[L] = p ^ M0) [NeZero N0] [NeZero M0]
  {π : 𝒪[K]} (hπ : Irreducible π) {π' : 𝒪[proPCorrespondingField g K]} (hπ' : Irreducible π')
  {ϖ : 𝒪[L]} (hϖ : Irreducible ϖ) {ϖ' : 𝒪[proPCorrespondingField g L]} (hϖ' : Irreducible ϖ')

/-- Let `K ≤ L` (`hKL`) be finite Galois over `E` inside `maximalPExtension E p` (`hK`, `hL`), let
`g` respect the filtrations at the positive indices (`hg`), let the residue fields of `K` and of `L`
have `p ^ N0` and `p ^ M0` elements (`hN`, `hM`), with `N0 ≠ 0` and `M0 ≠ 0`, and let `π`, `π'`, `ϖ`
and `ϖ'` be uniformizers of `K`, `proPCorrespondingField g K`, `L` and `proPCorrespondingField g L`.
Then the substitution of the coordinate `coordinateInf` of `L` into the chart
`chartInf hKL hL hM π hϖ` of `K` in `L` is the substitution of the twisted chart
`twistedChartInf E p g hg hL hKL hM π' hϖ hϖ'` into the coordinate of `K`. In the paper's notation,
with $K''$ the image of `proPCorrespondingField g K` under the paper's $\alpha$, this is the
restriction of `etaField E p g hg L hL hM hϖ hϖ'` to `K` being `etaField E p g hg K hK hN hπ hπ'`
followed by the paper's $\beta^0$, read in the chart of `proPCorrespondingField g L`. It is
`LocalFieldReconstruction.subst_eq_subst_of_comparable` for the limit maps of `K` and of `L`, which
are comparable by `LocalFieldReconstruction.restrictionCoeff_comp_specialMapOf`, with the trace
formulas and condition C at infinity of `LocalFieldReconstruction.EqualChar.ProP.InertiaConditionC`
([Abrashkin 2010, Prop. 6.1][Abrashkin2010]). -/
theorem subst_coordinateInf_eq :
    (chartInf hKL hL hM π hϖ).subst (coordinateInf E p g hg L hL hM hϖ hϖ').toPowerSeries =
      (coordinateInf E p g hg K hK hN hπ hπ').toPowerSeries.subst
        (twistedChartInf E p g hg hL hKL hM π' hϖ hϖ') := by
  have := Fact.mk hπ
  have := Fact.mk hπ'
  refine subst_eq_subst_of_comparable p _ _ (derivative_chartInf_ne_zero hKL hL hM hπ hϖ)
    (derivative_twistedChartInf_ne_zero E p g hg hL hKL hM hπ' hϖ hϖ')
    (isSpecialAdmissible_specialMapOf E p g hg K hK hN hπ hπ')
    (isSpecialAdmissible_specialMapOf E p g hg L hL hM hϖ hϖ')
    (restrictionCoeff_comp_specialMapOf E p g hg hK hL hKL hN hM hπ hπ' hϖ hϖ')
    (arrayOf_specialMapOf E p g hg K hK hN hπ hπ') (arrayOf_specialMapOf E p g hg L hL hM hϖ hϖ')
    (fun τ ↦ specialMapOf_comp_restrictionCoeff_inv E p g hg hL hKL hM hϖ hϖ' τ) ?_ ?_
  · exact fun y q h ↦ trace_eq_sum_subst hKL hL hM hϖ y q h
  · exact fun y q h ↦ trace_eq_sum_subst_twisted E p g hg hK hL hKL hM hϖ hϖ' y q h

/-- Under the hypotheses of `LocalFieldReconstruction.subst_coordinateInf_eq`, the isomorphism
`muField` of `L` onto `proPCorrespondingField g L` restricts on `K` to the isomorphism `muField` of
`K` onto `proPCorrespondingField g K`. The data on `K` (`N0`, `π`, `π'`) and on `L` (`M0`, `ϖ`,
`ϖ'`) are arbitrary, and no relation between them is assumed. The paper deduces this from its Prop.
3.5, applied to a field $K''$; here the twists of `K` and of `L` are equal
(`LocalFieldReconstruction.twistAut_eq`), and the restriction in coordinates
`LocalFieldReconstruction.subst_coordinateInf_eq`, with the twist undone on the coefficients, is the
equality of the two isomorphisms in the charts. The paper's telescoping of the powers of the
Frobenius is that equality of the twists, and no such field is built
([Abrashkin 2010, Prop. 6.1][Abrashkin2010]). -/
theorem coe_muField_restrict (x : K) :
    ((muField E p g hg L hL hM hϖ hϖ' ⟨x, hKL x.property⟩ : proPCorrespondingField g L) :
      AlgebraicClosure E) =
      ((muField E p g hg K hK hN hπ hπ' x : proPCorrespondingField g K) : AlgebraicClosure E) := by
  have hN' := natCard_residueField_proPCorrespondingField_eq_pow E p g hg K hK hN
  have hM' := natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM
  have hNM : N0 * p ^ 0 ∣ M0 :=
    dvd_of_natCard_residueField_eq_pow hKL (natCard_residueField_eq_pow_mul_pow_zero hN) hM
  have h₀ : M0 = M0 * p ^ 0 := by rw [pow_zero, mul_one]
  have hT := twistAut_eq E p g hg hK hL hKL hN hM hπ hπ' hϖ hϖ'
  have hσK := inclusion_comp_iterateFrobeniusEquiv_symm E p g hg hK hN hπ hπ'
  have hσL := inclusion_comp_iterateFrobeniusEquiv_symm E p g hg hL hM hϖ hϖ'
  rw [← hT] at hσK
  have key : ∀ y : K, ((muField E p g hg L hL hM hϖ hϖ' (IntermediateField.inclusion hKL y) :
      proPCorrespondingField g L) : AlgebraicClosure E) =
      ((muField E p g hg K hK hN hπ hπ' y : proPCorrespondingField g K) : AlgebraicClosure E) := by
    intro y
    obtain ⟨z, rfl⟩ := (constantsChart K.val.toRingHom
      (natCard_residueField_eq_pow_mul_pow_zero hN) hπ).surjective y
    rw [← IntermediateField.coe_inclusion (proPCorrespondingField_mono g hKL),
      muField_chart E p g hg K hK hN hπ hπ',
      inclusion_constantsChart_le (proPCorrespondingField_mono g hKL) hM' hπ' hϖ'
        (natCard_residueField_eq_pow_mul_pow_zero hN') hNM,
      ← constantsChart_congr_exponent (proPCorrespondingField g L).val.toRingHom h₀ hM'
        (natCard_residueField_eq_pow_mul_pow_zero hM') hϖ',
      inclusion_constantsChart_le hKL hM hπ hϖ (natCard_residueField_eq_pow_mul_pow_zero hN) hNM,
      ← constantsChart_congr_exponent L.val.toRingHom h₀ hM
        (natCard_residueField_eq_pow_mul_pow_zero hM) hϖ,
      muField_chart E p g hg L hL hM hϖ hϖ']
    congr 2
    have h1 := subst_coordinateInf_eq E p g hg hK hL hKL hN hM hπ hπ' hϖ hϖ'
    rw [chartInf, twistedChartInf, chartInf, coordinateInf, coordinateInf] at h1
    refine laurentSeriesCongr_restrict _ _ _ _ _ _ _ _ _ _ ?_ ?_ z
    · refine comp_symm_eq_comp_symm _ _ _ ?_ _ _ _ hσK hσL
      exact RingHom.ext fun _ ↦ rfl
    · refine map_symm_subst_eq _ _ _ _ _ ?_ ?_ _ _ _ hσK hσL
        (constantCoeff_chartCoeff (proPCorrespondingField_mono g hKL) hM' hπ' hϖ') _ _ h1
      · exact RingHom.ext fun _ ↦ rfl
      · exact RingHom.ext fun _ ↦ rfl
  exact key x

/-- Under the hypotheses of `LocalFieldReconstruction.twistedInertiaCoord`, the coordinate
`inertiaCoordInf hKL hL hM hϖ τ` of an element `τ` of the inertia group of `L` over `K`, followed by
the coordinate of `L`, is the coordinate of `L` followed by the coordinate
`twistedInertiaCoord E p g hg hL hKL hM hϖ hϖ' τ` of its image: this is the commutation of
`etaField E p g hg L hL hM hϖ hϖ'`, the paper's $\eta_{L L'}$, with inertia, in coordinates. It is
condition C at infinity `LocalFieldReconstruction.specialMapOf_comp_restrictionCoeff_inv` read on
the analytic parts by `LocalFieldReconstruction.mul_eq_mul_of_comp_restrictionCoeff_inv`
([Abrashkin 2010, Prop. 6.1][Abrashkin2010]). -/
theorem inertiaCoord_mul_coordinateInf (τ : 𝕀[K, L, hKL]) :
    inertiaCoordInf hKL hL hM hϖ τ * coordinateInf E p g hg L hL hM hϖ hϖ' =
      coordinateInf E p g hg L hL hM hϖ hϖ' * twistedInertiaCoord E p g hg hL hKL hM hϖ hϖ' τ :=
  mul_eq_mul_of_comp_restrictionCoeff_inv p
    (isSpecialAdmissible_specialMapOf E p g hg L hL hM hϖ hϖ')
    (arrayOf_specialMapOf E p g hg L hL hM hϖ hϖ')
    (specialMapOf_comp_restrictionCoeff_inv E p g hg hL hKL hM hϖ hϖ' τ)

include hKL in
/-- Let `K ≤ L` (`hKL`) be finite Galois over `E` inside `maximalPExtension E p` (`hL`), let `g`
respect the filtrations at the positive indices (`hg`), let the residue field of `L` have `p ^ M0`
elements (`hM`), with `M0 ≠ 0`, and let `ϖ` and `ϖ'` be uniformizers of `L` and of
`proPCorrespondingField g L`. Let `σ` lie in the inertia subgroup of the absolute Galois group of
`E` (`hσ`) and fix `K` (`hσK`), and let the class of `σ'` be the image under `g` of that of `σ`
(`h`). Then `muField` of `L` intertwines `σ` on `L` with `σ'` on `proPCorrespondingField g L`. In
the paper's notation, this is the commutation of $\mu_{L L'}$, here
`muField E p g hg L hL hM hϖ hϖ'`, with each element of the inertia group of `L` over `K` on one
side and the image of its class under `g` on the other
([Abrashkin 2010, Prop. 6.1][Abrashkin2010]). -/
theorem muField_galoisAut_of_le (σ σ' : Field.absoluteGaloisGroup E)
    (hσ : σ ∈ TauCeti.inertiaSubgroup E) (hσK : ∀ x ∈ K, galoisAut σ x = x)
    (h : g (QuotientGroup.mk σ) = QuotientGroup.mk σ') (x : L) :
    ((muField E p g hg L hL hM hϖ hϖ' ⟨galoisAut σ x, (congrArg (· ∈ L)
      (AlgEquiv.restrictNormal_commutes (galoisAut σ) L x)).mp
        ((galoisAut σ).restrictNormal L x).property⟩ : proPCorrespondingField g L) :
          AlgebraicClosure E) =
      galoisAut σ' (muField E p g hg L hL hM hϖ hϖ' x : AlgebraicClosure E) := by
  let := (IntermediateField.inclusion hKL).toRingHom.toAlgebra
  have := valuativeExtension_inclusion hKL
  have := moduleFinite_inclusion hKL
  have hM' := natCard_residueField_proPCorrespondingField_eq_pow E p g hg L hL hM
  let τ : TauCeti.LocalFieldsRamification.lowerRamificationGroup K L 0 :=
    ⟨restrictInertia hKL σ hσK, mem_lowerRamificationGroup_zero_restrictInertia hKL hσ hσK⟩
  have hτ : ∀ y : L, galoisAut σ (y : AlgebraicClosure E) = (τ.val y : AlgebraicClosure E) :=
    fun y ↦ (coe_restrictInertia_apply hKL σ hσK y).symm
  rw [galoisAut_eq_inertiaImage E p g hg hKL τ hτ h]
  have hx : (⟨galoisAut σ x, (congrArg (· ∈ L)
      (AlgEquiv.restrictNormal_commutes (galoisAut σ) L x)).mp
        ((galoisAut σ).restrictNormal L x).property⟩ : L) = τ.val x := Subtype.ext (hτ x)
  rw [hx]
  refine congrArg Subtype.val ?_
  -- the commutation of the coordinates, over the constants of the level `0`
  have hρ : TauCeti.FormalCoordinate.map
      (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField L p hL hM 0))
      (inertiaCoord₀ hKL hM hϖ τ) = inertiaCoordInf hKL hL hM hϖ τ := by
    rw [inertiaCoord₀, inertiaCoordInf, ← TauCeti.FormalCoordinate.map_comp]
    exact congrArg (fun f ↦ TauCeti.FormalCoordinate.map f _) (RingHom.ext fun _ ↦ rfl)
  have hρ' : TauCeti.FormalCoordinate.map
      (Subfield.inclusion (powFixedSubfield_le_maximalPExtensionConstantField L p hL hM 0))
      (inertiaCoord₀ (proPCorrespondingField_mono g hKL) hM' hϖ'
        (inertiaImage E p g hg hKL τ)) =
      inertiaCoordInf (proPCorrespondingField_mono g hKL)
        (proPCorrespondingField_le_maximalPExtension g L) hM' hϖ'
        (inertiaImage E p g hg hKL τ) := by
    rw [inertiaCoord₀, inertiaCoordInf, ← TauCeti.FormalCoordinate.map_comp]
    exact congrArg (fun f ↦ TauCeti.FormalCoordinate.map f _) (RingHom.ext fun _ ↦ rfl)
  have hcomm := mul_map_eq_of_map _ _ _ (inclusion_comp_iterateFrobeniusEquiv E p g hg hL hM hϖ hϖ')
    (ρ := inertiaCoord₀ hKL hM hϖ τ) (ψ := coordinate E p g hg L hL hM hϖ hϖ')
    (ρ' := inertiaCoord₀ (proPCorrespondingField_mono g hKL) hM' hϖ'
      (inertiaImage E p g hg hKL τ)) (by
        rw [hρ, hρ']
        exact inertiaCoord_mul_coordinateInf E p g hg hL hKL hM hϖ hϖ' τ)
  obtain ⟨z, rfl⟩ := (constantsChart L.val.toRingHom
    (natCard_residueField_eq_pow_mul_pow_zero hM) hϖ).surjective x
  rw [inertia_constantsChart₀ hKL hM hϖ τ z, muField_chart, muField_chart,
    inertia_constantsChart₀ (proPCorrespondingField_mono g hKL) hM' hϖ'
      (inertiaImage E p g hg hKL τ)]
  exact congrArg _ (laurentSeriesCongr_substAlgEquiv_comm _ hcomm z)

/-- Let `L` be finite Galois over `E` inside `maximalPExtension E p` (`hL`), let `g` respect the
filtrations at the positive indices (`hg`), let the residue field of `L` have `p ^ M0` elements
(`hM`), with `M0 ≠ 0`, and let `ϖ` and `ϖ'` be uniformizers of `L` and of
`proPCorrespondingField g L`. Let `σ` lie in the inertia subgroup of the absolute Galois group of
`E` (`hσ`), and let the class of `σ'` be the image under `g` of that of `σ` (`h`). Then `muField` of
`L` intertwines `σ` on `L` with `σ'` on `proPCorrespondingField g L`. This is
`LocalFieldReconstruction.muField_galoisAut_of_le` for `K` the bottom intermediate field, which
every `σ` fixes, the case that the paper uses ([Abrashkin 2010, Prop. 6.1][Abrashkin2010]). -/
theorem muField_galoisAut (σ σ' : Field.absoluteGaloisGroup E)
    (hσ : σ ∈ TauCeti.inertiaSubgroup E) (h : g (QuotientGroup.mk σ) = QuotientGroup.mk σ')
    (x : L) :
    ((muField E p g hg L hL hM hϖ hϖ' ⟨galoisAut σ x, (congrArg (· ∈ L)
      (AlgEquiv.restrictNormal_commutes (galoisAut σ) L x)).mp
        ((galoisAut σ).restrictNormal L x).property⟩ : proPCorrespondingField g L) :
          AlgebraicClosure E) =
      galoisAut σ' (muField E p g hg L hL hM hϖ hϖ' x : AlgebraicClosure E) := by
  let B : IntermediateField E (AlgebraicClosure E) := ⊥
  let _ := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) B
  let _ := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E) B
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) B
  have := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) B
  let _ := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E)
    (proPCorrespondingField g B)
  let _ := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E)
    (proPCorrespondingField g B)
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E)
    (proPCorrespondingField g B)
  have := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E)
    (proPCorrespondingField g B)
  refine muField_galoisAut_of_le E p g hg (K := B) hL bot_le hM hϖ hϖ' σ σ' hσ
    (fun y hy ↦ ?_) h x
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
  exact (galoisAut σ).commutes a

end Tower

end LocalFieldReconstruction
