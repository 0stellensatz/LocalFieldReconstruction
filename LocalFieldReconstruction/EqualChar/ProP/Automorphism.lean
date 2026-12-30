module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Reduction.MaximalPExtensionTransport
public import LocalFieldReconstruction.LocalField.ConstantField
public import LocalFieldReconstruction.LocalField.FieldIsomorphism

/-!
# Field isomorphisms of local fields, and the reduction to automorphisms

Let `f : K₀ ≃+* K₁` be an isomorphism of nonarchimedean local fields, and `θ` an isomorphism of
their algebraic closures extending it, as `hθ` says. As `f` is continuous
(`LocalFieldReconstruction.continuous_ringEquiv`), conjugation by `θ` maps the upper ramification
group `TauCeti.localAbsoluteUpperRamificationGroup K₀ v` onto that of `K₁`, for every `v`
(`TauCeti.mem_localAbsoluteUpperRamificationGroup_iff_of_ringEquiv`). Passing to the quotients, the
isomorphism `proPQuotientCongr hθ p` of maximal pro-`p` quotients maps `proPFiltration K₀ p v` onto
`proPFiltration K₁ p v`.

Two local fields of characteristic `p` whose residue fields have the same order are isomorphic: each
is the Laurent series field over its residue field (`LocalFieldReconstruction.laurentSeriesEquiv`,
[Serre 1979, Chap. II, §4, Thm. 2][Serre1979]), and two finite fields of the same order are
isomorphic (`FiniteField.ringEquivOfCardEq`).

Together, these reduce the theorem for maximal pro-`p` quotients to the case where `K₁` is `K₀`, as
[Abrashkin 2010, §6, p.44][Abrashkin2010] does when it identifies the maximal `p`-extensions of the
two fields. Given an isomorphism `f₀ : K₀ ≃+* K₁` and an extension `θ₀` of it, as `hθ₀` says, a
filtration-preserving isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` followed by the
inverse of `proPQuotientCongr hθ₀ p` is a filtration-preserving automorphism of `ProPQuotient K₀ p`.
If that automorphism is induced by an extension `θ₁` of an automorphism `f₁` of `K₀`, then `g` is
induced by `θ₁.trans θ₀`, which extends `f₁.trans f₀`.

## Main definitions

* `LocalFieldReconstruction.ringEquivOfResidueFieldEquiv p hπ₀ hπ₁ e`: for uniformizers `π₀`, `π₁`
  of local fields of characteristic `p` and an isomorphism `e` of their residue fields, the
  isomorphism `K₀ ≃+* K₁` mapping `π₀` to `π₁` and the Teichmüller lift of each element of the
  residue field of `K₀` to that of its image under `e`.

## Main statements

* `LocalFieldReconstruction.map_proPQuotientCongr_proPFiltration`: `proPQuotientCongr hθ p` maps
  `proPFiltration K₀ p v` onto `proPFiltration K₁ p v`, for every `v`.
* `LocalFieldReconstruction.nonempty_ringEquiv_of_natCard_residueField_eq`: local fields of
  characteristic `p` whose residue fields have the same order are isomorphic.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_ringEquiv`: when `K₀` and `K₁` are
  isomorphic, the theorem for maximal pro-`p` quotients follows from its case for `K₀` alone.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_natCard_residueField_eq`: the same, for
  local fields of characteristic `p` whose residue fields have the same order.

## Implementation notes

* The filtration statements hold for every `θ` extending `f`, not only for a chosen one, as
  `TauCeti.mem_localAbsoluteUpperRamificationGroup_iff_of_ringEquiv` does: the reduction composes
  the extension `θ₀` of `f₀` with an extension `θ₁` that the case of `K₀` alone produces. Neither
  need be the embedding of algebraic closures that `Field.absoluteGaloisGroup.map` chooses, through
  which `TauCeti.absoluteGaloisGroupMapEquiv` acts.
* The hypothesis `hAut` of the reduction is the theorem for `K₀` alone: it is stated for every
  filtration-preserving automorphism of `ProPQuotient K₀ p`, in the form of the theorem for two
  fields with `K₀` in place of `K₁`. So the theorem for two fields follows once it is proved for
  one, and only that case has to be proved by hand.
* `RingEquiv.trans` composes in diagrammatic order: `θ₁.trans θ₀` acts as `θ₁`, then `θ₀`.
  Accordingly `LocalFieldReconstruction.conjugate_trans` says that conjugation by `θ₁.trans θ₀` is
  conjugation by `θ₁`, then by `θ₀`, so `g` maps the image of `σ` to that of the element acting as
  `θ₀.symm`, `θ₁.symm`, `σ`, `θ₁` and `θ₀` in turn. The source leaves this step implicit.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics 67, Springer, New York (1979).
-/

@[expose] public section

open ValuativeRel IsLocalRing

namespace LocalFieldReconstruction

variable {K₀ K₁ : Type*}
  [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
  [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-! ## Field isomorphisms preserve the filtrations -/

section Filtration

variable {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))

/-- Conjugation by an isomorphism `θ` of algebraic closures extending an isomorphism `f : K₀ ≃+* K₁`
of local fields maps the upper ramification group of `K₀` onto that of `K₁`, for every `v`
(`TauCeti.mem_localAbsoluteUpperRamificationGroup_iff_of_ringEquiv`). -/
theorem map_conjugateEquiv_localAbsoluteUpperRamificationGroup
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
        ((conjugateEquiv hθ : Field.absoluteGaloisGroup K₀ ≃* Field.absoluteGaloisGroup K₁) :
          Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
      TauCeti.localAbsoluteUpperRamificationGroup K₁ v := by
  ext τ
  obtain ⟨σ, rfl⟩ := exists_conjugate_eq hθ τ
  have hσ : ∀ y : AlgebraicClosure K₀, θ (galoisAut σ y) = galoisAut (conjugate hθ σ) (θ y) :=
    fun y ↦ (congrArg θ (congrArg (galoisAut σ) (θ.symm_apply_apply y).symm)).trans
      (galoisAut_conjugate_apply hθ σ (θ y)).symm
  exact (Subgroup.mem_map_iff_mem (f := ((conjugateEquiv hθ :
      Field.absoluteGaloisGroup K₀ ≃* Field.absoluteGaloisGroup K₁) :
        Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁))
      (conjugateEquiv hθ).injective).trans
    (TauCeti.mem_localAbsoluteUpperRamificationGroup_iff_of_ringEquiv f (continuous_ringEquiv f) θ
      hθ (v := v) hσ)

variable (p : ℕ)

/-- The isomorphism `proPQuotientCongr hθ p` of maximal pro-`p` quotients induced by conjugation by
`θ` maps `proPFiltration K₀ p v` onto `proPFiltration K₁ p v`, for every `v`. -/
theorem map_proPQuotientCongr_proPFiltration
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (proPFiltration K₀ p v).map (proPQuotientCongr hθ p : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      proPFiltration K₁ p v := by
  have hsq : (proPQuotientCongr hθ p : ProPQuotient K₀ p →* ProPQuotient K₁ p).comp
        (QuotientGroup.mk' (proPKernel K₀ p)) =
      (QuotientGroup.mk' (proPKernel K₁ p)).comp
        ((conjugateEquiv hθ : Field.absoluteGaloisGroup K₀ ≃* Field.absoluteGaloisGroup K₁) :
          Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) :=
    MonoidHom.ext fun σ ↦ proPQuotientCongr_mk hθ p σ
  rw [proPFiltration, proPFiltration, Subgroup.map_map, hsq, ← Subgroup.map_map,
    map_conjugateEquiv_localAbsoluteUpperRamificationGroup hθ v]

/-- The inverse of `proPQuotientCongr hθ p` maps `proPFiltration K₁ p v` onto
`proPFiltration K₀ p v`, for every `v`. -/
theorem map_proPQuotientCongr_symm_proPFiltration
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (proPFiltration K₁ p v).map
        ((proPQuotientCongr hθ p).symm : ProPQuotient K₁ p →* ProPQuotient K₀ p) =
      proPFiltration K₀ p v :=
  (Subgroup.map_symm_eq_iff_map_eq (proPFiltration K₀ p v)
    (e := (proPQuotientCongr hθ p : ProPQuotient K₀ p ≃* ProPQuotient K₁ p))).mpr
    (map_proPQuotientCongr_proPFiltration hθ p v)

end Filtration

/-! ## Local fields of characteristic `p` with residue fields of the same order -/

section Cohen

variable (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP K₁ p] {π₀ : 𝒪[K₀]} (hπ₀ : Irreducible π₀)
  {π₁ : 𝒪[K₁]} (hπ₁ : Irreducible π₁) (e : 𝓀[K₀] ≃+* 𝓀[K₁])

/-- For uniformizers `π₀`, `π₁` of local fields of characteristic `p` and an isomorphism `e` of
their residue fields, the isomorphism `K₀ ≃+* K₁` mapping `π₀` to `π₁` and the Teichmüller lift of
each element of the residue field of `K₀` to that of its image under `e`, through the
identifications of `K₀` and `K₁` with the Laurent series fields over their residue fields by the
Cohen structure theorem `LocalFieldReconstruction.laurentSeriesEquiv`
([Serre 1979, Chap. II, §4, Thm. 2][Serre1979]). -/
noncomputable def ringEquivOfResidueFieldEquiv : K₀ ≃+* K₁ :=
  (laurentSeriesEquiv p hπ₀).symm.trans ((laurentSeriesCongr e).trans (laurentSeriesEquiv p hπ₁))

/-- `ringEquivOfResidueFieldEquiv p hπ₀ hπ₁ e` maps `π₀` to `π₁`. -/
@[simp]
theorem ringEquivOfResidueFieldEquiv_uniformizer :
    ringEquivOfResidueFieldEquiv p hπ₀ hπ₁ e π₀ = π₁ := by
  have h₀ : (π₀ : K₀) = laurentSeriesEquiv p hπ₀ (PowerSeries.X : PowerSeries 𝓀[K₀]) := by
    rw [laurentSeriesEquiv_coe, powerSeriesEquiv_X]
  rw [h₀, ringEquivOfResidueFieldEquiv, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
    RingEquiv.trans_apply, laurentSeriesCongr_ofPowerSeries, PowerSeries.map_X,
    laurentSeriesEquiv_coe, powerSeriesEquiv_X]

/-- `ringEquivOfResidueFieldEquiv p hπ₀ hπ₁ e` maps the Teichmüller lift of `a` to that of `e a`. -/
@[simp]
theorem ringEquivOfResidueFieldEquiv_teichmullerLift (a : 𝓀[K₀]) :
    ringEquivOfResidueFieldEquiv p hπ₀ hπ₁ e ((TauCeti.teichmullerLift K₀ a : 𝒪[K₀]) : K₀) =
      ((TauCeti.teichmullerLift K₁ (e a) : 𝒪[K₁]) : K₁) := by
  rw [← powerSeriesEquiv_C (p := p) hπ₀, ← laurentSeriesEquiv_coe, ringEquivOfResidueFieldEquiv,
    RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingEquiv.trans_apply,
    laurentSeriesCongr_ofPowerSeries, PowerSeries.map_C, laurentSeriesEquiv_coe,
    powerSeriesEquiv_C]
  rfl

include p in
/-- Two local fields of characteristic `p` whose residue fields have the same order are isomorphic,
as each is the Laurent series field over its residue field and two finite fields of the same order
are isomorphic, by `FiniteField.ringEquivOfCardEq` ([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
theorem nonempty_ringEquiv_of_natCard_residueField_eq
    (h : Nat.card 𝓀[K₀] = Nat.card 𝓀[K₁]) : Nonempty (K₀ ≃+* K₁) := by
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K₀]
  obtain ⟨ϖ₁, hϖ₁⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K₁]
  let _ := Fintype.ofFinite 𝓀[K₀]
  let _ := Fintype.ofFinite 𝓀[K₁]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact ⟨ringEquivOfResidueFieldEquiv p hϖ₀ hϖ₁ (FiniteField.ringEquivOfCardEq h)⟩

end Cohen

/-! ## Reduction to automorphisms -/

section Reduction

/-- If every filtration-preserving automorphism of `ProPQuotient K₀ p` is induced by an automorphism
of `K₀`, as `hAut` says, then, given a field isomorphism `f₀ : K₀ ≃+* K₁`, every
filtration-preserving isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` maps the image of
each `σ` to that of `conjugate hθ σ`, for an isomorphism `θ` of algebraic closures extending a field
isomorphism `f : K₀ ≃+* K₁` ([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringEquiv (p : ℕ) (f₀ : K₀ ≃+* K₁)
    (hAut : ∀ g' : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₀ p,
      (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
        (proPFiltration K₀ p v).map (g' : ProPQuotient K₀ p →* ProPQuotient K₀ p) =
          proPFiltration K₀ p v) →
      ∃ f : K₀ ≃+* K₀, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₀,
        ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₀ _ (f a),
          ∀ σ, g' (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ))
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) := by
  -- step 1
  obtain ⟨θ₀, hθ₀⟩ := exists_algebraicClosure_ringEquiv f₀
  -- step 2
  have hg' (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) (hv : 0 < (v : ℝ)) :
      (proPFiltration K₀ p v).map
          ((g.trans (proPQuotientCongr hθ₀ p).symm : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₀ p) :
            ProPQuotient K₀ p →* ProPQuotient K₀ p) =
        proPFiltration K₀ p v := by
    have hc : ((g.trans (proPQuotientCongr hθ₀ p).symm :
          ProPQuotient K₀ p ≃ₜ* ProPQuotient K₀ p) : ProPQuotient K₀ p →* ProPQuotient K₀ p) =
        ((proPQuotientCongr hθ₀ p).symm : ProPQuotient K₁ p →* ProPQuotient K₀ p).comp
          (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) :=
      MonoidHom.ext fun _ ↦ rfl
    rw [hc, ← Subgroup.map_map, hg v hv, map_proPQuotientCongr_symm_proPFiltration]
  -- step 3
  obtain ⟨f₁, θ₁, hθ₁, h₁⟩ := hAut _ hg'
  refine ⟨f₁.trans f₀, θ₁.trans θ₀, trans_apply_algebraMap hθ₁ hθ₀, fun σ ↦ ?_⟩
  -- step 4
  calc g (QuotientGroup.mk σ)
      = proPQuotientCongr hθ₀ p
          ((g.trans (proPQuotientCongr hθ₀ p).symm) (QuotientGroup.mk σ)) := by
        rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.apply_symm_apply]
    _ = proPQuotientCongr hθ₀ p (QuotientGroup.mk (conjugate hθ₁ σ)) := by rw [h₁]
    _ = QuotientGroup.mk (conjugate (trans_apply_algebraMap hθ₁ hθ₀) σ) := by
        rw [proPQuotientCongr_mk, conjugate_trans]

/-- If every filtration-preserving automorphism of `ProPQuotient K₀ p` is induced by an automorphism
of `K₀`, as `hAut` says, and `K₀` and `K₁` have characteristic `p` and residue fields of the same
order, then every filtration-preserving isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p`
maps the image of each `σ` to that of `conjugate hθ σ`, for an isomorphism `θ` of algebraic closures
extending a field isomorphism `f : K₀ ≃+* K₁` ([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_natCard_residueField_eq (p : ℕ) [Fact p.Prime]
    [CharP K₀ p] [CharP K₁ p] (h : Nat.card 𝓀[K₀] = Nat.card 𝓀[K₁])
    (hAut : ∀ g' : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₀ p,
      (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
        (proPFiltration K₀ p v).map (g' : ProPQuotient K₀ p →* ProPQuotient K₀ p) =
          proPFiltration K₀ p v) →
      ∃ f : K₀ ≃+* K₀, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₀,
        ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₀ _ (f a),
          ∀ σ, g' (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ))
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  (nonempty_ringEquiv_of_natCard_residueField_eq p h).elim fun f₀ ↦
    exists_ringEquiv_eq_conjugate_of_ringEquiv p f₀ hAut g hg

end Reduction

end LocalFieldReconstruction
