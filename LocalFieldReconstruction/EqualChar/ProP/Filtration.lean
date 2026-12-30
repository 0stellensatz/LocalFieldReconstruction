module

public import Mathlib
public import LocalFieldReconstruction.Ramification.HerbrandExamples
public import LocalFieldReconstruction.EqualChar.Reduction.MaximalPExtensionTransport
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Duality

/-!
# The upper ramification filtration of the maximal pro-`p` quotient

Let `K` be a nonarchimedean local field whose residue field has characteristic `p`, and
`ProPQuotient K p` the maximal pro-`p` quotient of `Field.absoluteGaloisGroup K`, with its upper
ramification filtration `proPFiltration K p`, the image of
`TauCeti.localAbsoluteUpperRamificationGroup K`. This file describes the filtration at the indices
`v` with `0 ≤ (v : ℝ)` and `(v : ℝ) ≤ 1`, and its trace on the subgroup `proPFixingSubgroup L p` of
`ProPQuotient K p` that an intermediate field `L` of `AlgebraicClosure K` inside the maximal
`p`-extension `maximalPExtension K p` cuts out.

At every index `v` with `0 ≤ (v : ℝ)` and `(v : ℝ) ≤ 1`, `proPFiltration K p v` is the image
`proPInertiaSubgroup K p` of the inertia subgroup `TauCeti.inertiaSubgroup K`. So, for local fields
`K₀` and `K₁` whose residue fields both have characteristic `p`, an isomorphism of maximal pro-`p`
quotients that respects the filtration at the indices `v` with `0 < (v : ℝ)` maps
`proPInertiaSubgroup K₀ p` onto `proPInertiaSubgroup K₁ p`, and respects the filtration at `0` as
well.

An intermediate field `L` inside `maximalPExtension K p` has the same maximal `p`-extension as `K`
([Abrashkin 2010, §6][Abrashkin2010]): the homomorphism
`proPIncl L p : ProPQuotient L p →* ProPQuotient K p` induced by the inclusion of absolute Galois
groups is injective, with image `proPFixingSubgroup L p`. For `L` finite and Galois over `K`,
`proPIncl L p` maps the filtration of `ProPQuotient L p` at `u` onto the part in
`proPFixingSubgroup L p` of the filtration of `ProPQuotient K p` at `herbrand K L u`, which is the
pro-`p` form of the compatibility of the lower numbering with subgroups, read in the upper numbering
through the transitivity of the Herbrand functions ([Serre 1979, Chap. IV, §1, Prop. 2][Serre1979],
[Serre 1979, Chap. IV, §3, Prop. 15][Serre1979]), and the inertia subgroup of `ProPQuotient L p`
onto the part in `proPFixingSubgroup L p` of that of `ProPQuotient K p`. The restriction to `L`
factors through `ProPQuotient K p`, as `proPRestrictNormalHom hL`, with kernel
`proPFixingSubgroup L p`, and maps the filtration onto the upper ramification filtration of
`L ≃ₐ[K] L` ([Serre 1979, Chap. IV, §3, Prop. 14][Serre1979]).

## Main definitions

* `LocalFieldReconstruction.openNormalFixedField K U`: the fixed field of an open normal subgroup
  `U` of `Field.absoluteGaloisGroup K`, a finite Galois extension of `K`.
* `LocalFieldReconstruction.proPInertiaSubgroup K p`: the image of the inertia subgroup in
  `ProPQuotient K p`.
* `LocalFieldReconstruction.proPFixingSubgroup L p`: the image of the fixing subgroup of `L` in
  `ProPQuotient K p`.
* `LocalFieldReconstruction.proPRestrictNormalHom hL`: the restriction to `L`, from
  `ProPQuotient K p` to `L ≃ₐ[K] L`.

## Main statements

* `LocalFieldReconstruction.proPFiltration_eq_proPInertiaSubgroup`: for `p` the residue
  characteristic, `proPFiltration K p v = proPInertiaSubgroup K p` at every index `v` with
  `0 ≤ (v : ℝ)` and `(v : ℝ) ≤ 1`.
* `LocalFieldReconstruction.map_proPInertiaSubgroup_of_forall_pos` and
  `LocalFieldReconstruction.map_proPFiltration_of_forall_pos`: for `K₀` and `K₁` both of residue
  characteristic `p`, an isomorphism of maximal pro-`p` quotients respecting the filtration at the
  indices `v` with `0 < (v : ℝ)` maps inertia onto inertia, and respects the filtration at every
  index `v` with `0 ≤ (v : ℝ)`.
* `LocalFieldReconstruction.injective_proPIncl` and `LocalFieldReconstruction.range_proPIncl`:
  `proPIncl L p` embeds `ProPQuotient L p` onto `proPFixingSubgroup L p`.
* `LocalFieldReconstruction.map_proPIncl_proPFiltration` and
  `LocalFieldReconstruction.comap_proPIncl_proPFiltration`: the filtration of `ProPQuotient L p` is
  the trace on `proPFixingSubgroup L p` of that of `ProPQuotient K p`, reindexed by the Herbrand
  function of `L` / `K`.
* `LocalFieldReconstruction.map_proPIncl_proPInertiaSubgroup`: the same for the inertia subgroups.
* `LocalFieldReconstruction.ker_proPRestrictNormalHom` and
  `LocalFieldReconstruction.map_proPRestrictNormalHom_proPFiltration`: the kernel of the restriction
  to `L`, and the image of the filtration.

## Implementation notes

* The equality `proPFiltration K p v = proPInertiaSubgroup K p` is proved at the finite levels. For
  an open normal subgroup `U` of `Field.absoluteGaloisGroup K` containing `proPKernel K p`, the
  fixed field `openNormalFixedField K U` is a finite Galois extension of `K` whose Galois group is a
  `p`-group, so its lower ramification groups of index `0` and `1` agree, the quotient having order
  prime to `p` ([Serre 1979, Chap. IV, §2, Cor. 1 to Prop. 7, p.67][Serre1979]), and so do its upper
  ramification groups of index `0` and `v`. Hence the inertia subgroup lies in
  `TauCeti.localAbsoluteUpperRamificationGroup K v ⊔ proPKernel K p ⊔ U.toSubgroup` for every open
  normal subgroup `U`, so in `TauCeti.localAbsoluteUpperRamificationGroup K v ⊔ proPKernel K p`, a
  closed subgroup and so the intersection of these (`Subgroup.eq_iInf_sup_openNormalSubgroup`). This
  avoids comparing the images of the inertia and wild inertia subgroups, which needs the tame
  quotient to be of order prime to `p` and the image of a closure to be the closure of the image.
* The hypothesis `ringChar 𝓀[K] = p` cannot be dropped. For a residue characteristic ℓ other than
  `p`, the wild inertia subgroup is a pro-ℓ group, so `proPFiltration K p v` is trivial for
  `0 < (v : ℝ)`, while `proPInertiaSubgroup K p`, the image of the tame inertia, is not when `K`
  contains the `p`-th roots of unity.
* `proPFixingSubgroup L p` is a subgroup of `ProPQuotient K p`, and `ProPQuotient L p` is a
  different type, which the homomorphism `proPIncl L p` of
  `LocalFieldReconstruction.EqualChar.ArtinSchreier.Duality` maps onto it. Neither takes a
  hypothesis on `L`; the statements needing `L` to lie in `maximalPExtension K p` take it as `hL`.
* The image of an intersection under the quotient map is computed by the modular law
  `LocalFieldReconstruction.Subgroup.map_inf_of_ker_le`: a homomorphism whose kernel lies in `A`
  maps `A ⊓ B` onto the intersection of the images. Mathlib has the case of an injective
  homomorphism, `Subgroup.map_inf_eq`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open TauCeti TauCeti.LocalFieldsRamification IntermediateField
open scoped ValuativeRel

namespace LocalFieldReconstruction

/-! ## The fixed field of an open normal subgroup -/

section FixedField

variable (K : Type*) [Field K] (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K))

/-- The fixed field of an open normal subgroup `U` of `Field.absoluteGaloisGroup K`: the elements of
the separable closure `separableClosure K (AlgebraicClosure K)` fixed by `U`. -/
noncomputable def openNormalFixedField : IntermediateField K (AlgebraicClosure K) :=
  fixedField U.toSubgroup ⊓ separableClosure K (AlgebraicClosure K)

/-- The fixing subgroup of `openNormalFixedField K U` is `U`: a closed subgroup is the fixing
subgroup of its fixed field. -/
theorem fixingSubgroup_openNormalFixedField :
    (openNormalFixedField K U).fixingSubgroup = U.toSubgroup := by
  have hU : IsClosed (U.toSubgroup : Set (Field.absoluteGaloisGroup K)) :=
    Subgroup.isClosed_of_isOpen _ U.isOpen'
  rw [openNormalFixedField, fixingSubgroup_inf_separableClosure]
  exact TauCeti.fixingSubgroup_fixedField hU

/-- `openNormalFixedField K U` is finite over `K`: the open subgroup `U` contains the fixing
subgroup of some finite intermediate field `L`, and `openNormalFixedField K U` lies in `L`. -/
instance finiteDimensional_openNormalFixedField :
    FiniteDimensional K (openNormalFixedField K U) := by
  have hopen : IsOpen (U.toSubgroup : Set (Field.absoluteGaloisGroup K)) := U.isOpen'
  obtain ⟨L, hL, hLH⟩ := (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) _).mp
    (hopen.mem_nhds (Subgroup.one_mem _))
  have hle : openNormalFixedField K U ≤ L := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_inf.mp hx
    have hfix : x ∈ fixedField (L ⊓ separableClosure K (AlgebraicClosure K)).fixingSubgroup := by
      rw [fixingSubgroup_inf_separableClosure]
      exact (mem_fixedField_iff _ _).mpr fun τ hτ ↦ (mem_fixedField_iff _ _).mp hx₁ τ (hLH hτ)
    have hmem := (fixedField_fixingSubgroup_inf_separableClosure
      (inf_le_right : L ⊓ separableClosure K (AlgebraicClosure K) ≤ _)).le
      (mem_inf.mpr ⟨hfix, hx₂⟩)
    exact (mem_inf.mp hmem).1
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

/-- `openNormalFixedField K U` is Galois over `K`: it is separable, lying in the separable closure,
and normal, since `U` is normal. -/
instance isGalois_openNormalFixedField : IsGalois K (openNormalFixedField K U) := by
  have : Algebra.IsSeparable K (openNormalFixedField K U) :=
    (le_separableClosure_iff K (AlgebraicClosure K) _).mp inf_le_right
  have hnormal : U.toSubgroup.Normal := U.isNormal'
  have : Normal K (openNormalFixedField K U) := by
    refine normal_iff_forall_map_le'.mpr fun σ y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).mp hy
    obtain ⟨hx₁, hx₂⟩ := mem_inf.mp hx
    refine mem_inf.mpr ⟨(mem_fixedField_iff _ _).mpr fun τ hτ ↦ ?_,
      (map_mem_separableClosure_iff (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)).mpr hx₂⟩
    have h : σ.symm (τ (σ x)) = x := (mem_fixedField_iff _ _).mp hx₁ _ (hnormal.conj_mem' τ hτ σ)
    exact (σ.symm_apply_eq).mp h
  exact ⟨⟩

variable {K U} {p : ℕ}

/-- For `U` containing `proPKernel K p`, `openNormalFixedField K U` lies in
`maximalPExtension K p`. -/
theorem openNormalFixedField_le_maximalPExtension (hU : proPKernel K p ≤ U.toSubgroup) :
    openNormalFixedField K U ≤ maximalPExtension K p :=
  (le_maximalPExtension_iff_proPKernel_le p (inf_le_right : openNormalFixedField K U ≤ _)).mpr
    (hU.trans (fixingSubgroup_openNormalFixedField K U).ge)

/-- For `U` containing `proPKernel K p`, the Galois group of `openNormalFixedField K U` over `K` is
a `p`-group. -/
theorem isPGroup_openNormalFixedField (hU : proPKernel K p ≤ U.toSubgroup) :
    IsPGroup p (openNormalFixedField K U ≃ₐ[K] openNormalFixedField K U) :=
  (le_maximalPExtension_iff_isPGroup p _).mp (openNormalFixedField_le_maximalPExtension hU)

end FixedField

/-! ## The filtration at the indices from `0` to `1` -/

section Inertia

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (p : ℕ)

/-- For `p` the residue characteristic, the upper ramification group of `K` of index `0`, the
inertia subgroup, lies in the join of the one of index `v` and `proPKernel K p`, for `0 ≤ (v : ℝ)`
and `(v : ℝ) ≤ 1`. The join is closed, so it is the intersection of its joins with the open normal
subgroups `U` of `Field.absoluteGaloisGroup K` (`Subgroup.eq_iInf_sup_openNormalSubgroup`). The
fixed field of `U.toSubgroup ⊔ proPKernel K p` is a finite Galois extension whose Galois group is a
`p`-group, so its upper ramification groups of index `0` and `v` agree
(`LocalFieldReconstruction.upperRamificationGroup_eq_upperRamificationGroup_zero_of_isPGroup`), and
are the images of those of `K`
(`TauCeti.map_restrictNormalHom_localAbsoluteUpperRamificationGroup`). -/
theorem localAbsoluteUpperRamificationGroup_zero_le_sup_proPKernel (hp : ringChar 𝓀[K] = p)
    {v : RamificationIndexDomain} (hv0 : 0 ≤ (v : ℝ)) (hv1 : (v : ℝ) ≤ 1) :
    TauCeti.localAbsoluteUpperRamificationGroup K ⟨0, by norm_num⟩ ≤
      TauCeti.localAbsoluteUpperRamificationGroup K v ⊔ proPKernel K p := by
  -- the join is closed, as the product of a compact subgroup and a closed normal one
  have hA : IsClosed ((TauCeti.localAbsoluteUpperRamificationGroup K v ⊔ proPKernel K p :
      Subgroup (Field.absoluteGaloisGroup K)) : Set (Field.absoluteGaloisGroup K)) := by
    rw [Subgroup.mul_normal]
    exact (isClosed_proPKernel K p).mul_left_of_isCompact
      (isClosed_localAbsoluteUpperRamificationGroup K v).isCompact
  refine (le_iInf fun U ↦ ?_).trans (Subgroup.eq_iInf_sup_openNormalSubgroup _ hA).ge
  -- the fixed field `M` of `U.toSubgroup ⊔ proPKernel K p` is a finite Galois `p`-extension
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup (Field.absoluteGaloisGroup K),
      V.toSubgroup = U.toSubgroup ⊔ proPKernel K p :=
    ⟨{ toSubgroup := U.toSubgroup ⊔ proPKernel K p
       isOpen' := Subgroup.isOpen_mono le_sup_left U.isOpen'
       isNormal' := Subgroup.sup_normal _ _ }, rfl⟩
  set M := openNormalFixedField K V
  have : FiniteDimensional K M := finiteDimensional_openNormalFixedField K V
  have : IsGalois K M := isGalois_openNormalFixedField K V
  have hG : IsPGroup p (M ≃ₐ[K] M) := isPGroup_openNormalFixedField (le_sup_right.trans hV.ge)
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) M
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) M
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) M
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) M
  -- restriction to `M` maps the upper ramification groups of index `0` and `v` onto one group
  have h := upperRamificationGroup_eq_upperRamificationGroup_zero_of_isPGroup hp hG hv0 hv1
  rw [← map_restrictNormalHom_localAbsoluteUpperRamificationGroup M v,
    ← map_restrictNormalHom_localAbsoluteUpperRamificationGroup M ⟨0, by norm_num⟩] at h
  intro σ hσ
  obtain ⟨τ, hτ, hτσ⟩ : ∃ τ : Field.absoluteGaloisGroup K,
      τ ∈ TauCeti.localAbsoluteUpperRamificationGroup K v ∧
        AlgEquiv.restrictNormalHom M τ = AlgEquiv.restrictNormalHom M σ := by
    have hσ' := Subgroup.mem_map_of_mem (AlgEquiv.restrictNormalHom M) hσ
    rw [← h] at hσ'
    exact Subgroup.mem_map.mp hσ'
  -- so `σ` is `τ` times an element of the fixing subgroup of `M`
  have hker : τ⁻¹ * σ ∈ V.toSubgroup :=
    (fixingSubgroup_openNormalFixedField K V).le
      ((restrictNormalHom_ker M).le ((MonoidHom.eq_iff _).mp hτσ.symm))
  have hmem := Subgroup.mul_mem_sup hτ hker
  rw [mul_inv_cancel_left, hV] at hmem
  have hle : TauCeti.localAbsoluteUpperRamificationGroup K v ⊔ (U.toSubgroup ⊔ proPKernel K p) ≤
      TauCeti.localAbsoluteUpperRamificationGroup K v ⊔ proPKernel K p ⊔ U.toSubgroup :=
    sup_le (le_sup_left.trans le_sup_left) (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  exact hle hmem

/-- For `p` the residue characteristic, the filtration of `ProPQuotient K p` at an index `v` with
`0 ≤ (v : ℝ)` and `(v : ℝ) ≤ 1` is the one at `0`. -/
theorem proPFiltration_eq_proPFiltration_zero (hp : ringChar 𝓀[K] = p)
    {v : RamificationIndexDomain} (hv0 : 0 ≤ (v : ℝ)) (hv1 : (v : ℝ) ≤ 1) :
    proPFiltration K p v = proPFiltration K p ⟨0, by norm_num⟩ := by
  refine le_antisymm (Subgroup.map_mono (localAbsoluteUpperRamificationGroup_antitone K
    (show (⟨0, by norm_num⟩ : RamificationIndexDomain) ≤ v from hv0))) ?_
  have h : (TauCeti.localAbsoluteUpperRamificationGroup K v ⊔ proPKernel K p).map
      (QuotientGroup.mk' (proPKernel K p)) = proPFiltration K p v := by
    rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).ge,
      sup_bot_eq]
    rfl
  exact (Subgroup.map_mono
    (localAbsoluteUpperRamificationGroup_zero_le_sup_proPKernel K p hp hv0 hv1)).trans h.le

/-- The image in the maximal pro-`p` quotient `ProPQuotient K p` of the inertia subgroup
`TauCeti.inertiaSubgroup K`: the inertia subgroup of the Galois group of `maximalPExtension K p`
over `K`. -/
noncomputable def proPInertiaSubgroup : Subgroup (ProPQuotient K p) :=
  (TauCeti.inertiaSubgroup K).map (QuotientGroup.mk' (proPKernel K p))

/-- The filtration of `ProPQuotient K p` at `0` is the image of the inertia subgroup. -/
theorem proPFiltration_zero : proPFiltration K p ⟨0, by norm_num⟩ = proPInertiaSubgroup K p := by
  rw [proPFiltration, proPInertiaSubgroup, localAbsoluteUpperRamificationGroup_zero]

/-- For `p` the residue characteristic, the filtration of `ProPQuotient K p` at an index `v` with
`0 ≤ (v : ℝ)` and `(v : ℝ) ≤ 1` is the image of the inertia subgroup. -/
theorem proPFiltration_eq_proPInertiaSubgroup (hp : ringChar 𝓀[K] = p)
    {v : RamificationIndexDomain} (hv0 : 0 ≤ (v : ℝ)) (hv1 : (v : ℝ) ≤ 1) :
    proPFiltration K p v = proPInertiaSubgroup K p :=
  (proPFiltration_eq_proPFiltration_zero K p hp hv0 hv1).trans (proPFiltration_zero K p)

/-- The filtration of `ProPQuotient K p` at an index `v` with `0 ≤ (v : ℝ)` lies in the image of the
inertia subgroup. -/
theorem proPFiltration_le_proPInertiaSubgroup {v : RamificationIndexDomain} (hv0 : 0 ≤ (v : ℝ)) :
    proPFiltration K p v ≤ proPInertiaSubgroup K p :=
  Subgroup.map_mono (localAbsoluteUpperRamificationGroup_le_inertiaSubgroup K hv0)

end Inertia

/-! ## Isomorphisms respecting the filtration at the positive indices -/

section Isomorphism

variable {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] {p : ℕ}

/-- An isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` mapping the filtration of
`ProPQuotient K₀ p` at every index `v` with `0 < (v : ℝ)` onto that of `ProPQuotient K₁ p` maps the
image of the inertia subgroup of `K₀` onto that of `K₁`, for `p` the residue characteristic of both:
both are the filtration at `1`. -/
theorem map_proPInertiaSubgroup_of_forall_pos (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (h₀ : ringChar 𝓀[K₀] = p) (h₁ : ringChar 𝓀[K₁] = p)
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    (proPInertiaSubgroup K₀ p).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      proPInertiaSubgroup K₁ p := by
  rw [← proPFiltration_eq_proPInertiaSubgroup K₀ p h₀ (v := ⟨1, by norm_num⟩) zero_le_one le_rfl,
    ← proPFiltration_eq_proPInertiaSubgroup K₁ p h₁ (v := ⟨1, by norm_num⟩) zero_le_one le_rfl]
  exact hg ⟨1, by norm_num⟩ zero_lt_one

/-- An isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` mapping the filtration of
`ProPQuotient K₀ p` at every index `v` with `0 < (v : ℝ)` onto that of `ProPQuotient K₁ p` does so
at every index `v` with `0 ≤ (v : ℝ)`, for `p` the residue characteristic of both. This is the
pro-`p` form of `LocalFieldReconstruction.map_localAbsoluteUpperRamificationGroup_of_forall_pos`. -/
theorem map_proPFiltration_of_forall_pos (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (h₀ : ringChar 𝓀[K₀] = p) (h₁ : ringChar 𝓀[K₁] = p)
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v)
    (v : RamificationIndexDomain) (hv : 0 ≤ (v : ℝ)) :
    (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      proPFiltration K₁ p v := by
  rcases le_or_gt (v : ℝ) 1 with hv1 | hv1
  · rw [proPFiltration_eq_proPInertiaSubgroup K₀ p h₀ hv hv1,
      proPFiltration_eq_proPInertiaSubgroup K₁ p h₁ hv hv1]
    exact map_proPInertiaSubgroup_of_forall_pos g h₀ h₁ hg
  · exact hg v (zero_lt_one.trans hv1)

end Isomorphism

/-! ## The subgroup cut out by a subextension of the maximal `p`-extension -/

section Subextension

variable {K : Type*} [Field K] (L : IntermediateField K (AlgebraicClosure K)) (p : ℕ)

/-- The image in `ProPQuotient K p` of the fixing subgroup of `L`. For `L` inside
`maximalPExtension K p`, this is the Galois group of `maximalPExtension K p` over `L`, which is the
maximal `p`-extension of `L` ([Abrashkin 2010, §6][Abrashkin2010]). -/
noncomputable def proPFixingSubgroup : Subgroup (ProPQuotient K p) :=
  (L.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup K)).map
    (QuotientGroup.mk' (proPKernel K p))

/-- The image of `proPIncl L p` is `proPFixingSubgroup L p`, as the image of
`absoluteGaloisGroupIncl L` is the fixing subgroup of `L`. -/
theorem range_proPIncl : (proPIncl L p).range = proPFixingSubgroup L p := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨absoluteGaloisGroupIncl L σ, absoluteGaloisGroupIncl_mem_fixingSubgroup L σ, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨σ, rfl⟩ := (range_absoluteGaloisGroupIncl L).ge hτ
    exact ⟨QuotientGroup.mk σ, rfl⟩

/-- For `L` finite over `K`, `proPFixingSubgroup L p` is open, as the image of the open subgroup
`L.fixingSubgroup` under the open quotient map. -/
theorem isOpen_proPFixingSubgroup [FiniteDimensional K L] :
    IsOpen (proPFixingSubgroup L p : Set (ProPQuotient K p)) :=
  QuotientGroup.isOpenMap_coe _ (fixingSubgroup_isOpen L)

/-- For `L` normal over `K`, `proPFixingSubgroup L p` is normal, as the image of the normal subgroup
`L.fixingSubgroup` under a surjective homomorphism. -/
instance proPFixingSubgroup_normal [Normal K L] : (proPFixingSubgroup L p).Normal := by
  have : L.fixingSubgroup.Normal := L.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
  exact this.map (QuotientGroup.mk' (proPKernel K p))
    (QuotientGroup.mk'_surjective (proPKernel K p))

variable (K) in
/-- The image in `ProPQuotient K p` of the fixing subgroup of `maximalPExtension K p` is trivial. -/
theorem proPFixingSubgroup_maximalPExtension :
    proPFixingSubgroup (maximalPExtension K p) p = ⊥ := by
  rw [proPFixingSubgroup, fixingSubgroup_maximalPExtension]
  exact (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' _).ge

variable {L p}

/-- For `L` inside `maximalPExtension K p`, `proPIncl L p` is injective: the kernel `proPKernel L p`
of the maximal pro-`p` quotient of `L` is the preimage of `proPKernel K p`
(`LocalFieldReconstruction.proPKernel_eq_comap_absoluteGaloisGroupIncl`). -/
theorem injective_proPIncl (hL : L ≤ maximalPExtension K p) :
    Function.Injective (proPIncl L p) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  rw [proPIncl_mk, QuotientGroup.eq_one_iff] at hx
  rw [QuotientGroup.eq_one_iff, proPKernel_eq_comap_absoluteGaloisGroupIncl hL]
  exact hx

/-- For `L` inside `maximalPExtension K p`, the preimage of `proPFixingSubgroup L p` in
`Field.absoluteGaloisGroup K` is the fixing subgroup of `L`, which contains `proPKernel K p`. -/
theorem comap_mk_proPFixingSubgroup (hL : L ≤ maximalPExtension K p) :
    (proPFixingSubgroup L p).comap (QuotientGroup.mk' (proPKernel K p)) =
      (L.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup K)) := by
  ext σ
  refine ⟨fun ⟨τ, hτ, h⟩ ↦ ?_, fun h ↦ ⟨σ, h, rfl⟩⟩
  have : τ⁻¹ * σ ∈ L.fixingSubgroup := proPKernel_le_fixingSubgroup hL (QuotientGroup.eq.mp h)
  exact (congrArg (· ∈ L.fixingSubgroup) (mul_inv_cancel_left τ σ)).mp
    (L.fixingSubgroup.mul_mem hτ this)

end Subextension

/-! ## The restriction to a normal subextension -/

section Restriction

variable {K : Type*} [Field K] {L : IntermediateField K (AlgebraicClosure K)} [Normal K L] {p : ℕ}

/-- For `L` normal over `K` and inside `maximalPExtension K p`, the restriction to `L`, from
`ProPQuotient K p` to `L ≃ₐ[K] L`: the restriction from `Field.absoluteGaloisGroup K` is trivial on
`proPKernel K p`, which fixes `L`. -/
noncomputable def proPRestrictNormalHom (hL : L ≤ maximalPExtension K p) :
    ProPQuotient K p →* (L ≃ₐ[K] L) :=
  QuotientGroup.lift (proPKernel K p)
    (AlgEquiv.restrictNormalHom L : Field.absoluteGaloisGroup K →* (L ≃ₐ[K] L))
    ((proPKernel_le_fixingSubgroup hL).trans (restrictNormalHom_ker L).ge)

/-- `proPRestrictNormalHom hL` maps the image of `σ` to the restriction of `σ` to `L`. -/
@[simp]
theorem proPRestrictNormalHom_mk (hL : L ≤ maximalPExtension K p)
    (σ : Field.absoluteGaloisGroup K) :
    proPRestrictNormalHom hL (QuotientGroup.mk σ) = AlgEquiv.restrictNormalHom L σ :=
  rfl

/-- `proPRestrictNormalHom hL` is surjective, as the restriction to `L` is. -/
theorem surjective_proPRestrictNormalHom (hL : L ≤ maximalPExtension K p) :
    Function.Surjective (proPRestrictNormalHom hL) := by
  intro τ
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K) τ
  exact ⟨QuotientGroup.mk σ, rfl⟩

/-- The kernel of `proPRestrictNormalHom hL` is `proPFixingSubgroup L p`, the image of the kernel
`L.fixingSubgroup` of the restriction to `L`. -/
theorem ker_proPRestrictNormalHom (hL : L ≤ maximalPExtension K p) :
    (proPRestrictNormalHom hL).ker = proPFixingSubgroup L p := by
  ext x
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MonoidHom.mem_ker, proPRestrictNormalHom_mk]
  exact MonoidHom.mem_ker.symm.trans ((SetLike.ext_iff.mp (restrictNormalHom_ker L) σ).trans
    (SetLike.ext_iff.mp (comap_mk_proPFixingSubgroup hL) σ).symm)

end Restriction

/-! ## The filtration on the subgroup cut out by a finite Galois subextension -/

/-- The modular law: a homomorphism `f` whose kernel lies in `A` maps `A ⊓ B` onto
`A.map f ⊓ B.map f`. An element of `B` with the same image as an element of `A` differs from it by
an element of the kernel, so lies in `A`. Mathlib's `Subgroup.map_inf_eq` is the case of an
injective `f`. -/
theorem Subgroup.map_inf_of_ker_le {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    {A B : Subgroup G} (h : f.ker ≤ A) : (A ⊓ B).map f = A.map f ⊓ B.map f := by
  refine le_antisymm (Subgroup.map_inf_le _ _ _) ?_
  rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
  have hk : a⁻¹ * b ∈ A := h ((MonoidHom.eq_iff f).mp hab)
  exact ⟨b, ⟨by simpa using A.mul_mem ha hk, hb⟩, hab⟩

section Filtration

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K L] [IsGalois K L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  {p : ℕ}

/-- For `L` finite and Galois over `K` and inside `maximalPExtension K p`, `proPIncl L p` maps the
filtration of `ProPQuotient L p` at `u` onto the part in `proPFixingSubgroup L p` of the filtration
of `ProPQuotient K p` at `herbrand K L u`: the image under the quotient map of the absolute form
`LocalFieldReconstruction.map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup`, through
the modular law `LocalFieldReconstruction.Subgroup.map_inf_of_ker_le`. At the finite levels, this is
the compatibility of the lower numbering with subgroups, read in the upper numbering through the
transitivity of the Herbrand functions ([Serre 1979, Chap. IV, §1, Prop. 2][Serre1979],
[Serre 1979, Chap. IV, §3, Prop. 15][Serre1979]). -/
theorem map_proPIncl_proPFiltration (hL : L ≤ maximalPExtension K p) (u : RamificationIndexDomain) :
    (proPFiltration L p u).map (proPIncl L p) =
      proPFixingSubgroup L p ⊓ proPFiltration K p (herbrand K L u) := by
  have h : (proPIncl L p).comp (QuotientGroup.mk' (proPKernel L p)) =
      (QuotientGroup.mk' (proPKernel K p)).comp
        (absoluteGaloisGroupIncl L : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) :=
    MonoidHom.ext fun σ ↦ proPIncl_mk L p σ
  unfold proPFiltration
  rw [Subgroup.map_map, h, ← Subgroup.map_map,
    map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup]
  exact Subgroup.map_inf_of_ker_le
    ((QuotientGroup.ker_mk' _).trans_le (proPKernel_le_fixingSubgroup hL))

/-- For `L` finite and Galois over `K` and inside `maximalPExtension K p`, the preimage under
`proPIncl L p` of the filtration of `ProPQuotient K p` at `v` is the filtration of
`ProPQuotient L p` at `inverseHerbrand K L v`. -/
theorem comap_proPIncl_proPFiltration (hL : L ≤ maximalPExtension K p)
    (v : RamificationIndexDomain) :
    (proPFiltration K p v).comap (proPIncl L p) = proPFiltration L p (inverseHerbrand K L v) := by
  have h := map_proPIncl_proPFiltration hL (inverseHerbrand K L v)
  rw [herbrand_inverseHerbrand, ← range_proPIncl] at h
  rw [← Subgroup.comap_map_eq_self_of_injective (injective_proPIncl hL)
    (proPFiltration L p (inverseHerbrand K L v)), h]
  ext x
  simp

/-- For `L` finite and Galois over `K` and inside `maximalPExtension K p`, `proPIncl L p` maps the
image of the inertia subgroup of `L` onto the part in `proPFixingSubgroup L p` of the image of the
inertia subgroup of `K`. -/
theorem map_proPIncl_proPInertiaSubgroup (hL : L ≤ maximalPExtension K p) :
    (proPInertiaSubgroup L p).map (proPIncl L p) =
      proPFixingSubgroup L p ⊓ proPInertiaSubgroup K p := by
  have h := map_proPIncl_proPFiltration hL ⟨0, by norm_num⟩
  rwa [herbrand_of_coe_le_zero K L (u := ⟨0, by norm_num⟩) le_rfl, proPFiltration_zero,
    proPFiltration_zero] at h

/-- For `L` finite and Galois over `K` and inside `maximalPExtension K p`,
`proPRestrictNormalHom hL` maps the filtration of `ProPQuotient K p` at `v` onto the upper
ramification group `upperRamificationGroup K L v`
([Serre 1979, Chap. IV, §3, Prop. 14][Serre1979]). -/
theorem map_proPRestrictNormalHom_proPFiltration (hL : L ≤ maximalPExtension K p)
    (v : RamificationIndexDomain) :
    (proPFiltration K p v).map (proPRestrictNormalHom hL) = upperRamificationGroup K L v := by
  have h : (proPRestrictNormalHom hL).comp (QuotientGroup.mk' (proPKernel K p)) =
      AlgEquiv.restrictNormalHom L :=
    MonoidHom.ext fun σ ↦ rfl
  rw [proPFiltration, Subgroup.map_map, h]
  exact map_restrictNormalHom_localAbsoluteUpperRamificationGroup L v

end Filtration

end LocalFieldReconstruction
