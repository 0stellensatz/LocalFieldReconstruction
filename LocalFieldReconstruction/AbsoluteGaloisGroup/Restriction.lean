module

public import Mathlib
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
public import LocalFieldReconstruction.Ramification.AbsoluteSubgroup
public import LocalFieldReconstruction.Basic
public import LocalFieldReconstruction.Ramification.HerbrandUpper
public import LocalFieldReconstruction.Ramification.Inertia
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Subextension

/-!
# Restricting an isomorphism of absolute Galois groups to a finite Galois subextension

Let `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` be an isomorphism of the
absolute Galois groups of two fields, `N` an intermediate field of `AlgebraicClosure K₀` over `K₀`,
and `correspondingField α N` the subextension of `AlgebraicClosure K₁` over `K₁` corresponding to
it, whose fixing subgroup is the image under `α` of that of `N`
(`LocalFieldReconstruction.fixingSubgroup_correspondingField`). Read through the embeddings
`absoluteGaloisGroupIncl N` and `absoluteGaloisGroupIncl (correspondingField α N)` onto the fixing
subgroups, `α` restricts to an isomorphism `restrictEquiv α N` of the absolute Galois groups of `N`
and of `correspondingField α N`, which induces an isomorphism `proPRestrictEquiv α N p` of their
maximal pro-`p` quotients. For `N` normal over `K₀`, `α` also induces an isomorphism
`galoisGroupEquiv α N` of the Galois groups of `N` over `K₀` and of `correspondingField α N` over
`K₁`, the quotients of the absolute Galois groups by the fixing subgroups.

For nonarchimedean local fields `K₀`, `K₁`, `N` finite and Galois over `K₀`, and `α` mapping the
upper ramification groups of positive index of `K₀` onto those of `K₁`, these isomorphisms respect
the upper ramification filtrations. First, `α` then maps the upper ramification group of `K₀` of
every index `v` with `0 ≤ (v : ℝ)` onto that of `K₁`
(`LocalFieldReconstruction.map_localAbsoluteUpperRamificationGroup_of_forall_pos`), and the
restriction to `N` maps the upper ramification groups of `K₀` onto those of `N` over `K₀`
([Serre 1979, Chap. IV, §3, Prop. 14][Serre1979]), so `galoisGroupEquiv α N` maps the upper
ramification groups of `N` over `K₀` onto those of `correspondingField α N` over `K₁`. The two
extensions then have the same Herbrand function, which the orders of these groups determine
(`LocalFieldReconstruction.herbrand_eq_of_natCard_upperRamificationGroup_eq`). Second, the upper
ramification group of `N` of index `u` is the part in the fixing subgroup of `N` of that of `K₀` of
index `herbrand K₀ N u`, by the subgroup theorem for the upper numbering in its absolute form
(`LocalFieldReconstruction.comap_mapOfAlgebra_localAbsoluteUpperRamificationGroup`), and likewise
for `correspondingField α N`, with the same Herbrand function. So `restrictEquiv α N` maps the upper
ramification group of `N` of each positive index onto that of `correspondingField α N`, and
`proPRestrictEquiv α N p` maps their images in the maximal pro-`p` quotients onto each other.

This is the hypothesis under which the theorem for maximal pro-`p` quotients
([Abrashkin 2010, Thm. A][Abrashkin2010]) applies to `N` and `correspondingField α N`, in the
deduction from it of the theorem for absolute Galois groups, which
[Abrashkin 2010, p.2][Abrashkin2010] calls easy and does not write out. The same steps appear in the
deduction there of the mixed-characteristic case of the theorem for maximal pro-`p` quotients from
the equal-characteristic one ([Abrashkin 2010, §7.3][Abrashkin2010]). The file also records the
characteristic of a residue field, and that `proPKernel K p` is Tau Ceti's `TauCeti.proPKernel`.

## Main definitions

* `LocalFieldReconstruction.restrictEquiv α N`: the isomorphism
  `Field.absoluteGaloisGroup N ≃ₜ* Field.absoluteGaloisGroup (correspondingField α N)` induced by
  `α`.
* `LocalFieldReconstruction.galoisGroupEquiv α N`: the isomorphism
  `(N ≃ₐ[K₀] N) ≃* (correspondingField α N ≃ₐ[K₁] correspondingField α N)` induced by `α`.
* `LocalFieldReconstruction.proPRestrictEquiv α N p`: the isomorphism
  `ProPQuotient N p ≃ₜ* ProPQuotient (correspondingField α N) p` induced by `restrictEquiv α N`.

## Main statements

* `LocalFieldReconstruction.charP_residueField_of_charP`,
  `LocalFieldReconstruction.ringChar_residueField_of_charP`,
  `LocalFieldReconstruction.ringChar_residueField_eq_ringChar`,
  `LocalFieldReconstruction.ringChar_intermediateField`: the residue field of a field of
  characteristic `p ≠ 0`, for any valuation, has characteristic `p`, and so does an intermediate
  field of an extension of a field of characteristic `p`.
* `LocalFieldReconstruction.proPKernel_eq_tauCeti`: `proPKernel K p` is
  `TauCeti.proPKernel p (Field.absoluteGaloisGroup K)`.
* `LocalFieldReconstruction.comap_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup` and
  `LocalFieldReconstruction.map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup`: the
  upper ramification filtration of a finite Galois subextension `N` inside the absolute Galois group
  of `K`.
* `LocalFieldReconstruction.absoluteGaloisGroupIncl_restrictEquiv`: `restrictEquiv α N` is `α` read
  through the embeddings.
* `LocalFieldReconstruction.galoisGroupEquiv_restrictNormal`: `galoisGroupEquiv α N` is `α` read
  through the restrictions.
* `LocalFieldReconstruction.map_galoisGroupEquiv_upperRamificationGroup`,
  `LocalFieldReconstruction.herbrand_eq_herbrand_correspondingField` and
  `LocalFieldReconstruction.inverseHerbrand_eq_inverseHerbrand_correspondingField`:
  `galoisGroupEquiv α N` respects the upper ramification filtrations, and `N` and
  `correspondingField α N` have the same Herbrand functions.
* `LocalFieldReconstruction.map_restrictEquiv_localAbsoluteUpperRamificationGroup`:
  `restrictEquiv α N` respects the upper ramification groups of positive index.
* `LocalFieldReconstruction.map_proPRestrictEquiv_proPFiltration`: so does
  `proPRestrictEquiv α N p`, in the form of the hypothesis `hg` of the theorem for maximal pro-`p`
  quotients in `LocalFieldReconstruction.Main`.

## Implementation notes

* What needs local-field structures on `N` and on `correspondingField α N` takes them as instance
  arguments, compatible with those of `K₀` and `K₁` (`ValuativeExtension`): every compatible
  structure gives the same upper ramification groups, and an application installs
  `TauCeti.finiteIntermediateFieldValuativeRel` and its companions.
* `absoluteGaloisGroupIncl N` is `Field.absoluteGaloisGroup.mapOfAlgebra K N` for the algebra
  structure of `AlgebraicClosure N` over `AlgebraicClosure K` given by the inverse of
  `algebraicClosureEquiv N`. That structure is installed only inside the proof comparing the two, as
  it gives `AlgebraicClosure N` a second algebra structure over `N`
  (`LocalFieldReconstruction.AbsoluteGaloisGroup.Subextension`).
* `galoisGroupEquiv α N` is assembled from `QuotientGroup.quotientKerEquivOfSurjective` for the
  restrictions to `N` and to `correspondingField α N`, whose kernels are the fixing subgroups, and
  from `QuotientGroup.congr` for `α`, which matches them. The restrictions are taken as
  homomorphisms from `Field.absoluteGaloisGroup K₀` and `Field.absoluteGaloisGroup K₁`, not from
  `AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀`, the type `AlgEquiv.restrictNormalHom` gives
  them, so that their kernels are subgroups of the absolute Galois groups for `QuotientGroup.congr`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open IntermediateField TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction

/-! ## The characteristic of a residue field -/

section Characteristic

variable (L : Type*) [Field L] [ValuativeRel L]

/-- A field of characteristic `p`, for `p ≠ 0`, has a residue field of characteristic `p` for every
valuation. -/
theorem charP_residueField_of_charP (p : ℕ) [CharP L p] (hp : p ≠ 0) :
    CharP (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation L))) p := by
  have : CharP (Valuation.integer (ValuativeRel.valuation L)) p :=
    (Valuation.integer (ValuativeRel.valuation L)).subtype.charP Subtype.val_injective p
  exact CharP.of_ringHom_of_ne_zero (IsLocalRing.residue _) p hp

/-- A field of characteristic `p`, for `p ≠ 0`, has a residue field of characteristic `p` for every
valuation, in the form of `ringChar`. -/
theorem ringChar_residueField_of_charP (p : ℕ) [CharP L p] (hp : p ≠ 0) :
    ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation L))) = p := by
  have := charP_residueField_of_charP L p hp
  exact ringChar.eq _ p

/-- A field of positive characteristic has a residue field of the same characteristic for every
valuation. -/
theorem ringChar_residueField_eq_ringChar (h : ringChar L ≠ 0) :
    ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation L))) =
      ringChar L := by
  have := charP_residueField_of_charP L (ringChar L) h
  exact ringChar.eq _ _

/-- An intermediate field `N` of an extension `Ω` of `K` has the characteristic of `K`. -/
theorem ringChar_intermediateField {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (N : IntermediateField K Ω) : ringChar N = ringChar K :=
  (Algebra.ringChar_eq K N).symm

end Characteristic

/-! ## The kernel of the maximal pro-`p` quotient -/

/-- `proPKernel K p` is Tau Ceti's pro-`p` kernel `TauCeti.proPKernel p` of
`Field.absoluteGaloisGroup K`: both are the intersection of the open normal subgroups with quotient
a `p`-group. -/
theorem proPKernel_eq_tauCeti (K : Type*) [Field K] (p : ℕ) :
    proPKernel K p = TauCeti.proPKernel p (Field.absoluteGaloisGroup K) := by
  ext σ
  rw [TauCeti.mem_proPKernel_iff, proPKernel]
  simp only [Subgroup.mem_iInf]

/-! ## The upper filtration of a finite Galois subextension in the absolute Galois group -/

section Inclusion

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (N : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K N] [IsGalois K N]
  [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N] [ValuativeExtension K N]

/-- The preimage under `absoluteGaloisGroupIncl N` of the upper ramification group of `K` of index
`v` is the upper ramification group of `N` of index `inverseHerbrand K N v`, for `N` finite and
Galois over `K`: the absolute subgroup theorem
`LocalFieldReconstruction.comap_mapOfAlgebra_localAbsoluteUpperRamificationGroup`, as
`absoluteGaloisGroupIncl N` is `Field.absoluteGaloisGroup.mapOfAlgebra K N` for the algebra
structure of `AlgebraicClosure N` over `AlgebraicClosure K` given by the inverse of
`algebraicClosureEquiv N` ([Serre 1979, Chap. IV, §1, Prop. 2][Serre1979],
[Serre 1979, Chap. IV, §3, Prop. 15][Serre1979]). -/
theorem comap_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup
    (v : RamificationIndexDomain) :
    (TauCeti.localAbsoluteUpperRamificationGroup K v).comap
        (absoluteGaloisGroupIncl N : Field.absoluteGaloisGroup N →* Field.absoluteGaloisGroup K) =
      TauCeti.localAbsoluteUpperRamificationGroup N (inverseHerbrand K N v) := by
  set e := algebraicClosureEquiv N
  have hK (c : K) : algebraMap K (AlgebraicClosure N) c = e.symm (algebraMap K _ c) :=
    (IsScalarTower.algebraMap_apply K N (AlgebraicClosure N) c).trans
      ((e.symm.commutes _).symm.trans
        (congrArg e.symm (IsScalarTower.algebraMap_apply K N _ c).symm))
  have hse (y : AlgebraicClosure N) : e.symm (e y) = y := e.symm_apply_apply y
  have hinj : Function.Injective e.symm := e.symm.injective
  -- `AlgebraicClosure N` becomes an algebra over `AlgebraicClosure K`; what is needed of `e` above
  -- is stated first, as this gives `AlgebraicClosure N` a second algebra structure over `N`
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure N) := e.symm.toRingHom.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure N) :=
    IsScalarTower.of_algebraMap_eq hK
  have h : (absoluteGaloisGroupIncl N :
      Field.absoluteGaloisGroup N →* Field.absoluteGaloisGroup K) =
        (Field.absoluteGaloisGroup.mapOfAlgebra K N :
          Field.absoluteGaloisGroup N →* Field.absoluteGaloisGroup K) := by
    refine MonoidHom.ext fun σ ↦ AlgEquiv.ext fun x ↦ hinj ?_
    exact (hse _).trans (TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K N σ x).symm
  rw [h]
  exact comap_mapOfAlgebra_localAbsoluteUpperRamificationGroup K N v

/-- The image under `absoluteGaloisGroupIncl N` of the upper ramification group of `N` of index `u`
is the part in the fixing subgroup of `N` of the upper ramification group of `K` of index
`herbrand K N u`, for `N` finite and Galois over `K`. -/
theorem map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup
    (u : RamificationIndexDomain) :
    (TauCeti.localAbsoluteUpperRamificationGroup N u).map
        (absoluteGaloisGroupIncl N : Field.absoluteGaloisGroup N →* Field.absoluteGaloisGroup K) =
      (N.fixingSubgroup ⊓ TauCeti.localAbsoluteUpperRamificationGroup K (herbrand K N u) :
        Subgroup (Field.absoluteGaloisGroup K)) := by
  have h := comap_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup N (herbrand K N u)
  rw [inverseHerbrand_herbrand] at h
  rw [← h, Subgroup.map_comap_eq]
  exact congrArg (· ⊓ _) (range_absoluteGaloisGroupIncl N)

end Inclusion

/-! ## The restriction of `α` -/

section Restriction

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]
  (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
  (N : IntermediateField K₀ (AlgebraicClosure K₀))

/-- `α`, from the fixing subgroup of `N` onto that of `correspondingField α N`, its image. -/
noncomputable def fixingSubgroupMapEquiv :
    N.fixingSubgroup ≃ₜ* (correspondingField α N).fixingSubgroup where
  toFun σ := ⟨α σ.val, (apply_mem_fixingSubgroup_correspondingField_iff α N σ.val).2 σ.property⟩
  invFun τ := ⟨α.symm τ.val, (apply_mem_fixingSubgroup_correspondingField_iff α N (α.symm τ.val)).1
    ((congrArg (· ∈ (correspondingField α N).fixingSubgroup) (α.apply_symm_apply τ.val)).mpr
      τ.property)⟩
  left_inv σ := Subtype.ext (α.symm_apply_apply σ.val)
  right_inv τ := Subtype.ext (α.apply_symm_apply τ.val)
  map_mul' σ τ := Subtype.ext (map_mul α σ.val τ.val)
  continuous_toFun := (α.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (α.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- The isomorphism of the absolute Galois groups of `N` and of `correspondingField α N` induced by
`α` through their embeddings onto the fixing subgroups. -/
noncomputable def restrictEquiv :
    Field.absoluteGaloisGroup N ≃ₜ* Field.absoluteGaloisGroup (correspondingField α N) :=
  (absoluteGaloisGroupInclEquiv N).trans
    ((fixingSubgroupMapEquiv α N).trans
      (absoluteGaloisGroupInclEquiv (correspondingField α N)).symm)

/-- `restrictEquiv α N` is `α` read through the embeddings `absoluteGaloisGroupIncl`. -/
theorem absoluteGaloisGroupIncl_restrictEquiv (σ : Field.absoluteGaloisGroup N) :
    absoluteGaloisGroupIncl (correspondingField α N) (restrictEquiv α N σ) =
      α (absoluteGaloisGroupIncl N σ) := by
  change ((absoluteGaloisGroupInclEquiv (correspondingField α N)
      ((absoluteGaloisGroupInclEquiv (correspondingField α N)).symm
        (fixingSubgroupMapEquiv α N (absoluteGaloisGroupInclEquiv N σ))) :
          AlgebraicClosure K₁ ≃ₐ[K₁] AlgebraicClosure K₁)) = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- `(restrictEquiv α N).symm` is `α.symm` read through the embeddings `absoluteGaloisGroupIncl`. -/
theorem absoluteGaloisGroupIncl_restrictEquiv_symm
    (τ : Field.absoluteGaloisGroup (correspondingField α N)) :
    absoluteGaloisGroupIncl N ((restrictEquiv α N).symm τ) =
      α.symm (absoluteGaloisGroupIncl (correspondingField α N) τ) := by
  rw [α.eq_symm_apply, ← absoluteGaloisGroupIncl_restrictEquiv,
    ContinuousMulEquiv.apply_symm_apply]

/-- The isomorphism of the maximal pro-`p` quotients of the absolute Galois groups of `N` and of
`correspondingField α N` induced by `restrictEquiv α N`. -/
noncomputable def proPRestrictEquiv (p : ℕ) :
    ProPQuotient N p ≃ₜ* ProPQuotient (correspondingField α N) p :=
  (restrictEquiv α N).quotientCongr (proPKernel N p) (proPKernel (correspondingField α N) p) (by
    rw [proPKernel_eq_tauCeti, proPKernel_eq_tauCeti]
    exact TauCeti.map_proPKernel_eq (restrictEquiv α N))

/-- `proPRestrictEquiv α N p` maps the image of `σ` to that of `restrictEquiv α N σ`. -/
theorem proPRestrictEquiv_mk (p : ℕ) (σ : Field.absoluteGaloisGroup N) :
    proPRestrictEquiv α N p (QuotientGroup.mk σ) = QuotientGroup.mk (restrictEquiv α N σ) :=
  ContinuousMulEquiv.quotientCongr_mk _ _ _ _ σ

/-- The restriction to a normal intermediate field `N`, as a homomorphism from the absolute Galois
group, so that its kernel is a subgroup of `Field.absoluteGaloisGroup K`. -/
noncomputable def restrictHom {K : Type*} [Field K]
    (N : IntermediateField K (AlgebraicClosure K)) [Normal K N] :
    Field.absoluteGaloisGroup K →* (N ≃ₐ[K] N) :=
  AlgEquiv.restrictNormalHom N

/-- The restriction to a normal intermediate field is onto. -/
theorem restrictHom_surjective {K : Type*} [Field K]
    (N : IntermediateField K (AlgebraicClosure K)) [Normal K N] :
    Function.Surjective (restrictHom N) :=
  AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)

/-- The kernel of the restriction to `N` is the fixing subgroup of `N`. -/
private theorem mem_ker_restrictHom_iff {K : Type*} [Field K]
    (N : IntermediateField K (AlgebraicClosure K)) [Normal K N] (σ : Field.absoluteGaloisGroup K) :
    σ ∈ (restrictHom N).ker ↔ σ ∈ N.fixingSubgroup :=
  SetLike.ext_iff.1 N.restrictNormalHom_ker σ

/-- The restrictions to `N` and to `correspondingField α N` have kernels the fixing subgroups, which
`α` matches. -/
theorem map_ker_restrictHom [Normal K₀ N] :
    (restrictHom N).ker.map ((α : Field.absoluteGaloisGroup K₀ ≃* Field.absoluteGaloisGroup K₁) :
        Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
      (restrictHom (correspondingField α N)).ker := by
  ext τ
  rw [Subgroup.mem_map, mem_ker_restrictHom_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (apply_mem_fixingSubgroup_correspondingField_iff α N σ).2
      ((mem_ker_restrictHom_iff N σ).1 hσ)
  · intro hτ
    refine ⟨α.symm τ, (mem_ker_restrictHom_iff N _).2
      ((apply_mem_fixingSubgroup_correspondingField_iff α N _).1 ?_), α.apply_symm_apply τ⟩
    rwa [α.apply_symm_apply]

/-- The isomorphism of the Galois groups of `N` over `K₀` and of `correspondingField α N` over `K₁`
induced by `α`, for `N` normal over `K₀`: the Galois groups are the quotients of the absolute Galois
groups by the fixing subgroups, which `α` matches. -/
noncomputable def galoisGroupEquiv [Normal K₀ N] :
    (N ≃ₐ[K₀] N) ≃* (correspondingField α N ≃ₐ[K₁] correspondingField α N) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (restrictHom_surjective N)).symm.trans
    ((QuotientGroup.congr _ _ (α : Field.absoluteGaloisGroup K₀ ≃* Field.absoluteGaloisGroup K₁)
        (map_ker_restrictHom α N)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _
        (restrictHom_surjective (correspondingField α N))))

/-- `galoisGroupEquiv α N` maps the restriction of `σ` to `N` to the restriction of `α σ` to
`correspondingField α N`. -/
theorem galoisGroupEquiv_restrictNormal [Normal K₀ N] (σ : Field.absoluteGaloisGroup K₀) :
    galoisGroupEquiv α N (AlgEquiv.restrictNormal σ N) =
      AlgEquiv.restrictNormal (α σ) (correspondingField α N) := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _ (restrictHom_surjective N)).symm
      (AlgEquiv.restrictNormal σ N) = QuotientGroup.mk σ :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [galoisGroupEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, h]
  rfl

end Restriction

/-! ## Compatibility with the upper ramification filtrations -/

section Filtration

variable {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁]
  (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
  (N : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ N] [IsGalois K₀ N]
  [ValuativeRel N] [TopologicalSpace N] [IsNonarchimedeanLocalField N] [ValuativeExtension K₀ N]
  [ValuativeRel (correspondingField α N)] [TopologicalSpace (correspondingField α N)]
  [IsNonarchimedeanLocalField (correspondingField α N)]
  [ValuativeExtension K₁ (correspondingField α N)]

/-- For `α` respecting the upper ramification groups of positive index, `galoisGroupEquiv α N` maps
the upper ramification group of `N` over `K₀` of every index `v` with `0 ≤ (v : ℝ)` onto that of
`correspondingField α N` over `K₁`: the restriction maps the upper ramification groups of the
absolute Galois groups onto those of the finite Galois groups
([Serre 1979, Chap. IV, §3, Prop. 14][Serre1979]), and `α` respects them at every index `v` with
`0 ≤ (v : ℝ)`, index `0` included
(`LocalFieldReconstruction.map_localAbsoluteUpperRamificationGroup_of_forall_pos`). -/
theorem map_galoisGroupEquiv_upperRamificationGroup
    (hα : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (v : RamificationIndexDomain) (hv : 0 ≤ (v : ℝ)) :
    (upperRamificationGroup K₀ N v).map (galoisGroupEquiv α N :
        (N ≃ₐ[K₀] N) →* (correspondingField α N ≃ₐ[K₁] correspondingField α N)) =
      upperRamificationGroup K₁ (correspondingField α N) v := by
  have h₀ : upperRamificationGroup K₀ N v =
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map (restrictHom N) :=
    (TauCeti.map_restrictNormalHom_localAbsoluteUpperRamificationGroup N v).symm
  have h₁ : upperRamificationGroup K₁ (correspondingField α N) v =
      (TauCeti.localAbsoluteUpperRamificationGroup K₁ v).map
        (restrictHom (correspondingField α N)) :=
    (TauCeti.map_restrictNormalHom_localAbsoluteUpperRamificationGroup
      (correspondingField α N) v).symm
  rw [h₀, h₁, ← map_localAbsoluteUpperRamificationGroup_of_forall_pos α hα v hv,
    Subgroup.map_map, Subgroup.map_map]
  exact congrArg (fun f ↦ Subgroup.map f _)
    (MonoidHom.ext fun σ ↦ galoisGroupEquiv_restrictNormal α N σ)

/-- For `α` respecting the upper ramification groups of positive index, the upper ramification
groups of `correspondingField α N` over `K₁` and of `N` over `K₀` of every index `v` with
`0 ≤ (v : ℝ)` have the same order. -/
theorem natCard_upperRamificationGroup_correspondingField
    (hα : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (v : RamificationIndexDomain) (hv : 0 ≤ (v : ℝ)) :
    Nat.card (upperRamificationGroup K₁ (correspondingField α N) v) =
      Nat.card (upperRamificationGroup K₀ N v) := by
  rw [← map_galoisGroupEquiv_upperRamificationGroup α N hα v hv]
  exact Nat.card_congr ((upperRamificationGroup K₀ N v).equivMapOfInjective _
    (galoisGroupEquiv α N).injective).toEquiv.symm

/-- For `α` respecting the upper ramification groups of positive index, `N` over `K₀` and
`correspondingField α N` over `K₁` have the same Herbrand function. -/
theorem herbrand_eq_herbrand_correspondingField
    (hα : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    herbrand K₀ N = herbrand K₁ (correspondingField α N) :=
  herbrand_eq_of_natCard_upperRamificationGroup_eq K₀ N K₁ (correspondingField α N)
    fun v hv ↦ (natCard_upperRamificationGroup_correspondingField α N hα v hv).symm

/-- For `α` respecting the upper ramification groups of positive index, `N` over `K₀` and
`correspondingField α N` over `K₁` have the same inverse Herbrand function. -/
theorem inverseHerbrand_eq_inverseHerbrand_correspondingField
    (hα : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    inverseHerbrand K₀ N = inverseHerbrand K₁ (correspondingField α N) :=
  inverseHerbrand_eq_of_natCard_upperRamificationGroup_eq K₀ N K₁ (correspondingField α N)
    fun v hv ↦ (natCard_upperRamificationGroup_correspondingField α N hα v hv).symm

/-- The Herbrand function of a finite Galois extension is positive at positive indices. -/
private theorem coe_herbrand_pos {u : RamificationIndexDomain} (hu : 0 < (u : ℝ)) :
    0 < (herbrand K₀ N u : ℝ) := by
  have h := herbrand_strictMono K₀ N (show (⟨0, by norm_num⟩ : RamificationIndexDomain) < u from hu)
  rwa [herbrand_of_coe_le_zero K₀ N le_rfl] at h

/-- For `α` respecting the upper ramification groups of positive index, `restrictEquiv α N` maps the
upper ramification group of `N` of every positive index `u` onto that of `correspondingField α N`.
Inside the absolute Galois groups, the first is the part in the fixing subgroup of `N` of the upper
ramification group of `K₀` of index `herbrand K₀ N u`, and the second the part in the fixing
subgroup of `correspondingField α N` of that of `K₁` of index
`herbrand K₁ (correspondingField α N) u`, the same index; `α` maps the one onto the other. -/
theorem map_restrictEquiv_localAbsoluteUpperRamificationGroup
    (hα : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (u : RamificationIndexDomain) (hu : 0 < (u : ℝ)) :
    (TauCeti.localAbsoluteUpperRamificationGroup N u).map
        (restrictEquiv α N : Field.absoluteGaloisGroup N →*
          Field.absoluteGaloisGroup (correspondingField α N)) =
      TauCeti.localAbsoluteUpperRamificationGroup (correspondingField α N) u := by
  apply Subgroup.map_injective (f := (absoluteGaloisGroupIncl (correspondingField α N) :
    Field.absoluteGaloisGroup (correspondingField α N) →* Field.absoluteGaloisGroup K₁))
    (absoluteGaloisGroupIncl_injective (correspondingField α N))
  have hcomp : (absoluteGaloisGroupIncl (correspondingField α N) :
        Field.absoluteGaloisGroup (correspondingField α N) →* Field.absoluteGaloisGroup K₁).comp
        (restrictEquiv α N : Field.absoluteGaloisGroup N →*
          Field.absoluteGaloisGroup (correspondingField α N)) =
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁).comp
        (absoluteGaloisGroupIncl N : Field.absoluteGaloisGroup N →* Field.absoluteGaloisGroup K₀) :=
    MonoidHom.ext (absoluteGaloisGroupIncl_restrictEquiv α N)
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map,
    map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup,
    map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup,
    ← herbrand_eq_herbrand_correspondingField α N hα, ← hα _ (coe_herbrand_pos N hu)]
  exact (Subgroup.map_inf_eq _ _
    (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) α.injective).trans
    (congrArg (· ⊓ _) (fixingSubgroup_correspondingField α N).symm)

/-- For `α` respecting the upper ramification groups of positive index, `proPRestrictEquiv α N p`
maps the image of the upper ramification group of `N` of every positive index onto that of
`correspondingField α N`: the hypothesis `hg` of the theorem for maximal pro-`p` quotients in
`LocalFieldReconstruction.Main`, for `N` and `correspondingField α N`
([Abrashkin 2010, Thm. A][Abrashkin2010]). -/
theorem map_proPRestrictEquiv_proPFiltration
    (hα : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (p : ℕ) :
    ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration N p v).map (proPRestrictEquiv α N p :
          ProPQuotient N p →* ProPQuotient (correspondingField α N) p) =
        proPFiltration (correspondingField α N) p v := by
  intro v hv
  rw [proPFiltration, proPFiltration, Subgroup.map_map,
    ← map_restrictEquiv_localAbsoluteUpperRamificationGroup α N hα v hv, Subgroup.map_map]
  exact congrArg (fun f ↦ Subgroup.map f _) (MonoidHom.ext fun σ ↦ proPRestrictEquiv_mk α N p σ)

end Filtration

end LocalFieldReconstruction
