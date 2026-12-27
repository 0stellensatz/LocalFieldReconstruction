module

public import Mathlib
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import LocalFieldReconstruction.Basic
public import LocalFieldReconstruction.AbsoluteGaloisGroup.ArtinSchreierExtension

/-!
# Subextensions of an algebraic closure and their absolute Galois groups

Let `N` be an intermediate field of `AlgebraicClosure K` over `K`. Then `AlgebraicClosure K` is an
algebraic closure of `N` too, and `algebraicClosureEquiv N` identifies it with `AlgebraicClosure N`
over `N`. Conjugation by this identification embeds `Field.absoluteGaloisGroup N` into
`Field.absoluteGaloisGroup K` as a topological group, onto the fixing subgroup `N.fixingSubgroup`.

An isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` then carries the
subextensions of `AlgebraicClosure K₀` over `K₀` to those of `AlgebraicClosure K₁` over `K₁`: `N`
goes to `correspondingField α N`, the elements of the separable closure fixed by the image under `α`
of `N.fixingSubgroup`. By the fundamental theorem of infinite Galois theory for the separable
closure ([Milne 2022, Thm. 7.13, p.98][MilneFT]), which `TauCeti.fixingSubgroup_fixedField` and
`IntermediateField.fixedField_fixingSubgroup_inf_separableClosure` state for the algebraic closure,
the fixing subgroup of `correspondingField α N` is that image; `correspondingField α N` is finite
when `N` is, Galois when `N` is normal, and carried back to `N` by `α.symm` when `N` is separable.
This is the dictionary through which the statement for absolute Galois groups is deduced from the
one for maximal pro-`p` quotients, a deduction that [Abrashkin 2010, p.2][Abrashkin2010] calls easy
and does not write out. Two facts about separable elements used there close the file.

## Main definitions

* `LocalFieldReconstruction.algebraicClosureEquiv N`: an isomorphism
  `AlgebraicClosure N ≃ₐ[N] AlgebraicClosure K`.
* `LocalFieldReconstruction.absoluteGaloisGroupIncl N`: the embedding
  `Field.absoluteGaloisGroup N →ₜ* Field.absoluteGaloisGroup K`.
* `LocalFieldReconstruction.absoluteGaloisGroupInclEquiv N`: the embedding as an isomorphism
  `Field.absoluteGaloisGroup N ≃ₜ* N.fixingSubgroup`.
* `LocalFieldReconstruction.correspondingField α N`: the subextension of `AlgebraicClosure K₁` over
  `K₁` corresponding to `N` under `α`.

## Main statements

* `LocalFieldReconstruction.galoisAut_absoluteGaloisGroupIncl_apply`,
  `LocalFieldReconstruction.absoluteGaloisGroupIncl_injective`,
  `LocalFieldReconstruction.range_absoluteGaloisGroupIncl`: the embedding is conjugation by
  `algebraicClosureEquiv N`, is injective, and has image `N.fixingSubgroup`.
* `LocalFieldReconstruction.fixingSubgroup_correspondingField`: the fixing subgroup of
  `correspondingField α N` is the image under `α` of `N.fixingSubgroup`.
* `LocalFieldReconstruction.finiteDimensional_correspondingField`,
  `LocalFieldReconstruction.isGalois_correspondingField`: `correspondingField α N` is finite when
  `N` is, and Galois when `N` is normal.
* `LocalFieldReconstruction.correspondingField_mono`,
  `LocalFieldReconstruction.correspondingField_symm_correspondingField`,
  `LocalFieldReconstruction.correspondingField_bot`: the correspondence is monotone, is inverted by
  `α.symm` on separable subextensions, and sends `K₀` to `K₁`.
* `LocalFieldReconstruction.mem_separableClosure_of_pow_sub_self_mem`: in characteristic `p`, `z` is
  separable when `z ^ p - z` is.
* `LocalFieldReconstruction.mem_of_forall_fixingSubgroup_apply_eq`: a separable element fixed by the
  fixing subgroup of a separable subextension `M` lies in `M`.

## Implementation notes

* `algebraicClosureEquiv N` is a choice, made by `IsAlgClosure.equiv`. Another one differs from it
  by an automorphism of `AlgebraicClosure N` over `N`, an element of `Field.absoluteGaloisGroup N`,
  and composes `absoluteGaloisGroupIncl N` with conjugation by that element, which leaves its image
  unchanged.
* `absoluteGaloisGroupIncl N` is defined as the conjugation, so that it acts as
  `galoisAut_absoluteGaloisGroupIncl_apply` says by definition. It is continuous as it is
  `Field.absoluteGaloisGroup.mapOfAlgebra K N`, once `AlgebraicClosure N` is made an algebra over
  `AlgebraicClosure K` through `(algebraicClosureEquiv N).symm`. That algebra structure is not an
  instance: through it `AlgebraicClosure N` would get a second algebra structure over `N`, equal to
  the first, but not by definition.
* `correspondingField α N` is taken inside the separable closure, as
  `LocalFieldReconstruction.solvableField` is. A fixed field contains every purely inseparable
  element (`TauCeti.mem_perfectClosure_iff_fixed`), so without the intersection the field
  corresponding to `K₀` would be the perfect closure of `K₁`, and `α.symm` would not carry the
  correspondence back.
* `N.fixingSubgroup` is a subgroup of `AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀`, which
  `Field.absoluteGaloisGroup K₀` is only by definition, so its image under `α` mixes the two types,
  and is written with `α` cast to a monoid homomorphism:
  `N.fixingSubgroup.map (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁)`. Lean
  accepts it by unfolding `Field.absoluteGaloisGroup`, but `rw` with a lemma about `Subgroup.map`
  does not see through it, and the proofs here argue on membership instead.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux 22 (2010), no. 1, 1–50.
* [MilneFT] J. S. Milne, *Fields and Galois Theory*, version 5.10, course notes (2022),
  <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
-/

@[expose] public section

namespace LocalFieldReconstruction

open IntermediateField

section Inclusion

variable {K : Type*} [Field K] (N : IntermediateField K (AlgebraicClosure K))

/-- `AlgebraicClosure K` is an algebraic closure of each intermediate field `N`: it is algebraically
closed, and algebraic over `N` since it is over `K`. -/
instance isAlgClosure_intermediateField : IsAlgClosure N (AlgebraicClosure K) :=
  ⟨inferInstance, inferInstance⟩

/-- The identification of `AlgebraicClosure N` with `AlgebraicClosure K` over `N`, two algebraic
closures of `N`. -/
noncomputable def algebraicClosureEquiv : AlgebraicClosure N ≃ₐ[N] AlgebraicClosure K :=
  IsAlgClosure.equiv N (AlgebraicClosure N) (AlgebraicClosure K)

/-- The inclusion of the absolute Galois group of `N` into that of `K`: `σ` goes to its conjugate by
`algebraicClosureEquiv N`, an automorphism of `AlgebraicClosure K` over `N`, hence over `K`. -/
noncomputable def absoluteGaloisGroupIncl :
    Field.absoluteGaloisGroup N →ₜ* Field.absoluteGaloisGroup K where
  toFun σ := (AlgEquiv.autCongr (algebraicClosureEquiv N) (galoisAut σ)).restrictScalars K
  map_one' := AlgEquiv.ext fun x ↦ (algebraicClosureEquiv N).apply_symm_apply x
  map_mul' σ τ := AlgEquiv.ext fun x ↦ congrArg (algebraicClosureEquiv N)
    (congrArg (galoisAut σ) ((algebraicClosureEquiv N).symm_apply_apply _).symm)
  continuous_toFun := by
    -- The map is `Field.absoluteGaloisGroup.mapOfAlgebra K N`, for `AlgebraicClosure N` made an
    -- algebra over `AlgebraicClosure K` by the inverse of `algebraicClosureEquiv N`. What is
    -- needed of that inverse is stated first, as the new instance makes a second, propositionally
    -- equal, algebra structure of `AlgebraicClosure N` over `N`.
    set e := algebraicClosureEquiv N
    have hK (c : K) : algebraMap K (AlgebraicClosure N) c = e.symm (algebraMap K _ c) :=
      (IsScalarTower.algebraMap_apply K N (AlgebraicClosure N) c).trans
        ((e.symm.commutes _).symm.trans
          (congrArg e.symm (IsScalarTower.algebraMap_apply K N _ c).symm))
    have hinj : Function.Injective e.symm := e.symm.injective
    have hse (y : AlgebraicClosure N) : e.symm (e y) = y := e.symm_apply_apply y
    let : Algebra (AlgebraicClosure K) (AlgebraicClosure N) := e.symm.toRingHom.toAlgebra
    have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure N) :=
      IsScalarTower.of_algebraMap_eq hK
    refine (Field.absoluteGaloisGroup.mapOfAlgebra K N).continuous.congr fun σ ↦
      AlgEquiv.ext fun x ↦ hinj ?_
    exact (TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes K N σ x).trans (hse _).symm

/-- `absoluteGaloisGroupIncl N σ` acts as `(algebraicClosureEquiv N).symm`, then `σ`, then
`algebraicClosureEquiv N`. -/
theorem galoisAut_absoluteGaloisGroupIncl_apply (σ : Field.absoluteGaloisGroup N)
    (x : AlgebraicClosure K) :
    galoisAut (absoluteGaloisGroupIncl N σ) x =
      algebraicClosureEquiv N (galoisAut σ ((algebraicClosureEquiv N).symm x)) :=
  rfl

/-- `absoluteGaloisGroupIncl N` is injective, as conjugation by an isomorphism. -/
theorem absoluteGaloisGroupIncl_injective : Function.Injective (absoluteGaloisGroupIncl N) := by
  intro σ τ h
  refine AlgEquiv.ext fun y ↦ (algebraicClosureEquiv N).injective ?_
  have := congrArg (fun g ↦ galoisAut g (algebraicClosureEquiv N y)) h
  simp only [galoisAut_absoluteGaloisGroupIncl_apply, AlgEquiv.symm_apply_apply] at this
  exact this

/-- `absoluteGaloisGroupIncl N σ` fixes `N`, since `algebraicClosureEquiv N` is `N`-linear. -/
theorem absoluteGaloisGroupIncl_mem_fixingSubgroup (σ : Field.absoluteGaloisGroup N) :
    absoluteGaloisGroupIncl N σ ∈ N.fixingSubgroup := by
  refine (mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ ?_
  change galoisAut (absoluteGaloisGroupIncl N σ) x = x
  rw [galoisAut_absoluteGaloisGroupIncl_apply]
  have hx' : x = algebraMap N (AlgebraicClosure K) ⟨x, hx⟩ := rfl
  rw [hx', AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]

/-- The image of `absoluteGaloisGroupIncl N` is `N.fixingSubgroup`: an automorphism `τ` fixing `N`
is `N`-linear, and is the image of its conjugate by `(algebraicClosureEquiv N).symm`. -/
theorem range_absoluteGaloisGroupIncl :
    (absoluteGaloisGroupIncl N).toMonoidHom.range = N.fixingSubgroup := by
  refine le_antisymm ?_ fun τ hτ ↦ ?_
  · rintro _ ⟨σ, rfl⟩
    exact absoluteGaloisGroupIncl_mem_fixingSubgroup N σ
  · refine ⟨AlgEquiv.autCongr (algebraicClosureEquiv N).symm
      (N.fixingSubgroupEquiv ⟨τ, hτ⟩), AlgEquiv.ext fun x ↦ ?_⟩
    change algebraicClosureEquiv N ((algebraicClosureEquiv N).symm
      (galoisAut τ (algebraicClosureEquiv N ((algebraicClosureEquiv N).symm x)))) =
        galoisAut τ x
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- `absoluteGaloisGroupIncl N`, onto its image `N.fixingSubgroup`: an isomorphism of topological
groups, the inverse being continuous since `Field.absoluteGaloisGroup N` is compact and
`N.fixingSubgroup` Hausdorff. -/
noncomputable def absoluteGaloisGroupInclEquiv :
    Field.absoluteGaloisGroup N ≃ₜ* N.fixingSubgroup :=
  let f : Field.absoluteGaloisGroup N ≃* N.fixingSubgroup := MulEquiv.ofBijective
    ((absoluteGaloisGroupIncl N).toMonoidHom.codRestrict N.fixingSubgroup
      (absoluteGaloisGroupIncl_mem_fixingSubgroup N))
    ⟨fun σ τ h ↦ absoluteGaloisGroupIncl_injective N (congrArg Subtype.val h), fun τ ↦ by
      obtain ⟨σ, hσ⟩ := (range_absoluteGaloisGroupIncl N).ge τ.property
      exact ⟨σ, Subtype.ext hσ⟩⟩
  have hf : Continuous f := (absoluteGaloisGroupIncl N).continuous.subtype_mk _
  { f with
    continuous_toFun := hf
    continuous_invFun := (hf.homeoOfEquivCompactToT2 (f := f.toEquiv)).symm.continuous }

/-- `absoluteGaloisGroupInclEquiv N σ` is `absoluteGaloisGroupIncl N σ`. -/
theorem coe_absoluteGaloisGroupInclEquiv_apply (σ : Field.absoluteGaloisGroup N) :
    (absoluteGaloisGroupInclEquiv N σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) =
      absoluteGaloisGroupIncl N σ :=
  rfl

end Inclusion

section Correspondence

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]
  (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)

/-- The intermediate field of `AlgebraicClosure K₁` over `K₁` corresponding to `N` under `α`: the
elements of the separable closure fixed by the image under `α` of `N.fixingSubgroup`. -/
noncomputable def correspondingField (N : IntermediateField K₀ (AlgebraicClosure K₀)) :
    IntermediateField K₁ (AlgebraicClosure K₁) :=
  fixedField (N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁)) ⊓
    separableClosure K₁ (AlgebraicClosure K₁)

/-- `correspondingField α N` lies in the separable closure. -/
theorem correspondingField_le_separableClosure (N : IntermediateField K₀ (AlgebraicClosure K₀)) :
    correspondingField α N ≤ separableClosure K₁ (AlgebraicClosure K₁) :=
  inf_le_right

/-- The image under `α` of `N.fixingSubgroup` is closed, as `N.fixingSubgroup` is. -/
theorem isClosed_map_fixingSubgroup (N : IntermediateField K₀ (AlgebraicClosure K₀)) :
    IsClosed ((N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) :
        Subgroup (Field.absoluteGaloisGroup K₁)) : Set (Field.absoluteGaloisGroup K₁)) := by
  exact α.toHomeomorph.isClosedMap _ (fixingSubgroup_isClosed_of_isAlgebraic N)

/-- The fixing subgroup of `correspondingField α N` is the image under `α` of `N.fixingSubgroup`,
a closed subgroup, so the fixing subgroup of its fixed field
([Milne 2022, Thm. 7.13, p.98][MilneFT]). -/
theorem fixingSubgroup_correspondingField (N : IntermediateField K₀ (AlgebraicClosure K₀)) :
    (correspondingField α N).fixingSubgroup =
      N.fixingSubgroup.map (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) := by
  rw [correspondingField, fixingSubgroup_inf_separableClosure]
  exact TauCeti.fixingSubgroup_fixedField (isClosed_map_fixingSubgroup α N)

/-- `α σ` fixes `correspondingField α N` exactly when `σ` fixes `N`. -/
theorem apply_mem_fixingSubgroup_correspondingField_iff
    (N : IntermediateField K₀ (AlgebraicClosure K₀)) (σ : Field.absoluteGaloisGroup K₀) :
    α σ ∈ (correspondingField α N).fixingSubgroup ↔ σ ∈ N.fixingSubgroup := by
  rw [fixingSubgroup_correspondingField α N]
  refine ⟨?_, fun h ↦ ⟨σ, h, rfl⟩⟩
  rintro ⟨ρ, hρ, h⟩
  exact (congrArg (· ∈ N.fixingSubgroup) (α.injective h)).mp hρ

/-- For `N` finite over `K₀`, `correspondingField α N` is finite over `K₁`: the image under `α` of
the open subgroup `N.fixingSubgroup` is open, so contains the fixing subgroup of some finite `L`,
and `correspondingField α N` lies in `L`. -/
instance finiteDimensional_correspondingField (N : IntermediateField K₀ (AlgebraicClosure K₀))
    [FiniteDimensional K₀ N] : FiniteDimensional K₁ (correspondingField α N) := by
  have hopen : IsOpen ((N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) :
        Subgroup (Field.absoluteGaloisGroup K₁)) : Set (Field.absoluteGaloisGroup K₁)) := by
    exact α.toHomeomorph.isOpenMap _ (fixingSubgroup_isOpen N)
  obtain ⟨L, hL, hLH⟩ := (krullTopology_mem_nhds_one_iff K₁ (AlgebraicClosure K₁) _).mp
    (hopen.mem_nhds (Subgroup.one_mem _))
  have hle : correspondingField α N ≤ L := by
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := mem_inf.mp hx
    have hfix : x ∈ fixedField (L ⊓ separableClosure K₁ (AlgebraicClosure K₁)).fixingSubgroup := by
      rw [fixingSubgroup_inf_separableClosure]
      exact (mem_fixedField_iff _ _).mpr fun τ hτ ↦ (mem_fixedField_iff _ _).mp hx₁ τ (hLH hτ)
    have hmem := (fixedField_fixingSubgroup_inf_separableClosure
      (inf_le_right : L ⊓ separableClosure K₁ (AlgebraicClosure K₁) ≤ _)).le
      (mem_inf.mpr ⟨hfix, hx₂⟩)
    exact (mem_inf.mp hmem).1
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

/-- For `N` normal over `K₀`, `correspondingField α N` is Galois over `K₁`: it is separable, lying
in the separable closure, and normal, since the image under `α` of the normal subgroup
`N.fixingSubgroup` is normal. -/
instance isGalois_correspondingField (N : IntermediateField K₀ (AlgebraicClosure K₀))
    [Normal K₀ N] : IsGalois K₁ (correspondingField α N) := by
  have : Algebra.IsSeparable K₁ (correspondingField α N) :=
    (le_separableClosure_iff K₁ (AlgebraicClosure K₁) _).mp
      (correspondingField_le_separableClosure α N)
  have hnormal : (N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁)).Normal := by
    have : N.fixingSubgroup.Normal := N.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
    exact this.map _ α.surjective
  have : Normal K₁ (correspondingField α N) := by
    refine normal_iff_forall_map_le'.mpr fun σ y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).mp hy
    obtain ⟨hx₁, hx₂⟩ := mem_inf.mp hx
    refine mem_inf.mpr ⟨(mem_fixedField_iff _ _).mpr fun τ hτ ↦ ?_,
      (map_mem_separableClosure_iff (σ : AlgebraicClosure K₁ →ₐ[K₁] AlgebraicClosure K₁)).mpr hx₂⟩
    have h : σ.symm (τ (σ x)) = x := (mem_fixedField_iff _ _).mp hx₁ _ (hnormal.conj_mem' τ hτ σ)
    exact (σ.symm_apply_eq).mp h
  exact ⟨⟩

/-- `correspondingField α` is monotone. -/
theorem correspondingField_mono {N M : IntermediateField K₀ (AlgebraicClosure K₀)} (h : N ≤ M) :
    correspondingField α N ≤ correspondingField α M :=
  inf_le_inf_right _ (fixedField_le (Subgroup.map_mono (fixingSubgroup_le h)))

/-- For `N` separable over `K₀`, the field corresponding under `α.symm` to `correspondingField α N`
is `N`. -/
theorem correspondingField_symm_correspondingField
    (N : IntermediateField K₀ (AlgebraicClosure K₀)) [Algebra.IsSeparable K₀ N] :
    correspondingField α.symm (correspondingField α N) = N := by
  have h : (correspondingField α N).fixingSubgroup.map
      (α.symm : Field.absoluteGaloisGroup K₁ →* Field.absoluteGaloisGroup K₀) =
        N.fixingSubgroup := by
    rw [fixingSubgroup_correspondingField α N]
    ext σ
    refine ⟨?_, fun hσ ↦ ⟨α σ, ⟨σ, hσ, rfl⟩, α.symm_apply_apply σ⟩⟩
    rintro ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
    exact (congrArg (· ∈ N.fixingSubgroup) (α.symm_apply_apply ρ)).mpr hρ
  exact (congrArg (fun H ↦ fixedField H ⊓ separableClosure K₀ (AlgebraicClosure K₀)) h).trans
    (fixedField_fixingSubgroup_inf_separableClosure (le_separableClosure K₀ _ N))

/-- The field corresponding to `K₀` is `K₁`. -/
theorem correspondingField_bot : correspondingField α ⊥ = ⊥ := by
  have h : (⊥ : IntermediateField K₀ (AlgebraicClosure K₀)).fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        (⊥ : IntermediateField K₁ (AlgebraicClosure K₁)).fixingSubgroup := by
    ext σ
    refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨α.symm σ, ?_, α.apply_symm_apply σ⟩⟩
    · rw [fixingSubgroup_bot]
      exact Subgroup.mem_top σ
    · rw [fixingSubgroup_bot]
      exact Subgroup.mem_top _
  exact (congrArg (fun H ↦ fixedField H ⊓ separableClosure K₁ (AlgebraicClosure K₁)) h).trans
    (fixedField_fixingSubgroup_inf_separableClosure bot_le)

end Correspondence

section Separable

variable {K : Type*} [Field K]

/-- In characteristic `p`, `z` is separable over `K` when `z ^ p - z` is: `z` is a root of the
Artin–Schreier polynomial over the separable closure with constant term `-(z ^ p - z)`, which is
separable (`LocalFieldReconstruction.separable_X_pow_sub_X_sub_C`), so `z` is separable over the
separable closure, hence over `K`. -/
theorem mem_separableClosure_of_pow_sub_self_mem (p : ℕ) [CharP K p] {z : AlgebraicClosure K}
    (hz : z ^ p - z ∈ separableClosure K (AlgebraicClosure K)) :
    z ∈ separableClosure K (AlgebraicClosure K) := by
  set S := separableClosure K (AlgebraicClosure K)
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  rw [mem_separableClosure_iff]
  refine IsSeparable.of_algebra_isSeparable_of_isSeparable K (E := S) ?_
  refine (separable_X_pow_sub_X_sub_C p (⟨_, hz⟩ : S)).of_dvd (minpoly.dvd S z ?_)
  simp

/-- An element `w` of the separable closure fixed by `M.fixingSubgroup`, for an intermediate field
`M` inside the separable closure, lies in `M`: by the Galois correspondence for the separable
closure, `M` is the part of the fixed field of `M.fixingSubgroup` inside it
(`IntermediateField.fixedField_fixingSubgroup_inf_separableClosure`). -/
theorem mem_of_forall_fixingSubgroup_apply_eq {M : IntermediateField K (AlgebraicClosure K)}
    (hM : M ≤ separableClosure K (AlgebraicClosure K)) {w : AlgebraicClosure K}
    (hw : w ∈ separableClosure K (AlgebraicClosure K))
    (hfix : ∀ τ ∈ M.fixingSubgroup, τ w = w) : w ∈ M :=
  (fixedField_fixingSubgroup_inf_separableClosure hM).le
    (mem_inf.mpr ⟨(mem_fixedField_iff _ _).mpr hfix, hw⟩)

end Separable

end LocalFieldReconstruction
