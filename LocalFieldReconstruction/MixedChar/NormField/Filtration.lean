module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.Basic
public import LocalFieldReconstruction.AbsoluteGaloisGroup.MaximalPExtension
public import LocalFieldReconstruction.MixedChar.Tower.ProPKernel
public import LocalFieldReconstruction.MixedChar.Tower.Transport
public import LocalFieldReconstruction.MixedChar.NormField.GaloisEquiv
public import LocalFieldReconstruction.MixedChar.NormField.Ramification

/-!
# The upper ramification filtration of the field of norms

Let `D : LocalFieldReconstruction.MixedChar.NormFieldData K p` be an upper tower of `K`, with group
`⨅ n, D.H n`, field of norms `D.normField ⊤` and Herbrand function `D.isUpperTower.towerHerbrand`.
This file computes the upper ramification filtration of the absolute Galois group of the field of
norms, and of its maximal pro-`p` quotient, in terms of those of `K`
([Wintenberger 1983, Cor. 3.3.6][Wintenberger1983]), and transports a filtered isomorphism of
maximal pro-`p` quotients of two local fields to their fields of norms.

The isomorphism `D.galoisNormEquiv` of `⨅ n, D.H n` with the absolute Galois group of the field of
norms maps `σ` into the upper ramification group at `u` exactly when `σ` lies in the upper
ramification group of `K` at `D.isUpperTower.towerHerbrand u`. The upper group of the field of norms
is cut out by the finite Galois extensions inside its algebraic closure, each of which lies in the
image of the field of norms `D.normExt U` of some open normal subgroup `U` (by a primitive element),
and upper groups pass to Galois subextensions. On the image of `D.normExt U` the restriction of
`D.galoisNormEquiv σ` is the action of `σ` on `D.normExt U`, transported, where the comparison at
finite level `NormFieldData.exists_forall_galoisHom_mem_upperRamificationGroup_iff` applies: `σ`
lies in the upper group of `K` at `D.isUpperTower.towerHerbrand u` up to `U ⊓ D.H m`. The upper
group of `K` is closed, so the intersection over `U` of these conditions is membership in it.

The kernel of the maximal pro-`p` quotient of `K` lies in `⨅ n, D.H n`, whose quotients are
`p`-groups, and `D.galoisNormEquiv` maps it onto that of the field of norms. So the maximal pro-`p`
quotient of the field of norms is the image of `⨅ n, D.H n` in that of `K`, and its filtration is
read there at `D.isUpperTower.towerHerbrand u`. For a filtered isomorphism `g` of maximal pro-`p`
quotients of `K₀` and `K₁`, and the transport along `g` of an upper tower of `K₀`, `g` maps the
image of the first tower onto that of the second, the two towers have the same Herbrand function,
and the restriction of `g` is a filtered isomorphism of the maximal pro-`p` quotients of the fields
of norms.

## Main definitions

* `LocalFieldReconstruction.MixedChar.NormFieldData.normExtAlgebraicClosureEquiv`: the field of
  norms of `U` is isomorphic to its image in the algebraic closure of the field of norms of `⊤`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.proPNormEquiv`: the maximal pro-`p` quotient of
  the field of norms of `⊤` is the image of `⨅ n, D.H n` in that of `K`.
* `LocalFieldReconstruction.MixedChar.proPNormQuotientEquiv`: the isomorphism of the maximal
  pro-`p` quotients of two fields of norms induced by an isomorphism of those of `K₀` and `K₁`.

## Main statements

* `NormFieldData.galoisNormEquiv_mem_localAbsoluteUpperRamificationGroup_iff`: the upper
  ramification filtration of the field of norms.
* `LocalFieldReconstruction.MixedChar.NormFieldData.map_subgroupOf_proPKernel`: `D.galoisNormEquiv`
  maps the pro-`p` kernel of `K` onto that of the field of norms.
* `LocalFieldReconstruction.MixedChar.NormFieldData.mem_proPFiltration_iff`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.map_proPFiltration_proPNormEquiv`: the
  filtration of the maximal pro-`p` quotient of the field of norms.
* `LocalFieldReconstruction.MixedChar.exists_proPQuotient_normField_equiv`: a filtered isomorphism
  of maximal pro-`p` quotients of `K₀` and `K₁` induces one of the fields of norms of an upper
  tower of `K₀` and of its transport.

## Implementation notes

* The upper ramification groups of the field of norms are read on the images
  `D.normExtAlgebraicClosure U` in its algebraic closure, with the structure of local field of
  Tau Ceti (`TauCeti.finiteIntermediateFieldValuativeRel`); they are compared with those of
  `D.normExt U`, with the structure given by the norm of the tilt field, along the isomorphism
  `NormFieldData.normExtAlgebraicClosureEquiv`
  (`TauCeti.LocalFieldsRamification.comap_autCongr_upperRamificationGroup`, which rests on the
  uniqueness of the extension of the valuation).
* As in `LocalFieldReconstruction.MixedChar.NormField.GaloisEquiv`, the steps that need no field of
  norms are proved over arbitrary fields, and instances on `D.normExtAlgebraicClosure U` over the
  field of norms are supplied directly: instance search for them through the subfield times out.

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open TauCeti TauCeti.Perfectoid TauCeti.LocalFieldsRamification IntermediateField

namespace LocalFieldReconstruction.MixedChar

section General

section Restriction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Upper ramification groups pass to Galois subextensions: if the restriction of `σ` to a finite
Galois extension `N` lies in the upper ramification group at `u`, so does its restriction to a
Galois subextension `M`. The restriction to `N` lifts to an element of the absolute upper
ramification group (`TauCeti.exists_mem_localAbsoluteUpperRamificationGroup_restrictNormal_eq`),
which restricts to `M` as `σ` does. -/
theorem restrictNormal_mem_upperRamificationGroup_of_le
    {M N : IntermediateField F (AlgebraicClosure F)} (hMN : M ≤ N)
    [Module.Finite F M] [IsGalois F M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [ValuativeExtension F M]
    [Module.Finite F N] [IsGalois F N] [ValuativeRel N] [TopologicalSpace N]
    [IsNonarchimedeanLocalField N] [ValuativeExtension F N]
    {σ : Field.absoluteGaloisGroup F} {u : RamificationIndexDomain}
    (h : AlgEquiv.restrictNormal σ N ∈ upperRamificationGroup F N u) :
    AlgEquiv.restrictNormal σ M ∈ upperRamificationGroup F M u := by
  obtain ⟨τ, hτ, hτσ⟩ := exists_mem_localAbsoluteUpperRamificationGroup_restrictNormal_eq N h
  have hστ : AlgEquiv.restrictNormal σ M = AlgEquiv.restrictNormal τ M := by
    ext x
    have h' := congrArg (fun g : N ≃ₐ[F] N ↦ ((g ⟨x, hMN x.property⟩ : N) :
      AlgebraicClosure F)) hτσ
    have e (χ : Gal(AlgebraicClosure F/F)) (E : IntermediateField F (AlgebraicClosure F))
        [Normal F E] (y : E) :
        ((AlgEquiv.restrictNormal χ E y : E) : AlgebraicClosure F) = χ y :=
      AlgEquiv.restrictNormal_commutes χ E y
    exact ((e σ M x).trans ((e σ N ⟨x, hMN x.property⟩).symm.trans
      (h'.symm.trans (e τ N ⟨x, hMN x.property⟩)))).trans (e τ M x).symm
  rw [hστ]
  exact restrictNormal_mem_upperRamificationGroup M hτ

end Restriction

variable {F : Type*} [Field F]

/-- The restriction of `χ` to a normal subextension `E` of `AlgebraicClosure F` acts as `χ`. -/
theorem coe_restrictNormal_apply (χ : Gal(AlgebraicClosure F/F))
    (E : IntermediateField F (AlgebraicClosure F)) [Normal F E] (y : E) :
    ((AlgEquiv.restrictNormal χ E y : E) : AlgebraicClosure F) = χ y :=
  AlgEquiv.restrictNormal_commutes χ E y

/-- A finite separable subextension `M` of `AlgebraicClosure F` lies in the image
`sepClosureFieldRange F (N i)` of some member of a family `N` of intermediate fields of a
separable closure `S` covering `S`: `M` is generated by one element, which lies in some `N i`. -/
theorem exists_le_sepClosureFieldRange {S : Type*} [Field S] [Algebra F S] [IsSepClosure F S]
    {ι : Type*} {N : ι → IntermediateField F S} (hN : ∀ x : S, ∃ i, x ∈ N i)
    (M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F M]
    [Algebra.IsSeparable F M] : ∃ i, M ≤ sepClosureFieldRange F (N i) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F M
  have ha : (α : AlgebraicClosure F) ∈ separableClosure F (AlgebraicClosure F) :=
    mem_separableClosure_iff.2
      (IsSeparable.map M.val M.val.injective (Algebra.IsSeparable.isSeparable F α))
  set j := IsSepClosure.equiv F (SeparableClosure F) S
  obtain ⟨i, hi⟩ := hN (j ⟨α, ha⟩)
  refine ⟨i, fun x hx ↦ ?_⟩
  have hαi : (α : AlgebraicClosure F) ∈ sepClosureFieldRange F (N i) :=
    AlgHom.mem_fieldRange.2 ⟨⟨j ⟨α, ha⟩, hi⟩, by simp [j]⟩
  have hxα : x ∈ (F⟮α⟯).map M.val := ⟨⟨x, hx⟩, hα ▸ mem_top, rfl⟩
  rw [adjoin_map, Set.image_singleton] at hxα
  exact (adjoin_simple_le_iff.2 hαi) hxα

/-- `galEquivAbsoluteGaloisGroup F S ν` acts on the image in `AlgebraicClosure F` of an element `x`
of the separable closure `S` as `ν` acts on `x`. -/
theorem galEquivAbsoluteGaloisGroup_apply_coe_symm {S : Type*} [Field S] [Algebra F S]
    [IsSepClosure F S] (ν : Gal(S/F)) (x : S) :
    DFunLike.coe (F := Gal(AlgebraicClosure F/F)) (galEquivAbsoluteGaloisGroup F S ν)
        ((IsSepClosure.equiv F (SeparableClosure F) S).symm x : AlgebraicClosure F) =
      ((IsSepClosure.equiv F (SeparableClosure F) S).symm (ν x) : AlgebraicClosure F) := by
  set j := IsSepClosure.equiv F (SeparableClosure F) S
  have h1 : absoluteGaloisGroupRestrictEquiv F (galEquivAbsoluteGaloisGroup F S ν) (j.symm x) =
      j.symm (ν x) := by
    rw [AlgEquiv.eq_symm_apply, isSepClosureEquiv_restrict_galEquivAbsoluteGaloisGroup,
      j.apply_symm_apply]
  exact (coe_absoluteGaloisGroupRestrictEquiv_apply F _ _).symm.trans (congrArg Subtype.val h1)

variable {Ω : Type*} [Field Ω] [Algebra F Ω] {S N : IntermediateField F Ω} [IsSepClosure F S]
  (hle : N ≤ S)

/-- For intermediate fields `N ≤ S` of `Ω` over `F`, with `S` a separable closure of `F`, the
isomorphism of `N` with its image `sepClosureFieldRange F (N.comap S.val)` in
`AlgebraicClosure F`, through `IsSepClosure.equiv`. -/
noncomputable def sepClosureFieldRangeEquiv : N ≃ₐ[F] sepClosureFieldRange F (N.comap S.val) :=
  ((separableClosure F (AlgebraicClosure F)).val.comp
    ((IsSepClosure.equiv F (SeparableClosure F) S).symm.toAlgHom.comp
      (IntermediateField.inclusion hle))).equivFieldRange.trans
    (IntermediateField.equivOfEq (by
      ext x
      simp only [sepClosureFieldRange, AlgHom.mem_fieldRange]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨⟨inclusion hle z, z.property⟩, rfl⟩
      · rintro ⟨w, rfl⟩
        exact ⟨⟨w.val, w.property⟩, rfl⟩))

/-- `sepClosureFieldRangeEquiv hle` maps `z` to the image of `z` under `IsSepClosure.equiv`. -/
theorem coe_sepClosureFieldRangeEquiv_apply (z : N) :
    (sepClosureFieldRangeEquiv hle z : AlgebraicClosure F) =
      ((IsSepClosure.equiv F (SeparableClosure F) S).symm (inclusion hle z) :
        AlgebraicClosure F) :=
  rfl

/-- Transported along `sepClosureFieldRangeEquiv hle`, an automorphism `g` of `N` acting as `ν`
on `N` is the restriction of any `χ` acting as `ν` on the image of `S` in
`AlgebraicClosure F`. -/
theorem autCongr_sepClosureFieldRangeEquiv_of_forall
    [Normal F (sepClosureFieldRange F (N.comap S.val))] (χ : Gal(AlgebraicClosure F/F))
    (ν : Gal(S/F)) (hχ : ∀ x : S,
      χ ((IsSepClosure.equiv F (SeparableClosure F) S).symm x : AlgebraicClosure F) =
        ((IsSepClosure.equiv F (SeparableClosure F) S).symm (ν x) : AlgebraicClosure F))
    (g : N ≃ₐ[F] N) (hg : ∀ z : N, (g z : Ω) = (ν (inclusion hle z) : Ω)) :
    AlgEquiv.autCongr (sepClosureFieldRangeEquiv hle) g =
      AlgEquiv.restrictNormal χ (sepClosureFieldRange F (N.comap S.val)) := by
  ext y
  obtain ⟨z, rfl⟩ := (sepClosureFieldRangeEquiv hle).surjective y
  rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, coe_restrictNormal_apply,
    coe_sepClosureFieldRangeEquiv_apply, coe_sepClosureFieldRangeEquiv_apply, hχ]
  congr 2
  exact Subtype.ext (hg z)

/-- Transported along `sepClosureFieldRangeEquiv hle`, an automorphism `g` of `N` acting as `ν`
on `N` is the restriction of `galEquivAbsoluteGaloisGroup F S ν` to the image of `N`. -/
theorem autCongr_sepClosureFieldRangeEquiv
    [hN : Normal F (sepClosureFieldRange F (N.comap S.val))]
    (ν : Gal(S/F)) (g : N ≃ₐ[F] N) (hg : ∀ z : N, (g z : Ω) = (ν (inclusion hle z) : Ω)) :
    AlgEquiv.autCongr (sepClosureFieldRangeEquiv hle) g =
      AlgEquiv.restrictNormal (galEquivAbsoluteGaloisGroup F S ν)
        (sepClosureFieldRange F (N.comap S.val)) :=
  autCongr_sepClosureFieldRangeEquiv_of_forall hle _ ν
    (galEquivAbsoluteGaloisGroup_apply_coe_symm ν) g hg

end General

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

section Absolute

variable (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K))

/-- The field of norms of `U` is isomorphic, over the field of norms of `⊤`, to its image
`D.normExtAlgebraicClosure U` in `AlgebraicClosure (D.normField ⊤)`. -/
noncomputable def normExtAlgebraicClosureEquiv :
    D.normExt U ≃ₐ[D.normField ⊤] D.normExtAlgebraicClosure U :=
  sepClosureFieldRangeEquiv (D.normExt_le_normFieldUnion U)

/-- The module structure of `D.normExtAlgebraicClosure U` over the field of norms of `⊤`, supplied
directly: instance search for it through the subfield times out. -/
noncomputable scoped instance instModuleNormExtAlgebraicClosure :
    Module (D.normField ⊤) (D.normExtAlgebraicClosure U) :=
  Algebra.toModule

/-- The scalar multiplication of `D.normExtAlgebraicClosure U`, supplied directly. -/
noncomputable scoped instance instSMulNormExtAlgebraicClosure :
    SMul (D.normField ⊤) (D.normExtAlgebraicClosure U) :=
  Algebra.toSMul

/-- The scalar tower of `D.normExtAlgebraicClosure U` in `AlgebraicClosure (D.normField ⊤)`,
supplied directly. -/
instance isScalarTower_normExtAlgebraicClosure :
    IsScalarTower (D.normField ⊤) (D.normExtAlgebraicClosure U)
      (AlgebraicClosure (D.normField ⊤)) :=
  IntermediateField.isScalarTower_mid' _

/-- The image of the field of norms of `U` in `AlgebraicClosure (D.normField ⊤)` is
finite-dimensional over the field of norms of `⊤`. -/
instance finiteDimensional_normExtAlgebraicClosure :
    FiniteDimensional (D.normField ⊤) (D.normExtAlgebraicClosure U) :=
  haveI := D.finiteDimensional_normExt U.isOpen
  (D.normExtAlgebraicClosureEquiv U).toLinearEquiv.finiteDimensional

/-- The image of the field of norms of `U` in `AlgebraicClosure (D.normField ⊤)` is Galois over the
field of norms of `⊤`. -/
instance isGalois_normExtAlgebraicClosure :
    IsGalois (D.normField ⊤) (D.normExtAlgebraicClosure U) :=
  haveI := D.isGalois_normExt U.isOpen
  IsGalois.of_algEquiv (D.normExtAlgebraicClosureEquiv U)

/-- The action of `σ` on the field of norms of `U`, transported to its image in
`AlgebraicClosure (D.normField ⊤)`, is the restriction of `D.galoisNormEquiv σ`. -/
theorem autCongr_galoisHom (σ : ↥(⨅ n, D.H n)) :
    AlgEquiv.autCongr (D.normExtAlgebraicClosureEquiv U) (D.galoisHom U σ) =
      AlgEquiv.restrictNormal (D.galoisNormEquiv σ) (D.normExtAlgebraicClosure U) := by
  have h := autCongr_sepClosureFieldRangeEquiv (Ω := tiltField p ℂ_[p])
    (S := D.normFieldUnion) (N := D.normExt U) (D.normExt_le_normFieldUnion U)
    (hN := (D.isGalois_normExtAlgebraicClosure U).to_normal) (D.galoisUnionEquiv σ)
    (D.galoisHom U σ) fun _ ↦ rfl
  exact h

/-- **Ramification of the fields of norms at finite level, in the algebraic closure.** For any
structure of local field on the image `D.normExtAlgebraicClosure U` of the field of norms of `U`,
at every large enough level `m`, the restriction of `D.galoisNormEquiv σ` lies in its upper
ramification group at `u` exactly when `σ` lies in the upper ramification group of `K` at the
Herbrand function of the tower at `u`, up to `U ⊓ D.H m`: the statement
`NormFieldData.exists_forall_galoisHom_mem_upperRamificationGroup_iff` for the field of norms of
`U`, transported along `NormFieldData.normExtAlgebraicClosureEquiv`. -/
theorem exists_forall_restrictNormal_galoisNormEquiv_mem_iff [PerfectField K]
    [IsNonarchimedeanLocalField (D.normField ⊤)]
    [ValuativeRel (D.normExtAlgebraicClosure U)] [TopologicalSpace (D.normExtAlgebraicClosure U)]
    [IsNonarchimedeanLocalField (D.normExtAlgebraicClosure U)]
    [ValuativeExtension (D.normField ⊤) (D.normExtAlgebraicClosure U)]
    (u : RamificationIndexDomain) :
    ∃ m₀, ∀ m ≥ m₀, ∀ σ : ↥(⨅ n, D.H n),
      AlgEquiv.restrictNormal (D.galoisNormEquiv σ) (D.normExtAlgebraicClosure U) ∈
          upperRamificationGroup (D.normField ⊤) (D.normExtAlgebraicClosure U) u ↔
        (σ : Field.absoluteGaloisGroup K) ∈
          localAbsoluteUpperRamificationGroup K (D.isUpperTower.towerHerbrand u) ⊔
            ((U : Subgroup (Field.absoluteGaloisGroup K)) ⊓ D.H m) := by
  have := D.finiteDimensional_normExt U.isOpen
  have := D.isGalois_normExt U.isOpen
  have := D.isNonarchimedeanLocalField_normExt U.isOpen
  obtain ⟨m₀, h⟩ := D.exists_forall_galoisHom_mem_upperRamificationGroup_iff U.isOpen u
  refine ⟨m₀, fun m hm σ ↦ ?_⟩
  rw [← h m hm σ, ← D.autCongr_galoisHom U σ,
    ← comap_autCongr_upperRamificationGroup (D.normExtAlgebraicClosureEquiv U) u]
  rfl

/-- Every finite Galois extension of the field of norms of `⊤` inside its algebraic closure lies in
the image of the field of norms of some open normal subgroup `U`. -/
theorem exists_le_normExtAlgebraicClosure
    (M : IntermediateField (D.normField ⊤) (AlgebraicClosure (D.normField ⊤)))
    [FiniteDimensional (D.normField ⊤) M] [Algebra.IsSeparable (D.normField ⊤) M] :
    ∃ U : OpenNormalSubgroup (Field.absoluteGaloisGroup K), M ≤ D.normExtAlgebraicClosure U :=
  exists_le_sepClosureFieldRange (S := D.normFieldUnion)
    (N := fun U : OpenNormalSubgroup (Field.absoluteGaloisGroup K) ↦
      (D.normExt U).comap D.normFieldUnion.val)
    (fun x ↦ D.mem_normFieldUnion_iff.1 x.property) M

/-- **The upper ramification filtration of the field of norms.** Under the isomorphism
`D.galoisNormEquiv` of the group `⨅ n, D.H n` of the tower with the absolute Galois group of the
field of norms of `⊤`, the upper ramification group at `u` of the field of norms is the part of the
group of the tower lying in the upper ramification group of `K` at `D.isUpperTower.towerHerbrand u`,
the value at `u` of the Herbrand function of the tower
([Wintenberger 1983, Cor. 3.3.6][Wintenberger1983]). -/
theorem galoisNormEquiv_mem_localAbsoluteUpperRamificationGroup_iff [PerfectField K]
    [IsNonarchimedeanLocalField (D.normField ⊤)] (σ : ↥(⨅ n, D.H n))
    (u : RamificationIndexDomain) :
    D.galoisNormEquiv σ ∈ localAbsoluteUpperRamificationGroup (D.normField ⊤) u ↔
      (σ : Field.absoluteGaloisGroup K) ∈
        localAbsoluteUpperRamificationGroup K (D.isUpperTower.towerHerbrand u) := by
  constructor
  · -- step 1: `σ` lies in the upper group of `K` up to every open normal subgroup, which is closed
    intro h
    rw [Subgroup.eq_iInf_sup_openNormalSubgroup _
      (isClosed_localAbsoluteUpperRamificationGroup K _)]
    refine Subgroup.mem_iInf.2 fun U ↦ ?_
    let := finiteIntermediateFieldValuativeRel (D.normField ⊤)
      (AlgebraicClosure (D.normField ⊤)) (D.normExtAlgebraicClosure U)
    let := finiteIntermediateFieldTopology (D.normField ⊤)
      (AlgebraicClosure (D.normField ⊤)) (D.normExtAlgebraicClosure U)
    have := finiteIntermediateField_isNonarchimedeanLocalField (D.normField ⊤)
      (AlgebraicClosure (D.normField ⊤)) (D.normExtAlgebraicClosure U)
    have := finiteIntermediateField_valuativeExtension (D.normField ⊤)
      (AlgebraicClosure (D.normField ⊤)) (D.normExtAlgebraicClosure U)
    obtain ⟨m₀, hm⟩ := D.exists_forall_restrictNormal_galoisNormEquiv_mem_iff U u
    exact (sup_le_sup_left inf_le_left _ :
        _ ≤ localAbsoluteUpperRamificationGroup K _ ⊔ (U : Subgroup _))
      ((hm m₀ le_rfl σ).1 (restrictNormal_mem_upperRamificationGroup _ h))
  · -- step 2: every finite Galois extension lies in the image of a field of norms
    intro h
    rw [mem_localAbsoluteUpperRamificationGroup_iff]
    intro M _ _ _ _ _ _
    obtain ⟨U, hU⟩ := D.exists_le_normExtAlgebraicClosure M
    let := finiteIntermediateFieldValuativeRel (D.normField ⊤)
      (AlgebraicClosure (D.normField ⊤)) (D.normExtAlgebraicClosure U)
    let := finiteIntermediateFieldTopology (D.normField ⊤)
      (AlgebraicClosure (D.normField ⊤)) (D.normExtAlgebraicClosure U)
    have := finiteIntermediateField_isNonarchimedeanLocalField (D.normField ⊤)
      (AlgebraicClosure (D.normField ⊤)) (D.normExtAlgebraicClosure U)
    have := finiteIntermediateField_valuativeExtension (D.normField ⊤)
      (AlgebraicClosure (D.normField ⊤)) (D.normExtAlgebraicClosure U)
    obtain ⟨m₀, hm⟩ := D.exists_forall_restrictNormal_galoisNormEquiv_mem_iff U u
    exact restrictNormal_mem_upperRamificationGroup_of_le hU
      ((hm m₀ le_rfl σ).2 (Subgroup.mem_sup_left h))

end Absolute

section ProP

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The quotient of the absolute Galois group of `K` by `D.H n` is a `p`-group: its order is
`D.d ^ n`, a power of `p`. -/
theorem isPGroup_quotient_H (n : ℕ) :
    haveI := D.isUpperTower.normal n
    IsPGroup p (Field.absoluteGaloisGroup K ⧸ D.H n) := by
  have := D.isUpperTower.normal n
  refine IsPGroup.of_card (n := D.f * n) ?_
  rw [← Subgroup.index, D.index_H, D.d_eq, ← pow_mul]

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The groups of the tower contain the kernel of the maximal pro-`p` quotient of `K`. -/
theorem proPKernel_le_H (n : ℕ) : proPKernel K p ≤ D.H n :=
  have := D.isUpperTower.normal n
  groupProPKernel_le (D.isUpperTower.isOpen n) (D.isPGroup_quotient_H n)

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The group `⨅ n, D.H n` of the tower contains the kernel of the maximal pro-`p` quotient of
`K`. -/
theorem proPKernel_le_iInf_H : proPKernel K p ≤ ⨅ n, D.H n :=
  le_iInf D.proPKernel_le_H

/-- **The pro-`p` kernel of the field of norms.** The isomorphism `D.galoisNormEquiv` maps the
kernel of the maximal pro-`p` quotient of `K`, which lies in the group `⨅ n, D.H n` of the tower,
onto that of the field of norms of `⊤`
(`LocalFieldReconstruction.map_groupProPKernel_eq_proPKernel`). -/
theorem map_subgroupOf_proPKernel :
    ((proPKernel K p).subgroupOf (⨅ n, D.H n)).map
        (D.galoisNormEquiv : ↥(⨅ n, D.H n) →* Field.absoluteGaloisGroup (D.normField ⊤)) =
      proPKernel (D.normField ⊤) p :=
  map_groupProPKernel_eq_proPKernel D.isUpperTower.antitone D.isUpperTower.isOpen
    D.isUpperTower.normal D.isPGroup_quotient_H rfl D.galoisNormEquiv

/-- `D.galoisNormEquiv σ` lies in the pro-`p` kernel of the field of norms of `⊤` exactly when `σ`
lies in that of `K`. -/
theorem galoisNormEquiv_mem_proPKernel_iff (σ : ↥(⨅ n, D.H n)) :
    D.galoisNormEquiv σ ∈ proPKernel (D.normField ⊤) p ↔
      (σ : Field.absoluteGaloisGroup K) ∈ proPKernel K p := by
  rw [← D.map_subgroupOf_proPKernel]
  exact ⟨fun ⟨τ, hτ, he⟩ ↦ D.galoisNormEquiv.injective he ▸ hτ, fun h ↦ ⟨σ, h, rfl⟩⟩

/-- The map from the absolute Galois group of the field of norms of `⊤` to the image of the group
`⨅ n, D.H n` of the tower in the maximal pro-`p` quotient of `K`, through `D.galoisNormEquiv`. -/
noncomputable def proPNormHom : Field.absoluteGaloisGroup (D.normField ⊤) →*
    ↥((⨅ n, D.H n).map (QuotientGroup.mk' (proPKernel K p))) :=
  (((QuotientGroup.mk' (proPKernel K p)).comp (⨅ n, D.H n).subtype).codRestrict _
    fun σ ↦ (⟨σ, σ.property, rfl⟩ :
      _ ∈ (⨅ n, D.H n).map (QuotientGroup.mk' (proPKernel K p)))).comp
    (D.galoisNormEquiv.symm : Field.absoluteGaloisGroup (D.normField ⊤) →* ↥(⨅ n, D.H n))

/-- `D.proPNormHom τ` is the class of the element of the group of the tower corresponding to `τ`.
-/
theorem coe_proPNormHom_apply (τ : Field.absoluteGaloisGroup (D.normField ⊤)) :
    (D.proPNormHom τ : ProPQuotient K p) =
      QuotientGroup.mk (D.galoisNormEquiv.symm τ : Field.absoluteGaloisGroup K) :=
  rfl

/-- `D.proPNormHom` is onto. -/
theorem proPNormHom_surjective : Function.Surjective D.proPNormHom := by
  rintro ⟨_, σ, hσ, rfl⟩
  refine ⟨D.galoisNormEquiv ⟨σ, hσ⟩, Subtype.ext ?_⟩
  rw [coe_proPNormHom_apply, ContinuousMulEquiv.symm_apply_apply]
  rfl

/-- The kernel of `D.proPNormHom` is the pro-`p` kernel of the field of norms of `⊤`
(`NormFieldData.galoisNormEquiv_mem_proPKernel_iff`). -/
theorem ker_proPNormHom : D.proPNormHom.ker = proPKernel (D.normField ⊤) p := by
  ext τ
  obtain ⟨σ, rfl⟩ := D.galoisNormEquiv.surjective τ
  rw [MonoidHom.mem_ker, D.galoisNormEquiv_mem_proPKernel_iff, ← Subtype.coe_inj,
    coe_proPNormHom_apply, ContinuousMulEquiv.symm_apply_apply, OneMemClass.coe_one,
    QuotientGroup.eq_one_iff]

/-- `D.proPNormHom` is continuous. -/
theorem continuous_proPNormHom : Continuous D.proPNormHom :=
  (QuotientGroup.continuous_mk.comp
    (continuous_subtypeVal.comp D.galoisNormEquiv.symm.continuous)).subtype_mk _

/-- **The maximal pro-`p` quotient of the field of norms.** The maximal pro-`p` quotient of the
field of norms of `⊤` is isomorphic, as a topological group, to the image of the group
`⨅ n, D.H n` of the tower in the maximal pro-`p` quotient of `K`: the kernel of the maximal
pro-`p` quotient of `K` lies in `⨅ n, D.H n`, and `D.galoisNormEquiv` maps it onto that of the
field of norms (`NormFieldData.map_subgroupOf_proPKernel`). -/
noncomputable def proPNormEquiv : ProPQuotient (D.normField ⊤) p ≃ₜ*
    ↥((⨅ n, D.H n).map (QuotientGroup.mk' (proPKernel K p))) :=
  let e := (QuotientGroup.quotientMulEquivOfEq D.ker_proPNormHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ D.proPNormHom_surjective)
  have hc : Continuous e :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 D.continuous_proPNormHom
  { e with
    continuous_toFun := hc
    continuous_invFun := (hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

/-- `D.proPNormEquiv` maps the class of `D.galoisNormEquiv σ` to the class of `σ`. -/
theorem coe_proPNormEquiv_mk (σ : ↥(⨅ n, D.H n)) :
    (D.proPNormEquiv (QuotientGroup.mk (D.galoisNormEquiv σ)) : ProPQuotient K p) =
      QuotientGroup.mk (σ : Field.absoluteGaloisGroup K) := by
  change (D.proPNormHom (D.galoisNormEquiv σ) : ProPQuotient K p) = _
  rw [coe_proPNormHom_apply, ContinuousMulEquiv.symm_apply_apply]

/-- **The pro-`p` filtration of the field of norms.** An element `x` of the maximal pro-`p` quotient
of the field of norms of `⊤` lies in its filtration at `u` exactly when its image under
`D.proPNormEquiv` lies in the filtration of the maximal pro-`p` quotient of `K` at
`D.isUpperTower.towerHerbrand u`, the value at `u` of the Herbrand function of the tower
(`NormFieldData.galoisNormEquiv_mem_localAbsoluteUpperRamificationGroup_iff`). -/
theorem mem_proPFiltration_iff [PerfectField K] [IsNonarchimedeanLocalField (D.normField ⊤)]
    (x : ProPQuotient (D.normField ⊤) p) (u : RamificationIndexDomain) :
    x ∈ proPFiltration (D.normField ⊤) p u ↔
      (D.proPNormEquiv x : ProPQuotient K p) ∈
        proPFiltration K p (D.isUpperTower.towerHerbrand u) := by
  induction x using QuotientGroup.induction_on with | H τ => ?_
  obtain ⟨σ, rfl⟩ := D.galoisNormEquiv.surjective τ
  rw [coe_proPNormEquiv_mk]
  constructor
  · rintro ⟨τ', hτ', he⟩
    obtain ⟨ρ, rfl⟩ := D.galoisNormEquiv.surjective τ'
    refine ⟨ρ, (D.galoisNormEquiv_mem_localAbsoluteUpperRamificationGroup_iff ρ u).1 hτ', ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at he ⊢
    rw [← map_inv, ← map_mul, D.galoisNormEquiv_mem_proPKernel_iff] at he
    simpa using he
  · rintro ⟨ρ, hρ, he⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at he
    have hρL : ρ ∈ ⨅ n, D.H n := by
      have h := mul_mem σ.property (inv_mem (D.proPKernel_le_iInf_H he))
      simpa using h
    refine ⟨D.galoisNormEquiv ⟨ρ, hρL⟩,
      (D.galoisNormEquiv_mem_localAbsoluteUpperRamificationGroup_iff _ u).2 hρ, ?_⟩
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq, ← map_inv, ← map_mul,
      D.galoisNormEquiv_mem_proPKernel_iff]
    simpa using he

/-- The image under `D.proPNormEquiv` of the filtration of the maximal pro-`p` quotient of the field
of norms of `⊤` at `u` is, inside the maximal pro-`p` quotient of `K`, the part of the image of the
group `⨅ n, D.H n` of the tower lying in the filtration at `D.isUpperTower.towerHerbrand u`, the
value at `u` of the Herbrand function of the tower. -/
theorem map_proPFiltration_proPNormEquiv [PerfectField K]
    [IsNonarchimedeanLocalField (D.normField ⊤)] (u : RamificationIndexDomain) :
    ((proPFiltration (D.normField ⊤) p u).map
        (D.proPNormEquiv : ProPQuotient (D.normField ⊤) p →*
          ↥((⨅ n, D.H n).map (QuotientGroup.mk' (proPKernel K p))))).map
        ((⨅ n, D.H n).map (QuotientGroup.mk' (proPKernel K p))).subtype =
      proPFiltration K p (D.isUpperTower.towerHerbrand u) ⊓
        (⨅ n, D.H n).map (QuotientGroup.mk' (proPKernel K p)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(D.mem_proPFiltration_iff x u).1 hx, (D.proPNormEquiv x).property⟩
  · rintro ⟨hy, hyA⟩
    refine ⟨⟨y, hyA⟩, ⟨D.proPNormEquiv.symm ⟨y, hyA⟩,
      (D.mem_proPFiltration_iff _ u).2 (by simpa using hy), by simp⟩, rfl⟩

end ProP

end NormFieldData

section Transport

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁] {p : ℕ}

/-- For a chain `H` of subgroups containing the pro-`p` kernel, `g` maps the image of
`⨅ n, H n` in `ProPQuotient K₀ p` onto the image of `⨅ n, transportTower g H n` in
`ProPQuotient K₁ p`. -/
theorem map_map_mk'_iInf_eq (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    {H : ℕ → Subgroup (Field.absoluteGaloisGroup K₀)} (hker : ∀ n, proPKernel K₀ p ≤ H n) :
    ((⨅ n, H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
        (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      (⨅ n, transportTower g H n).map (QuotientGroup.mk' (proPKernel K₁ p)) := by
  have h₁ : (⨅ n, H n).map (QuotientGroup.mk' (proPKernel K₀ p)) =
      ⨅ n, (H n).map (QuotientGroup.mk' (proPKernel K₀ p)) := by
    refine le_antisymm (le_iInf fun n ↦ Subgroup.map_mono (iInf_le _ n)) fun y hy ↦ ?_
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective _ y
    refine ⟨σ, Subgroup.mem_iInf.2 fun n ↦ ?_, rfl⟩
    have h := Subgroup.mem_iInf.1 hy n
    rwa [← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
      sup_eq_left.2 (hker n)] at h
  rw [h₁, Subgroup.map_iInf _ g.injective]
  simp only [transportTower]
  rw [← Subgroup.comap_iInf, Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective _)]

/-- The Herbrand functions of two upper towers of equal degrees agree
(`LocalFieldReconstruction.MixedChar.IsUpperTower.towerHerbrand_eq_towerHerbrand`). -/
theorem IsUpperTower.towerHerbrand_eq_towerHerbrand_of_eq [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [PerfectField K₀] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] [PerfectField K₁] {d d' : ℕ} (hd : d = d')
    {H : ℕ → Subgroup (Field.absoluteGaloisGroup K₀)}
    {H' : ℕ → Subgroup (Field.absoluteGaloisGroup K₁)} (hH : IsUpperTower K₀ d H)
    (hH' : IsUpperTower K₁ d' H') : hH.towerHerbrand = hH'.towerHerbrand := by
  subst hd
  exact hH.towerHerbrand_eq_towerHerbrand hH'

end Transport

section Pair

variable {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K₀ p]
  [FinitePadicExtension K₁ p] (D₀ : NormFieldData K₀ p) (D₁ : NormFieldData K₁ p)
  (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)

/-- For towers `D₀`, `D₁` whose groups have images matched by `g` in the maximal pro-`p`
quotients, the isomorphism of the maximal pro-`p` quotients of their fields of norms induced by
`g`, through `NormFieldData.proPNormEquiv`. -/
noncomputable def proPNormQuotientEquiv
    (hA : ((⨅ n, D₀.H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
        (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p))) :
    ProPQuotient (D₀.normField ⊤) p ≃ₜ* ProPQuotient (D₁.normField ⊤) p :=
  D₀.proPNormEquiv.trans ((g.ofSubgroups _ _ hA).trans D₁.proPNormEquiv.symm)

variable {D₀ D₁ g}

/-- Through `NormFieldData.proPNormEquiv`, `proPNormQuotientEquiv D₀ D₁ g hA` acts as `g`. -/
theorem coe_proPNormEquiv_proPNormQuotientEquiv
    (hA : ((⨅ n, D₀.H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
        (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p)))
    (x : ProPQuotient (D₀.normField ⊤) p) :
    (D₁.proPNormEquiv (proPNormQuotientEquiv D₀ D₁ g hA x) : ProPQuotient K₁ p) =
      g (D₀.proPNormEquiv x) := by
  simp only [proPNormQuotientEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply]
  exact ContinuousMulEquiv.coe_ofSubgroups_apply g hA _

/-- `proPNormQuotientEquiv D₀ D₁ g hA` maps the class of `D₀.galoisNormEquiv σ₀` to the class of
`D₁.galoisNormEquiv σ₁` whenever `g` maps the class of `σ₀` to that of `σ₁`. -/
theorem proPNormQuotientEquiv_mk
    (hA : ((⨅ n, D₀.H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
        (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p)))
    {σ₀ : ↥(⨅ n, D₀.H n)} {σ₁ : ↥(⨅ n, D₁.H n)}
    (h : g (QuotientGroup.mk (σ₀ : Field.absoluteGaloisGroup K₀) : ProPQuotient K₀ p) =
      (QuotientGroup.mk (σ₁ : Field.absoluteGaloisGroup K₁) : ProPQuotient K₁ p)) :
    proPNormQuotientEquiv D₀ D₁ g hA (QuotientGroup.mk (D₀.galoisNormEquiv σ₀)) =
      QuotientGroup.mk (D₁.galoisNormEquiv σ₁) := by
  refine D₁.proPNormEquiv.injective (Subtype.ext ?_)
  rw [coe_proPNormEquiv_proPNormQuotientEquiv, NormFieldData.coe_proPNormEquiv_mk,
    NormFieldData.coe_proPNormEquiv_mk, h]

/-- **The induced isomorphism respects the filtrations.** If `g` maps `proPFiltration K₀ p v` onto
`proPFiltration K₁ p v` for every `0 < (v : ℝ)`, and the towers have the same degree, then
`proPNormQuotientEquiv D₀ D₁ g hA` maps the filtration of the maximal pro-`p` quotient of the field
of norms of `D₀` onto that of `D₁` at every `0 < (v : ℝ)`: by
`NormFieldData.mem_proPFiltration_iff`, both are read at `D₀.isUpperTower.towerHerbrand v` in the
maximal pro-`p` quotients of `K₀` and `K₁`, the Herbrand function being common to the two towers,
and this index is positive. -/
theorem map_proPFiltration_proPNormQuotientEquiv [PerfectField K₀] [PerfectField K₁]
    [IsNonarchimedeanLocalField (D₀.normField ⊤)] [IsNonarchimedeanLocalField (D₁.normField ⊤)]
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v)
    (hd : D₁.d = D₀.d)
    (hA : ((⨅ n, D₀.H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
        (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p)))
    (v : RamificationIndexDomain) (hv : 0 < (v : ℝ)) :
    (proPFiltration (D₀.normField ⊤) p v).map
        (proPNormQuotientEquiv D₀ D₁ g hA :
          ProPQuotient (D₀.normField ⊤) p →* ProPQuotient (D₁.normField ⊤) p) =
      proPFiltration (D₁.normField ⊤) p v := by
  have hΦ : D₁.isUpperTower.towerHerbrand = D₀.isUpperTower.towerHerbrand :=
    IsUpperTower.towerHerbrand_eq_towerHerbrand_of_eq hd _ _
  have hΦv : 0 < (D₀.isUpperTower.towerHerbrand v : ℝ) :=
    D₀.isUpperTower.coe_towerHerbrand_pos_iff.2 hv
  -- step 1: `g` preserves membership in the filtration at `D₀.isUpperTower.towerHerbrand v`
  have hgmem (z : ProPQuotient K₀ p) :
      g z ∈ proPFiltration K₁ p (D₀.isUpperTower.towerHerbrand v) ↔
        z ∈ proPFiltration K₀ p (D₀.isUpperTower.towerHerbrand v) := by
    rw [← hg _ hΦv]
    exact ⟨fun ⟨z', hz', he⟩ ↦ g.injective he ▸ hz', fun h ↦ ⟨z, h, rfl⟩⟩
  -- step 2: so does the induced isomorphism, at `v`
  have key (x : ProPQuotient (D₀.normField ⊤) p) :
      proPNormQuotientEquiv D₀ D₁ g hA x ∈ proPFiltration (D₁.normField ⊤) p v ↔
        x ∈ proPFiltration (D₀.normField ⊤) p v := by
    rw [D₁.mem_proPFiltration_iff, D₀.mem_proPFiltration_iff,
      coe_proPNormEquiv_proPNormQuotientEquiv, hΦ, hgmem]
  ext y
  obtain ⟨x, rfl⟩ := (proPNormQuotientEquiv D₀ D₁ g hA).surjective y
  refine ⟨fun ⟨x', hx', he⟩ ↦ ?_, fun h ↦ ⟨x, (key x).1 h, rfl⟩⟩
  rw [(proPNormQuotientEquiv D₀ D₁ g hA).injective he] at hx'
  exact (key x).2 hx'

/-- **Filtered isomorphism of the maximal pro-`p` quotients of the fields of norms.** Let `g` be a
filtered isomorphism of the maximal pro-`p` quotients of `K₀` and `K₁`, `D₀` an upper tower of
`K₀`, and `D₁` an upper tower of `K₁` of the same degree whose groups are the transport of those of
`D₀` along `g` (`LocalFieldReconstruction.MixedChar.transportTower`). Then `g` maps the image of the
group of `D₀` onto that of `D₁`, and induces an isomorphism `g'` of the maximal pro-`p` quotients
of the fields of norms which respects their filtrations at every `0 < (v : ℝ)`, and maps the class
of `D₀.galoisNormEquiv σ₀` to the class of `D₁.galoisNormEquiv σ₁` whenever `g` maps the class
of `σ₀` to that of `σ₁`. -/
theorem exists_proPQuotient_normField_equiv [PerfectField K₀] [PerfectField K₁]
    [IsNonarchimedeanLocalField (D₀.normField ⊤)] [IsNonarchimedeanLocalField (D₁.normField ⊤)]
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v)
    (hd : D₁.d = D₀.d) (hH : D₁.H = transportTower g D₀.H) :
    ((⨅ n, D₀.H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
        (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p)) ∧
    ∃ g' : ProPQuotient (D₀.normField ⊤) p ≃ₜ* ProPQuotient (D₁.normField ⊤) p,
      (∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
        (proPFiltration (D₀.normField ⊤) p v).map
            (g' : ProPQuotient (D₀.normField ⊤) p →* ProPQuotient (D₁.normField ⊤) p) =
          proPFiltration (D₁.normField ⊤) p v) ∧
      ∀ (σ₀ : ↥(⨅ n, D₀.H n)) (σ₁ : ↥(⨅ n, D₁.H n)),
        g (QuotientGroup.mk (σ₀ : Field.absoluteGaloisGroup K₀) : ProPQuotient K₀ p) =
            (QuotientGroup.mk (σ₁ : Field.absoluteGaloisGroup K₁) : ProPQuotient K₁ p) →
          g' (QuotientGroup.mk (D₀.galoisNormEquiv σ₀)) =
            QuotientGroup.mk (D₁.galoisNormEquiv σ₁) := by
  have hA : ((⨅ n, D₀.H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
      (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p)) := by
    rw [hH]
    exact map_map_mk'_iInf_eq g D₀.proPKernel_le_H
  exact ⟨hA, proPNormQuotientEquiv D₀ D₁ g hA,
    map_proPFiltration_proPNormQuotientEquiv hg hd hA,
    fun _ _ h ↦ proPNormQuotientEquiv_mk hA h⟩

end Pair

end LocalFieldReconstruction.MixedChar
