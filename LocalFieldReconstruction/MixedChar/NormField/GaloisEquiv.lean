module

public import Mathlib
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.KrullTopology
public import LocalFieldReconstruction.MixedChar.NormField.SepClosed

/-!
# The Galois group of an upper tower is the absolute Galois group of its field of norms

Let `D : LocalFieldReconstruction.MixedChar.NormFieldData K p` be an upper tower of `K`, with group
`⨅ n, D.H n`, and let `D.normField ⊤` be its field of norms. This file identifies `⨅ n, D.H n`,
with the topology induced from the absolute Galois group of `K`, with the absolute Galois group of
`D.normField ⊤` as a topological group ([Wintenberger 1983, Cor. 3.2.3][Wintenberger1983]).

First, the Galois action on the norm rings is faithful without restriction: an element `σ` of the
absolute Galois group of `K` acting trivially on the norm ring of an open normal subgroup `U` lies
in `U ⊓ D.H n` for every `n`. The proof of
`LocalFieldReconstruction.MixedChar.NormFieldData.mem_inf_of_forall_smul_eq` goes through with
the uniformizer of `D.field ⊤ 1` it uses, which `σ` fixes only if `σ ∈ D.H 1`, replaced by the
untilt of a `D.d`-th root of an element of the norm ring of `⊤` whose untilt has norm `D.r`: it
has norm `D.ρ`, and `σ` fixes it as it fixes the norm ring. So an element acting trivially on
`D.normField ⊤` lies in `⨅ n, D.H n`, and only the identity acts trivially on the union
`D.normFieldUnion` of the fields of norms.

The union is a separable closure of `D.normField ⊤`, and `⨅ n, D.H n` acts on it through the tilt
(`LocalFieldReconstruction.MixedChar.NormFieldData.galoisHomUnion`). The action is injective by
faithfulness, and onto: an automorphism `ν` restricts to each field of norms `D.normField U`, which
is Galois over `D.normField ⊤`, where it is the action of an element of `⨅ n, D.H n`
(`LocalFieldReconstruction.MixedChar.NormFieldData.galoisHom_surjective`); the elements acting as
`ν` on `D.normField U` form a coset of `U ⊓ ⨅ n, D.H n`, a closed set, and these cosets are
directed, so the compactness of `⨅ n, D.H n` gives an element acting as `ν` everywhere. The action
is continuous for the Krull topology, as `U ⊓ ⨅ n, D.H n` fixes `D.normField U`, and a continuous
bijection from a compact group onto a Hausdorff one is an isomorphism of topological groups. It is
transported to `Field.absoluteGaloisGroup (D.normField ⊤)` by an isomorphism of
`SeparableClosure (D.normField ⊤)` with the union (`IsSepClosure.equiv`) and Tau Ceti's
`TauCeti.absoluteGaloisGroupRestrictEquiv`.

## Main definitions

* `LocalFieldReconstruction.MixedChar.galEquivAbsoluteGaloisGroup`: for a separable closure `S` of
  `F`, the isomorphism of `Gal(S/F)` with `Field.absoluteGaloisGroup F`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.galoisHomUnion`: the action of `⨅ n, D.H n` on
  the union of the fields of norms.
* `LocalFieldReconstruction.MixedChar.NormFieldData.galoisNormEquiv`: the isomorphism of
  topological groups of `⨅ n, D.H n` with `Field.absoluteGaloisGroup (D.normField ⊤)`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.normExtAlgebraicClosure`: the field of norms
  of `U`, carried into `AlgebraicClosure (D.normField ⊤)`.

## Main statements

* `LocalFieldReconstruction.MixedChar.NormFieldData.mem_inf_H_of_forall_smul_eq`: an element of
  the absolute Galois group of `K` acting trivially on the norm ring of `U` lies in `U ⊓ D.H n`
  for every `n`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.mem_iInf_H_of_forall_tiltGalois_eq`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.eq_one_of_forall_tiltGalois_eq`: an element
  acting trivially on the field of norms of `⊤` lies in `⨅ n, D.H n`, and one acting trivially on
  the union of the fields of norms is `1`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.isSepClosure_normFieldUnion`: the union of the
  fields of norms is a separable closure of the field of norms of `⊤`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.isSepClosureEquiv_restrict_galoisNormEquiv`:
  `D.galoisNormEquiv σ` acts on the separable closure as `σ` acts on the tilt field.
* `LocalFieldReconstruction.MixedChar.NormFieldData.map_subgroupOf_galoisNormEquiv`: it maps
  `U ⊓ ⨅ n, D.H n` onto the subgroup fixing the field of norms of `U`.

## Implementation notes

* The Galois group is first identified with `Gal(S/F)` for `S` the union `D.normFieldUnion`, an
  `IntermediateField` of the tilt field, on which the action is explicit; the comparison with
  `Field.absoluteGaloisGroup (D.normField ⊤)` goes through `IsSepClosure.equiv`, a noncanonical
  isomorphism, so only statements through it are meaningful, such as
  `LocalFieldReconstruction.MixedChar.NormFieldData.isSepClosureEquiv_restrict_galoisNormEquiv`.
* The steps that need no field of norms (the restriction of an automorphism to a normal
  subextension, the continuity criterion for the Krull topology, the comparison of `Gal(S/F)` with
  `Field.absoluteGaloisGroup F`) are proved for arbitrary fields first: instance search on the
  subfield `D.normField ⊤` of the tilt field is slow, and the instances
  `LocalFieldReconstruction.MixedChar.NormFieldData.instAlgebraNormFieldUnion` and
  `LocalFieldReconstruction.MixedChar.NormFieldData.instSMulNormFieldUnion` are supplied directly.

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open TauCeti TauCeti.Perfectoid TauCeti.LocalFieldsRamification IntermediateField PreTilt

namespace LocalFieldReconstruction.MixedChar

section General

variable {F : Type*} [Field F]

/-- An `F`-automorphism `ν` of an extension `L` restricts to a normal subextension `N`. -/
theorem exists_algEquiv_coe_eq {Ω : Type*} [Field Ω] [Algebra F Ω] {N L : IntermediateField F Ω}
    (hle : N ≤ L) [Normal F N] (ν : L ≃ₐ[F] L) :
    ∃ g : N ≃ₐ[F] N, ∀ z : N, (g z : Ω) = ν (inclusion hle z) := by
  let φ : N →ₐ[F] Ω := (L.val.comp ν.toAlgHom).comp (inclusion hle)
  have hφ (z : N) : φ z ∈ N :=
    (AlgHom.fieldRange_of_normal φ).le (AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
  let g : N →ₐ[F] N :=
    { toFun := fun z ↦ ⟨φ z, hφ z⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
      commutes' := fun c ↦ Subtype.ext (φ.commutes c) }
  exact ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), fun z ↦ rfl⟩

open scoped Topology in
/-- A homomorphism `f` from a topological group to `Gal(S/F)` is continuous for the Krull topology
as soon as every element of `S` is fixed by `f g` for all `g` near `1`: a finite subextension is
spanned by finitely many elements. -/
theorem continuous_of_forall_eventually_apply_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {S : Type*} [Field S] [Algebra F S] (f : G →* Gal(S/F))
    (h : ∀ x : S, ∀ᶠ g in 𝓝 1, f g x = x) : Continuous f := by
  refine continuous_of_continuousAt_one f fun N hN ↦ ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨M, _, hMN⟩ := hN
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := M)
  refine Filter.mem_map.2 <| Filter.mem_of_superset
    ((Filter.eventually_all_finset s).2 fun x _ ↦ h x) fun g hg ↦ hMN ?_
  have hgM : ((f g).toAlgHom.comp M.val).toLinearMap = M.val.toLinearMap :=
    LinearMap.ext_on hs fun x hx ↦ hg x hx
  exact (IntermediateField.mem_fixingSubgroup_iff M _).2 fun x hx ↦ by
    simpa using LinearMap.congr_fun hgM ⟨x, hx⟩

variable (F) (S : Type*) [Field S] [Algebra F S] [IsSepClosure F S]

/-- For a separable closure `S` of `F`, the isomorphism of topological groups of `Gal(S/F)` with
the absolute Galois group of `F`: conjugation by the isomorphism `IsSepClosure.equiv` of
`SeparableClosure F` with `S`, followed by the inverse of
`TauCeti.absoluteGaloisGroupRestrictEquiv`. -/
noncomputable def galEquivAbsoluteGaloisGroup : Gal(S/F) ≃ₜ* Field.absoluteGaloisGroup F :=
  (IsSepClosure.equiv F (SeparableClosure F) S).symm.autCongrContinuousMulEquiv.trans
    (absoluteGaloisGroupRestrictEquiv F).symm

variable {F S}

/-- `galEquivAbsoluteGaloisGroup F S ν`, restricted to `SeparableClosure F`, acts as `ν` through
`IsSepClosure.equiv`. -/
theorem isSepClosureEquiv_restrict_galEquivAbsoluteGaloisGroup
    (ν : Gal(S/F)) (y : SeparableClosure F) :
    IsSepClosure.equiv F (SeparableClosure F) S
        (absoluteGaloisGroupRestrictEquiv F (galEquivAbsoluteGaloisGroup F S ν) y) =
      ν (IsSepClosure.equiv F (SeparableClosure F) S y) := by
  rw [galEquivAbsoluteGaloisGroup, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply, AlgEquiv.autCongrContinuousMulEquiv_apply,
    AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_symm,
    AlgEquiv.apply_symm_apply]

variable (F) in
/-- The image of an intermediate field `N` of a separable closure `S` of `F` in
`AlgebraicClosure F`, through `IsSepClosure.equiv` and `SeparableClosure F`. -/
noncomputable def sepClosureFieldRange (N : IntermediateField F S) :
    IntermediateField F (AlgebraicClosure F) :=
  ((separableClosure F (AlgebraicClosure F)).val.comp
    ((IsSepClosure.equiv F (SeparableClosure F) S).symm.toAlgHom.comp N.val)).fieldRange

/-- `galEquivAbsoluteGaloisGroup F S ν` fixes the image `sepClosureFieldRange F N` of `N` exactly
when `ν` fixes `N`. -/
theorem galEquivAbsoluteGaloisGroup_mem_fixingSubgroup_iff (ν : Gal(S/F))
    (N : IntermediateField F S) :
    galEquivAbsoluteGaloisGroup F S ν ∈ (sepClosureFieldRange F N).fixingSubgroup ↔
      ν ∈ N.fixingSubgroup := by
  set j := IsSepClosure.equiv F (SeparableClosure F) S
  -- the action on `j.symm x`, through the restriction to the separable closure
  have key (x : S) : DFunLike.coe (F := Gal(AlgebraicClosure F/F))
      (galEquivAbsoluteGaloisGroup F S ν) (j.symm x : AlgebraicClosure F) =
        (j.symm (ν x) : AlgebraicClosure F) := by
    have h1 : absoluteGaloisGroupRestrictEquiv F (galEquivAbsoluteGaloisGroup F S ν) (j.symm x) =
        j.symm (ν x) := by
      rw [AlgEquiv.eq_symm_apply,
        isSepClosureEquiv_restrict_galEquivAbsoluteGaloisGroup,
        j.apply_symm_apply]
    exact (coe_absoluteGaloisGroupRestrictEquiv_apply F _ _).symm.trans (congrArg Subtype.val h1)
  refine (IntermediateField.mem_fixingSubgroup_iff (sepClosureFieldRange F N)
    (galEquivAbsoluteGaloisGroup F S ν : Gal(AlgebraicClosure F/F))).trans ?_
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have h' : DFunLike.coe (F := Gal(AlgebraicClosure F/F)) (galEquivAbsoluteGaloisGroup F S ν)
        (j.symm x : AlgebraicClosure F) = j.symm x :=
      h _ (AlgHom.mem_fieldRange.2 ⟨⟨x, hx⟩, rfl⟩)
    rw [key] at h'
    exact j.symm.injective (Subtype.ext h')
  · rintro h _ ⟨⟨x, hx⟩, rfl⟩
    exact (key x).trans (by rw [h x hx]; rfl)

end General

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

section Faithful

variable {U : Subgroup (Field.absoluteGaloisGroup K)}

/-- An element `σ` of the absolute Galois group of `K` acting trivially on the norm ring of an open
normal subgroup `U` lies in `U ⊓ D.H n` for every `n`. Unlike
`LocalFieldReconstruction.MixedChar.NormFieldData.mem_inf_of_forall_smul_eq`, `σ` is not assumed
to lie in `D.H 1`: the element of norm `D.ρ` fixed by `σ` is the untilt of a `D.d`-th root of an
element of the norm ring of `⊤`, not a uniformizer of `D.field ⊤ 1`
([Wintenberger 1983, Lem. 3.1.3.1][Wintenberger1983]). -/
theorem mem_inf_H_of_forall_smul_eq (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    [U.Normal] {σ : Field.absoluteGaloisGroup K}
    (h : ∀ x ∈ D.normRing U, padicGaloisEquiv K p σ • x = x) (n : ℕ) : σ ∈ U ⊓ D.H n := by
  have : CharZero K := FinitePadicExtension.charZero K p
  have hτσ : (padicGaloisEquiv K p).symm (padicGaloisEquiv K p σ) = σ :=
    (padicGaloisEquiv K p).symm_apply_apply σ
  -- step 1: the untilt of a `D.d`-th root of an element `x₀` of the norm ring of `⊤` with untilt
  -- of norm `D.r` has norm `D.ρ` and is fixed by `σ`
  obtain ⟨x₀, hx₀, hx₀r⟩ := D.exists_mem_normRing_top_norm_untilt_eq_r
  have hx₀U : x₀ ∈ D.normRing U := D.normRing_anti le_top hx₀
  have hc : ((D.root 1 x₀ : 𝓞_ℂ_[p]) : ℂ_[p]) ∈ D.completionField U :=
    D.untilt_iterate_mem_completionField hx₀U 1
  have hcρ : ‖((D.root 1 x₀ : 𝓞_ℂ_[p]) : ℂ_[p])‖ = D.ρ := by
    have h1 := D.norm_root_pow 1 x₀
    rw [hx₀r, pow_one, ← D.ρ_pow_d] at h1
    exact (pow_left_inj₀ (norm_nonneg _) D.ρ_nonneg D.d_pos.ne').1 h1
  have hτc := D.smul_untilt_iterate_eq h hx₀U 1
  -- step 2: `σ` fixes `D.field U n`
  have hfix : ∀ y ∈ D.field U n, galoisAut σ y = y := by
    intro y hy
    have h' := D.smul_eq_of_forall_smul_eq hU h hc hcρ.ge (hcρ.trans_lt D.ρ_lt_one) hτc
      (D.padicComplexEmbedding_mem_completionField hy)
    rw [← padicComplexEmbedding_galoisAut, hτσ] at h'
    exact (padicComplexEmbedding K p).injective h'
  rw [← fixingSubgroup_fixedField_of_isOpen (D.isUpperTower.isOpen_inf hU n)]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 hfix

/-- An element of the absolute Galois group of `K` acting trivially on the field of norms of an open
normal subgroup `U` lies in `U ⊓ D.H n` for every `n`. -/
theorem mem_inf_H_of_forall_tiltGalois_eq (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    [U.Normal] {σ : Field.absoluteGaloisGroup K}
    (h : ∀ z ∈ D.normField U, tiltGalois K p (padicGaloisEquiv K p σ) z = z) (n : ℕ) :
    σ ∈ U ⊓ D.H n :=
  D.mem_inf_H_of_forall_smul_eq hU (fun x hx ↦ toTilt_injective <| by
    rw [← tiltGalois_toTilt]
    exact h _ (D.toTilt_mem_normField hx)) n

/-- An element of the absolute Galois group of `K` acting trivially on the field of norms of `⊤`
lies in `⨅ n, D.H n`, the group of the tower. -/
theorem mem_iInf_H_of_forall_tiltGalois_eq {σ : Field.absoluteGaloisGroup K}
    (h : ∀ z ∈ D.normField ⊤, tiltGalois K p (padicGaloisEquiv K p σ) z = z) :
    σ ∈ ⨅ n, D.H n :=
  Subgroup.mem_iInf.2 fun n ↦ (D.mem_inf_H_of_forall_tiltGalois_eq (by simp) h n).2

/-- The absolute Galois group of `K` acts faithfully on the union of the fields of norms: an element
acting trivially on it lies in every open normal subgroup, so is `1`. -/
theorem eq_one_of_forall_tiltGalois_eq {σ : Field.absoluteGaloisGroup K}
    (h : ∀ z ∈ D.normFieldUnion, tiltGalois K p (padicGaloisEquiv K p σ) z = z) : σ = 1 := by
  by_contra hσ
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := σ)) (Ne.symm hσ)
  have hσU : σ ∈ (U : Subgroup (Field.absoluteGaloisGroup K)) :=
    (D.mem_inf_H_of_forall_tiltGalois_eq U.isOpen
      (fun z hz ↦ h z (D.mem_normFieldUnion_iff.2 ⟨U, hz⟩)) 0).1
  exact hU hσU rfl

end Faithful

section Union

/-- The algebra structure of `D.normFieldUnion` over the field of norms of `⊤`, supplied directly:
instance search for it through the subfield times out. -/
noncomputable instance instAlgebraNormFieldUnion : Algebra (D.normField ⊤) D.normFieldUnion :=
  IntermediateField.algebra' _

/-- The scalar multiplication of the algebra `D.normFieldUnion`, supplied directly. -/
noncomputable scoped instance instSMulNormFieldUnion : SMul (D.normField ⊤) D.normFieldUnion :=
  Algebra.toSMul

/-- The union of the fields of norms is separable over the field of norms of `⊤`: it is the
supremum of the Galois extensions `D.normExt U`. -/
theorem isSeparable_normFieldUnion :
    Algebra.IsSeparable (D.normField ⊤) D.normFieldUnion := by
  have : ∀ U : OpenNormalSubgroup (Field.absoluteGaloisGroup K),
      Algebra.IsSeparable (D.normField ⊤) (D.normExt U) :=
    fun U ↦ (D.isGalois_normExt U.isOpen).to_isSeparable
  exact IntermediateField.isSeparable_iSup _ _

/-- The union of the fields of norms is a separable closure of the field of norms of `⊤`
([Wintenberger 1983, Cor. 3.2.3][Wintenberger1983]). -/
instance isSepClosure_normFieldUnion : IsSepClosure (D.normField ⊤) D.normFieldUnion :=
  ⟨D.isSepClosed_normFieldUnion, D.isSeparable_normFieldUnion⟩

theorem normExt_le_normFieldUnion (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K)) :
    D.normExt U ≤ D.normFieldUnion :=
  le_iSup (fun U : OpenNormalSubgroup (Field.absoluteGaloisGroup K) ↦ D.normExt U) U

/-- The union of the fields of norms is stable under the Galois action. -/
theorem tiltGalois_mem_normFieldUnion (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    {z : tiltField p ℂ_[p]} (hz : z ∈ D.normFieldUnion) :
    tiltGalois K p τ z ∈ D.normFieldUnion := by
  obtain ⟨U, hU⟩ := D.mem_normFieldUnion_iff.1 hz
  exact D.mem_normFieldUnion_iff.2 ⟨U, D.tiltGalois_mem_normField τ hU⟩

/-- The automorphism of the union of the fields of norms over the field of norms of `⊤` induced by
`τ`, for `τ` fixing the field of norms of `⊤` pointwise. -/
noncomputable def normFieldUnionAut (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (hτ : ∀ z ∈ D.normField ⊤, tiltGalois K p τ z = z) :
    D.normFieldUnion ≃ₐ[D.normField ⊤] D.normFieldUnion :=
  AlgEquiv.ofCommutes
    { toFun := fun z ↦ ⟨tiltGalois K p τ (z : tiltField p ℂ_[p]),
        D.tiltGalois_mem_normFieldUnion τ z.property⟩
      invFun := fun z ↦ ⟨tiltGalois K p τ⁻¹ (z : tiltField p ℂ_[p]),
        D.tiltGalois_mem_normFieldUnion τ⁻¹ z.property⟩
      left_inv := fun z ↦ Subtype.ext <| by
        simp only
        rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
      right_inv := fun z ↦ Subtype.ext <| by
        simp only
        rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
      map_mul' := fun x y ↦ Subtype.ext (map_mul (tiltGalois K p τ) (x : tiltField p ℂ_[p]) y)
      map_add' := fun x y ↦ Subtype.ext (map_add (tiltGalois K p τ) (x : tiltField p ℂ_[p]) y) }
    fun z ↦ Subtype.ext (hτ z z.property)

theorem coe_normFieldUnionAut_apply (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (hτ : ∀ z ∈ D.normField ⊤, tiltGalois K p τ z = z) (z : D.normFieldUnion) :
    ((D.normFieldUnionAut τ hτ z : D.normFieldUnion) : tiltField p ℂ_[p]) =
      tiltGalois K p τ (z : tiltField p ℂ_[p]) :=
  rfl

/-- The action of the group `⨅ n, D.H n` of the tower on the union of the fields of norms, by
automorphisms over the field of norms of `⊤`. -/
noncomputable def galoisHomUnion :
    ↥(⨅ n, D.H n) →* (D.normFieldUnion ≃ₐ[D.normField ⊤] D.normFieldUnion) where
  toFun σ :=
    D.normFieldUnionAut (padicGaloisEquiv K p σ) fun _ ↦
      D.tiltGalois_eq_self_of_mem_iInf σ.property
  map_one' := AlgEquiv.ext fun z ↦ Subtype.ext <| by
    rw [coe_normFieldUnionAut_apply, OneMemClass.coe_one, map_one, map_one, RingAut.one_apply,
      AlgEquiv.one_apply]
  map_mul' σ σ' := AlgEquiv.ext fun z ↦ Subtype.ext <| by
    rw [coe_normFieldUnionAut_apply, AlgEquiv.mul_apply, coe_normFieldUnionAut_apply,
      coe_normFieldUnionAut_apply, Subgroup.coe_mul, map_mul, map_mul, RingAut.mul_apply]

theorem coe_galoisHomUnion_apply (σ : ↥(⨅ n, D.H n)) (z : D.normFieldUnion) :
    ((D.galoisHomUnion σ z : D.normFieldUnion) : tiltField p ℂ_[p]) =
      tiltGalois K p (padicGaloisEquiv K p σ) (z : tiltField p ℂ_[p]) :=
  rfl

/-- The action of `⨅ n, D.H n` on the union of the fields of norms is faithful
(`LocalFieldReconstruction.MixedChar.NormFieldData.eq_one_of_forall_tiltGalois_eq`). -/
theorem galoisHomUnion_injective : Function.Injective D.galoisHomUnion := by
  refine (injective_iff_map_eq_one _).2 fun σ h ↦ Subtype.ext ?_
  refine D.eq_one_of_forall_tiltGalois_eq fun z hz ↦ ?_
  have h' := congrArg (fun f ↦ ((f ⟨z, hz⟩ : D.normFieldUnion) : tiltField p ℂ_[p])) h
  simpa only [coe_galoisHomUnion_apply, AlgEquiv.one_apply] using h'

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The group `⨅ n, D.H n` of the tower is closed, an intersection of open subgroups. -/
theorem isClosed_iInf_H : IsClosed ((⨅ n, D.H n : Subgroup (Field.absoluteGaloisGroup K)) :
    Set (Field.absoluteGaloisGroup K)) := by
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun n ↦ Subgroup.isClosed_of_isOpen _ (D.isUpperTower.isOpen n)

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The group `⨅ n, D.H n` of the tower is compact. -/
instance instCompactSpaceIInfH : CompactSpace ↥(⨅ n, D.H n) :=
  isCompact_iff_compactSpace.1 D.isClosed_iInf_H.isCompact

/-- An automorphism `ν` of the union of the fields of norms acts on the field of norms of `U` as an
element of `⨅ n, D.H n`: it restricts to it, a Galois extension of the field of norms of `⊤`
(`LocalFieldReconstruction.MixedChar.NormFieldData.galoisHom_surjective`). -/
theorem exists_forall_tiltGalois_eq (ν : D.normFieldUnion ≃ₐ[D.normField ⊤] D.normFieldUnion)
    (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K)) :
    ∃ σ : ↥(⨅ n, D.H n), ∀ z : D.normFieldUnion, (z : tiltField p ℂ_[p]) ∈ D.normField U →
      tiltGalois K p (padicGaloisEquiv K p σ) z = ν z := by
  have : Normal (D.normField ⊤) (D.normExt U) := (D.isGalois_normExt U.isOpen).to_normal
  obtain ⟨g, hg⟩ := exists_algEquiv_coe_eq (D.normExt_le_normFieldUnion U) ν
  obtain ⟨σ, hσ⟩ := D.galoisHom_surjective U.isOpen g
  refine ⟨σ, fun z hz ↦ ?_⟩
  have h := congrArg (fun f ↦ ((f ⟨z, hz⟩ : D.normExt U) : tiltField p ℂ_[p])) hσ
  simp only [coe_galoisHom_apply] at h
  exact h.trans (hg ⟨z, hz⟩)

/-- Every automorphism `ν` of the union of the fields of norms over the field of norms of `⊤` comes
from an element of `⨅ n, D.H n`. The elements acting as `ν` on the field of norms of `U` form a
coset of `U ⊓ ⨅ n, D.H n`, a closed set; these cosets are directed, and `⨅ n, D.H n` is compact,
so they meet. -/
theorem galoisHomUnion_surjective : Function.Surjective D.galoisHomUnion := by
  intro ν
  choose σU hσU using D.exists_forall_tiltGalois_eq ν
  let C : OpenNormalSubgroup (Field.absoluteGaloisGroup K) → Set ↥(⨅ n, D.H n) := fun U ↦
    {σ | ∀ z : D.normFieldUnion, (z : tiltField p ℂ_[p]) ∈ D.normField U →
      tiltGalois K p (padicGaloisEquiv K p σ) z = ν z}
  -- step 1: `C U` is a coset of the open subgroup `U ⊓ ⨅ n, D.H n`, hence closed
  have hC (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K)) :
      C U = (fun σ : ↥(⨅ n, D.H n) ↦ ((σU U : Field.absoluteGaloisGroup K)⁻¹ * σ)) ⁻¹'
        (U : Set (Field.absoluteGaloisGroup K)) := by
    ext σ
    constructor
    · intro h
      refine (D.mem_inf_H_of_forall_tiltGalois_eq U.isOpen (fun z hz ↦ ?_) 0).1
      have h1 : tiltGalois K p (padicGaloisEquiv K p σ) z = _ :=
        h ⟨z, D.mem_normFieldUnion_iff.2 ⟨U, hz⟩⟩ hz
      have h2 : tiltGalois K p (padicGaloisEquiv K p (σU U)) z = _ :=
        hσU U ⟨z, D.mem_normFieldUnion_iff.2 ⟨U, hz⟩⟩ hz
      rw [map_mul, map_mul, RingAut.mul_apply, h1, ← h2, ← RingAut.mul_apply, ← map_mul,
        ← map_mul, inv_mul_cancel, map_one, map_one, RingAut.one_apply]
    · intro h z hz
      have hu : ∀ n, (σU U : Field.absoluteGaloisGroup K)⁻¹ * σ ∈ D.H n :=
        Subgroup.mem_iInf.1 (mul_mem (inv_mem (σU U).property) σ.property)
      rw [← hσU U z hz, ← mul_inv_cancel_left (σU U : Field.absoluteGaloisGroup K) σ, map_mul,
        map_mul, RingAut.mul_apply, D.tiltGalois_eq_self h hu hz]
  have hcl (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K)) : IsClosed (C U) := by
    rw [hC U]
    exact (Subgroup.isClosed_of_isOpen _ U.isOpen).preimage
      (continuous_const.mul continuous_subtypeVal)
  -- step 2: the sets `C U` are directed, so by compactness they have a common point
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun U U' ↦ ⟨U ⊓ U',
      fun _ h z hz ↦ h z (D.normField_anti (U := ((U ⊓ U' : OpenNormalSubgroup _) :
        Subgroup (Field.absoluteGaloisGroup K))) (fun _ h ↦ h.1) hz),
      fun _ h z hz ↦ h z (D.normField_anti (U := ((U ⊓ U' : OpenNormalSubgroup _) :
        Subgroup (Field.absoluteGaloisGroup K))) (fun _ h ↦ h.2) hz)⟩)
    (fun U ↦ ⟨σU U, hσU U⟩) (fun U ↦ (hcl U).isCompact) hcl
  refine ⟨σ, AlgEquiv.ext fun z ↦ Subtype.ext ?_⟩
  obtain ⟨U, hU⟩ := D.mem_normFieldUnion_iff.1 z.property
  exact Set.mem_iInter.1 hσ U z hU

/-- The action of `⨅ n, D.H n` on the union of the fields of norms is continuous for the Krull
topology: `U ⊓ ⨅ n, D.H n` fixes the field of norms of `U`. -/
theorem continuous_galoisHomUnion : Continuous D.galoisHomUnion := by
  refine continuous_of_forall_eventually_apply_eq _ fun x ↦ ?_
  obtain ⟨U, hU⟩ := D.mem_normFieldUnion_iff.1 x.property
  filter_upwards [(U.isOpen.preimage continuous_subtypeVal).mem_nhds
    (one_mem (U : Subgroup (Field.absoluteGaloisGroup K)))] with σ hσ
  exact Subtype.ext (D.tiltGalois_eq_self hσ (Subgroup.mem_iInf.1 σ.property) hU)

theorem isIntegral_normFieldUnion : Algebra.IsIntegral (D.normField ⊤) D.normFieldUnion :=
  have := D.isSeparable_normFieldUnion
  ⟨Algebra.IsSeparable.isIntegral (D.normField ⊤)⟩

/-- The group `⨅ n, D.H n` of the tower is the Galois group of the union of the fields of norms
over the field of norms of `⊤`, as a topological group: a continuous bijection from a compact
group onto a Hausdorff one. -/
noncomputable def galoisUnionEquiv :
    ↥(⨅ n, D.H n) ≃ₜ* (D.normFieldUnion ≃ₐ[D.normField ⊤] D.normFieldUnion) :=
  haveI := D.isIntegral_normFieldUnion
  haveI := krullTopology_t2 (K := D.normField ⊤) (L := D.normFieldUnion)
  let e := MulEquiv.ofBijective D.galoisHomUnion
    ⟨D.galoisHomUnion_injective, D.galoisHomUnion_surjective⟩
  { e with
    continuous_toFun := D.continuous_galoisHomUnion
    continuous_invFun :=
      (D.continuous_galoisHomUnion.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

theorem galoisUnionEquiv_apply (σ : ↥(⨅ n, D.H n)) :
    D.galoisUnionEquiv σ = D.galoisHomUnion σ :=
  rfl

end Union

section AbsoluteGaloisGroup

/-- **The Galois group of an upper tower is the absolute Galois group of its field of norms**: the
group `⨅ n, D.H n` of the tower, with the topology induced from the absolute Galois group of `K`,
is isomorphic as a topological group to the absolute Galois group of the field of norms of `⊤`
([Wintenberger 1983, Cor. 3.2.3][Wintenberger1983]). -/
noncomputable def galoisNormEquiv :
    ↥(⨅ n, D.H n) ≃ₜ* Field.absoluteGaloisGroup (D.normField ⊤) :=
  D.galoisUnionEquiv.trans (galEquivAbsoluteGaloisGroup (D.normField ⊤) D.normFieldUnion)

/-- `D.galoisNormEquiv σ`, restricted to `SeparableClosure (D.normField ⊤)` and carried to the union
of the fields of norms by `IsSepClosure.equiv`, acts as `σ` acts on the tilt field. -/
theorem isSepClosureEquiv_restrict_galoisNormEquiv
    (σ : ↥(⨅ n, D.H n)) (y : SeparableClosure (D.normField ⊤)) :
    (IsSepClosure.equiv (D.normField ⊤) (SeparableClosure (D.normField ⊤)) D.normFieldUnion
        (absoluteGaloisGroupRestrictEquiv (D.normField ⊤) (D.galoisNormEquiv σ) y) :
        tiltField p ℂ_[p]) =
      tiltGalois K p (padicGaloisEquiv K p σ)
        (IsSepClosure.equiv (D.normField ⊤) (SeparableClosure (D.normField ⊤))
          D.normFieldUnion y) := by
  rw [galoisNormEquiv, ContinuousMulEquiv.trans_apply,
    isSepClosureEquiv_restrict_galEquivAbsoluteGaloisGroup,
    galoisUnionEquiv_apply, coe_galoisHomUnion_apply]

/-- An element of `⨅ n, D.H n` fixes the field of norms of `U`, inside the union, exactly when it
lies in `U`. -/
theorem galoisHomUnion_mem_fixingSubgroup_iff
    (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K)) (σ : ↥(⨅ n, D.H n)) :
    D.galoisHomUnion σ ∈ ((D.normExt U).comap D.normFieldUnion.val).fixingSubgroup ↔
      (σ : Field.absoluteGaloisGroup K) ∈ U := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    refine (D.mem_inf_H_of_forall_tiltGalois_eq U.isOpen (fun z hz ↦ ?_) 0).1
    exact congrArg Subtype.val (h ⟨z, D.mem_normFieldUnion_iff.2 ⟨U, hz⟩⟩ hz)
  · intro h x hx
    exact Subtype.ext (D.tiltGalois_eq_self h (Subgroup.mem_iInf.1 σ.property) hx)

variable (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K))

/-- The field of norms of `U`, carried into `AlgebraicClosure (D.normField ⊤)` through the
isomorphism `IsSepClosure.equiv` of `SeparableClosure (D.normField ⊤)` with the union of the
fields of norms. -/
noncomputable def normExtAlgebraicClosure :
    IntermediateField (D.normField ⊤) (AlgebraicClosure (D.normField ⊤)) :=
  sepClosureFieldRange (D.normField ⊤) ((D.normExt U).comap D.normFieldUnion.val)

/-- `D.galoisNormEquiv σ` fixes the field of norms of `U` exactly when `σ` lies in `U`. -/
theorem galoisNormEquiv_mem_fixingSubgroup_iff (σ : ↥(⨅ n, D.H n)) :
    D.galoisNormEquiv σ ∈ (D.normExtAlgebraicClosure U).fixingSubgroup ↔
      (σ : Field.absoluteGaloisGroup K) ∈ U :=
  (galEquivAbsoluteGaloisGroup_mem_fixingSubgroup_iff _ _).trans
    (D.galoisHomUnion_mem_fixingSubgroup_iff U σ)

/-- `D.galoisNormEquiv` maps `U ⊓ ⨅ n, D.H n` onto the subgroup of the absolute Galois group of
the field of norms of `⊤` fixing the field of norms of `U`. -/
theorem map_subgroupOf_galoisNormEquiv :
    ((U : Subgroup (Field.absoluteGaloisGroup K)).subgroupOf (⨅ n, D.H n)).map
        (D.galoisNormEquiv : ↥(⨅ n, D.H n) →* Field.absoluteGaloisGroup (D.normField ⊤)) =
      (D.normExtAlgebraicClosure U).fixingSubgroup := by
  ext τ
  obtain ⟨σ, rfl⟩ := D.galoisNormEquiv.surjective τ
  exact (Subgroup.mem_map_iff_mem D.galoisNormEquiv.injective).trans
    (Subgroup.mem_subgroupOf.trans (D.galoisNormEquiv_mem_fixingSubgroup_iff U σ).symm)

end AbsoluteGaloisGroup

end NormFieldData

end LocalFieldReconstruction.MixedChar
