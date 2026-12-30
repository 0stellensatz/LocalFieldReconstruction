module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ProP.Filtration

/-!
# Restricting an isomorphism of maximal pro-`p` quotients to a finite Galois subextension

Let `g : ProPQuotient E₀ p ≃ₜ* ProPQuotient E₁ p` be an isomorphism of the maximal pro-`p` quotients
of the absolute Galois groups of two fields, and `K` an intermediate field of `AlgebraicClosure E₀`
over `E₀`, finite and normal over `E₀`. The field `proPCorrespondingField g K` corresponding to `K`
under `g` is the finite Galois extension of `E₁` inside `maximalPExtension E₁ p` whose subgroup
`proPFixingSubgroup (proPCorrespondingField g K) p` of `ProPQuotient E₁ p` is the image under `g` of
`proPFixingSubgroup K p` (`LocalFieldReconstruction.map_proPFixingSubgroup_proPCorrespondingField`).
For `K` inside `maximalPExtension E₀ p`, `g` induces an isomorphism `proPGaloisGroupEquiv g K hK` of
the Galois groups of `K` over `E₀` and of `proPCorrespondingField g K` over `E₁`, the quotients of
the maximal pro-`p` quotients by these subgroups, and, read through the embeddings `proPIncl` onto
the subgroups, an isomorphism `proPSubgroupEquiv g K hK` of the maximal pro-`p` quotients of `K` and
of `proPCorrespondingField g K`.

For nonarchimedean local fields `E₀`, `E₁` whose residue fields have characteristic `p`, and `g`
mapping `proPFiltration E₀ p v` onto `proPFiltration E₁ p v` at every index `v` with `0 < (v : ℝ)`,
these isomorphisms respect the ramification filtrations. First, `g` then respects the filtration at
every index `v` with `0 ≤ (v : ℝ)` (`LocalFieldReconstruction.map_proPFiltration_of_forall_pos`),
and the restriction to `K` maps it onto the upper ramification filtration of `K` over `E₀`
([Serre 1979, Chap. IV, §3, Prop. 14][Serre1979]), so `proPGaloisGroupEquiv g K hK` maps the upper
ramification groups of `K` over `E₀` onto those of `proPCorrespondingField g K` over `E₁`. The two
extensions then have the same Herbrand function, which the orders of these groups determine
([Serre 1979, Chap. IV, §3, p.74][Serre1979]), the same ramification index, the order of the upper
ramification group of index `0`, the same degree, and so the same inertia degree. Second,
`proPIncl K p` maps the filtration of `ProPQuotient K p` at `w` onto the part in
`proPFixingSubgroup K p` of that of `ProPQuotient E₀ p` at `herbrand E₀ K w`
(`LocalFieldReconstruction.map_proPIncl_proPFiltration`), and likewise for
`proPCorrespondingField g K`, with the same Herbrand function. So `proPSubgroupEquiv g K hK` maps
the filtration of `ProPQuotient K p` at every positive index onto that of
`ProPQuotient (proPCorrespondingField g K) p`, and the image of the inertia subgroup of `K` onto
that of `proPCorrespondingField g K`.

This is the step of [Abrashkin 2010, §6][Abrashkin2010] from `g` to a finite Galois extension `K` of
`E₀` inside its maximal `p`-extension and the extension K′ of `E₁` matching it, here
`proPCorrespondingField g K`, which the paper takes without proof: `g` maps the Galois group of the
maximal `p`-extension over `K` onto that over `proPCorrespondingField g K`, respecting the
ramification filtrations, and the two fields have the same ramification index and inertia degree.

## Main definitions

* `LocalFieldReconstruction.proPCorrespondingField g K`: the intermediate field of
  `AlgebraicClosure E₁` over `E₁` corresponding to `K` under `g`.
* `LocalFieldReconstruction.proPGaloisGroupEquiv g K hK`: the isomorphism
  `(K ≃ₐ[E₀] K) ≃* (proPCorrespondingField g K ≃ₐ[E₁] proPCorrespondingField g K)` induced by `g`.
* `LocalFieldReconstruction.proPInclEquiv hK`: the isomorphism of `ProPQuotient K p` onto its image
  `proPFixingSubgroup K p` under `proPIncl K p`.
* `LocalFieldReconstruction.proPSubgroupEquiv g K hK`: the isomorphism
  `ProPQuotient K p ≃ₜ* ProPQuotient (proPCorrespondingField g K) p` induced by `g`.

## Main statements

* `LocalFieldReconstruction.map_proPFixingSubgroup_proPCorrespondingField`: `g` maps
  `proPFixingSubgroup K p` onto `proPFixingSubgroup (proPCorrespondingField g K) p`.
* `LocalFieldReconstruction.proPCorrespondingField_symm_proPCorrespondingField`: for `K` inside
  `maximalPExtension E₀ p`, `proPCorrespondingField g.symm (proPCorrespondingField g K) = K`.
* `LocalFieldReconstruction.proPGaloisGroupEquiv_proPRestrictNormalHom`:
  `proPGaloisGroupEquiv g K hK` is `g` read through the restrictions.
* `LocalFieldReconstruction.map_proPGaloisGroupEquiv_upperRamificationGroup`,
  `LocalFieldReconstruction.herbrand_eq_herbrand_proPCorrespondingField` and
  `LocalFieldReconstruction.inverseHerbrand_eq_inverseHerbrand_proPCorrespondingField`:
  `proPGaloisGroupEquiv g K hK` respects the upper ramification filtrations, and `K` and
  `proPCorrespondingField g K` have the same Herbrand functions.
* `LocalFieldReconstruction.ramificationIndex_proPCorrespondingField`,
  `LocalFieldReconstruction.finrank_proPCorrespondingField` and
  `LocalFieldReconstruction.inertiaDegree_proPCorrespondingField`: `K` and
  `proPCorrespondingField g K` have the same ramification index, degree and inertia degree.
* `LocalFieldReconstruction.proPIncl_proPSubgroupEquiv`: `proPSubgroupEquiv g K hK` is `g` read
  through the embeddings `proPIncl`.
* `LocalFieldReconstruction.map_proPSubgroupEquiv_proPFiltration` and
  `LocalFieldReconstruction.map_proPSubgroupEquiv_proPInertiaSubgroup`: `proPSubgroupEquiv g K hK`
  respects the filtrations at the positive indices, and the images of the inertia subgroups.

## Implementation notes

* The file follows `LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction` step by step, with
  `ProPQuotient E₀ p` and `proPFixingSubgroup K p` in place of `Field.absoluteGaloisGroup E₀` and
  the fixing subgroup of `K`. The field `proPCorrespondingField g K` is `openNormalFixedField E₁` of
  the preimage `proPCorrespondingSubgroup g K` in `Field.absoluteGaloisGroup E₁` of the image under
  `g` of `proPFixingSubgroup K p`, an open normal subgroup containing `proPKernel E₁ p`. It takes no
  hypothesis that `K` lies in `maximalPExtension E₀ p`; what needs `proPFixingSubgroup K p` to be
  the Galois group of the maximal `p`-extension over `K` takes it as `hK`.
* `proPGaloisGroupEquiv g K hK` is assembled from `QuotientGroup.quotientKerEquivOfSurjective` for
  `proPRestrictNormalHom hK` and for its analogue for `proPCorrespondingField g K`, whose kernels
  are the two subgroups, and from `QuotientGroup.congr` for `g`, which matches them.
* What needs local-field structures on `K` and on `proPCorrespondingField g K` takes them as
  instance arguments, compatible with those of `E₀` and `E₁` (`ValuativeExtension`), as
  `LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction` does.
* The hypotheses `ringChar 𝓀[E₀] = p` and `ringChar 𝓀[E₁] = p` are needed only at the index `0`. `g`
  is assumed to respect the filtration at the positive indices, while the Herbrand functions and the
  ramification index also depend on the upper ramification group of index `0`, the inertia group.
  For `p` the residue characteristic, the filtration at the indices from `0` to `1` is the image of
  the inertia subgroup (`LocalFieldReconstruction.proPFiltration_eq_proPInertiaSubgroup`), so `g`
  respects it at `0` as well; otherwise nothing makes `g` map the image of the inertia subgroup of
  `E₀` onto that of `E₁`.
* The ramification index, inertia degree and degree identify the unramified extensions. Let `L`
  contain `K`, be finite and Galois over `E₀` inside `maximalPExtension E₀ p`, and be unramified
  over `K`. Then `proPCorrespondingField g L` contains `proPCorrespondingField g K`
  (`LocalFieldReconstruction.proPCorrespondingField_mono`); its ramification index over `E₁` is that
  of `L` over `E₀`, which is that of `K` over `E₀`, so that of `proPCorrespondingField g K` over
  `E₁`; and its degree over `proPCorrespondingField g K` is that of `L` over `K`. So it is the
  unramified extension of `proPCorrespondingField g K` of that degree inside `AlgebraicClosure E₁`,
  as [Abrashkin 2010, §6][Abrashkin2010] states for the unramified extensions of degree a power of
  `p`. That identification is made where those extensions are built, from the equalities of this
  file.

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

/-! ## The corresponding field -/

section Correspondence

variable {E₀ E₁ : Type*} [Field E₀] [Field E₁] {p : ℕ}
  (g : ProPQuotient E₀ p ≃ₜ* ProPQuotient E₁ p)
  (K : IntermediateField E₀ (AlgebraicClosure E₀)) [FiniteDimensional E₀ K] [Normal E₀ K]

/-- The open normal subgroup of `Field.absoluteGaloisGroup E₁` corresponding to `K` under `g`: the
preimage of the image under `g` of `proPFixingSubgroup K p`. It is open, as `proPFixingSubgroup K p`
is for `K` finite over `E₀`, and normal, as `proPFixingSubgroup K p` is for `K` normal over `E₀`. -/
noncomputable def proPCorrespondingSubgroup :
    OpenNormalSubgroup (Field.absoluteGaloisGroup E₁) where
  toSubgroup := ((proPFixingSubgroup K p).map (g : ProPQuotient E₀ p →* ProPQuotient E₁ p)).comap
    (QuotientGroup.mk' (proPKernel E₁ p))
  isOpen' := by
    have h : IsOpen (((proPFixingSubgroup K p).map
        (g : ProPQuotient E₀ p →* ProPQuotient E₁ p) : Subgroup (ProPQuotient E₁ p)) :
          Set (ProPQuotient E₁ p)) :=
      g.toHomeomorph.isOpenMap _ (isOpen_proPFixingSubgroup K p)
    exact h.preimage QuotientGroup.continuous_mk
  isNormal' := ((proPFixingSubgroup_normal K p).map
    (g : ProPQuotient E₀ p →* ProPQuotient E₁ p) g.surjective).comap _

/-- The intermediate field of `AlgebraicClosure E₁` over `E₁` corresponding to `K` under `g`: the
fixed field of `proPCorrespondingSubgroup g K`. It is a finite Galois extension of `E₁` inside
`maximalPExtension E₁ p` whose subgroup `proPFixingSubgroup (proPCorrespondingField g K) p` is the
image under `g` of `proPFixingSubgroup K p` ([Abrashkin 2010, §6][Abrashkin2010]). -/
noncomputable def proPCorrespondingField : IntermediateField E₁ (AlgebraicClosure E₁) :=
  openNormalFixedField E₁ (proPCorrespondingSubgroup g K)

/-- `proPCorrespondingField g K` is finite over `E₁`, as the fixed field of an open subgroup. -/
instance finiteDimensional_proPCorrespondingField :
    FiniteDimensional E₁ (proPCorrespondingField g K) :=
  finiteDimensional_openNormalFixedField E₁ _

/-- `proPCorrespondingField g K` is Galois over `E₁`, as the fixed field of an open normal subgroup
of `Field.absoluteGaloisGroup E₁`. -/
instance isGalois_proPCorrespondingField : IsGalois E₁ (proPCorrespondingField g K) :=
  isGalois_openNormalFixedField E₁ _

/-- The fixing subgroup of `proPCorrespondingField g K` is the preimage in
`Field.absoluteGaloisGroup E₁` of the image under `g` of `proPFixingSubgroup K p`. -/
theorem fixingSubgroup_proPCorrespondingField :
    ((proPCorrespondingField g K).fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E₁)) =
      ((proPFixingSubgroup K p).map (g : ProPQuotient E₀ p →* ProPQuotient E₁ p)).comap
        (QuotientGroup.mk' (proPKernel E₁ p)) :=
  fixingSubgroup_openNormalFixedField E₁ _

/-- `proPCorrespondingField g K` lies in `maximalPExtension E₁ p`: its fixing subgroup, a preimage
under the quotient map by `proPKernel E₁ p`, contains `proPKernel E₁ p`. -/
theorem proPCorrespondingField_le_maximalPExtension :
    proPCorrespondingField g K ≤ maximalPExtension E₁ p :=
  openNormalFixedField_le_maximalPExtension
    ((QuotientGroup.ker_mk' (proPKernel E₁ p)).ge.trans (Subgroup.ker_le_comap _ _))

/-- `g` maps `proPFixingSubgroup K p` onto `proPFixingSubgroup (proPCorrespondingField g K) p`: both
have as preimage in `Field.absoluteGaloisGroup E₁` the fixing subgroup of
`proPCorrespondingField g K`, and the quotient map is onto. -/
theorem map_proPFixingSubgroup_proPCorrespondingField :
    (proPFixingSubgroup K p).map (g : ProPQuotient E₀ p →* ProPQuotient E₁ p) =
      proPFixingSubgroup (proPCorrespondingField g K) p :=
  (Subgroup.comap_injective (QuotientGroup.mk'_surjective (proPKernel E₁ p))
    ((comap_mk_proPFixingSubgroup (proPCorrespondingField_le_maximalPExtension g K)).trans
      (fixingSubgroup_proPCorrespondingField g K))).symm

/-- `g x` lies in `proPFixingSubgroup (proPCorrespondingField g K) p` exactly when `x` lies in
`proPFixingSubgroup K p`. -/
theorem apply_mem_proPFixingSubgroup_proPCorrespondingField_iff (x : ProPQuotient E₀ p) :
    g x ∈ proPFixingSubgroup (proPCorrespondingField g K) p ↔ x ∈ proPFixingSubgroup K p := by
  rw [← map_proPFixingSubgroup_proPCorrespondingField g K]
  exact Subgroup.mem_map_iff_mem g.injective

variable {K} in
/-- `proPCorrespondingField g` is monotone. -/
theorem proPCorrespondingField_mono {L : IntermediateField E₀ (AlgebraicClosure E₀)}
    [FiniteDimensional E₀ L] [Normal E₀ L] (h : K ≤ L) :
    proPCorrespondingField g K ≤ proPCorrespondingField g L :=
  inf_le_inf_right _ (fixedField_le (Subgroup.comap_mono (Subgroup.map_mono
    (Subgroup.map_mono (fixingSubgroup_le h)))))

/-- For `K` inside `maximalPExtension E₀ p`, the field corresponding under `g.symm` to
`proPCorrespondingField g K` is `K`: it is the fixed field of the preimage of
`proPFixingSubgroup K p`, which is the fixing subgroup of `K`, and `K` is separable over `E₀`. -/
theorem proPCorrespondingField_symm_proPCorrespondingField (hK : K ≤ maximalPExtension E₀ p) :
    proPCorrespondingField g.symm (proPCorrespondingField g K) = K := by
  have hid : (g.symm : ProPQuotient E₁ p →* ProPQuotient E₀ p).comp
      (g : ProPQuotient E₀ p →* ProPQuotient E₁ p) = MonoidHom.id _ :=
    MonoidHom.ext g.symm_apply_apply
  have h : (proPCorrespondingSubgroup g.symm (proPCorrespondingField g K)).toSubgroup =
      (K.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E₀)) := by
    refine Eq.trans ?_ (comap_mk_proPFixingSubgroup hK)
    refine congrArg (Subgroup.comap (QuotientGroup.mk' (proPKernel E₀ p))) ?_
    rw [← map_proPFixingSubgroup_proPCorrespondingField g K, Subgroup.map_map, hid,
      Subgroup.map_id]
  exact (congrArg (fun H ↦ fixedField H ⊓ separableClosure E₀ (AlgebraicClosure E₀)) h).trans
    (fixedField_fixingSubgroup_inf_separableClosure
      (hK.trans (maximalPExtension_le_separableClosure E₀ p)))

/-- `g`, from `proPFixingSubgroup K p` onto `proPFixingSubgroup (proPCorrespondingField g K) p`, its
image. -/
noncomputable def proPFixingSubgroupMapEquiv :
    proPFixingSubgroup K p ≃ₜ* proPFixingSubgroup (proPCorrespondingField g K) p where
  toFun x := ⟨g x.val,
    (apply_mem_proPFixingSubgroup_proPCorrespondingField_iff g K x.val).2 x.property⟩
  invFun y := ⟨g.symm y.val,
    (apply_mem_proPFixingSubgroup_proPCorrespondingField_iff g K (g.symm y.val)).1
      ((congrArg (· ∈ proPFixingSubgroup (proPCorrespondingField g K) p)
        (g.apply_symm_apply y.val)).mpr y.property)⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x.val)
  right_inv y := Subtype.ext (g.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul g x.val y.val)
  continuous_toFun := (g.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (g.symm.continuous.comp continuous_subtypeVal).subtype_mk _

end Correspondence

/-! ## The Galois groups -/

section GaloisGroup

variable {E₀ E₁ : Type*} [Field E₀] [Field E₁] {p : ℕ}
  (g : ProPQuotient E₀ p ≃ₜ* ProPQuotient E₁ p)
  (K : IntermediateField E₀ (AlgebraicClosure E₀)) [FiniteDimensional E₀ K] [Normal E₀ K]

/-- The restrictions to `K` and to `proPCorrespondingField g K` have kernels the subgroups the two
fields cut out, which `g` matches. -/
theorem map_ker_proPRestrictNormalHom (hK : K ≤ maximalPExtension E₀ p) :
    (proPRestrictNormalHom hK).ker.map ((g : ProPQuotient E₀ p ≃* ProPQuotient E₁ p) :
        ProPQuotient E₀ p →* ProPQuotient E₁ p) =
      (proPRestrictNormalHom (proPCorrespondingField_le_maximalPExtension g K)).ker := by
  rw [ker_proPRestrictNormalHom, ker_proPRestrictNormalHom]
  exact map_proPFixingSubgroup_proPCorrespondingField g K

/-- The isomorphism of the Galois groups of `K` over `E₀` and of `proPCorrespondingField g K` over
`E₁` induced by `g`, for `K` normal over `E₀` and inside `maximalPExtension E₀ p`: the Galois groups
are the quotients of the maximal pro-`p` quotients by `proPFixingSubgroup K p` and
`proPFixingSubgroup (proPCorrespondingField g K) p`, which `g` matches. -/
noncomputable def proPGaloisGroupEquiv (hK : K ≤ maximalPExtension E₀ p) :
    (K ≃ₐ[E₀] K) ≃* (proPCorrespondingField g K ≃ₐ[E₁] proPCorrespondingField g K) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_proPRestrictNormalHom hK)).symm.trans
    ((QuotientGroup.congr _ _ (g : ProPQuotient E₀ p ≃* ProPQuotient E₁ p)
        (map_ker_proPRestrictNormalHom g K hK)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _
        (surjective_proPRestrictNormalHom (proPCorrespondingField_le_maximalPExtension g K))))

/-- `proPGaloisGroupEquiv g K hK` maps the restriction of `x` to `K` to the restriction of `g x` to
`proPCorrespondingField g K`. -/
theorem proPGaloisGroupEquiv_proPRestrictNormalHom (hK : K ≤ maximalPExtension E₀ p)
    (x : ProPQuotient E₀ p) :
    proPGaloisGroupEquiv g K hK (proPRestrictNormalHom hK x) =
      proPRestrictNormalHom (proPCorrespondingField_le_maximalPExtension g K) (g x) := by
  have h : (QuotientGroup.quotientKerEquivOfSurjective _
      (surjective_proPRestrictNormalHom hK)).symm (proPRestrictNormalHom hK x) =
        QuotientGroup.mk x :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [proPGaloisGroupEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, h]
  rfl

end GaloisGroup

section Degree

variable {E₀ E₁ : Type*} [Field E₀] [Field E₁] {p : ℕ}
  (g : ProPQuotient E₀ p ≃ₜ* ProPQuotient E₁ p)
  (K : IntermediateField E₀ (AlgebraicClosure E₀)) [FiniteDimensional E₀ K] [IsGalois E₀ K]

/-- For `K` finite and Galois over `E₀` and inside `maximalPExtension E₀ p`,
`proPCorrespondingField g K` has the degree of `K` over `E₀`: their Galois groups are isomorphic. -/
theorem finrank_proPCorrespondingField (hK : K ≤ maximalPExtension E₀ p) :
    Module.finrank E₁ (proPCorrespondingField g K) = Module.finrank E₀ K := by
  rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr (proPGaloisGroupEquiv g K hK).toEquiv.symm

end Degree

/-! ## The inclusion of the maximal pro-`p` quotient of a subextension -/

section Inclusion

variable {E₀ : Type*} [Field E₀] {p : ℕ} {K : IntermediateField E₀ (AlgebraicClosure E₀)}

/-- `proPIncl K p`, onto its image `proPFixingSubgroup K p`, for `K` inside
`maximalPExtension E₀ p`: an isomorphism of topological groups, the inverse being continuous since
`ProPQuotient K p` is compact and `proPFixingSubgroup K p` Hausdorff. -/
noncomputable def proPInclEquiv (hK : K ≤ maximalPExtension E₀ p) :
    ProPQuotient K p ≃ₜ* proPFixingSubgroup K p :=
  let f : ProPQuotient K p ≃* proPFixingSubgroup K p := MulEquiv.ofBijective
    ((proPIncl K p).codRestrict (proPFixingSubgroup K p)
      fun x ↦ (range_proPIncl K p).le ⟨x, rfl⟩)
    ⟨fun x y h ↦ injective_proPIncl hK (congrArg Subtype.val h), fun y ↦ by
      obtain ⟨x, hx⟩ := (range_proPIncl K p).ge y.property
      exact ⟨x, Subtype.ext hx⟩⟩
  have hf : Continuous f := (continuous_proPIncl K p).subtype_mk _
  { f with
    continuous_toFun := hf
    continuous_invFun := (hf.homeoOfEquivCompactToT2 (f := f.toEquiv)).symm.continuous }

/-- `proPInclEquiv hK x` is `proPIncl K p x`. -/
theorem coe_proPInclEquiv_apply (hK : K ≤ maximalPExtension E₀ p) (x : ProPQuotient K p) :
    (proPInclEquiv hK x : ProPQuotient E₀ p) = proPIncl K p x :=
  rfl

end Inclusion

/-! ## The restriction of `g` to the subgroups -/

section Subgroup

variable {E₀ E₁ : Type*} [Field E₀] [Field E₁] {p : ℕ}
  (g : ProPQuotient E₀ p ≃ₜ* ProPQuotient E₁ p)
  (K : IntermediateField E₀ (AlgebraicClosure E₀)) [FiniteDimensional E₀ K] [Normal E₀ K]

/-- The isomorphism of the maximal pro-`p` quotients of `K` and of `proPCorrespondingField g K`
induced by `g` through their embeddings `proPIncl` onto `proPFixingSubgroup K p` and
`proPFixingSubgroup (proPCorrespondingField g K) p`, for `K` inside `maximalPExtension E₀ p`
([Abrashkin 2010, §6][Abrashkin2010]). -/
noncomputable def proPSubgroupEquiv (hK : K ≤ maximalPExtension E₀ p) :
    ProPQuotient K p ≃ₜ* ProPQuotient (proPCorrespondingField g K) p :=
  (proPInclEquiv hK).trans ((proPFixingSubgroupMapEquiv g K).trans
    (proPInclEquiv (proPCorrespondingField_le_maximalPExtension g K)).symm)

/-- `proPSubgroupEquiv g K hK` is `g` read through the embeddings `proPIncl`. -/
theorem proPIncl_proPSubgroupEquiv (hK : K ≤ maximalPExtension E₀ p) (x : ProPQuotient K p) :
    proPIncl (proPCorrespondingField g K) p (proPSubgroupEquiv g K hK x) = g (proPIncl K p x) := by
  rw [← coe_proPInclEquiv_apply (proPCorrespondingField_le_maximalPExtension g K),
    proPSubgroupEquiv, ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.apply_symm_apply]
  rfl

end Subgroup

/-! ## Compatibility with the ramification filtrations -/

section Filtration

variable {E₀ E₁ : Type*} [Field E₀] [ValuativeRel E₀] [TopologicalSpace E₀]
  [IsNonarchimedeanLocalField E₀] [Field E₁] [ValuativeRel E₁] [TopologicalSpace E₁]
  [IsNonarchimedeanLocalField E₁] {p : ℕ} (g : ProPQuotient E₀ p ≃ₜ* ProPQuotient E₁ p)
  (K : IntermediateField E₀ (AlgebraicClosure E₀)) [FiniteDimensional E₀ K] [IsGalois E₀ K]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeExtension E₀ K]
  [ValuativeRel (proPCorrespondingField g K)] [TopologicalSpace (proPCorrespondingField g K)]
  [IsNonarchimedeanLocalField (proPCorrespondingField g K)]
  [ValuativeExtension E₁ (proPCorrespondingField g K)]

/-- The Herbrand function of `K` over `E₀` is positive at positive indices. -/
private theorem coe_herbrand_pos {u : RamificationIndexDomain} (hu : 0 < (u : ℝ)) :
    0 < (herbrand E₀ K u : ℝ) := by
  have h := herbrand_strictMono E₀ K (show (⟨0, by norm_num⟩ : RamificationIndexDomain) < u from hu)
  rwa [herbrand_of_coe_le_zero E₀ K le_rfl] at h

variable (hK : K ≤ maximalPExtension E₀ p) (h₀ : ringChar 𝓀[E₀] = p) (h₁ : ringChar 𝓀[E₁] = p)
  (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
    (proPFiltration E₀ p v).map (g : ProPQuotient E₀ p →* ProPQuotient E₁ p) =
      proPFiltration E₁ p v)
include hK h₀ h₁ hg

/-- For `K` inside `maximalPExtension E₀ p`, `p` the residue characteristic of `E₀` and of `E₁`, and
`g` respecting the filtrations at the positive indices, `proPGaloisGroupEquiv g K hK` maps the upper
ramification group of `K` over `E₀` of every index `v` with `0 ≤ (v : ℝ)` onto that of
`proPCorrespondingField g K` over `E₁`: the restrictions map the filtrations of the maximal pro-`p`
quotients onto the upper ramification filtrations of the finite Galois groups
([Serre 1979, Chap. IV, §3, Prop. 14][Serre1979]), and `g` respects them at every index `v` with
`0 ≤ (v : ℝ)`, index `0` included (`LocalFieldReconstruction.map_proPFiltration_of_forall_pos`). -/
theorem map_proPGaloisGroupEquiv_upperRamificationGroup (v : RamificationIndexDomain)
    (hv : 0 ≤ (v : ℝ)) :
    (upperRamificationGroup E₀ K v).map (proPGaloisGroupEquiv g K hK :
        (K ≃ₐ[E₀] K) →* (proPCorrespondingField g K ≃ₐ[E₁] proPCorrespondingField g K)) =
      upperRamificationGroup E₁ (proPCorrespondingField g K) v := by
  rw [← map_proPRestrictNormalHom_proPFiltration hK v,
    ← map_proPRestrictNormalHom_proPFiltration (proPCorrespondingField_le_maximalPExtension g K) v,
    ← map_proPFiltration_of_forall_pos g h₀ h₁ hg v hv, Subgroup.map_map, Subgroup.map_map]
  exact congrArg (fun f ↦ Subgroup.map f _)
    (MonoidHom.ext fun x ↦ proPGaloisGroupEquiv_proPRestrictNormalHom g K hK x)

/-- For `K` inside `maximalPExtension E₀ p`, `p` the residue characteristic of `E₀` and of `E₁`, and
`g` respecting the filtrations at the positive indices, the upper ramification groups of
`proPCorrespondingField g K` over `E₁` and of `K` over `E₀` of every index `v` with `0 ≤ (v : ℝ)`
have the same order. -/
theorem natCard_upperRamificationGroup_proPCorrespondingField (v : RamificationIndexDomain)
    (hv : 0 ≤ (v : ℝ)) :
    Nat.card (upperRamificationGroup E₁ (proPCorrespondingField g K) v) =
      Nat.card (upperRamificationGroup E₀ K v) := by
  rw [← map_proPGaloisGroupEquiv_upperRamificationGroup g K hK h₀ h₁ hg v hv]
  exact Nat.card_congr ((upperRamificationGroup E₀ K v).equivMapOfInjective _
    (proPGaloisGroupEquiv g K hK).injective).toEquiv.symm

/-- For `K` inside `maximalPExtension E₀ p`, `p` the residue characteristic of `E₀` and of `E₁`, and
`g` respecting the filtrations at the positive indices, `K` over `E₀` and
`proPCorrespondingField g K` over `E₁` have the same Herbrand function, which the orders of the
upper ramification groups determine ([Serre 1979, Chap. IV, §3, p.74][Serre1979]). -/
theorem herbrand_eq_herbrand_proPCorrespondingField :
    herbrand E₀ K = herbrand E₁ (proPCorrespondingField g K) :=
  herbrand_eq_of_natCard_upperRamificationGroup_eq E₀ K E₁ (proPCorrespondingField g K)
    fun v hv ↦ (natCard_upperRamificationGroup_proPCorrespondingField g K hK h₀ h₁ hg v hv).symm

/-- For `K` inside `maximalPExtension E₀ p`, `p` the residue characteristic of `E₀` and of `E₁`, and
`g` respecting the filtrations at the positive indices, `K` over `E₀` and
`proPCorrespondingField g K` over `E₁` have the same inverse Herbrand function
([Serre 1979, Chap. IV, §3, p.74][Serre1979]). -/
theorem inverseHerbrand_eq_inverseHerbrand_proPCorrespondingField :
    inverseHerbrand E₀ K = inverseHerbrand E₁ (proPCorrespondingField g K) :=
  inverseHerbrand_eq_of_natCard_upperRamificationGroup_eq E₀ K E₁ (proPCorrespondingField g K)
    fun v hv ↦ (natCard_upperRamificationGroup_proPCorrespondingField g K hK h₀ h₁ hg v hv).symm

/-- For `K` inside `maximalPExtension E₀ p`, `p` the residue characteristic of `E₀` and of `E₁`, and
`g` respecting the filtrations at the positive indices, `proPCorrespondingField g K` over `E₁` has
the ramification index of `K` over `E₀`: both are the order of the upper ramification group of index
`0`, the inertia group. -/
theorem ramificationIndex_proPCorrespondingField :
    TauCeti.ramificationIndex E₁ (proPCorrespondingField g K) = TauCeti.ramificationIndex E₀ K := by
  rw [← natCard_lowerRamificationGroup_zero E₁ (proPCorrespondingField g K),
    ← natCard_lowerRamificationGroup_zero E₀ K, ← upperRamificationGroup_zero,
    ← upperRamificationGroup_zero]
  exact natCard_upperRamificationGroup_proPCorrespondingField g K hK h₀ h₁ hg _ le_rfl

/-- For `K` inside `maximalPExtension E₀ p`, `p` the residue characteristic of `E₀` and of `E₁`, and
`g` respecting the filtrations at the positive indices, `proPCorrespondingField g K` over `E₁` has
the inertia degree of `K` over `E₀`, as it has the same ramification index and degree. -/
theorem inertiaDegree_proPCorrespondingField :
    TauCeti.inertiaDegree E₁ (proPCorrespondingField g K) = TauCeti.inertiaDegree E₀ K := by
  have h := ramificationIndex_mul_inertiaDegree E₁ (proPCorrespondingField g K)
  rw [ramificationIndex_proPCorrespondingField g K hK h₀ h₁ hg,
    finrank_proPCorrespondingField g K hK, ← ramificationIndex_mul_inertiaDegree E₀ K] at h
  exact Nat.eq_of_mul_eq_mul_left (ramificationIndex_pos (K := E₀) (L := K)) h

/-- For `K` inside `maximalPExtension E₀ p`, `p` the residue characteristic of `E₀` and of `E₁`, and
`g` respecting the filtrations at the positive indices, `proPSubgroupEquiv g K hK` maps the
filtration of `ProPQuotient K p` at every positive index `w` onto that of
`ProPQuotient (proPCorrespondingField g K) p`. Through `proPIncl`, the first is the part in
`proPFixingSubgroup K p` of the filtration of `ProPQuotient E₀ p` at `herbrand E₀ K w`, and the
second the part in `proPFixingSubgroup (proPCorrespondingField g K) p` of that of
`ProPQuotient E₁ p` at `herbrand E₁ (proPCorrespondingField g K) w`, the same index; `g` maps the
one onto the other. This is the hypothesis `hg` of the theorem for maximal pro-`p` quotients in
`LocalFieldReconstruction.Main`, for `K` and `proPCorrespondingField g K`
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem map_proPSubgroupEquiv_proPFiltration (w : RamificationIndexDomain) (hw : 0 < (w : ℝ)) :
    (proPFiltration K p w).map (proPSubgroupEquiv g K hK :
        ProPQuotient K p →* ProPQuotient (proPCorrespondingField g K) p) =
      proPFiltration (proPCorrespondingField g K) p w := by
  have hK' := proPCorrespondingField_le_maximalPExtension g K
  apply Subgroup.map_injective (injective_proPIncl hK')
  have hcomp : (proPIncl (proPCorrespondingField g K) p).comp (proPSubgroupEquiv g K hK :
      ProPQuotient K p →* ProPQuotient (proPCorrespondingField g K) p) =
        (g : ProPQuotient E₀ p →* ProPQuotient E₁ p).comp (proPIncl K p) :=
    MonoidHom.ext (proPIncl_proPSubgroupEquiv g K hK)
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map, map_proPIncl_proPFiltration hK,
    map_proPIncl_proPFiltration hK', ← herbrand_eq_herbrand_proPCorrespondingField g K hK h₀ h₁ hg,
    ← hg _ (coe_herbrand_pos K hw)]
  exact (Subgroup.map_inf_eq _ _ (g : ProPQuotient E₀ p →* ProPQuotient E₁ p) g.injective).trans
    (congrArg (· ⊓ _) (map_proPFixingSubgroup_proPCorrespondingField g K))

/-- For `K` inside `maximalPExtension E₀ p`, `p` the residue characteristic of `E₀` and of `E₁`, and
`g` respecting the filtrations at the positive indices, `proPSubgroupEquiv g K hK` maps the image of
the inertia subgroup of `K` onto that of `proPCorrespondingField g K`: both are the filtration at
`1`, `p` being the residue characteristic of `K` and of `proPCorrespondingField g K` as well. -/
theorem map_proPSubgroupEquiv_proPInertiaSubgroup :
    (proPInertiaSubgroup K p).map (proPSubgroupEquiv g K hK :
        ProPQuotient K p →* ProPQuotient (proPCorrespondingField g K) p) =
      proPInertiaSubgroup (proPCorrespondingField g K) p := by
  have hK₀ : ringChar 𝓀[K] = p := (Algebra.ringChar_eq 𝓀[E₀] 𝓀[K]).symm.trans h₀
  have hK₁ : ringChar 𝓀[proPCorrespondingField g K] = p :=
    (Algebra.ringChar_eq 𝓀[E₁] 𝓀[proPCorrespondingField g K]).symm.trans h₁
  rw [← proPFiltration_eq_proPInertiaSubgroup K p hK₀ (v := ⟨1, by norm_num⟩) zero_le_one le_rfl,
    ← proPFiltration_eq_proPInertiaSubgroup _ p hK₁ (v := ⟨1, by norm_num⟩) zero_le_one le_rfl]
  exact map_proPSubgroupEquiv_proPFiltration g K hK h₀ h₁ hg ⟨1, by norm_num⟩ zero_lt_one

end Filtration

end LocalFieldReconstruction
