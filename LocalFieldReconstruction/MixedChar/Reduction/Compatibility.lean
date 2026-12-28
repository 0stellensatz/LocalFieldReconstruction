module

public import Mathlib
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
public import LocalFieldReconstruction.AbsoluteGaloisGroup.MaximalPExtension
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction
public import LocalFieldReconstruction.EqualChar.Reduction.Gluing
public import LocalFieldReconstruction.EqualChar.Reduction.MaximalPExtensionTransport

/-!
# Isomorphisms of algebraic closures compatible on maximal `p`-extensions

Let `K₀`, `K₁` be fields and `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁`.
For each finite Galois subextension `N` of `AlgebraicClosure K₀` over `K₀`, with `N'` the
subextension corresponding to it under `α` (`LocalFieldReconstruction.correspondingField`), the
theorem for maximal pro-`p` quotients in characteristic `0` yields an isomorphism
`Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁` mapping `N` onto `N'` that carries each `σ`
fixing `N` to `α σ` on the maximal `p`-extension of `N'`:
`LocalFieldReconstruction.MixedChar.IsPCompatible p α N N' Θ`. This file shows, as
`LocalFieldReconstruction.EqualChar.Reduction.Compatibility` does for Artin–Schreier extensions,
that this property determines `Θ` on `N`, that `Θ` then carries each `galoisAut τ` to
`galoisAut (α τ)` on `N`, and that the isomorphisms for `N ≤ M` agree on `N`, so that they glue
into one isomorphism of separable closures. This is the deduction of the theorem for absolute
Galois groups from the one for maximal pro-`p` quotients, which
[Abrashkin 2010, p.2][Abrashkin2010] calls easy and does not write out.

The maximal `p`-extension of `N'` is read inside `AlgebraicClosure K₁`, as
`LocalFieldReconstruction.MixedChar.pClosure p N'`: the elements fixed by the image of the pro-`p`
kernel of `N'`. It contains `N'`, grows with `N'`, and is preserved by every automorphism of
`AlgebraicClosure K₁` preserving `N'`.

Uniqueness, equivariance and compatibility all come from one rigidity statement,
`LocalFieldReconstruction.MixedChar.eq_of_isPCompatible_of_le`: for `N ≤ M`, an isomorphism `Θ₁`
compatible from `N` to `N'` and one `Θ₂` compatible from `M` to `M'`, both mapping `N` onto `N'`,
agree on `N`. The automorphism `ν` given by `Θ₁.symm` followed by `Θ₂` preserves `N'`, and both
compatibilities show that it commutes with every element of the fixing subgroup of `M'` on the
maximal `p`-extension of `N'`. Such a `ν` is the identity on `N'` when `N'` is a local field of
characteristic `0`, by the rigidity theorem
`LocalFieldReconstruction.MixedChar.eq_refl_of_forall_commute_maximalPExtension`; here this is a
hypothesis on `N'`, `LocalFieldReconstruction.MixedChar.IsPRigid p N'`.

## Main definitions

* `LocalFieldReconstruction.MixedChar.pClosure p N'`: the maximal `p`-extension of `N'`, inside
  `AlgebraicClosure K₁`.
* `LocalFieldReconstruction.MixedChar.IsPCompatible p α M N' Θ`: `Θ` carries each `σ` fixing `M`
  to `α σ` on `pClosure p N'`.
* `LocalFieldReconstruction.MixedChar.IsPRigid p N'`: an automorphism of `AlgebraicClosure K₁`
  preserving `N'` and commuting on `pClosure p N'` with an open subgroup of the absolute Galois
  group is the identity on `N'`.

## Main statements

* `LocalFieldReconstruction.MixedChar.subset_pClosure`,
  `LocalFieldReconstruction.MixedChar.pClosure_mono`,
  `LocalFieldReconstruction.MixedChar.apply_mem_pClosure_iff`: `N'` lies in `pClosure p N'`, which
  grows with `N'` and is preserved by the automorphisms preserving `N'`.
* `LocalFieldReconstruction.MixedChar.eq_of_isPCompatible_of_le`: the rigidity statement.
* `LocalFieldReconstruction.MixedChar.apply_galoisAut_of_isPCompatible`: equivariance.
* `LocalFieldReconstruction.MixedChar.mem_iff_of_isPCompatible_of_le`,
  `LocalFieldReconstruction.MixedChar.eq_of_isPCompatible_of_le_of_le`: compatibility.
* `LocalFieldReconstruction.MixedChar.exists_ringEquiv_eq_conjugate_of_forall_exists_isPCompatible`:
  the gluing, over all finite Galois subextensions.

## Implementation notes

* `LocalFieldReconstruction.MixedChar.pClosure p N'` is the set of `z` such that
  `(algebraicClosureEquiv N').symm z` is fixed by `proPKernel N' p`. It contains the image of
  `LocalFieldReconstruction.maximalPExtension N' p` under `algebraicClosureEquiv N'`
  (`LocalFieldReconstruction.MixedChar.algebraicClosureEquiv_mem_pClosure`), and is equal to it
  when `N'` is perfect, as in characteristic `0`; it is not asked to be separable, which nothing
  here needs.
* As in `LocalFieldReconstruction.EqualChar.Reduction.Compatibility`, rigidity enters only as a
  hypothesis on `N'`, and the rest is Galois theory, putting no valuation on `N'`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open IntermediateField

namespace LocalFieldReconstruction.MixedChar

/-! ## The maximal `p`-extension inside the ambient algebraic closure -/

section PClosure

variable {K : Type*} [Field K] (p : ℕ)

/-- The maximal `p`-extension of an intermediate field `N` of `AlgebraicClosure K`, read inside
`AlgebraicClosure K`: the elements `z` such that `(algebraicClosureEquiv N).symm z` is fixed by the
kernel `proPKernel N p` of the maximal pro-`p` quotient of `N`. -/
def pClosure (N : IntermediateField K (AlgebraicClosure K)) : Set (AlgebraicClosure K) :=
  {z | ∀ σ ∈ proPKernel N p,
    galoisAut σ ((algebraicClosureEquiv N).symm z) = (algebraicClosureEquiv N).symm z}

variable {p}

theorem mem_pClosure_iff {N : IntermediateField K (AlgebraicClosure K)}
    {z : AlgebraicClosure K} :
    z ∈ pClosure p N ↔ ∀ σ ∈ proPKernel N p,
      galoisAut σ ((algebraicClosureEquiv N).symm z) = (algebraicClosureEquiv N).symm z :=
  Iff.rfl

/-- `z` lies in `pClosure p N` exactly when it is fixed by the image of `proPKernel N p` under
`absoluteGaloisGroupIncl N`. -/
theorem mem_pClosure_iff_absoluteGaloisGroupIncl {N : IntermediateField K (AlgebraicClosure K)}
    {z : AlgebraicClosure K} :
    z ∈ pClosure p N ↔ ∀ σ ∈ proPKernel N p, galoisAut (absoluteGaloisGroupIncl N σ) z = z := by
  set j := algebraicClosureEquiv N
  refine forall₂_congr fun σ _ ↦ ?_
  rw [galoisAut_absoluteGaloisGroupIncl_apply]
  constructor
  · intro h
    rw [h, AlgEquiv.apply_symm_apply]
  · intro h
    calc galoisAut σ (j.symm z) = j.symm (j (galoisAut σ (j.symm z))) :=
          (j.symm_apply_apply _).symm
      _ = j.symm z := by rw [h]

/-- The image under `algebraicClosureEquiv N` of `maximalPExtension N p` lies in `pClosure p N`. -/
theorem algebraicClosureEquiv_mem_pClosure {N : IntermediateField K (AlgebraicClosure K)}
    {x : AlgebraicClosure N} (hx : x ∈ maximalPExtension N p) :
    algebraicClosureEquiv N x ∈ pClosure p N := by
  intro σ hσ
  rw [AlgEquiv.symm_apply_apply]
  exact (mem_maximalPExtension_iff.mp hx).2 σ hσ

/-- `N` lies in `pClosure p N`. -/
theorem subset_pClosure (N : IntermediateField K (AlgebraicClosure K)) :
    (N : Set (AlgebraicClosure K)) ⊆ pClosure p N := by
  intro z hz
  rw [mem_pClosure_iff_absoluteGaloisGroupIncl]
  intro σ _
  exact (mem_fixingSubgroup_iff _ _).mp (absoluteGaloisGroupIncl_mem_fixingSubgroup N σ) z hz

/-- `pClosure p N` grows with `N`: the pro-`p` kernel of `M ≥ N` maps into that of `N`, under the
embedding of the absolute Galois group of `M` into that of `N` given by the fixing subgroups. -/
theorem pClosure_mono {N M : IntermediateField K (AlgebraicClosure K)} (h : N ≤ M) :
    pClosure p N ⊆ pClosure p M := by
  intro z hz
  rw [mem_pClosure_iff_absoluteGaloisGroupIncl] at hz ⊢
  intro τ hτ
  -- the embedding of the absolute Galois group of `M` into that of `N`
  let φ : Field.absoluteGaloisGroup M →* Field.absoluteGaloisGroup N :=
    ((absoluteGaloisGroupInclEquiv N).symm : N.fixingSubgroup →* Field.absoluteGaloisGroup N).comp
      ((Subgroup.inclusion (fixingSubgroup_le h)).comp
        (absoluteGaloisGroupInclEquiv M : Field.absoluteGaloisGroup M →* M.fixingSubgroup))
  have hφ : Continuous φ := (absoluteGaloisGroupInclEquiv N).symm.continuous.comp
    ((continuous_subtypeVal.comp (absoluteGaloisGroupInclEquiv M).continuous).subtype_mk _)
  have hφτ : absoluteGaloisGroupIncl N (φ τ) = absoluteGaloisGroupIncl M τ := by
    rw [← coe_absoluteGaloisGroupInclEquiv_apply, ← coe_absoluteGaloisGroupInclEquiv_apply]
    change ((absoluteGaloisGroupInclEquiv N ((absoluteGaloisGroupInclEquiv N).symm
      (Subgroup.inclusion (fixingSubgroup_le h) (absoluteGaloisGroupInclEquiv M τ))) :
        N.fixingSubgroup) : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hmem : φ τ ∈ proPKernel N p := by
    rw [proPKernel_eq_tauCeti] at hτ ⊢
    exact TauCeti.map_proPKernel_le φ hφ ⟨τ, hτ, rfl⟩
  rw [← hφτ]
  exact hz _ hmem

/-- A ring automorphism `ν` of `AlgebraicClosure K` preserving `N` maps `pClosure p N` into
itself: read in `AlgebraicClosure N`, it extends an automorphism of `N`, and conjugation by it
preserves the pro-`p` kernel (`LocalFieldReconstruction.conjugate_mem_proPKernel_iff`). -/
theorem apply_mem_pClosure_of_mem {N : IntermediateField K (AlgebraicClosure K)}
    {ν : AlgebraicClosure K ≃+* AlgebraicClosure K} (hν : ∀ x, x ∈ N ↔ ν x ∈ N)
    {z : AlgebraicClosure K} (hz : z ∈ pClosure p N) : ν z ∈ pClosure p N := by
  set j := algebraicClosureEquiv N
  let ε : N ≃+* N := ν.restrict N N hν
  let ν' : AlgebraicClosure N ≃+* AlgebraicClosure N :=
    (j.toRingEquiv.trans ν).trans j.symm.toRingEquiv
  have hν' : ∀ a : N, ν' (algebraMap N _ a) = algebraMap N _ (ε a) := by
    intro a
    change j.symm (ν (j (algebraMap N _ a))) = _
    rw [AlgEquiv.commutes, ← AlgEquiv.commutes j.symm]
    rfl
  intro σ hσ
  have hjν : j.symm (ν z) = ν' (j.symm z) := by
    change _ = j.symm (ν (j (j.symm z)))
    rw [AlgEquiv.apply_symm_apply]
  rw [hjν]
  have h := hz _ ((conjugate_mem_proPKernel_iff (symm_apply_algebraMap hν')).mpr hσ)
  rw [galoisAut_conjugate_apply, RingEquiv.symm_symm, RingEquiv.symm_apply_eq] at h
  exact h

/-- A ring automorphism `ν` of `AlgebraicClosure K` preserving `N` preserves `pClosure p N`: read
in `AlgebraicClosure N`, it extends an automorphism of `N`, and conjugation by it preserves the
pro-`p` kernel (`LocalFieldReconstruction.conjugate_mem_proPKernel_iff`). -/
theorem apply_mem_pClosure_iff {N : IntermediateField K (AlgebraicClosure K)}
    {ν : AlgebraicClosure K ≃+* AlgebraicClosure K} (hν : ∀ x, x ∈ N ↔ ν x ∈ N)
    {z : AlgebraicClosure K} : ν z ∈ pClosure p N ↔ z ∈ pClosure p N := by
  have hν' : ∀ x, x ∈ N ↔ ν.symm x ∈ N := fun x ↦ by
    rw [hν (ν.symm x), RingEquiv.apply_symm_apply]
  refine ⟨fun h ↦ ?_, apply_mem_pClosure_of_mem hν⟩
  have := apply_mem_pClosure_of_mem hν' h
  rwa [RingEquiv.symm_apply_apply] at this

end PClosure

/-! ## Compatibility -/

section Compatibility

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁]

/-- `Θ` is compatible with `α` from `M` to `N'` on maximal `p`-extensions: for every `σ` fixing `M`
and every `z` in the maximal `p`-extension `pClosure p N'` of `N'`, the conjugate of `σ` by `Θ`
agrees with `α σ` at `z`. The isomorphisms that the theorem for maximal pro-`p` quotients yields
have this property for `N' = correspondingField α M`. -/
def IsPCompatible (p : ℕ) (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (M : IntermediateField K₀ (AlgebraicClosure K₀))
    (N' : IntermediateField K₁ (AlgebraicClosure K₁))
    (Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁) : Prop :=
  ∀ σ : Field.absoluteGaloisGroup K₀, σ ∈ M.fixingSubgroup →
    ∀ z ∈ pClosure p N', Θ (galoisAut σ (Θ.symm z)) = galoisAut (α σ) z

/-- Rigidity of `N'` on its maximal `p`-extension: a ring automorphism `ν` of
`AlgebraicClosure K₁` preserving `N'` and commuting on `pClosure p N'` with every element of an open
subgroup `U` of the absolute Galois group is the identity on `N'`. It holds for a local field `N'`
of characteristic `0` and residue characteristic `p`
(`LocalFieldReconstruction.MixedChar.eq_refl_of_forall_commute_maximalPExtension`). -/
def IsPRigid (p : ℕ) (N' : IntermediateField K₁ (AlgebraicClosure K₁)) : Prop :=
  ∀ ν : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₁, (∀ x, x ∈ N' ↔ ν x ∈ N') →
    ∀ U : Subgroup (Field.absoluteGaloisGroup K₁), IsOpen (U : Set (Field.absoluteGaloisGroup K₁)) →
      (∀ σ ∈ U, ∀ z ∈ pClosure p N', ν (galoisAut σ z) = galoisAut σ (ν z)) →
        ∀ x ∈ N', ν x = x

variable (p : ℕ) (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)

/-- The rigidity statement: for `N ≤ M` and `N' ≤ M'`, an isomorphism `Θ₁` of algebraic closures
compatible with `α` from `N` to `N'` and an isomorphism `Θ₂` compatible from `M` to `M'`, both
mapping `N` onto `N'`, agree on `N`, provided that `α` maps the fixing subgroup of `M` onto that of
`M'`, finite over `K₁`, and that `N'` is rigid on its maximal `p`-extension. -/
theorem eq_of_isPCompatible_of_le {N M : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' M' : IntermediateField K₁ (AlgebraicClosure K₁)} [FiniteDimensional K₁ M'] (hNM : N ≤ M)
    (hNM' : N' ≤ M')
    (hfix : M.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = M'.fixingSubgroup)
    (hrig : IsPRigid p N') {Θ₁ Θ₂ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (h₁ : ∀ x, x ∈ N ↔ Θ₁ x ∈ N') (h₂ : ∀ x, x ∈ N ↔ Θ₂ x ∈ N')
    (hΘ₁ : IsPCompatible p α N N' Θ₁) (hΘ₂ : IsPCompatible p α M M' Θ₂) :
    ∀ x ∈ N, Θ₁ x = Θ₂ x := by
  -- step 1: `Θ₁.symm` followed by `Θ₂` preserves `N'`
  let ν : AlgebraicClosure K₁ ≃+* AlgebraicClosure K₁ := Θ₁.symm.trans Θ₂
  have hν_apply (y : AlgebraicClosure K₁) : ν y = Θ₂ (Θ₁.symm y) := rfl
  have hν : ∀ y, y ∈ N' ↔ ν y ∈ N' := by
    intro y
    rw [hν_apply, ← h₂, h₁, RingEquiv.apply_symm_apply]
  -- step 2: both compatibilities make it commute with the fixing subgroup of `M'` on the maximal
  -- `p`-extension of `N'`
  have hcomm : ∀ τ ∈ M'.fixingSubgroup, ∀ z ∈ pClosure p N',
      ν (galoisAut τ z) = galoisAut τ (ν z) := by
    intro τ hτ z hz
    obtain ⟨σ, hσ, rfl⟩ := hfix.ge hτ
    have hνz : ν z ∈ pClosure p M' := pClosure_mono hNM' ((apply_mem_pClosure_iff hν).mpr hz)
    have e₁ := hΘ₁ σ (fixingSubgroup_le hNM hσ) z hz
    have e₂ := hΘ₂ σ hσ (ν z) hνz
    rw [hν_apply, RingEquiv.symm_apply_apply] at e₂
    change ν (galoisAut (α σ) z) = galoisAut (α σ) (ν z)
    rw [hν_apply (galoisAut _ z), hν_apply z, ← e₂, ← e₁, RingEquiv.symm_apply_apply]
  -- step 3: rigidity
  intro x hx
  have h := hrig ν hν _ (IntermediateField.fixingSubgroup_isOpen M') hcomm (Θ₁ x) ((h₁ x).mp hx)
  rw [hν_apply, RingEquiv.symm_apply_apply] at h
  exact h.symm

/-- **Equivariance**: an isomorphism `Θ` of algebraic closures that maps `N` onto `N'` and is
compatible with `α` from `N` to `N'` carries `galoisAut τ` to `galoisAut (α τ)` on `N`, for every
`τ`, when `N` is normal, `N'` finite and normal, `α` maps the fixing subgroup of `N` onto that of
`N'`, and `N'` is rigid on its maximal `p`-extension. The conjugate of `Θ` by `τ` and `α τ` again
maps `N` onto `N'` and is compatible from `N` to `N'`, so agrees with `Θ` on `N`. -/
theorem apply_galoisAut_of_isPCompatible {N : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' : IntermediateField K₁ (AlgebraicClosure K₁)} [Normal K₀ N] [FiniteDimensional K₁ N']
    [Normal K₁ N']
    (hfix : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hrig : IsPRigid p N') {Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hΘN : ∀ x, x ∈ N ↔ Θ x ∈ N') (hΘ : IsPCompatible p α N N' Θ)
    (τ : Field.absoluteGaloisGroup K₀) {x : AlgebraicClosure K₀} (hx : x ∈ N) :
    Θ (galoisAut τ x) = galoisAut (α τ) (Θ x) := by
  -- the conjugate of `Θ` by `τ` and `α τ`
  let Θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    ((galoisAut τ).symm.toRingEquiv.trans Θ).trans (galoisAut (α τ)).toRingEquiv
  have hΘ'_apply (u : AlgebraicClosure K₀) :
      Θ' u = galoisAut (α τ) (Θ ((galoisAut τ).symm u)) :=
    rfl
  have hΘ'_symm_apply (z : AlgebraicClosure K₁) :
      Θ'.symm z = galoisAut τ (Θ.symm ((galoisAut (α τ)).symm z)) :=
    rfl
  have hΘ'N : ∀ u, u ∈ N ↔ Θ' u ∈ N' := by
    intro u
    rw [hΘ'_apply, apply_mem_iff_of_normal, ← hΘN, apply_mem_iff_of_normal]
  have hΘ' : IsPCompatible p α N N' Θ' := by
    intro σ hσ z hz
    have hnormal : N.fixingSubgroup.Normal := N.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
    have hσ' : τ⁻¹ * σ * τ ∈ N.fixingSubgroup := hnormal.conj_mem' σ hσ τ
    have hz' : (galoisAut (α τ)).symm z ∈ pClosure p N' := by
      have hν : ∀ y, y ∈ N' ↔ (galoisAut (α τ)).symm.toRingEquiv y ∈ N' :=
        fun y ↦ (apply_mem_iff_of_normal (galoisAut (α τ)).symm).symm
      exact (apply_mem_pClosure_iff hν).mpr hz
    have h := hΘ _ hσ' _ hz'
    rw [map_mul, map_mul, map_inv] at h
    change Θ ((galoisAut τ).symm (galoisAut σ (galoisAut τ
      (Θ.symm ((galoisAut (α τ)).symm z))))) = (galoisAut (α τ)).symm (galoisAut (α σ)
        (galoisAut (α τ) ((galoisAut (α τ)).symm z))) at h
    rw [AlgEquiv.apply_symm_apply] at h
    rw [hΘ'_symm_apply, hΘ'_apply, h, AlgEquiv.apply_symm_apply]
  have h := eq_of_isPCompatible_of_le p α le_rfl le_rfl hfix hrig hΘ'N hΘN hΘ' hΘ
    (galoisAut τ x) ((apply_mem_iff_of_normal _).mpr hx)
  rw [hΘ'_apply, AlgEquiv.symm_apply_apply] at h
  exact h.symm

/-- **Compatibility**, first half: for `N ≤ M` and `N' ≤ M'`, an isomorphism `Θ` of algebraic
closures that maps `M` onto `M'` and is compatible with `α` from `M` to `M'` maps `N` onto `N'`,
when `α` maps the fixing subgroups of `N` and `M` onto those of `N'` and `M'`, `M` and `M'` are
finite Galois, and `M'` is rigid on its maximal `p`-extension. -/
theorem mem_iff_of_isPCompatible_of_le {N M : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' M' : IntermediateField K₁ (AlgebraicClosure K₁)} [IsGalois K₀ M]
    [FiniteDimensional K₁ M'] [IsGalois K₁ M'] (hNM : N ≤ M) (hNM' : N' ≤ M')
    (hfixN : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hfixM : M.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = M'.fixingSubgroup)
    (hrigM : IsPRigid p M') {Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hΘM : ∀ x, x ∈ M ↔ Θ x ∈ M') (hΘ : IsPCompatible p α M M' Θ) :
    ∀ x, x ∈ N ↔ Θ x ∈ N' := by
  have hN : N ≤ separableClosure K₀ _ := hNM.trans (le_separableClosure K₀ _ M)
  have hN' : N' ≤ separableClosure K₁ _ := hNM'.trans (le_separableClosure K₁ _ M')
  intro x
  constructor
  · intro hx
    refine mem_of_forall_fixingSubgroup_apply_eq hN'
      (le_separableClosure K₁ _ M' ((hΘM x).mp (hNM hx))) fun ρ hρ ↦ ?_
    obtain ⟨τ, hτ, rfl⟩ := hfixN.ge hρ
    have hτx : galoisAut τ x = x := (mem_fixingSubgroup_iff _ _).mp hτ x hx
    have h := apply_galoisAut_of_isPCompatible p α hfixM hrigM hΘM hΘ τ (hNM hx)
    rw [hτx] at h
    exact h.symm
  · intro hx
    have hxM : x ∈ M := (hΘM x).mpr (hNM' hx)
    refine mem_of_forall_fixingSubgroup_apply_eq hN (le_separableClosure K₀ _ M hxM)
      fun τ hτ ↦ Θ.injective ?_
    have hατ : α τ ∈ N'.fixingSubgroup := hfixN.le ⟨τ, hτ, rfl⟩
    change Θ (galoisAut τ x) = Θ x
    rw [apply_galoisAut_of_isPCompatible p α hfixM hrigM hΘM hΘ τ hxM]
    exact (mem_fixingSubgroup_iff _ _).mp hατ _ hx

/-- **Compatibility**: for `N ≤ M` and `N' ≤ M'`, an isomorphism `ΘM` of algebraic closures that
maps `M` onto `M'` and is compatible with `α` from `M` to `M'` agrees on `N` with an isomorphism
`ΘN` that maps `N` onto `N'` and is compatible from `N` to `N'`, under the hypotheses of
`LocalFieldReconstruction.MixedChar.mem_iff_of_isPCompatible_of_le` and rigidity of `N'`. -/
theorem eq_of_isPCompatible_of_le_of_le {N M : IntermediateField K₀ (AlgebraicClosure K₀)}
    {N' M' : IntermediateField K₁ (AlgebraicClosure K₁)} [IsGalois K₀ M]
    [FiniteDimensional K₁ M'] [IsGalois K₁ M'] (hNM : N ≤ M) (hNM' : N' ≤ M')
    (hfixN : N.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = N'.fixingSubgroup)
    (hfixM : M.fixingSubgroup.map
      (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) = M'.fixingSubgroup)
    (hrigN : IsPRigid p N') (hrigM : IsPRigid p M')
    {ΘN ΘM : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁} (hΘNN : ∀ x, x ∈ N ↔ ΘN x ∈ N')
    (hΘN : IsPCompatible p α N N' ΘN) (hΘMM : ∀ x, x ∈ M ↔ ΘM x ∈ M')
    (hΘM : IsPCompatible p α M M' ΘM) : ∀ x ∈ N, ΘM x = ΘN x := by
  have h := eq_of_isPCompatible_of_le p α hNM hNM' hfixM hrigN hΘNN
    (mem_iff_of_isPCompatible_of_le p α hNM hNM' hfixN hfixM hrigM hΘMM hΘM) hΘN hΘM
  exact fun x hx ↦ (h x hx).symm

end Compatibility

/-! ## Gluing -/

/-- `α` is conjugation by an isomorphism of algebraic closures extending one of `K₀` onto `K₁`
when, for each finite Galois subextension `N` of `AlgebraicClosure K₀`, `correspondingField α N` is
rigid on its maximal `p`-extension and some isomorphism of algebraic closures mapping `N` onto
`correspondingField α N` is compatible with `α` from `N` to `correspondingField α N`. By
compatibility (`LocalFieldReconstruction.MixedChar.eq_of_isPCompatible_of_le_of_le`) the
isomorphisms glue into one of the separable closures, `LocalFieldReconstruction.gluedEquiv`, which
carries `galoisAut σ` to `galoisAut (α σ)` by equivariance
(`LocalFieldReconstruction.MixedChar.apply_galoisAut_of_isPCompatible`), so
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_separableClosure` applies
([Abrashkin 2010, §7.4][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_forall_exists_isPCompatible
    {K₀ K₁ : Type*} [Field K₀] [Field K₁] (p : ℕ)
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hrig : ∀ (N : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ N]
      [IsGalois K₀ N], IsPRigid p (correspondingField α N))
    (hΘ : ∀ (N : IntermediateField K₀ (AlgebraicClosure K₀)) [FiniteDimensional K₀ N]
      [IsGalois K₀ N], ∃ Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
        (∀ x, x ∈ N ↔ Θ x ∈ correspondingField α N) ∧
          IsPCompatible p α N (correspondingField α N) Θ) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ := by
  -- step 1: the family of finite Galois subextensions, directed and covering both separable
  -- closures
  set 𝓕 := {N : IntermediateField K₀ (AlgebraicClosure K₀) |
    FiniteDimensional K₀ N ∧ IsGalois K₀ N ∧ (0 : AlgebraicClosure K₀) ∈ N}
  have hρ : (0 : AlgebraicClosure K₀) ∈ separableClosure K₀ (AlgebraicClosure K₀) := zero_mem _
  have hgal : ∀ N ∈ 𝓕, IsGalois K₀ N := fun _ hN ↦ hN.2.1
  have hdir : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, ∃ L ∈ 𝓕, N ≤ L ∧ M ≤ L :=
    directedOn_setOf_finiteDimensional_isGalois_mem 0
  have hcov : ∀ x ∈ separableClosure K₀ (AlgebraicClosure K₀), ∃ N ∈ 𝓕, x ∈ N :=
    fun _ hx ↦ exists_mem_setOf_finiteDimensional_isGalois_mem hρ hx
  have hcov' : ∀ y ∈ separableClosure K₁ (AlgebraicClosure K₁), ∃ N ∈ 𝓕,
      y ∈ correspondingField α N :=
    fun _ hy ↦ exists_mem_setOf_finiteDimensional_isGalois_mem_correspondingField α hρ hy
  -- step 2: one isomorphism `Θ N` for each `N`, as `hΘ` provides for the members of `𝓕`
  obtain ⟨N₀, hN₀, -⟩ := hcov 0 (zero_mem _)
  have hΘ' : ∀ N, ∃ Θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁, N ∈ 𝓕 →
      (∀ x, x ∈ N ↔ Θ x ∈ correspondingField α N) ∧
        IsPCompatible p α N (correspondingField α N) Θ := by
    intro N
    by_cases hN : N ∈ 𝓕
    · have := hN.1
      have := hN.2.1
      obtain ⟨Θ, h⟩ := hΘ N
      exact ⟨Θ, fun _ ↦ h⟩
    · have := hN₀.1
      have := hN₀.2.1
      exact ⟨(hΘ N₀).choose, fun h ↦ absurd h hN⟩
  choose Θ hΘN using hΘ'
  -- step 3: the isomorphisms for `N ≤ M` agree on `N`
  have hcompat : ∀ N ∈ 𝓕, ∀ M ∈ 𝓕, N ≤ M → ∀ x ∈ N, Θ M x = Θ N x := by
    intro N hN M hM hNM
    have := hN.1
    have := hN.2.1
    have := hM.1
    have := hM.2.1
    exact eq_of_isPCompatible_of_le_of_le p α hNM (correspondingField_mono α hNM)
      (fixingSubgroup_correspondingField α N).symm (fixingSubgroup_correspondingField α M).symm
      (hrig N) (hrig M) (hΘN N hN).1 (hΘN N hN).2 (hΘN M hM).1 (hΘN M hM).2
  -- step 4: each `Θ N` carries `galoisAut τ` to `galoisAut (α τ)` on `N`
  have hequiv : ∀ N ∈ 𝓕, ∀ τ : Field.absoluteGaloisGroup K₀, ∀ x ∈ N,
      Θ N (galoisAut τ x) = galoisAut (α τ) (Θ N x) := by
    intro N hN τ x hx
    have := hN.1
    have := hN.2.1
    exact apply_galoisAut_of_isPCompatible p α (fixingSubgroup_correspondingField α N).symm
      (hrig N) (hΘN N hN).1 (hΘN N hN).2 τ hx
  -- step 5: glue, and extend to the algebraic closures
  have hmem : ∀ N ∈ 𝓕, ∀ x, x ∈ N ↔ Θ N x ∈ correspondingField α N := fun N hN ↦ (hΘN N hN).1
  exact exists_ringEquiv_eq_conjugate_of_separableClosure α
    (gluedEquiv α hdir hcompat hgal hcov hcov' hmem)
    (galoisAut_gluedEquiv_apply α hdir hcompat hgal hcov hcov' hmem hequiv)

end LocalFieldReconstruction.MixedChar
