module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import LocalFieldReconstruction.LocalField.FieldIsomorphism
public import LocalFieldReconstruction.EqualChar.Solvable.Correspondence

/-!
# Gluing equivariant isomorphisms of finite Galois extensions by compactness

Let `E` be a nonarchimedean local field, `α` a topological automorphism of the solvable quotient
`SolvableQuotient E n` of its absolute Galois group, and `k ≤ n`. Suppose that every finite Galois
extension `N` of `E` in `AlgebraicClosure E` fixed by `closedDerived E k` has a ring isomorphism `μ`
onto its corresponding field `solvableCorrespondingField α N` that is equivariant with respect to
`α`: whenever `α` maps the image of `σ` to that of `τ`, `μ` carries the action of `σ` on `N` to that
of `τ`. This file shows that there are then an automorphism `f` of `E` and an extension `θ` of `f`
to `AlgebraicClosure E` such that, whenever `α` maps the image of `σ` to that of `τ`, the conjugate
of `σ` by `θ` and `τ` have the same image in `SolvableQuotient E k`. No assumption on the
characteristic of `E` is made.

The isomorphisms `μ` are not unique, so the ones given for `N` and for a larger `M` need not be
compatible; a compatible choice is found by compactness. Each `μ` maps `E` onto itself, as the field
corresponding to `E` is `E`, so it restricts to an automorphism of `E`; an automorphism of a local
field preserves its valuation, so `μ` preserves the spectral norm of `AlgebraicClosure E`. Consider
pairs `(Φ, Ψ)` of maps of `AlgebraicClosure E` to itself, with the product topology. For each `N`,
the pairs for which `Φ` restricts on `N` to a norm-preserving, additive, multiplicative and
equivariant map into `solvableCorrespondingField α N`, with inverse `Ψ`, form a closed set `C N`;
all of them lie in a product of balls of finite extensions of `E`, which is compact as `E` is
locally compact. Finitely many `N` lie in a single `M` of the family, and the isomorphism given for
`M`, extended by zero, lies in each of their `C N`: it maps `N` into
`solvableCorrespondingField α N` by equivariance. So all the `C N` meet, and a pair in their
intersection glues to an automorphism `F` of `solvableSeparableField E k`, the union of the `N`.
This `F` maps `E` onto itself, and its extension `θ` to `AlgebraicClosure E` conjugates `σ` to an
automorphism acting as `τ` on `solvableSeparableField E k`, whose fixing subgroup is
`closedDerived E k`.

## Main definitions

* `LocalFieldReconstruction.solvableSeparableField E k`: the elements of the separable closure of
  `E` fixed by `closedDerived E k`.
* `LocalFieldReconstruction.extendByZero`: a map from an intermediate field, extended by zero to
  `AlgebraicClosure E`.

## Main statements

* `LocalFieldReconstruction.valuation_ringEquiv_apply`: a ring automorphism of a nonarchimedean
  local field preserves its valuation.
* `LocalFieldReconstruction.norm_ringHom_apply`: a ring homomorphism from a subextension of
  `AlgebraicClosure E` that restricts to an automorphism of `E` preserves the spectral norm.
* `LocalFieldReconstruction.isCompact_setOf_mem_norm_le`: the balls of a finite extension of `E` are
  compact.
* `LocalFieldReconstruction.exists_forall_glued`: the compactness step, giving maps that restrict to
  equivariant isomorphisms on every `N` at once.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_exists_equivariant`: the main
  result.

## Implementation notes

* The norm on `AlgebraicClosure E` is
  `TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)`, the spectral norm for the
  normalized absolute value of `E`. It is not an instance, so statements and proofs install it
  locally.
* The condition `Ψ (Φ x) = x` is not closed in the product topology, as it evaluates `Ψ` at a
  varying point. It is replaced by `‖Ψ z - x‖ ≤ ‖z - Φ x‖` for all `z` in
  `solvableCorrespondingField α N`, which evaluates `Ψ` and `Φ` at fixed points only and gives back
  `Ψ (Φ x) = x` at `z = Φ x`; a norm-preserving isomorphism meets it with equality. The condition
  `Φ (Ψ y) = y` is treated the same way.
* The compact set bounds `Φ x` by a ball in the corresponding field of one chosen member of the
  family containing `x`, and similarly for `Ψ`; outside `solvableSeparableField E k` the chosen
  member is `⊥`.
-/

@[expose] public section

open IntermediateField ValuativeRel

namespace LocalFieldReconstruction

/-! ## Automorphisms of a local field preserve its valuation -/

section Automorphism

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- A ring automorphism `f` of a nonarchimedean local field preserves the valuation. It preserves
the valuative relation (`LocalFieldReconstruction.vle_map_iff`), so it maps an element `y` of the
largest valuation below `1` to one of valuation at most that of `y`, and so does `f.symm`; hence `f`
preserves the valuation of `y`, and every valuation is an integer power of that of `y`. -/
theorem valuation_ringEquiv_apply (f : E ≃+* E) (a : E) : valuation E (f a) = valuation E a := by
  have hf : ∀ x y : E, valuation E (f x) ≤ valuation E (f y) ↔ valuation E x ≤ valuation E y :=
    fun x y ↦ by
      rw [← (valuation E).vle_iff_le, ← (valuation E).vle_iff_le]
      exact vle_map_iff f x y
  have h1 : ∀ x : E, valuation E (f x) < 1 ↔ valuation E x < 1 := fun x ↦ by
    simpa only [map_one, not_le] using (hf 1 x).not
  obtain ⟨y, hy⟩ := valuation_surjective (uniformizer E)
  have hy1 : valuation E y < 1 := hy ▸ uniformizer_lt_one
  have hfy : valuation E (f y) = valuation E y := by
    refine le_antisymm ?_ ?_
    · rw [hy]
      exact le_uniformizer_iff.mpr ((h1 y).mpr hy1)
    · have h' : valuation E (f.symm y) ≤ valuation E y := by
        rw [hy]
        exact le_uniformizer_iff.mpr ((h1 (f.symm y)).mp (by rwa [f.apply_symm_apply]))
      have := (hf (f.symm y) y).mpr h'
      rwa [f.apply_symm_apply] at this
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨m, hm⟩ : ∃ m : ℤ, valuation E a = valuation E (y ^ m) :=
    ⟨_, by simpa [map_zpow₀, hy] using TauCeti.valuation_eq_uniformizer_zpow (Units.mk0 a ha)⟩
  have hfa : valuation E (f a) = valuation E (f (y ^ m)) :=
    le_antisymm ((hf _ _).mpr hm.le) ((hf _ _).mpr hm.ge)
  rw [hfa, map_zpow₀, map_zpow₀, hfy, ← map_zpow₀, ← hm]

/-- A ring automorphism of a nonarchimedean local field preserves its normalized absolute value. -/
theorem normalizedAbsoluteValue_ringEquiv_apply (f : E ≃+* E) (a : E) :
    TauCeti.normalizedAbsoluteValue E (f a) = TauCeti.normalizedAbsoluteValue E a :=
  le_antisymm
    ((TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff _ _).mpr
      (valuation_ringEquiv_apply f a).le)
    ((TauCeti.normalizedAbsoluteValue_le_normalizedAbsoluteValue_iff _ _).mpr
      (valuation_ringEquiv_apply f a).ge)

end Automorphism

/-! ## Equivariant maps and the correspondence -/

section Equivariant

variable {E : Type*} [Field E]

/-- An automorphism of `AlgebraicClosure E` over `E` maps a normal intermediate field `N` into
itself. -/
theorem galoisAut_apply_mem {N : IntermediateField E (AlgebraicClosure E)} [Normal E N]
    (σ : Field.absoluteGaloisGroup E) {x : AlgebraicClosure E} (hx : x ∈ N) :
    galoisAut σ x ∈ N :=
  normal_iff_forall_map_le'.mp ‹_› (galoisAut σ) ((mem_map _).mpr ⟨x, hx, rfl⟩)

/-- A ring isomorphism `μ` of intermediate fields `M`, `M'` of `AlgebraicClosure E` over `E` mapping
`E` into `E`, as does `μ.symm`, restricts to an automorphism `f` of `E`. -/
theorem exists_ringEquiv_algebraMap {M M' : IntermediateField E (AlgebraicClosure E)}
    (μ : M ≃+* M')
    (h₁ : ∀ a : E, (μ (algebraMap E M a) : AlgebraicClosure E) ∈
      (⊥ : IntermediateField E (AlgebraicClosure E)))
    (h₂ : ∀ a : E, (μ.symm (algebraMap E M' a) : AlgebraicClosure E) ∈
      (⊥ : IntermediateField E (AlgebraicClosure E))) :
    ∃ f : E ≃+* E, ∀ a : E,
      (μ (algebraMap E M a) : AlgebraicClosure E) = algebraMap E (AlgebraicClosure E) (f a) := by
  choose g hg using fun a ↦ mem_bot.mp (h₁ a)
  choose g' hg' using fun a ↦ mem_bot.mp (h₂ a)
  have hg₀ (a : E) : μ (algebraMap E M a) = algebraMap E M' (g a) := Subtype.ext (hg a).symm
  have hg₀' (a : E) : μ.symm (algebraMap E M' a) = algebraMap E M (g' a) :=
    Subtype.ext (hg' a).symm
  let f : E ≃+* E :=
    { toFun := g
      invFun := g'
      left_inv := fun a ↦ (algebraMap E M).injective
        (by rw [← hg₀', ← hg₀, μ.symm_apply_apply])
      right_inv := fun b ↦ (algebraMap E M').injective
        (by rw [← hg₀, ← hg₀', μ.apply_symm_apply])
      map_mul' := fun a b ↦ (algebraMap E M').injective
        (by rw [map_mul, ← hg₀, ← hg₀, ← hg₀, map_mul, map_mul])
      map_add' := fun a b ↦ (algebraMap E M').injective
        (by rw [map_add, ← hg₀, ← hg₀, ← hg₀, map_add, map_add]) }
  exact ⟨f, fun a ↦ (hg a).symm⟩

open Classical in
/-- The map `AlgebraicClosure E → AlgebraicClosure E` that is `φ` on `M` and `0` off `M`. -/
noncomputable def extendByZero {M : IntermediateField E (AlgebraicClosure E)}
    (φ : M → AlgebraicClosure E) (x : AlgebraicClosure E) : AlgebraicClosure E :=
  if hx : x ∈ M then φ ⟨x, hx⟩ else 0

/-- On `M`, `LocalFieldReconstruction.extendByZero φ` is `φ`. -/
theorem extendByZero_of_mem {M : IntermediateField E (AlgebraicClosure E)}
    (φ : M → AlgebraicClosure E) {x : AlgebraicClosure E} (hx : x ∈ M) :
    extendByZero φ x = φ ⟨x, hx⟩ := by
  simp only [extendByZero, hx, ↓reduceDIte]

/-- Off `M`, `LocalFieldReconstruction.extendByZero φ` is `0`. -/
theorem extendByZero_of_notMem {M : IntermediateField E (AlgebraicClosure E)}
    (φ : M → AlgebraicClosure E) {x : AlgebraicClosure E} (hx : x ∉ M) :
    extendByZero φ x = 0 := by
  simp only [extendByZero, hx, ↓reduceDIte]

variable {n : ℕ} (α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n)

/-- A map `φ` from an intermediate field `M` into the separable closure, equivariant with respect to
`α` (whenever `α` maps the image of `σ` to that of `τ`, `φ` carries `σ` to `τ`), maps the elements
of `M` lying in `N` into `solvableCorrespondingField α N`: such an element is fixed by every `σ`
fixing `N`, so its image is fixed by every `τ` fixing `solvableCorrespondingField α N`. -/
theorem mem_solvableCorrespondingField_of_equivariant
    {M : IntermediateField E (AlgebraicClosure E)} {φ : M → AlgebraicClosure E}
    (hφsep : ∀ x, φ x ∈ separableClosure E (AlgebraicClosure E))
    (hφ : ∀ σ τ : Field.absoluteGaloisGroup E, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
      ∀ x y : M, (y : AlgebraicClosure E) = galoisAut σ x → φ y = galoisAut τ (φ x))
    {N : IntermediateField E (AlgebraicClosure E)} (x : M) (hx : (x : AlgebraicClosure E) ∈ N) :
    φ x ∈ solvableCorrespondingField α N := by
  refine mem_of_forall_fixingSubgroup_apply_eq (solvableCorrespondingField_le_separableClosure α N)
    (hφsep x) fun τ hτ ↦ ?_
  obtain ⟨σ, hσ, hστ⟩ := (mem_solvableCorrespondingSubgroup_iff α N τ).mp
    ((SetLike.ext_iff.mp (fixingSubgroup_solvableCorrespondingField α N) τ).mp hτ)
  exact (hφ σ τ hστ x x ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ hx).symm).symm

/-- The inverse of an isomorphism `μ : M ≃+* M'` equivariant with respect to `α`, from a normal
`M`, is equivariant with respect to `α.symm`. -/
theorem equivariant_symm {M M' : IntermediateField E (AlgebraicClosure E)} [Normal E M]
    (μ : M ≃+* M')
    (hμ : ∀ σ τ : Field.absoluteGaloisGroup E, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
      ∀ x y : M, (y : AlgebraicClosure E) = galoisAut σ x →
        (μ y : AlgebraicClosure E) = galoisAut τ (μ x))
    (σ τ : Field.absoluteGaloisGroup E) (hστ : α.symm (QuotientGroup.mk σ) = QuotientGroup.mk τ)
    (x y : M') (hxy : (y : AlgebraicClosure E) = galoisAut σ x) :
    (μ.symm y : AlgebraicClosure E) = galoisAut τ (μ.symm x) := by
  have hτσ : α (QuotientGroup.mk τ) = QuotientGroup.mk σ := by
    rw [← hστ, α.apply_symm_apply]
  let w : M := ⟨galoisAut τ (μ.symm x), galoisAut_apply_mem τ (μ.symm x).property⟩
  have hw : μ w = y := by
    refine Subtype.ext ?_
    rw [hμ τ σ hτσ (μ.symm x) w rfl, μ.apply_symm_apply, hxy]
  rw [← hw, μ.symm_apply_apply]

end Equivariant

/-! ## The subextensions of the fixed field of a closed derived subgroup -/

section Subextension

variable {E : Type*} [Field E]

/-- The elements of the separable closure fixed by `closedDerived E k`. -/
noncomputable abbrev solvableSeparableField (E : Type*) [Field E] (k : ℕ) :
    IntermediateField E (AlgebraicClosure E) :=
  fixedField (closedDerived E k) ⊓ separableClosure E (AlgebraicClosure E)

/-- `solvableSeparableField E k` is Galois over `E`, as `closedDerived E k` is normal. -/
instance isGalois_solvableSeparableField (k : ℕ) : IsGalois E (solvableSeparableField E k) :=
  isGalois_fixedField_inf_separableClosure (closedDerived E k)

/-- A separable `N` fixed by `closedDerived E k` lies in `solvableSeparableField E k`. -/
theorem le_solvableSeparableField {k : ℕ} {N : IntermediateField E (AlgebraicClosure E)}
    (hsep : N ≤ separableClosure E (AlgebraicClosure E))
    (hN : closedDerived E k ≤ N.fixingSubgroup) : N ≤ solvableSeparableField E k :=
  le_inf ((le_fixedField_iff_le_fixingSubgroup _ _).mpr hN) hsep

/-- The fixing subgroup of `solvableSeparableField E k` is `closedDerived E k`, a closed
subgroup. -/
theorem fixingSubgroup_solvableSeparableField (k : ℕ) :
    ((solvableSeparableField E k).fixingSubgroup : Subgroup (Field.absoluteGaloisGroup E)) =
      closedDerived E k := by
  rw [fixingSubgroup_inf_separableClosure]
  exact TauCeti.fixingSubgroup_fixedField (H := closedDerived E k)
    (Subgroup.isClosed_topologicalClosure (Subgroup.derivedSeries (Field.absoluteGaloisGroup E) k))

/-- An element `x` of `solvableSeparableField E k` lies in a finite Galois subextension fixed by
`closedDerived E k`: the normal closure of `E⟮x⟯`, which lies in the Galois extension
`solvableSeparableField E k`. -/
theorem exists_mem_of_mem_solvableSeparableField {k : ℕ} {x : AlgebraicClosure E}
    (hx : x ∈ solvableSeparableField E k) :
    ∃ N : IntermediateField E (AlgebraicClosure E), FiniteDimensional E N ∧ IsGalois E N ∧
      closedDerived E k ≤ N.fixingSubgroup ∧ x ∈ N := by
  have : FiniteDimensional E E⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have hle : normalClosure E E⟮x⟯ (AlgebraicClosure E) ≤ solvableSeparableField E k :=
    normalClosure_le_iff_of_normal.mpr (adjoin_simple_le_iff.mpr hx)
  have := (le_separableClosure_iff E _ _).mp (hle.trans inf_le_right)
  exact ⟨normalClosure E E⟮x⟯ (AlgebraicClosure E), inferInstance, ⟨⟩,
    (le_fixedField_iff_le_fixingSubgroup _ _).mp (hle.trans inf_le_left),
    le_normalClosure E⟮x⟯ (mem_adjoin_simple_self E x)⟩

end Subextension

/-! ## The spectral norm on the algebraic closure -/

section Norm

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- A ring homomorphism `φ` from an intermediate field `M` to `AlgebraicClosure E` that restricts to
an automorphism `f` of `E` preserves the spectral norm: `x ↦ ‖φ x‖` is an absolute value on `M`
extending the normalized absolute value of `E`, which `f` preserves
(`LocalFieldReconstruction.normalizedAbsoluteValue_ringEquiv_apply`), so it is the spectral norm of
`M` (`TauCeti.algebraicExtensionNormedField_norm_unique`), as is `x ↦ ‖(x : AlgebraicClosure E)‖`.
-/
theorem norm_ringHom_apply {M : IntermediateField E (AlgebraicClosure E)}
    (φ : M →+* AlgebraicClosure E) (f : E ≃+* E)
    (hφ : ∀ a : E, φ (algebraMap E M a) = algebraMap E (AlgebraicClosure E) (f a)) (x : M) :
    letI := TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)
    ‖φ x‖ = ‖(x : AlgebraicClosure E)‖ := by
  let _ := TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)
  have key : ∀ (ψ : M →+* AlgebraicClosure E) (e : E ≃+* E),
      (∀ a : E, ψ (algebraMap E M a) = algebraMap E (AlgebraicClosure E) (e a)) →
        NumberField.place ψ x = (letI := TauCeti.algebraicExtensionNormedField E M; ‖x‖) :=
    fun ψ e he ↦ TauCeti.algebraicExtensionNormedField_norm_unique E (fun a ↦ by
      rw [NumberField.place_apply, he, TauCeti.algebraicExtensionNormedField_norm_algebraMap,
        normalizedAbsoluteValue_ringEquiv_apply]) x
  have h₁ := key φ f hφ
  have h₂ := key M.val.toRingHom (RingEquiv.refl E) fun a ↦ rfl
  rw [NumberField.place_apply] at h₁ h₂
  exact h₁.trans h₂.symm

/-- Every automorphism of `AlgebraicClosure E` over `E` preserves the spectral norm. -/
theorem norm_galoisAut_apply (σ : Field.absoluteGaloisGroup E) (z : AlgebraicClosure E) :
    letI := TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)
    ‖galoisAut σ z‖ = ‖z‖ := by
  let _ := TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)
  let _ := TauCeti.normalizedNontriviallyNormedField E
  exact (spectralNorm_eq_of_equiv σ z).symm

/-- Every automorphism of `AlgebraicClosure E` over `E` is continuous for the spectral norm, being
an isometry. -/
theorem continuous_galoisAut (σ : Field.absoluteGaloisGroup E) :
    letI := TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)
    Continuous (galoisAut σ) := by
  let _ := TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)
  exact (AddMonoidHomClass.isometry_of_norm (galoisAut σ) (norm_galoisAut_apply σ)).continuous

/-- For `M` finite over `E`, the elements of `M` of spectral norm at most `r` form a compact subset
of `AlgebraicClosure E`: `AlgebraicClosure E` with the spectral norm is a normed space over `E`
with its normalized absolute value, and `M` is a finite-dimensional subspace over the locally
compact field `E`, so proper. -/
theorem isCompact_setOf_mem_norm_le (M : IntermediateField E (AlgebraicClosure E))
    [FiniteDimensional E M] (r : ℝ) :
    letI := TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)
    IsCompact {y : AlgebraicClosure E | y ∈ M ∧ ‖y‖ ≤ r} := by
  let _ := TauCeti.algebraicExtensionNormedField E (AlgebraicClosure E)
  let _ := TauCeti.normalizedNontriviallyNormedField E
  have := TauCeti.normalizedNormedField_completeSpace E
  have := TauCeti.normalizedNormedField_isUltrametricDist E
  have : @LocallyCompactSpace E (TauCeti.normalizedNormedFieldTopology E) := by
    rw [TauCeti.normalizedNormedField_topology_eq]
    infer_instance
  let _ := spectralNorm.normedSpace E (AlgebraicClosure E)
  let V : Submodule E (AlgebraicClosure E) := Subalgebra.toSubmodule M.toSubalgebra
  have : FiniteDimensional E V := (inferInstance : FiniteDimensional E M)
  have : ProperSpace V := FiniteDimensional.proper E V
  convert (isCompact_closedBall (0 : V) r).image continuous_subtypeVal using 1
  ext z
  constructor
  · rintro ⟨hz, hr⟩
    exact ⟨⟨z, hz⟩, by simpa using hr, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, by simpa using hy⟩

end Norm

/-! ## Gluing by compactness -/

section Gluing

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

local notation "Ω" => AlgebraicClosure E

/-- The compactness step towards
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_forall_exists_equivariant`, under the
same hypothesis: there are maps `Φ`, `Ψ` of `AlgebraicClosure E` to itself that, on every finite
Galois `N` fixed by `closedDerived E k`, restrict to mutually inverse maps between `N` and
`solvableCorrespondingField α N`, with `Φ` additive, multiplicative and equivariant with respect to
`α` on `N`. The pairs meeting these conditions on `N`, phrased as closed conditions, and preserving
the spectral norm there form a closed set `C N` in a compact product of balls. Finitely many `N` lie
in a common `M` of the family, where the given isomorphism, extended by zero, lies in each of their
`C N`; so all the `C N` meet. -/
theorem exists_forall_glued {k n : ℕ} (hkn : k ≤ n)
    (α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n)
    (h : ∀ N : IntermediateField E (AlgebraicClosure E), FiniteDimensional E N → IsGalois E N →
      closedDerived E k ≤ N.fixingSubgroup →
        ∃ μ : N ≃+* solvableCorrespondingField α N,
          ∀ σ τ : Field.absoluteGaloisGroup E, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            ∀ x y : N, (y : AlgebraicClosure E) = galoisAut σ x →
              ((μ y : solvableCorrespondingField α N) : AlgebraicClosure E) = galoisAut τ (μ x)) :
    ∃ Φ Ψ : Ω → Ω, ∀ N : IntermediateField E Ω, FiniteDimensional E N → IsGalois E N →
      closedDerived E k ≤ N.fixingSubgroup →
        (∀ x ∈ N, Φ x ∈ solvableCorrespondingField α N) ∧
        (∀ y ∈ solvableCorrespondingField α N, Ψ y ∈ N) ∧
        (∀ x ∈ N, Ψ (Φ x) = x) ∧ (∀ y ∈ solvableCorrespondingField α N, Φ (Ψ y) = y) ∧
        (∀ x ∈ N, ∀ y ∈ N, Φ (x + y) = Φ x + Φ y ∧ Φ (x * y) = Φ x * Φ y) ∧
        (∀ σ τ : Field.absoluteGaloisGroup E, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
          ∀ x ∈ N, Φ (galoisAut σ x) = galoisAut τ (Φ x)) := by
  classical
  let _ := TauCeti.algebraicExtensionNormedField E Ω
  -- step 1: the family of the finite Galois subextensions fixed by `closedDerived E k`
  let S : Set (IntermediateField E Ω) :=
    {N | FiniteDimensional E N ∧ IsGalois E N ∧ closedDerived E k ≤ N.fixingSubgroup}
  have hSsep : ∀ N ∈ S, N ≤ separableClosure E Ω := fun N ⟨_, _, _⟩ ↦ le_separableClosure E Ω N
  have hSn : ∀ N ∈ S, closedDerived E n ≤ N.fixingSubgroup :=
    fun N hN ↦ (closedDerived_anti E hkn).trans hN.2.2
  have hScorr : ∀ N ∈ S, solvableCorrespondingField α N ∈ S := fun N ⟨_, _, hNk⟩ ↦
    ⟨inferInstance, inferInstance,
      closedDerived_le_fixingSubgroup_solvableCorrespondingField α hkn hNk⟩
  have hScorr' : ∀ N ∈ S, solvableCorrespondingField α.symm N ∈ S := fun N ⟨_, _, hNk⟩ ↦
    ⟨inferInstance, inferInstance,
      closedDerived_le_fixingSubgroup_solvableCorrespondingField α.symm hkn hNk⟩
  have hSsymm : ∀ N ∈ S,
      solvableCorrespondingField α.symm (solvableCorrespondingField α N) = N := fun N hN ↦
    solvableCorrespondingField_symm_solvableCorrespondingField α (hSn N hN) (hSsep N hN)
  have hSbot : (⊥ : IntermediateField E Ω) ∈ S :=
    ⟨inferInstance, inferInstance, fun σ _ ↦ mem_fixingSubgroup_bot σ⟩
  have hSsup : ∀ N ∈ S, ∀ M ∈ S, N ⊔ M ∈ S := fun N ⟨_, _, hN⟩ M ⟨_, _, hM⟩ ↦
    ⟨inferInstance, inferInstance, (le_fixedField_iff_le_fixingSubgroup _ _).mp
      (sup_le ((le_fixedField_iff_le_fixingSubgroup _ _).mpr hN)
        ((le_fixedField_iff_le_fixingSubgroup _ _).mpr hM))⟩
  have hSle : ∀ N ∈ S, N ≤ solvableSeparableField E k :=
    fun N hN ↦ le_solvableSeparableField (hSsep N hN) hN.2.2
  have hNx : ∀ x : Ω, ∃ N ∈ S, x ∈ solvableSeparableField E k → x ∈ N := by
    intro x
    by_cases hx : x ∈ solvableSeparableField E k
    · obtain ⟨N, hNf, hNg, hNk, hxN⟩ := exists_mem_of_mem_solvableSeparableField hx
      exact ⟨N, ⟨hNf, hNg, hNk⟩, fun _ ↦ hxN⟩
    · exact ⟨⊥, hSbot, fun h ↦ absurd h hx⟩
  choose Nx hNxS hxNx using hNx
  -- step 2: the compact space of candidate pairs
  let K (M : IntermediateField E Ω) (x : Ω) : Set Ω := {y | y ∈ M ∧ ‖y‖ ≤ ‖x‖}
  have hK : ∀ M ∈ S, ∀ x, IsCompact (K M x) := fun M hM x ↦
    have := hM.1
    isCompact_setOf_mem_norm_le M ‖x‖
  let B : Set ((Ω → Ω) × (Ω → Ω)) :=
    Set.univ.pi (fun x ↦ K (solvableCorrespondingField α (Nx x)) x) ×ˢ
      Set.univ.pi (fun x ↦ K (solvableCorrespondingField α.symm (Nx x)) x)
  have hB : IsCompact B :=
    (isCompact_univ_pi fun x ↦ hK _ (hScorr _ (hNxS x)) x).prod
      (isCompact_univ_pi fun x ↦ hK _ (hScorr' _ (hNxS x)) x)
  -- step 3: the closed conditions at each member of the family
  let C (N : IntermediateField E Ω) : Set ((Ω → Ω) × (Ω → Ω)) :=
    (⋂ x ∈ N, {p | p.1 x ∈ K (solvableCorrespondingField α N) x}) ∩
    ((⋂ y ∈ solvableCorrespondingField α N, {p | p.2 y ∈ K N y}) ∩
    ((⋂ x ∈ N, ⋂ y ∈ N, {p | p.1 (x + y) = p.1 x + p.1 y} ∩ {p | p.1 (x * y) = p.1 x * p.1 y}) ∩
    ((⋂ x ∈ N, ⋂ z ∈ solvableCorrespondingField α N, {p | ‖p.2 z - x‖ ≤ ‖z - p.1 x‖}) ∩
    ((⋂ y ∈ solvableCorrespondingField α N, ⋂ w ∈ N, {p | ‖p.1 w - y‖ ≤ ‖w - p.2 y‖}) ∩
    (⋂ σ : Field.absoluteGaloisGroup E, ⋂ τ : Field.absoluteGaloisGroup E,
      ⋂ (_ : α (QuotientGroup.mk σ) = QuotientGroup.mk τ), ⋂ x ∈ N,
        {p | p.1 (galoisAut σ x) = galoisAut τ (p.1 x)})))))
  have hc₁ (x : Ω) : Continuous fun p : (Ω → Ω) × (Ω → Ω) ↦ p.1 x :=
    (continuous_apply x).comp continuous_fst
  have hc₂ (x : Ω) : Continuous fun p : (Ω → Ω) × (Ω → Ω) ↦ p.2 x :=
    (continuous_apply x).comp continuous_snd
  have hC : ∀ N ∈ S, IsClosed (C N) := by
    intro N hN
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))))
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        (hK _ (hScorr N hN) x).isClosed.preimage (hc₁ x)
    · exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ (hK N hN y).isClosed.preimage (hc₂ y)
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun y ↦
        isClosed_iInter fun _ ↦ (isClosed_eq (hc₁ _) ((hc₁ x).add (hc₁ y))).inter
          (isClosed_eq (hc₁ _) ((hc₁ x).mul (hc₁ y)))
    · exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun z ↦
        isClosed_iInter fun _ ↦ isClosed_le ((hc₂ z).sub continuous_const).norm
          (continuous_const.sub (hc₁ x)).norm
    · exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun w ↦
        isClosed_iInter fun _ ↦ isClosed_le ((hc₁ w).sub continuous_const).norm
          (continuous_const.sub (hc₂ y)).norm
    · exact isClosed_iInter fun σ ↦ isClosed_iInter fun τ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
          isClosed_eq (hc₁ _) ((continuous_galoisAut τ).comp (hc₁ x))
  -- step 4: finitely many conditions are met by the isomorphism at a common upper bound
  have hub (u : Finset S) : ∃ M ∈ S, ∀ i ∈ u, (i : IntermediateField E Ω) ≤ M := by
    induction u using Finset.induction_on with
    | empty => exact ⟨⊥, hSbot, by simp⟩
    | insert i u _ ih =>
      obtain ⟨M, hM, hle⟩ := ih
      refine ⟨i ⊔ M, hSsup _ i.property _ hM, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact le_sup_left
      · exact (hle j hj).trans le_sup_right
  have hfin (u : Finset S) : (B ∩ ⋂ i ∈ u, C i).Nonempty := by
    obtain ⟨M, hM, hle⟩ := hub u
    have := hM.1
    have := hM.2.1
    obtain ⟨μ, hμ⟩ := h M hM.1 hM.2.1 hM.2.2
    have hM'S := hScorr M hM
    have hμsep (x : M) : ((μ x : solvableCorrespondingField α M) : Ω) ∈ separableClosure E Ω :=
      hSsep _ hM'S (μ x).property
    have hμsep' (y : solvableCorrespondingField α M) :
        ((μ.symm y : M) : Ω) ∈ separableClosure E Ω :=
      hSsep _ hM (μ.symm y).property
    have hμR (N : IntermediateField E Ω) (x : M) (hx : (x : Ω) ∈ N) :
        ((μ x : solvableCorrespondingField α M) : Ω) ∈ solvableCorrespondingField α N :=
      mem_solvableCorrespondingField_of_equivariant α (φ := fun x ↦ (μ x : Ω)) hμsep hμ x hx
    have hμR' (N : IntermediateField E Ω) (y : solvableCorrespondingField α M)
        (hy : (y : Ω) ∈ N) : ((μ.symm y : M) : Ω) ∈ solvableCorrespondingField α.symm N :=
      mem_solvableCorrespondingField_of_equivariant α.symm (φ := fun y ↦ (μ.symm y : Ω)) hμsep'
        (equivariant_symm α μ hμ) y hy
    obtain ⟨f, hf⟩ := exists_ringEquiv_algebraMap μ
      (fun a ↦ by
        have := hμR ⊥ (algebraMap E M a) (IntermediateField.algebraMap_mem _ a)
        rwa [solvableCorrespondingField_bot] at this)
      (fun a ↦ by
        have := hμR' ⊥ (algebraMap E _ a) (IntermediateField.algebraMap_mem _ a)
        rwa [solvableCorrespondingField_bot] at this)
    have hnorm (x : M) : ‖((μ x : solvableCorrespondingField α M) : Ω)‖ = ‖(x : Ω)‖ :=
      norm_ringHom_apply ((solvableCorrespondingField α M).val.toRingHom.comp μ.toRingHom) f hf x
    have hnorm' (y : solvableCorrespondingField α M) : ‖((μ.symm y : M) : Ω)‖ = ‖(y : Ω)‖ := by
      rw [← hnorm, μ.apply_symm_apply]
    let p₀ : (Ω → Ω) × (Ω → Ω) :=
      (extendByZero fun x : M ↦ (μ x : Ω),
        extendByZero fun y : solvableCorrespondingField α M ↦ (μ.symm y : Ω))
    have hΦ (x : Ω) (hx : x ∈ M) : p₀.1 x = (μ ⟨x, hx⟩ : Ω) :=
      extendByZero_of_mem (fun x : M ↦ (μ x : Ω)) hx
    have hΨ (y : Ω) (hy : y ∈ solvableCorrespondingField α M) :
        p₀.2 y = (μ.symm ⟨y, hy⟩ : Ω) :=
      extendByZero_of_mem (fun y : solvableCorrespondingField α M ↦ (μ.symm y : Ω)) hy
    refine ⟨p₀, ⟨Set.mem_univ_pi.mpr fun x ↦ ?_, Set.mem_univ_pi.mpr fun y ↦ ?_⟩,
      Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    · by_cases hx : x ∈ M
      · rw [hΦ x hx]
        exact ⟨hμR _ ⟨x, hx⟩ (hxNx x (hSle M hM hx)), (hnorm ⟨x, hx⟩).le⟩
      · rw [show p₀.1 x = 0 from extendByZero_of_notMem (fun x : M ↦ (μ x : Ω)) hx]
        exact ⟨zero_mem _, by simp⟩
    · by_cases hy : y ∈ solvableCorrespondingField α M
      · rw [hΨ y hy]
        exact ⟨hμR' _ ⟨y, hy⟩ (hxNx y (hSle _ hM'S hy)), (hnorm' ⟨y, hy⟩).le⟩
      · rw [show p₀.2 y = 0 from
          extendByZero_of_notMem (fun y : solvableCorrespondingField α M ↦ (μ.symm y : Ω)) hy]
        exact ⟨zero_mem _, by simp⟩
    obtain ⟨N, hN⟩ := i
    have hNM : N ≤ M := hle _ hi
    have hNM' := solvableCorrespondingField_mono α hNM
    have := hN.2.1
    refine ⟨Set.mem_iInter₂.mpr fun x hx ↦ ?_, Set.mem_iInter₂.mpr fun y hy ↦ ?_,
      Set.mem_iInter₂.mpr fun x hx ↦ Set.mem_iInter₂.mpr fun y hy ↦ ?_,
      Set.mem_iInter₂.mpr fun x hx ↦ Set.mem_iInter₂.mpr fun z hz ↦ ?_,
      Set.mem_iInter₂.mpr fun y hy ↦ Set.mem_iInter₂.mpr fun w hw ↦ ?_,
      Set.mem_iInter₂.mpr fun σ τ ↦ Set.mem_iInter.mpr fun hστ ↦
        Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩
    · change p₀.1 x ∈ K _ x
      rw [hΦ x (hNM hx)]
      exact ⟨hμR _ ⟨x, hNM hx⟩ hx, (hnorm _).le⟩
    · change p₀.2 y ∈ K N y
      rw [hΨ y (hNM' hy)]
      have h' := hμR' _ ⟨y, hNM' hy⟩ hy
      rw [hSsymm N hN] at h'
      exact ⟨h', (hnorm' _).le⟩
    · change p₀.1 (x + y) = p₀.1 x + p₀.1 y ∧ p₀.1 (x * y) = p₀.1 x * p₀.1 y
      rw [hΦ _ (add_mem (hNM hx) (hNM hy)), hΦ _ (mul_mem (hNM hx) (hNM hy)), hΦ x (hNM hx),
        hΦ y (hNM hy)]
      exact ⟨congrArg Subtype.val (map_add μ ⟨x, hNM hx⟩ ⟨y, hNM hy⟩),
        congrArg Subtype.val (map_mul μ ⟨x, hNM hx⟩ ⟨y, hNM hy⟩)⟩
    · change ‖p₀.2 z - x‖ ≤ ‖z - p₀.1 x‖
      rw [hΨ z (hNM' hz), hΦ x (hNM hx)]
      have h' := hnorm' (⟨z, hNM' hz⟩ - μ ⟨x, hNM hx⟩)
      rw [map_sub, μ.symm_apply_apply, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub] at h'
      exact h'.le
    · change ‖p₀.1 w - y‖ ≤ ‖w - p₀.2 y‖
      rw [hΦ w (hNM hw), hΨ y (hNM' hy)]
      have h' := hnorm (⟨w, hNM hw⟩ - μ.symm ⟨y, hNM' hy⟩)
      rw [map_sub, μ.apply_symm_apply, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub] at h'
      exact h'.le
    · change p₀.1 (galoisAut σ x) = galoisAut τ (p₀.1 x)
      rw [hΦ _ (hNM (galoisAut_apply_mem σ hx)), hΦ x (hNM hx)]
      exact hμ σ τ hστ ⟨x, hNM hx⟩ ⟨galoisAut σ x, hNM (galoisAut_apply_mem σ hx)⟩ rfl
  obtain ⟨p, -, hp⟩ := hB.inter_iInter_nonempty (fun i : S ↦ C i) (fun i ↦ hC i i.property) hfin
  refine ⟨p.1, p.2, fun N hNf hNg hNk ↦ ?_⟩
  have hpN : p ∈ C N := Set.mem_iInter.mp hp ⟨N, hNf, hNg, hNk⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hpN
  have h₁' (x : Ω) (hx : x ∈ N) := Set.mem_iInter₂.mp h₁ x hx
  have h₂' (y : Ω) (hy : y ∈ solvableCorrespondingField α N) := Set.mem_iInter₂.mp h₂ y hy
  refine ⟨fun x hx ↦ (h₁' x hx).1, fun y hy ↦ (h₂' y hy).1, fun x hx ↦ ?_, fun y hy ↦ ?_,
    fun x hx y hy ↦ Set.mem_iInter₂.mp (Set.mem_iInter₂.mp h₃ x hx) y hy,
    fun σ τ hστ x hx ↦ Set.mem_iInter₂.mp (Set.mem_iInter.mp (Set.mem_iInter₂.mp h₆ σ τ) hστ) x hx⟩
  · have h := Set.mem_iInter₂.mp (Set.mem_iInter₂.mp h₄ x hx) (p.1 x) (h₁' x hx).1
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  · have h := Set.mem_iInter₂.mp (Set.mem_iInter₂.mp h₅ y hy) (p.2 y) (h₂' y hy).1
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h

/-- Let `E` be a nonarchimedean local field, `α` a topological automorphism of
`SolvableQuotient E n`, and `k ≤ n`. If every finite Galois extension `N` of `E` fixed by
`closedDerived E k` has a ring isomorphism onto `solvableCorrespondingField α N` that is equivariant
with respect to `α`, then there are an automorphism `f` of `E` and an extension `θ` of `f` to
`AlgebraicClosure E` such that, whenever `α` maps the image of `σ` to that of `τ`, the conjugate of
`σ` by `θ` has the same image as `τ` in `SolvableQuotient E k`. The maps of
`LocalFieldReconstruction.exists_forall_glued` glue to an automorphism `F` of
`solvableSeparableField E k`, the union of these `N`. It maps `E` onto itself, as
`solvableCorrespondingField α ⊥ = ⊥`, and `θ` is an extension of `F` (`IsAlgClosure.equivOfEquiv`).
By equivariance, the conjugate of `σ` by `θ` acts as `τ` on `solvableSeparableField E k`, whose
fixing subgroup is `closedDerived E k`. -/
theorem exists_ringEquiv_eq_conjugate_of_forall_exists_equivariant {k n : ℕ} (hkn : k ≤ n)
    (α : SolvableQuotient E n ≃ₜ* SolvableQuotient E n)
    (h : ∀ N : IntermediateField E (AlgebraicClosure E), FiniteDimensional E N → IsGalois E N →
      closedDerived E k ≤ N.fixingSubgroup →
        ∃ μ : N ≃+* solvableCorrespondingField α N,
          ∀ σ τ : Field.absoluteGaloisGroup E, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            ∀ x y : N, (y : AlgebraicClosure E) = galoisAut σ x →
              ((μ y : solvableCorrespondingField α N) : AlgebraicClosure E) = galoisAut τ (μ x)) :
    ∃ f : E ≃+* E, ∃ θ : AlgebraicClosure E ≃+* AlgebraicClosure E,
      ∃ hθ : ∀ a : E, θ (algebraMap E _ a) = algebraMap E _ (f a),
        ∀ σ τ : Field.absoluteGaloisGroup E, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
          (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient E k) = QuotientGroup.mk τ := by
  obtain ⟨Φ, Ψ, hΦΨ⟩ := exists_forall_glued hkn α h
  -- step 1: the finite Galois subextensions fixed by `closedDerived E k` cover the field `L`
  let L := solvableSeparableField E k
  have hL (N : IntermediateField E Ω) [FiniteDimensional E N] [IsGalois E N]
      (hNk : closedDerived E k ≤ N.fixingSubgroup) : N ≤ L ∧ solvableCorrespondingField α N ≤ L :=
    ⟨le_solvableSeparableField (le_separableClosure E Ω N) hNk,
      le_solvableSeparableField (solvableCorrespondingField_le_separableClosure α N)
        (closedDerived_le_fixingSubgroup_solvableCorrespondingField α hkn hNk)⟩
  have hcov (x : Ω) (hx : x ∈ L) : ∃ N : IntermediateField E Ω, FiniteDimensional E N ∧
      IsGalois E N ∧ closedDerived E k ≤ N.fixingSubgroup ∧ x ∈ N :=
    exists_mem_of_mem_solvableSeparableField hx
  have hcov' (y : Ω) (hy : y ∈ L) : ∃ N : IntermediateField E Ω, FiniteDimensional E N ∧
      IsGalois E N ∧ closedDerived E k ≤ N.fixingSubgroup ∧
        y ∈ solvableCorrespondingField α N := by
    obtain ⟨N₀, hN₀f, hN₀g, hN₀k, hyN₀⟩ := hcov y hy
    have hN₀ : solvableCorrespondingField α (solvableCorrespondingField α.symm N₀) = N₀ :=
      solvableCorrespondingField_symm_solvableCorrespondingField α.symm
        ((closedDerived_anti E hkn).trans hN₀k) (le_separableClosure E Ω N₀)
    refine ⟨solvableCorrespondingField α.symm N₀, inferInstance, inferInstance,
      closedDerived_le_fixingSubgroup_solvableCorrespondingField α.symm hkn hN₀k, ?_⟩
    rw [hN₀]
    exact hyN₀
  have hcov₂ (x : Ω) (hx : x ∈ L) (y : Ω) (hy : y ∈ L) : ∃ N : IntermediateField E Ω,
      FiniteDimensional E N ∧ IsGalois E N ∧ closedDerived E k ≤ N.fixingSubgroup ∧
        x ∈ N ∧ y ∈ N := by
    obtain ⟨N₁, _, _, hN₁k, hxN₁⟩ := hcov x hx
    obtain ⟨N₂, _, _, hN₂k, hyN₂⟩ := hcov y hy
    exact ⟨N₁ ⊔ N₂, inferInstance, inferInstance, (le_fixedField_iff_le_fixingSubgroup _ _).mp
      (sup_le ((le_fixedField_iff_le_fixingSubgroup _ _).mpr hN₁k)
        ((le_fixedField_iff_le_fixingSubgroup _ _).mpr hN₂k)),
      le_sup_left (a := N₁) hxN₁, le_sup_right (a := N₁) hyN₂⟩
  -- step 2: the glued maps restrict to an automorphism `F` of `L`
  have hΦL (x : Ω) (hx : x ∈ L) : Φ x ∈ L := by
    obtain ⟨N, hNf, hNg, hNk, hxN⟩ := hcov x hx
    exact (hL N hNk).2 ((hΦΨ N hNf hNg hNk).1 x hxN)
  have hΨL (y : Ω) (hy : y ∈ L) : Ψ y ∈ L := by
    obtain ⟨N, hNf, hNg, hNk, hyN⟩ := hcov' y hy
    exact (hL N hNk).1 ((hΦΨ N hNf hNg hNk).2.1 y hyN)
  let F : L ≃+* L :=
    { toFun := fun x ↦ ⟨Φ x, hΦL x x.property⟩
      invFun := fun y ↦ ⟨Ψ y, hΨL y y.property⟩
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨N, hNf, hNg, hNk, hxN⟩ := hcov x x.property
        exact (hΦΨ N hNf hNg hNk).2.2.1 x hxN
      right_inv := fun y ↦ Subtype.ext <| by
        obtain ⟨N, hNf, hNg, hNk, hyN⟩ := hcov' y y.property
        exact (hΦΨ N hNf hNg hNk).2.2.2.1 y hyN
      map_mul' := fun x y ↦ Subtype.ext <| by
        obtain ⟨N, hNf, hNg, hNk, hxN, hyN⟩ := hcov₂ x x.property y y.property
        exact ((hΦΨ N hNf hNg hNk).2.2.2.2.1 x hxN y hyN).2
      map_add' := fun x y ↦ Subtype.ext <| by
        obtain ⟨N, hNf, hNg, hNk, hxN, hyN⟩ := hcov₂ x x.property y y.property
        exact ((hΦΨ N hNf hNg hNk).2.2.2.2.1 x hxN y hyN).1 }
  -- step 3: `F` restricts to an automorphism `f` of `E`, and extends to `θ`
  have hbot := hΦΨ ⊥ inferInstance inferInstance fun σ _ ↦ mem_fixingSubgroup_bot σ
  rw [solvableCorrespondingField_bot] at hbot
  obtain ⟨f, hf⟩ := exists_ringEquiv_algebraMap F
    (fun a ↦ hbot.1 _ (IntermediateField.algebraMap_mem ⊥ a))
    (fun a ↦ hbot.2.1 _ (IntermediateField.algebraMap_mem ⊥ a))
  let θ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω F
  have hθ (a : E) : θ (algebraMap E Ω a) = algebraMap E Ω (f a) :=
    (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω F (algebraMap E L a)).trans (hf a)
  -- step 4: the conjugate of `σ` by `θ` agrees with `τ` on `L`
  refine ⟨f, θ, hθ, fun σ τ hστ ↦ QuotientGroup.eq.mpr ?_⟩
  refine (SetLike.ext_iff.mp (fixingSubgroup_solvableSeparableField (E := E) k) _).mp ?_
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ ?_
  obtain ⟨N, hNf, hNg, hNk, hxN⟩ := hcov' x hx
  obtain ⟨-, h₂, -, h₄, -, h₆⟩ := hΦΨ N hNf hNg hNk
  have hΨx := h₂ x hxN
  have hσΨx : galoisAut σ (Ψ x) ∈ N := galoisAut_apply_mem σ hΨx
  have key : galoisAut (conjugate hθ σ) x = galoisAut τ x := by
    have e₁ : θ.symm x = Ψ x := IsAlgClosure.equivOfEquiv_symm_algebraMap Ω Ω F ⟨x, hx⟩
    have e₂ : θ (galoisAut σ (Ψ x)) = Φ (galoisAut σ (Ψ x)) :=
      IsAlgClosure.equivOfEquiv_algebraMap Ω Ω F ⟨_, (hL N hNk).1 hσΨx⟩
    change θ (galoisAut σ (θ.symm x)) = galoisAut τ x
    rw [e₁, e₂, h₆ σ τ hστ _ hΨx, h₄ x hxN]
  change galoisAut (conjugate hθ σ)⁻¹ (galoisAut τ x) = x
  rw [← key]
  exact AlgEquiv.symm_apply_apply (conjugate hθ σ) x

end Gluing

end LocalFieldReconstruction
