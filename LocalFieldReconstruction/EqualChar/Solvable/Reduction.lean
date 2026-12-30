module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ProP.Characteristic

/-!
# The strong `m`-step solvable theorem in equal characteristic, reduced to automorphisms

Let `K₀` and `K₁` be nonarchimedean local fields, `K₀` of positive characteristic, and
`α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n` an isomorphism of topological groups, for
some `1 ≤ n`, mapping `solvableFiltration K₀ n v` onto `solvableFiltration K₁ n v` for every
`0 ≤ (v : ℝ)`. This file shows that `K₀` and `K₁` are isomorphic, and reduces the strong
`m`-step solvable theorem in equal characteristic,
`StrongMStepSolvable.exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_ne_zero` in
`LocalFieldReconstruction.Main`, to the case where `K₁` is `K₀`, as
[Abrashkin 2010, §6, p.44][Abrashkin2010] does for the maximal pro-`p` quotients.

Let `p` be the residue characteristic of `K₀`, which is its characteristic. Every continuous
character of `Field.absoluteGaloisGroup K` with values in `Multiplicative (ZMod p)` is trivial on
the closed derived subgroups `closedDerived K n` for `1 ≤ n`, as its values commute and its kernel
is closed, and on `proPKernel K p`. So the continuous `ZMod p`-duals of `SolvableQuotient K n` and
of `ProPQuotient K p` are both that of the absolute Galois group, and are identified
(`LocalFieldReconstruction.proPSolvableDualEquiv`), the characters trivial on the ramification
subgroups corresponding to each other. Through this identification, the arguments that read the
characteristic and the order of the residue field off the maximal pro-`p` quotient apply to
`SolvableQuotient K n`: `K₁` has characteristic `p`, as otherwise the dual of `ProPQuotient K₁ p`
would be finite-dimensional while that of `ProPQuotient K₀ p` is not, and the residue fields of
`K₀` and `K₁` have the same order. So `K₀` and `K₁` are isomorphic
(`LocalFieldReconstruction.nonempty_ringEquiv_of_natCard_residueField_eq`).

Given an isomorphism `f₀ : K₀ ≃+* K₁` and an extension `θ₀` of it to algebraic closures,
conjugation by `θ₀` induces an isomorphism `solvableQuotientCongr hθ₀ n` of solvable quotients
preserving the filtrations, and `α` followed by its inverse is a filtration-preserving automorphism
of `SolvableQuotient K₀ n`. If that automorphism is induced, at a level `k`, by an extension `θ₁` of
an automorphism `f₁` of `K₀`, then `α` is induced at level `k` by `θ₁.trans θ₀`, which extends
`f₁.trans f₀`.

## Main definitions

* `LocalFieldReconstruction.solvableQuotientCongr hθ n`: the isomorphism
  `SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n` induced by conjugation by `θ`.
* `LocalFieldReconstruction.solvableInflationEquiv K p hn`: the identification of the continuous
  `ZMod p`-dual of `SolvableQuotient K n`, for `1 ≤ n`, with that of the absolute Galois group.
* `LocalFieldReconstruction.proPSolvableDualEquiv K p hn`: the identification of the continuous
  `ZMod p`-dual of `ProPQuotient K p` with that of `SolvableQuotient K n`.
* `LocalFieldReconstruction.solvableFiltrationOrth K n p v`: the continuous `ZMod p`-valued
  characters of `SolvableQuotient K n` trivial on `solvableFiltration K n v`.

## Main statements

* `LocalFieldReconstruction.map_solvableQuotientCongr_solvableFiltration`:
  `solvableQuotientCongr hθ n` maps `solvableFiltration K₀ n v` onto `solvableFiltration K₁ n v`.
* `LocalFieldReconstruction.charP_of_continuousMulEquiv_solvableQuotient`: if `K₀` has
  characteristic `p` and `SolvableQuotient K₀ n` and `SolvableQuotient K₁ n` are isomorphic
  topological groups, for `1 ≤ n`, then `K₁` has characteristic `p`.
* `LocalFieldReconstruction.natCard_residueField_eq_of_solvableQuotient`: a filtered isomorphism of
  solvable quotients of two local fields of characteristic `p` forces their residue fields to have
  the same order.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringEquiv`: when `K₀`
  and `K₁` are isomorphic, the strong theorem follows from its case for `K₀` alone.
* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_isFiltered_of_automorphism`: the
  strong `m`-step solvable theorem in equal characteristic follows from its case for automorphisms.

## Implementation notes

* The hypothesis `hAut` of the reduction is the theorem for one field: it is stated for every
  nonarchimedean local field `E` of characteristic a prime `p`, in `Type` as the fields of the
  targets are, and every filtration-preserving automorphism of `SolvableQuotient E (m + 3)`, in the
  form of the theorem for two fields with `E` in place of both.
* The reduction with a given field isomorphism holds for any two levels `n` and `k`, with no
  relation between them: the level `n` of the isomorphism and the level `k` at which it is induced
  enter separately.
* The residue characteristic `p` is read off `K₀` alone, as
  `LocalFieldReconstruction.proPTheorem_of_automorphism` does. The characteristic and the order of
  the residue field of `K₁` are read off the continuous `ZMod p`-duals, through which `α` acts, and
  no isomorphism of maximal pro-`p` quotients is formed.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel

namespace LocalFieldReconstruction

/-! ## Transport of the solvable quotients along an isomorphism of algebraic closures -/

section Transport

/-- An isomorphism of topological groups maps the closure of the `n`th derived subgroup of its
source into that of its target: it maps the derived subgroup into the derived subgroup, and is
continuous. -/
theorem apply_mem_topologicalClosure_derivedSeries_of_continuousMulEquiv {G H : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (e : G ≃ₜ* H) (n : ℕ) {x : G}
    (hx : x ∈ (Subgroup.derivedSeries G n).topologicalClosure) :
    e x ∈ (Subgroup.derivedSeries H n).topologicalClosure :=
  map_mem_closure e.continuous hx fun y hy ↦
    Subgroup.map_derivedSeries_le_derivedSeries (e : G →* H) n ⟨y, hy, rfl⟩

/-- An isomorphism of topological groups of absolute Galois groups maps `closedDerived K₀ n` onto
`closedDerived K₁ n`. -/
theorem map_closedDerived_continuousMulEquiv {K₀ K₁ : Type*} [Field K₀] [Field K₁]
    (e : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁) (n : ℕ) :
    (closedDerived K₀ n).map e.toMulEquiv.toMonoidHom = closedDerived K₁ n := by
  ext y
  rw [Subgroup.mem_map_equiv]
  refine ⟨fun h ↦ ?_, apply_mem_topologicalClosure_derivedSeries_of_continuousMulEquiv e.symm n⟩
  simpa using apply_mem_topologicalClosure_derivedSeries_of_continuousMulEquiv e n h

variable {K₀ K₁ : Type*} [Field K₀] [Field K₁] {f : K₀ ≃+* K₁}
  {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) (n : ℕ)

/-- The isomorphism of solvable quotients `SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n` induced
by conjugation by `θ`: it maps the image of `σ` to that of `conjugate hθ σ`. -/
def solvableQuotientCongr : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n :=
  (conjugateEquiv hθ).quotientCongr (closedDerived K₀ n) (closedDerived K₁ n)
    (map_closedDerived_continuousMulEquiv (conjugateEquiv hθ) n)

/-- `solvableQuotientCongr hθ n` maps the image of `σ` to that of `conjugate hθ σ`. -/
@[simp]
theorem solvableQuotientCongr_mk (σ : Field.absoluteGaloisGroup K₀) :
    solvableQuotientCongr hθ n (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  ContinuousMulEquiv.quotientCongr_mk _ _ _ _ σ

/-- The inverse of `solvableQuotientCongr hθ n` maps the image of `τ` to that of its conjugate by
`θ.symm`. -/
@[simp]
theorem solvableQuotientCongr_symm_mk (τ : Field.absoluteGaloisGroup K₁) :
    (solvableQuotientCongr hθ n).symm (QuotientGroup.mk τ) =
      QuotientGroup.mk (conjugate (symm_apply_algebraMap hθ) τ) :=
  ContinuousMulEquiv.quotientCongr_symm_mk _ _ _ _ τ

end Transport

section TransportFiltration

variable {K₀ K₁ : Type*}
  [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
  [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
  {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) (n : ℕ)

/-- The isomorphism `solvableQuotientCongr hθ n` of solvable quotients induced by conjugation by `θ`
maps `solvableFiltration K₀ n v` onto `solvableFiltration K₁ n v`, for every `v`. -/
theorem map_solvableQuotientCongr_solvableFiltration
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (solvableFiltration K₀ n v).map
        (solvableQuotientCongr hθ n : SolvableQuotient K₀ n →* SolvableQuotient K₁ n) =
      solvableFiltration K₁ n v := by
  have hsq : (solvableQuotientCongr hθ n : SolvableQuotient K₀ n →* SolvableQuotient K₁ n).comp
        (QuotientGroup.mk' (closedDerived K₀ n)) =
      (QuotientGroup.mk' (closedDerived K₁ n)).comp
        ((conjugateEquiv hθ : Field.absoluteGaloisGroup K₀ ≃* Field.absoluteGaloisGroup K₁) :
          Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) :=
    MonoidHom.ext fun σ ↦ solvableQuotientCongr_mk hθ n σ
  rw [solvableFiltration, solvableFiltration, Subgroup.map_map, hsq, ← Subgroup.map_map,
    map_conjugateEquiv_localAbsoluteUpperRamificationGroup hθ v]

/-- The inverse of `solvableQuotientCongr hθ n` maps `solvableFiltration K₁ n v` onto
`solvableFiltration K₀ n v`, for every `v`. -/
theorem map_solvableQuotientCongr_symm_solvableFiltration
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (solvableFiltration K₁ n v).map
        ((solvableQuotientCongr hθ n).symm : SolvableQuotient K₁ n →* SolvableQuotient K₀ n) =
      solvableFiltration K₀ n v :=
  (Subgroup.map_symm_eq_iff_map_eq (solvableFiltration K₀ n v)
    (e := (solvableQuotientCongr hθ n : SolvableQuotient K₀ n ≃* SolvableQuotient K₁ n))).mpr
    (map_solvableQuotientCongr_solvableFiltration hθ n v)

end TransportFiltration

/-! ## Characters of a solvable quotient -/

section Characters

variable {K : Type*} [Field K] (p : ℕ) {n : ℕ}

/-- For `1 ≤ n`, every continuous character `ψ` of `Field.absoluteGaloisGroup K` with values in
`Multiplicative (ZMod p)` is trivial on `closedDerived K n`: its kernel is closed and contains the
commutator subgroup, as the values commute. -/
theorem closedDerived_le_ker (hn : 1 ≤ n)
    (ψ : Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod p)) :
    closedDerived K n ≤ (ψ : Field.absoluteGaloisGroup K →* Multiplicative (ZMod p)).ker := by
  refine (closedDerived_anti K hn).trans (Subgroup.topologicalClosure_minimal _ ?_ ?_)
  · rw [Subgroup.derivedSeries_one]
    exact Group.Abelianization.commutator_le_ker _
  · exact isClosed_singleton.preimage ψ.continuous

/-- The descent of a continuous character `ψ` of `Field.absoluteGaloisGroup K` with values in
`Multiplicative (ZMod p)` to `SolvableQuotient K n`, for `1 ≤ n`. -/
def solvableLift (hn : 1 ≤ n) (ψ : Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod p)) :
    SolvableQuotient K n →ₜ* Multiplicative (ZMod p) where
  toMonoidHom := QuotientGroup.lift _ (ψ : Field.absoluteGaloisGroup K →* Multiplicative (ZMod p))
    (closedDerived_le_ker p hn ψ)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ψ.continuous

/-- The descent of `ψ` takes the value `ψ σ` at the class of `σ`. -/
@[simp]
theorem solvableLift_mk (hn : 1 ≤ n) (ψ : Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod p))
    (σ : Field.absoluteGaloisGroup K) : solvableLift p hn ψ (QuotientGroup.mk σ) = ψ σ :=
  rfl

variable (K) in
/-- **Inflation** for the solvable quotients: for `1 ≤ n`, precomposition with the projection
`SolvableQuotient.mkHom K n` identifies the continuous `ZMod p`-dual of `SolvableQuotient K n` with
that of `Field.absoluteGaloisGroup K`. The inverse is the descent
`LocalFieldReconstruction.solvableLift`. -/
def solvableInflationEquiv (hn : 1 ≤ n) :
    TauCeti.continuousZModDual p (SolvableQuotient K n) ≃ₗ[ZMod p]
      TauCeti.continuousZModDual p (Field.absoluteGaloisGroup K) where
  __ := (SolvableQuotient.mkHom K n).continuousZModDualMap
  invFun ψ := Additive.ofMul (solvableLift p hn (Additive.toMul ψ))
  left_inv χ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun τ ↦ by
    induction τ using QuotientGroup.induction_on with
    | H σ =>
      exact ContinuousMonoidHom.toMul_continuousZModDualMap_apply (SolvableQuotient.mkHom K n) χ σ
  right_inv ψ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦
    ContinuousMonoidHom.toMul_continuousZModDualMap_apply (SolvableQuotient.mkHom K n) _ σ

/-- Inflation precomposes a character of `SolvableQuotient K n` with the projection. -/
@[simp]
theorem solvableInflationEquiv_apply (hn : 1 ≤ n)
    (χ : TauCeti.continuousZModDual p (SolvableQuotient K n)) (σ : Field.absoluteGaloisGroup K) :
    Additive.toMul (solvableInflationEquiv K p hn χ) σ = Additive.toMul χ (QuotientGroup.mk σ) :=
  ContinuousMonoidHom.toMul_continuousZModDualMap_apply (SolvableQuotient.mkHom K n) χ σ

variable (K) in
/-- For `1 ≤ n`, the identification of the continuous `ZMod p`-dual of `ProPQuotient K p` with that
of `SolvableQuotient K n`, both being identified with that of `Field.absoluteGaloisGroup K` by
inflation (`LocalFieldReconstruction.inflationEquiv`,
`LocalFieldReconstruction.solvableInflationEquiv`). -/
def proPSolvableDualEquiv (hn : 1 ≤ n) :
    TauCeti.continuousZModDual p (ProPQuotient K p) ≃ₗ[ZMod p]
      TauCeti.continuousZModDual p (SolvableQuotient K n) :=
  (inflationEquiv K p).trans (solvableInflationEquiv K p hn).symm

/-- `proPSolvableDualEquiv K p hn ψ` takes the value of `ψ` at the class of `σ` at the class of
`σ`. -/
@[simp]
theorem proPSolvableDualEquiv_apply (hn : 1 ≤ n)
    (ψ : TauCeti.continuousZModDual p (ProPQuotient K p)) (σ : Field.absoluteGaloisGroup K) :
    Additive.toMul (proPSolvableDualEquiv K p hn ψ) (QuotientGroup.mk σ) =
      Additive.toMul ψ (QuotientGroup.mk σ) := by
  rw [← solvableInflationEquiv_apply p hn, proPSolvableDualEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, inflationEquiv_apply]

end Characters

/-! ## The characters trivial on the ramification subgroups -/

section Orthogonal

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (n p : ℕ)

/-- The continuous `ZMod p`-valued characters of `SolvableQuotient K n` that are trivial on the
ramification subgroup `solvableFiltration K n v`. -/
def solvableFiltrationOrth (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    Submodule (ZMod p) (TauCeti.continuousZModDual p (SolvableQuotient K n)) :=
  ⨅ τ ∈ solvableFiltration K n v, LinearMap.ker (TauCeti.continuousZModDual.evalₗ τ)

variable {K n p} in
/-- A character lies in `solvableFiltrationOrth K n p v` when it is trivial on
`solvableFiltration K n v`. -/
theorem mem_solvableFiltrationOrth {v : TauCeti.LocalFieldsRamification.RamificationIndexDomain}
    {χ : TauCeti.continuousZModDual p (SolvableQuotient K n)} :
    χ ∈ solvableFiltrationOrth K n p v ↔
      ∀ τ ∈ solvableFiltration K n v, Additive.toMul χ τ = 1 := by
  simp only [solvableFiltrationOrth, Submodule.mem_iInf, LinearMap.mem_ker,
    TauCeti.continuousZModDual.evalₗ_apply, toAdd_eq_zero]

variable {n} in
/-- For `1 ≤ n`, the identification `proPSolvableDualEquiv K p hn` maps the characters trivial on
`proPFiltration K p v` onto those trivial on `solvableFiltration K n v`: both are the characters of
`Field.absoluteGaloisGroup K` trivial on its upper ramification group of index `v`. -/
theorem map_proPSolvableDualEquiv_proPFiltrationOrth (hn : 1 ≤ n)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (proPFiltrationOrth K p v).map (proPSolvableDualEquiv K p hn).toLinearMap =
      solvableFiltrationOrth K n p v := by
  ext χ
  obtain ⟨ψ, rfl⟩ := (proPSolvableDualEquiv K p hn).surjective χ
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_proPFiltrationOrth,
    mem_solvableFiltrationOrth]
  simp only [proPFiltration, solvableFiltration, Subgroup.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, QuotientGroup.mk'_apply, proPSolvableDualEquiv_apply]

end Orthogonal

/-! ## The characteristic and the residue field -/

section ResidueField

/-- A linear equivalence carries the quotient `A ⧸ B` of two submodules, read inside `A`, to the
quotient of their images. -/
private theorem natCard_quotient_comap_subtype_eq {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (A B : Submodule R M) :
    Nat.card (A ⧸ B.comap A.subtype) =
      Nat.card (A.map e.toLinearMap ⧸
        (B.map e.toLinearMap).comap (A.map e.toLinearMap).subtype) := by
  refine Nat.card_congr (Submodule.Quotient.equiv _ _ (e.submoduleMap A) ?_).toEquiv
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨⟨y, hyA⟩, hyB, hyx⟩
    exact ⟨y, hyB, congrArg Subtype.val hyx⟩
  · rintro ⟨y, hyB, hyx⟩
    obtain ⟨y', hy'A, hy'⟩ := hx
    have hyy : y' = y := e.injective (hy'.trans hyx.symm)
    exact ⟨⟨y', hy'A⟩, show y' ∈ B from hyy ▸ hyB, Subtype.ext hy'⟩

variable {K₀ K₁ : Type*}
  [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
  [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
  (p : ℕ) [Fact p.Prime] {n : ℕ}

/-- Let `p` be a prime, `K₀` a nonarchimedean local field of characteristic `p`, and `K₁` a
nonarchimedean local field with `SolvableQuotient K₁ n` isomorphic to `SolvableQuotient K₀ n`, as a
topological group, by `α`, for some `1 ≤ n`. Then `K₁` has characteristic `p`. Otherwise
`ProPQuotient K₁ p` would be topologically finitely generated
(`LocalFieldReconstruction.isTopologicallyFinitelyGenerated_proPQuotient`), so its continuous
`ZMod p`-dual would be finite-dimensional (`TauCeti.finite_continuousZModDual`), and so would that
of `ProPQuotient K₀ p`, which `α` identifies with it through the duals of the solvable quotients,
while the latter is `ArtinSchreierQuotient K₀ p`, which is not
(`LocalFieldReconstruction.not_finite_artinSchreierQuotient`). -/
theorem charP_of_continuousMulEquiv_solvableQuotient [CharP K₀ p]
    (α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n) (hn : 1 ≤ n) : CharP K₁ p := by
  by_contra h
  have : NeZero (p : K₁) := ⟨fun h0 ↦ h ((CharP.charP_iff_prime_eq_zero Fact.out).mpr h0)⟩
  have := TauCeti.finite_continuousZModDual (p := p)
    (isTopologicallyFinitelyGenerated_proPQuotient K₁ p)
  have : Module.Finite (ZMod p) (TauCeti.continuousZModDual p (SolvableQuotient K₁ n)) :=
    Module.Finite.equiv (proPSolvableDualEquiv K₁ p hn)
  have : Module.Finite (ZMod p) (TauCeti.continuousZModDual p (SolvableQuotient K₀ n)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective
      (α.toContinuousMonoidHom.continuousZModDualMap (n := p))
      (ContinuousMulEquiv.continuousZModDualMap_bijective α))
  have : Module.Finite (ZMod p) (TauCeti.continuousZModDual p (ProPQuotient K₀ p)) :=
    Module.Finite.equiv (proPSolvableDualEquiv K₀ p hn).symm
  exact not_finite_artinSchreierQuotient K₀ p
    (Module.Finite.equiv (artinSchreierProPDualEquiv p).symm)

variable (K₀) in
/-- For a local field `K₀` of characteristic `p` and `1 ≤ n`, the characters of
`SolvableQuotient K₀ n` trivial on `solvableFiltration K₀ n v` for `(v : ℝ) = 2`, modulo those
trivial on it for `(v : ℝ) = 1`, are as many as the elements of the residue field `𝓀[K₀]`, as for
the maximal pro-`p` quotient
(`LocalFieldReconstruction.natCard_proPFiltrationOrth_two_quotient_one`). -/
theorem natCard_solvableFiltrationOrth_two_quotient_one [CharP K₀ p] (hn : 1 ≤ n) :
    Nat.card
      (solvableFiltrationOrth K₀ n p ⟨2, Set.mem_Ici.2 (neg_one_lt_zero.le.trans zero_le_two)⟩ ⧸
        (solvableFiltrationOrth K₀ n p
          ⟨1, Set.mem_Ici.2 (neg_one_lt_zero.le.trans zero_le_one)⟩).comap
          (solvableFiltrationOrth K₀ n p
            ⟨2, Set.mem_Ici.2 (neg_one_lt_zero.le.trans zero_le_two)⟩).subtype) =
      Nat.card 𝓀[K₀] := by
  rw [← natCard_proPFiltrationOrth_two_quotient_one K₀ p,
    natCard_quotient_comap_subtype_eq (proPSolvableDualEquiv K₀ p hn),
    map_proPSolvableDualEquiv_proPFiltrationOrth, map_proPSolvableDualEquiv_proPFiltrationOrth]

variable {p} in
/-- An isomorphism `α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n` of the solvable quotients
of two local fields of characteristic `p`, for `1 ≤ n`, that maps `solvableFiltration K₀ n v` onto
`solvableFiltration K₁ n v` for every `0 < (v : ℝ)` forces the residue fields to have the same
order: its transpose maps the characters trivial on the ramification subgroups of `K₁` onto those
of `K₀`, as for the maximal pro-`p` quotient
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem natCard_residueField_eq_of_solvableQuotient [CharP K₀ p] [CharP K₁ p]
    (α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n) (hn : 1 ≤ n)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (solvableFiltration K₀ n v).map (α : SolvableQuotient K₀ n →* SolvableQuotient K₁ n) =
        solvableFiltration K₁ n v) :
    Nat.card 𝓀[K₀] = Nat.card 𝓀[K₁] := by
  let T := LinearEquiv.ofBijective
    (α.toContinuousMonoidHom.continuousZModDualMap (n := p))
    (ContinuousMulEquiv.continuousZModDualMap_bijective α)
  have hT (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) (hv : 0 < (v : ℝ)) :
      (solvableFiltrationOrth K₁ n p v).map T.toLinearMap = solvableFiltrationOrth K₀ n p v := by
    ext ψ
    obtain ⟨χ, rfl⟩ := T.surjective ψ
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_solvableFiltrationOrth,
      mem_solvableFiltrationOrth, ← hα v hv]
    simp only [Subgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, T,
      LinearEquiv.ofBijective_apply, ContinuousMonoidHom.toMul_continuousZModDualMap_apply]
    rfl
  rw [← natCard_solvableFiltrationOrth_two_quotient_one K₀ p hn,
    ← natCard_solvableFiltrationOrth_two_quotient_one K₁ p hn,
    natCard_quotient_comap_subtype_eq T, hT ⟨2, _⟩ zero_lt_two, hT ⟨1, _⟩ zero_lt_one]

end ResidueField

/-! ## Reduction to automorphisms -/

section Reduction

variable {K₀ K₁ : Type*}
  [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
  [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Let `n` and `k` be levels. If every filtration-preserving automorphism `α'` of
`SolvableQuotient K₀ n` is induced at level `k` by an automorphism of `K₀`, as `hAut` says, then,
given a field isomorphism `f₀ : K₀ ≃+* K₁`, so is every filtration-preserving isomorphism
`α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n`: there is an isomorphism `θ` of algebraic
closures extending a field isomorphism `f : K₀ ≃+* K₁` such that, whenever `α` maps the image of `σ`
to that of `τ`, `conjugate hθ σ` and `τ` have the same image at level `k`. -/
theorem exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringEquiv {n k : ℕ} (f₀ : K₀ ≃+* K₁)
    (hAut : ∀ α' : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₀ n,
      (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
        (solvableFiltration K₀ n v).map (α' : SolvableQuotient K₀ n →* SolvableQuotient K₀ n) =
          solvableFiltration K₀ n v) →
      ∃ f : K₀ ≃+* K₀, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₀,
        ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₀ _ (f a),
          ∀ σ τ : Field.absoluteGaloisGroup K₀, α' (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient K₀ k) = QuotientGroup.mk τ)
    (α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (solvableFiltration K₀ n v).map (α : SolvableQuotient K₀ n →* SolvableQuotient K₁ n) =
        solvableFiltration K₁ n v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
          α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient K₁ k) = QuotientGroup.mk τ := by
  -- step 1
  obtain ⟨θ₀, hθ₀⟩ := exists_algebraicClosure_ringEquiv f₀
  -- step 2
  have hα' (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) (hv : 0 ≤ (v : ℝ)) :
      (solvableFiltration K₀ n v).map
          ((α.trans (solvableQuotientCongr hθ₀ n).symm :
              SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₀ n) :
            SolvableQuotient K₀ n →* SolvableQuotient K₀ n) =
        solvableFiltration K₀ n v := by
    have hc : ((α.trans (solvableQuotientCongr hθ₀ n).symm :
          SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₀ n) :
            SolvableQuotient K₀ n →* SolvableQuotient K₀ n) =
        ((solvableQuotientCongr hθ₀ n).symm : SolvableQuotient K₁ n →* SolvableQuotient K₀ n).comp
          (α : SolvableQuotient K₀ n →* SolvableQuotient K₁ n) :=
      MonoidHom.ext fun _ ↦ rfl
    rw [hc, ← Subgroup.map_map, hα v hv, map_solvableQuotientCongr_symm_solvableFiltration]
  -- step 3
  obtain ⟨f₁, θ₁, hθ₁, h₁⟩ := hAut _ hα'
  refine ⟨f₁.trans f₀, θ₁.trans θ₀, trans_apply_algebraMap hθ₁ hθ₀, fun σ τ hστ ↦ ?_⟩
  -- step 4
  have h' : (α.trans (solvableQuotientCongr hθ₀ n).symm) (QuotientGroup.mk σ) =
      QuotientGroup.mk (conjugate (symm_apply_algebraMap hθ₀) τ) := by
    rw [ContinuousMulEquiv.trans_apply, hστ, solvableQuotientCongr_symm_mk]
  rw [conjugate_trans hθ₁ hθ₀, ← solvableQuotientCongr_mk hθ₀ k, h₁ σ _ h',
    solvableQuotientCongr_mk, conjugate_conjugate_symm]

/-- The strong `m`-step solvable theorem in equal characteristic follows from its case for one
field, `hAut`. Let `K₀` be a local field of positive characteristic, `K₁` a local field, and
`α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)` a filtered isomorphism. The
residue characteristic `p` of `K₀` is prime and is the characteristic of `K₀`
(`LocalFieldReconstruction.fact_prime_of_ringChar_residueField`,
`LocalFieldReconstruction.charP_of_ringChar_ne_zero`), hence of `K₁`
(`LocalFieldReconstruction.charP_of_continuousMulEquiv_solvableQuotient`), and the two residue
fields have the same order (`LocalFieldReconstruction.natCard_residueField_eq_of_solvableQuotient`),
so `K₀` and `K₁` are isomorphic and
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringEquiv` applies
([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_isFiltered_of_automorphism (m : ℕ)
    (hAut : ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
      [IsNonarchimedeanLocalField E] (p : ℕ) [Fact p.Prime] [CharP E p]
      (α' : SolvableQuotient E (m + 3) ≃ₜ* SolvableQuotient E (m + 3)),
      (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
        (solvableFiltration E (m + 3) v).map
            (α' : SolvableQuotient E (m + 3) →* SolvableQuotient E (m + 3)) =
          solvableFiltration E (m + 3) v) →
      ∃ f : E ≃+* E, ∃ θ : AlgebraicClosure E ≃+* AlgebraicClosure E,
        ∃ hθ : ∀ a : E, θ (algebraMap E _ a) = algebraMap E _ (f a),
          ∀ σ τ : Field.absoluteGaloisGroup E, α' (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient E (m + 1)) =
              QuotientGroup.mk τ)
    (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
    (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (solvableFiltration K₀ (m + 3) v).map
          (α : SolvableQuotient K₀ (m + 3) →* SolvableQuotient K₁ (m + 3)) =
        solvableFiltration K₁ (m + 3) v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
          α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            (QuotientGroup.mk (conjugate hθ σ) : SolvableQuotient K₁ (m + 1)) =
              QuotientGroup.mk τ := by
  -- step 1
  obtain ⟨p, hp⟩ : ∃ p, ringChar 𝓀[K₀] = p := ⟨_, rfl⟩
  have := fact_prime_of_ringChar_residueField K₀ p hp
  have := charP_of_ringChar_ne_zero K₀ p h₀ hp
  -- step 2
  have hn : 1 ≤ m + 3 := by omega
  have := charP_of_continuousMulEquiv_solvableQuotient p α hn
  have hcard := natCard_residueField_eq_of_solvableQuotient α hn fun v hv ↦ hα v hv.le
  -- step 3
  obtain ⟨f₀⟩ := nonempty_ringEquiv_of_natCard_residueField_eq p hcard
  exact exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringEquiv f₀
    (fun α' hα' ↦ hAut K₀ p α' hα') α hα

end Reduction

end LocalFieldReconstruction
