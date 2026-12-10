import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration

/-!
# The targets

Every target of this repository, stated over Mathlib and Tau Ceti alone, each `sorry`. The
definitions are those of `ELFReconstruction.Basic`, restated here verbatim, so that this file
imports nothing of the repository and Comparator can check `ELFReconstruction.Main` against it.
-/

namespace ELFReconstruction

/-- The closed `m`th derived subgroup `G_K^{[m]}` of the absolute Galois group `G_K`: the closure
of its `m`th derived subgroup. -/
noncomputable abbrev closedDerived (K : Type*) [Field K] (m : ℕ) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  (Subgroup.derivedSeries (Field.absoluteGaloisGroup K) m).topologicalClosure

/-- `G_K^{[m]}` is normal, as the closure of a normal subgroup. -/
instance closedDerived_normal (K : Type*) [Field K] (m : ℕ) : (closedDerived K m).Normal :=
  haveI := Subgroup.derivedSeries_normal (Field.absoluteGaloisGroup K) m
  Subgroup.is_normal_topologicalClosure _

/-- The maximal `m`-step solvable quotient `G_K^{m} = G_K / G_K^{[m]}`, with the quotient
topology. -/
abbrev SolvableQuotient (K : Type*) [Field K] (m : ℕ) : Type _ :=
  Field.absoluteGaloisGroup K ⧸ closedDerived K m

/-- The image filtration: `G_K^{m} (v)` is the image in `G_K^{m}` of the upper ramification group
`G_K (v)`. -/
noncomputable def filtration (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m : ℕ)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    Subgroup (SolvableQuotient K m) :=
  (TauCeti.localAbsoluteUpperRamificationGroup K v).map (QuotientGroup.mk' (closedDerived K m))

/-- A continuous isomorphism `α : G_{K∘}^{m} ≃ₜ* G_{K∙}^{m}` is filtered when
`α (G_{K∘}^{m} (v)) = G_{K∙}^{m} (v)` for every `v ≥ 0`, the same `v` on both sides. -/
def IsFiltered {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] {m : ℕ}
    (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) : Prop :=
  ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
    (filtration K₀ m v).map (α : SolvableQuotient K₀ m →* SolvableQuotient K₁ m) =
      filtration K₁ m v

/-- An element `σ` of `G_K`, as the automorphism of `AlgebraicClosure K` over `K` that it is. -/
def galoisAut {K : Type*} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  σ

/-- The conjugate `θ σ θ⁻¹ ∈ G_{K∙}` of `σ ∈ G_{K∘}` along an isomorphism `θ` of algebraic closures
that extends the field isomorphism `f`, as `hθ` says. -/
noncomputable def conjugate {K₀ K₁ : Type*} [Field K₀] [Field K₁] (f : K₀ ≃+* K₁)
    (θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (σ : Field.absoluteGaloisGroup K₀) : Field.absoluteGaloisGroup K₁ :=
  AlgEquiv.ofRingEquiv (f := (θ.symm.trans (galoisAut σ).toRingEquiv).trans θ) fun b => by
    have h := hθ (f.symm b)
    rw [RingEquiv.apply_symm_apply] at h
    simp only [RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv]
    rw [← h, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- The class of `α : G_{K∘}^{m} ≃ₜ* G_{K∙}^{m}` is geometric: `α` is `σ ↦ θ σ θ⁻¹` for an
isomorphism `θ` of algebraic closures extending a continuous field isomorphism `f : K₀ ≃+* K₁`,
so that its class is `η^{m} (f)`. -/
def IsGeometric {K₀ K₁ : Type*} [Field K₀] [TopologicalSpace K₀] [Field K₁]
    [TopologicalSpace K₁] {m : ℕ} (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) :
    Prop :=
  ∃ f : K₀ ≃+* K₁, Continuous f ∧ ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
    ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
      ∀ σ : Field.absoluteGaloisGroup K₀,
        α (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate f θ hθ σ)

/-- `η^{m} : Isom (K∘, K∙) → Out_filt (G_{K∘}^{m}, G_{K∙}^{m})` is surjective: every filtered
isomorphism `G_{K∘}^{m} ≃ₜ* G_{K∙}^{m}` has a geometric class. -/
def EtaSurjective (K₀ K₁ : Type*) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] (m : ℕ) : Prop :=
  ∀ α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m, IsFiltered α → IsGeometric α

/-- `η^{m}` is injective: continuous field isomorphisms `f`, `f' : K₀ ≃+* K₁` with the same class,
that is, with extensions `θ`, `θ'` inducing the same isomorphism of `G^{m}`, are equal. -/
def EtaInjective (K₀ K₁ : Type*) [Field K₀] [TopologicalSpace K₀] [Field K₁]
    [TopologicalSpace K₁] (m : ℕ) : Prop :=
  ∀ f f' : K₀ ≃+* K₁, Continuous f → Continuous f' →
    ∀ (θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁)
      (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
      (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a)),
      (∀ σ : Field.absoluteGaloisGroup K₀,
        (QuotientGroup.mk (conjugate f θ hθ σ) : SolvableQuotient K₁ m) =
          QuotientGroup.mk (conjugate f' θ' hθ' σ)) →
        f = f'

/-- The field `K^{m}`: the elements of the separable closure `K^{sep}` of `K` in
`AlgebraicClosure K` fixed by `G_K^{[m]}`, so that `G_K^{m} = Gal (K^{m} / K)`. -/
noncomputable abbrev solvableField (K : Type*) [Field K] (m : ℕ) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.fixedField (closedDerived K m) ⊓ separableClosure K (AlgebraicClosure K)

/-- An isomorphism `θ : K∘^{r} ≃+* K∙^{r}` realizes `α : G_{K∘}^{n} ≃ₜ* G_{K∙}^{n}` at level `r`:
`θ (K∘) = K∙`, and `α_{r} (σ) = θ σ θ⁻¹` for every `σ`, where `α_{r}` is the isomorphism `α`
induces on `G^{r}`, read on `K^{r}`: `τ (θ x) = θ (σ x)` whenever `α` maps the image of `σ` to that
of `τ`. -/
def Realizes {K₀ K₁ : Type*} [Field K₀] [Field K₁] {n r : ℕ}
    (α : SolvableQuotient K₀ n ≃ₜ* SolvableQuotient K₁ n)
    (θ : solvableField K₀ r ≃+* solvableField K₁ r) : Prop :=
  (∃ f : K₀ ≃+* K₁, ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) ∧
    ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
      α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
        ∀ x y : solvableField K₀ r,
          galoisAut σ x = y → galoisAut τ (θ x) = θ y

end ELFReconstruction

/-!
# Metabelian geometricity and reconstruction with a loss of two levels

For equicharacteristic local fields `K∘`, `K∙`: (a) is `η²` bijective? (b) does every filtered
isomorphism `G_{K∘}^{m + 3} ≃ₜ* G_{K∙}^{m + 3}` induce at level `m + 1` an isomorphism realized by
a field isomorphism `K∘^{m + 1} ≃+* K∙^{m + 1}` mapping `K∘` onto `K∙`, and (b′) is that
isomorphism unique? These are the equal-characteristic counterparts of
[Hyeon 2025, Thms. 1.4 and 1.5][Hyeon2025]. Each part is a proposition `question_x` with its two
decided forms `question_x_yes` and `question_x_no`; the answer is the one proved.

## References

* [Hyeon2025] S.-H. Hyeon, *The `m`-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
-/

namespace ELFReconstruction.MetabelianLossOfTwoLevels

open ELFReconstruction

/-- Part (a): is `η²` bijective for all equicharacteristic local fields `K∘`, `K∙`? -/
def question_a : Prop :=
  ∀ (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
      EtaSurjective K₀ K₁ 2 ∧ EtaInjective K₀ K₁ 2

/-- Part (a), answered yes: `η²` is bijective for all equicharacteristic local fields. -/
theorem question_a_yes : question_a :=
  sorry

/-- Part (a), answered no: `η²` fails to be bijective for some equicharacteristic local fields. -/
theorem question_a_no : ¬ question_a :=
  sorry

/-- Part (b), first clause: does `S (m + 3, m + 1)` hold for every `m ≥ 0`, that is, does every
filtered isomorphism `α : G_{K∘}^{m + 3} ≃ₜ* G_{K∙}^{m + 3}` have an isomorphism
`θ : K∘^{m + 1} ≃+* K∙^{m + 1}` with `θ (K∘) = K∙` realizing the isomorphism it induces at level
`m + 1`? -/
def question_b : Prop :=
  ∀ (m : ℕ) (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
      ∀ α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3), IsFiltered α →
        ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ

/-- Part (b), first clause, answered yes: `S (m + 3, m + 1)` holds for every `m ≥ 0`. -/
theorem question_b_yes : question_b :=
  sorry

/-- Part (b), first clause, answered no: `S (m + 3, m + 1)` fails for some `m ≥ 0`. -/
theorem question_b_no : ¬ question_b :=
  sorry

/-- Part (b), second clause: is the realizing `θ_{m + 1}` unique when `m ≥ 1`, and its restriction
`θ₁ |_{K∘}` unique when `m = 0`? -/
def question_b' : Prop :=
  ∀ (m : ℕ) (K₀ K₁ : Type) [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁], ringChar K₀ ≠ 0 → ringChar K₁ ≠ 0 →
      ∀ α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3), IsFiltered α →
        ∀ θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1),
          Realizes α θ → Realizes α θ' →
            (1 ≤ m → θ = θ') ∧
              (m = 0 → ∀ a : K₀, θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a))

/-- Part (b), second clause, answered yes: `θ_{m + 1}` is unique for `m ≥ 1`, and `θ₁ |_{K∘}` is
unique for `m = 0`. -/
theorem question_b'_yes : question_b' :=
  sorry

/-- Part (b), second clause, answered no: uniqueness fails for some `m`. -/
theorem question_b'_no : ¬ question_b' :=
  sorry

end ELFReconstruction.MetabelianLossOfTwoLevels
