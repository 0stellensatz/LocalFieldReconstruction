import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration

/-!
# Solvable quotients of the absolute Galois group of a local field, and their isomorphisms

The maximal `m`-step solvable quotient `G_K^{m} = G_K / G_K^{[m]}` of the absolute Galois group of
a nonarchimedean local field `K`, with the image `G_K^{m} (v)` of the upper ramification
filtration, the isomorphisms between two of them that preserve it, and the map `η^{m}` from field
isomorphisms to their classes.

## Main definitions

* `closedDerived K m`, `SolvableQuotient K m`: `G_K^{[m]}`, the closure of the `m`th derived
  subgroup, and `G_K^{m}`.
* `filtration K m v`: `G_K^{m} (v)`, the image of `TauCeti.localAbsoluteUpperRamificationGroup K v`,
  in Serre's normalization.
* `IsFiltered α`: a continuous isomorphism `α : G_{K∘}^{m} ≃ₜ* G_{K∙}^{m}` with
  `α (G_{K∘}^{m} (v)) = G_{K∙}^{m} (v)` for every `v ≥ 0`; for `K∘ = K∙`, a filtration-preserving
  automorphism.
* `IsInner α`: an automorphism of `G_K^{m}` that is conjugation by an element.
* `InducesIdentityAt α r`: the automorphism `α` of `G_K^{n}` induces the identity on `G_K^{r}`.
* `conjugate f θ hθ σ` and `IsGeometric α`: the conjugate `θ σ θ⁻¹` along an isomorphism `θ` of
  algebraic closures extending a field isomorphism `f`, and the statement that `α` is one of these,
  read in `G^{m}`, for a continuous `f`; that is, that the class of `α` is geometric.
* `EtaSurjective K₀ K₁ m` and `EtaInjective K₀ K₁ m`: the two halves of the bijectivity of `η^{m}`.

## Implementation notes

* `InducesIdentityAt` does not form the induced automorphism: a continuous automorphism of
  `G_K^{n}` preserves each closed derived subgroup, and the induced map is the identity exactly
  when `σ` and `τ` have the same image whenever `α` maps the image of `σ` to that of `τ`.
* `G_K` is `Field.absoluteGaloisGroup K`, the automorphisms of `AlgebraicClosure K` over `K` with
  the Krull topology, not `Gal (K^sep / K)`. Restriction to the separable closure is an isomorphism
  of topological groups, since a purely inseparable extension has no automorphism over its base.
* `Out_filt` and `η^{m}` are not formed as quotients. The class `η^{m} (f)` consists exactly of the
  isomorphisms `σ ↦ θ σ θ⁻¹` of `G^{m}` for the isomorphisms `θ` of algebraic closures extending
  `f`: two extensions differ by an element of `G_{K∙}`, which acts on `G_{K∙}^{m}` as an inner
  automorphism, and every inner automorphism arises so. An isomorphism `K∘^{m} → K∙^{m}` extending
  `f` extends in turn to the algebraic closures, and such an extension restricts to one, so the
  question's extensions to `K^{m}` give the same class. Hence the class of `α` is geometric
  exactly when `IsGeometric α` holds, and `η^{m} (f) = η^{m} (f')` exactly when some extensions of
  `f` and `f'` give the same isomorphism of `G^{m}`, which is how `EtaInjective` reads it.
-/

namespace EtaSurjectivity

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
`α (G_{K∘}^{m} (v)) = G_{K∙}^{m} (v)` for every `v ≥ 0`, the same `v` on both sides; for
`K∘ = K∙`, a filtration-preserving automorphism of `G_K^{m}`. -/
def IsFiltered {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
    [IsNonarchimedeanLocalField K₁] {m : ℕ}
    (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) : Prop :=
  ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
    (filtration K₀ m v).map (α : SolvableQuotient K₀ m →* SolvableQuotient K₁ m) =
      filtration K₁ m v

/-- `α` is inner: conjugation by an element `g` of `G_K^{m}`. -/
def IsInner {K : Type*} [Field K] {m : ℕ}
    (α : SolvableQuotient K m ≃ₜ* SolvableQuotient K m) : Prop :=
  ∃ g : SolvableQuotient K m, ∀ x, α x = g * x * g⁻¹

/-- The automorphism that `α` of `G_K^{n}` induces on `G_K^{r}` is the identity: whenever `α`
maps the image of `σ` to that of `τ`, `σ` and `τ` have the same image in `G_K^{r}`. -/
def InducesIdentityAt {K : Type*} [Field K] {n : ℕ}
    (α : SolvableQuotient K n ≃ₜ* SolvableQuotient K n) (r : ℕ) : Prop :=
  ∀ σ τ : Field.absoluteGaloisGroup K, α (QuotientGroup.mk σ) = QuotientGroup.mk τ →
    (QuotientGroup.mk σ : SolvableQuotient K r) = QuotientGroup.mk τ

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

end EtaSurjectivity
