import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration

/-!
# Solvable quotients of the absolute Galois group of a local field, and their isomorphisms

The objects the statements of this repository are made over: the maximal `m`-step solvable
quotient `G_K^{m} = G_K / G_K^{[m]}` of the absolute Galois group of a nonarchimedean local field
`K`, with the image `G_K^{m} (v)` of the upper ramification filtration; the isomorphisms between two
of them that preserve it; the map `η^{m}` from field isomorphisms to their classes; and what it
means for a field isomorphism to realize a group isomorphism.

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
* `solvableField K m` and `Realizes α θ`: the field `K^{m}` of the elements of `K^{sep}` fixed by
  `G_K^{[m]}`, and the statement that an isomorphism `θ : K∘^{r} ≃+* K∙^{r}` maps `K∘` onto `K∙`
  and induces the isomorphism of `G^{r}` that `α` induces.

## Implementation notes

* A nonarchimedean local field is a field `K` with `[ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]`: equicharacteristic when `ringChar K ≠ 0`, mixed characteristic
  when `ringChar K = 0`. Mathlib's class says that the topology is the valuation's and is locally
  compact and not discrete, which for a field is being complete for a discrete valuation with
  finite residue field. The fields of the statements range over `Type`: every local field is
  isomorphic to one there, and every notion here is carried across a field isomorphism.
* `G_K` is `Field.absoluteGaloisGroup K`, the automorphisms of `AlgebraicClosure K` over `K` with
  the Krull topology, not `Gal (K^sep / K)`. Restriction to the separable closure is an isomorphism
  of topological groups, since a purely inseparable extension has no automorphism over its base,
  and every finite Galois subextension, through which the filtration is read, lies in `K^sep`.
* `closedDerived K m` is the closure of `Subgroup.derivedSeries G_K m`. It is the question's
  closed derived series `G^{[m + 1]} = closure [G^{[m]}, G^{[m]}]`: by induction on `m`, since the
  commutator of two elements of a closure is a limit of commutators, so lies in the closure of the
  commutator subgroup.
* The filtration is `TauCeti.localAbsoluteUpperRamificationGroup K v`, in Serre's normalization,
  indexed by `v ∈ [-1, ∞)` with `G_K (0)` the inertia group: `σ ∈ G_K (v)` exactly when the
  restriction of `σ` to every finite Galois subextension `M` lies in `Gal (M / K)^{v}`
  ([Serre 1979, Chap. IV, §3][Serre1979]). The statements ask for `v ≥ 0`, as the question does.
* A continuous group isomorphism of the profinite groups `G^{m}` is a `ContinuousMulEquiv`: a
  continuous bijection between compact Hausdorff spaces has a continuous inverse.
* `InducesIdentityAt` does not form the induced automorphism: a continuous automorphism of
  `G_K^{n}` preserves each closed derived subgroup, and the induced map is the identity exactly
  when `σ` and `τ` have the same image whenever `α` maps the image of `σ` to that of `τ`.
* `Out_filt` and `η^{m}` are not formed as quotients. The class `η^{m} (f)` consists exactly of the
  isomorphisms `σ ↦ θ σ θ⁻¹` of `G^{m}` for the isomorphisms `θ` of algebraic closures extending
  `f`: two extensions differ by an element of `G_{K∙}`, which acts on `G_{K∙}^{m}` as an inner
  automorphism, and every inner automorphism arises so. An isomorphism `K∘^{m} → K∙^{m}` extending
  `f` extends in turn to the algebraic closures, and such an extension restricts to one, so the
  question's extensions to `K^{m}` give the same class. Hence the class of `α` is geometric
  exactly when `IsGeometric α` holds, and `η^{m} (f) = η^{m} (f')` exactly when some extensions of
  `f` and `f'` give the same isomorphism of `G^{m}`, which is how `EtaInjective` reads it.
* `K^{m}` is taken inside `K^{sep} = separableClosure K (AlgebraicClosure K)`, as the question
  takes it, and not as the whole fixed field of `G_K^{[m]}` in `AlgebraicClosure K`. Every
  automorphism over `K` fixes every purely inseparable element (`x^{p^n} ∈ K` forces
  `σ (x)^{p^n} = x^{p^n}`), so in characteristic `p` that fixed field is the perfect closure of
  `K^{m}`; `solvableField K 0` would be the perfect closure of `K`, not `K`.
* `Realizes` does not form the induced `α_{m + 1}`. The equation `α_{m + 1} (σ) = θ σ θ⁻¹` is asked
  of every `σ ∈ G_{K∘}` and every `τ ∈ G_{K∙}` whose images in `G^{m + 3}` correspond under `α`,
  since the image of `τ` in `G^{m + 1}` is then `α_{m + 1}` of that of `σ`, and it is read on
  `K^{m + 1}`, where both act: `τ (θ x) = θ (σ x)`.
* `θ (K∘) = K∙` is the existence of a field isomorphism `f : K₀ ≃+* K₁` with
  `θ ∘ algebraMap = algebraMap ∘ f`, so `θ` maps `K∘` onto `K∙`; the question does not ask `f` to be
  continuous, and neither does `Realizes`.

## References

* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

namespace LocalFieldReconstruction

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

end LocalFieldReconstruction
