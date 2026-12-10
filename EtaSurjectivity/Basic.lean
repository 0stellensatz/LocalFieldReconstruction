import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration

/-!
# Solvable quotients of the absolute Galois group of a local field, and their automorphisms

The maximal `m`-step solvable quotient `G_K^{m} = G_K / G_K^{[m]}` of the absolute Galois group of
a nonarchimedean local field `K`, with the image `G_K^{m} (v)` of the upper ramification
filtration, and the automorphisms of `G_K^{m}` that preserve it.

## Main definitions

* `closedDerived K m`, `SolvableQuotient K m`: `G_K^{[m]}`, the closure of the `m`th derived
  subgroup, and `G_K^{m}`.
* `filtration K m v`: `G_K^{m} (v)`, the image of `TauCeti.localAbsoluteUpperRamificationGroup K v`,
  in Serre's normalization.
* `IsFiltered α`, `IsInner α`: a continuous automorphism of `G_K^{m}` preserving every `G_K^{m} (v)`
  with `v ≥ 0`, and one that is conjugation by an element.
* `InducesIdentityAt α r`: the automorphism `α` of `G_K^{n}` induces the identity on `G_K^{r}`.

## Implementation notes

* `InducesIdentityAt` does not form the induced automorphism: a continuous automorphism of
  `G_K^{n}` preserves each closed derived subgroup, and the induced map is the identity exactly
  when `σ` and `τ` have the same image whenever `α` maps the image of `σ` to that of `τ`.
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

/-- A continuous automorphism `α` of `G_K^{m}` is filtration-preserving when
`α (G_K^{m} (v)) = G_K^{m} (v)` for every `v ≥ 0`. -/
def IsFiltered {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {m : ℕ}
    (α : SolvableQuotient K m ≃ₜ* SolvableQuotient K m) : Prop :=
  ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
    (filtration K m v).map (α : SolvableQuotient K m →* SolvableQuotient K m) = filtration K m v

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

end EtaSurjectivity
