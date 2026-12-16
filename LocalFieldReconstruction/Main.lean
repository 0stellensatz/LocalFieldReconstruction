import Mathlib
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
import LocalFieldReconstruction.Basic

/-!
# Anabelian reconstruction of nonarchimedean local fields

The targets of the repository, documented, to be proved, in three parts:

* *Reconstruction from the absolute Galois group*: the published theorems of Mochizuki in mixed
  characteristic and of Abrashkin in equal characteristic, for `Field.absoluteGaloisGroup K`.
* *Reconstruction from the maximal pro-`p` quotient*: Abrashkin's theorem for
  `ProPQuotient K p`.
* *The `m`-step solvable theory*: for the maximal `m`-step solvable quotients
  `SolvableQuotient K m`, the published theorems of Hyeon in mixed characteristic, the failure of
  the surjectivity of η² and η³ and its return from η⁴ on, and the reconstruction with a loss of
  two levels in equal characteristic.
-/

/-! ## Reconstruction from the absolute Galois group -/

section Absolute

/-!
### The absolute Galois group determines a local field: mixed characteristic

For finite extensions `K₀`, `K₁` of `ℚ_[p]`, the map from the field isomorphisms `K₀ ≃+* K₁` to the
outer isomorphisms `Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` that respect the
upper ramification groups of positive index is a bijection
([Mochizuki 1997, Thm. 4.2][Mochizuki1997]).

#### Main statements

* `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`: the surjectivity, every filtered isomorphism
  being induced by a continuous field isomorphism.
* `eq_of_conjugate_eq_of_ringChar_eq_zero`: the injectivity.

The namespace `LocalFieldReconstruction.Galois` is shared with the equal-characteristic statement,
below, and with `exists_ringEquiv_eq_conjugate`, the two cases together.

#### Implementation notes

* A finite extension of `ℚ_[p]` is a field `K` with `[ValuativeRel K]`, `[TopologicalSpace K]` and
  `[IsNonarchimedeanLocalField K]`, and `ringChar K = 0`. That `K₀` and `K₁` lie over the same
  `ℚ_[p]`, as the source has it, is the equality of the characteristics of the residue fields
  `IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))`; the injectivity needs
  no such hypothesis, since an isomorphism `K₀ ≃+* K₁` exists in it.
* The isomorphisms of the source are the `ℚ_[p]`-algebra isomorphisms, which are all field
  isomorphisms, every one of them continuous. The surjectivity asks the field isomorphism to be
  continuous; the injectivity does not.
* The filtration is asked to be respected at the indices `v` with `0 < (v : ℝ)`, as the source asks,
  not at `0` also: the inertia group is not required to be preserved, which the source recovers from
  the group alone [Mochizuki 1997, Cor. 1.3][Mochizuki1997].
* Outer isomorphisms are not formed as a quotient, as for ηᵐ (`LocalFieldReconstruction.Basic`): the
  inner automorphisms are absorbed by the choice of the extension `θ` of `f` to the algebraic
  closures, in the surjectivity as in the injectivity.

#### References

* [Mochizuki1997] S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*,
  Internat. J. Math. **8** (1997), no. 4, 499–506.
-/

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Every isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting
the upper ramification groups of positive index, between finite extensions `K₀`, `K₁` of `ℚ_[p]`,
is conjugation by an isomorphism `θ` of algebraic closures extending a continuous field isomorphism
`f : K₀ ≃+* K₁` ([Mochizuki 1997, Thm. 4.2][Mochizuki1997]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
    (h₁ : ringChar K₁ = 0)
    (hp : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) =
      ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₁))))
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, Continuous f ∧ ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate f θ hθ σ :=
  sorry

/-- Field isomorphisms `f f' : K₀ ≃+* K₁` between finite extensions of `ℚ_[p]`, with extensions `θ`,
`θ'` to the algebraic closures by which they induce the same isomorphism of absolute Galois groups,
are equal ([Mochizuki 1997, Thm. 4.2][Mochizuki1997]). -/
theorem eq_of_conjugate_eq_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0) (h₁ : ringChar K₁ = 0)
    {f f' : K₀ ≃+* K₁} {θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a))
    (h : ∀ σ, conjugate f θ hθ σ = conjugate f' θ' hθ' σ) :
    f = f' :=
  sorry

end LocalFieldReconstruction.Galois

/-!
### The absolute Galois group determines a local field: equal characteristic

For equicharacteristic local fields `K₀`, `K₁` of the same characteristic, every isomorphism
`Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` that respects the upper ramification
filtrations is induced by a continuous field isomorphism `K₀ ≃+* K₁`: proved for `p ≠ 2` in
[Abrashkin 2000, Thm. A][Abrashkin2000], and for every `p` deduced from
[Abrashkin 2010, Thm. A][Abrashkin2010], the statement for the maximal `p`-extensions, as remarked
there [Abrashkin 2010, p.2][Abrashkin2010].

#### Main statements

* `exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero`: every filtered isomorphism is induced by a
  continuous field isomorphism.
* `exists_ringEquiv_eq_conjugate`: the same for local fields of the same characteristic and residue
  characteristic, with this case and Mochizuki's together, proved from them.

#### Implementation notes

* An equicharacteristic local field is a field `K` with `[ValuativeRel K]`, `[TopologicalSpace K]`
  and `[IsNonarchimedeanLocalField K]`, and `ringChar K ≠ 0`; that its residue characteristic is the
  `p` of the source is `ringChar K`, and `ringChar K₁ = ringChar K₀` says that the source's `p` is
  shared.
* The filtration is asked to be respected at the indices `v` with `0 ≤ (v : ℝ)`, as the source asks.
* The field isomorphism is asked to be continuous, as in the source: in positive characteristic a
  field isomorphism need not be.
* Only the existence is stated, as the source states it; the uniqueness of `f` is not.
* The theorem of the source for the maximal `p`-extensions, with their Galois groups, is stated in
  `LocalFieldReconstruction.GaloisProP`, below.

#### References

* [Abrashkin2000] V. A. Abrashkin, *On a local analogue of the Grothendieck conjecture*, Internat.
  J. Math. **11** (2000), no. 2, 133–175.
* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Every isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting
the upper ramification filtrations, between equicharacteristic local fields `K₀`, `K₁` of the same
characteristic, is conjugation by an isomorphism `θ` of algebraic closures extending a continuous
field isomorphism `f : K₀ ≃+* K₁` ([Abrashkin 2010, p.2][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ = ringChar K₀)
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, Continuous f ∧ ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate f θ hθ σ :=
  sorry

/-- Every isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting
the upper ramification filtrations, between local fields `K₀`, `K₁` of the same characteristic and
the same residue characteristic, is conjugation by an isomorphism `θ` of algebraic closures
extending a continuous field isomorphism `f : K₀ ≃+* K₁`: the two cases
`exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero` ([Mochizuki 1997, Thm. 4.2][Mochizuki1997]) and
`exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero` ([Abrashkin 2010, p.2][Abrashkin2010])
together. -/
theorem exists_ringEquiv_eq_conjugate (hchar : ringChar K₀ = ringChar K₁)
    (hp : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) =
      ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₁))))
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, Continuous f ∧ ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate f θ hθ σ := by
  by_cases h₀ : ringChar K₀ = 0
  · exact exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero K₀ K₁ h₀ (hchar ▸ h₀) hp α
      fun v hv => hα v hv.le
  · exact exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero K₀ K₁ h₀ hchar.symm α hα

end LocalFieldReconstruction.Galois

end Absolute

/-! ## Reconstruction from the maximal pro-`p` quotient -/

section ProP

/-!
### The maximal pro-`p` quotient determines a local field

For local fields `K₀`, `K₁` of the same residue characteristic `p`, in any characteristic, every
isomorphism `ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` of the Galois groups of the maximal
`p`-extensions that respects the upper ramification filtrations is induced by an isomorphism of
the maximal `p`-extensions mapping `K₀` onto `K₁` ([Abrashkin 2010, Thm. A][Abrashkin2010]).

#### Main statements

* `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`: every filtered isomorphism is induced by an
  isomorphism of the maximal `p`-extensions extending a continuous field isomorphism, for `K₀` of
  characteristic zero, proved through the field-of-norms functor
  [Abrashkin 2010, §7][Abrashkin2010].
* `exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero`: the same for `K₀` of positive
  characteristic [Abrashkin 2010, §6][Abrashkin2010].
* `exists_ringEquiv_eq_conjugate`: the two cases together, proved from them.

#### Implementation notes

* A local field of residue characteristic `p` is a field `K` with `[ValuativeRel K]`,
  `[TopologicalSpace K]` and `[IsNonarchimedeanLocalField K]` whose residue field
  `IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))` has characteristic `p`;
  `ringChar K` is not restricted, as in the source.
* The two cases restrict the characteristic of `K₀` alone, as the source's §6 and §7 do: each
  deduces that `K₁` has the same characteristic, from the isomorphism of the abelianizations.
* The source asks for a continuous isomorphism of the maximal `p`-extensions mapping `K₀` onto
  `K₁`. That is stated as an isomorphism `θ : pExtension K₀ p ≃+* pExtension K₁ p` extending a
  continuous `f : K₀ ≃+* K₁`: the valuation of `K₀` extends uniquely to the algebraic extension
  `pExtension K₀ p`, so `θ` is continuous exactly when `f` is.
* That `g` is the isomorphism `θ` induces is stated as `Realizes` states it, without forming the
  induced isomorphism (`LocalFieldReconstruction.Basic`).
* Only the existence is stated, as the source states it.

#### References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

namespace LocalFieldReconstruction.GaloisProP

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, between local fields `K₀`, `K₁` of residue characteristic `p` with `K₀`
of characteristic zero, is induced by an isomorphism `θ : pExtension K₀ p ≃+* pExtension K₁ p`
extending a continuous field isomorphism `f : K₀ ≃+* K₁`
([Abrashkin 2010, Thm. A, §7][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero (p : ℕ) (hK : ringChar K₀ = 0)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (h₁ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₁))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, Continuous f ∧ ∃ θ : pExtension K₀ p ≃+* pExtension K₁ p,
      (∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) ∧
        ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
          g (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            ∀ x y : pExtension K₀ p, galoisAut σ x = y → galoisAut τ (θ x) = θ y :=
  sorry

/-- Every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, between local fields `K₀`, `K₁` of residue characteristic `p` with `K₀`
of positive characteristic, is induced by an isomorphism `θ : pExtension K₀ p ≃+* pExtension K₁ p`
extending a continuous field isomorphism `f : K₀ ≃+* K₁`
([Abrashkin 2010, Thm. A, §6][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero (p : ℕ) (hK : ringChar K₀ ≠ 0)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (h₁ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₁))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, Continuous f ∧ ∃ θ : pExtension K₀ p ≃+* pExtension K₁ p,
      (∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) ∧
        ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
          g (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            ∀ x y : pExtension K₀ p, galoisAut σ x = y → galoisAut τ (θ x) = θ y :=
  sorry

/-- Every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, between local fields `K₀`, `K₁` of residue characteristic `p`, is
induced by an isomorphism `θ : pExtension K₀ p ≃+* pExtension K₁ p` of the maximal `p`-extensions
extending a continuous field isomorphism `f : K₀ ≃+* K₁`: `galoisAut τ (θ x) = θ y` whenever
`galoisAut σ x = y` and `g` maps the image of `σ` to that of `τ`
([Abrashkin 2010, Thm. A][Abrashkin2010]): the cases
`exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero` and
`exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero` together. -/
theorem exists_ringEquiv_eq_conjugate (p : ℕ)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (h₁ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₁))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, Continuous f ∧ ∃ θ : pExtension K₀ p ≃+* pExtension K₁ p,
      (∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a)) ∧
        ∀ (σ : Field.absoluteGaloisGroup K₀) (τ : Field.absoluteGaloisGroup K₁),
          g (QuotientGroup.mk σ) = QuotientGroup.mk τ →
            ∀ x y : pExtension K₀ p, galoisAut σ x = y → galoisAut τ (θ x) = θ y := by
  by_cases hK : ringChar K₀ = 0
  · exact exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero K₀ K₁ p hK h₀ h₁ g hg
  · exact exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero K₀ K₁ p hK h₀ h₁ g hg

end LocalFieldReconstruction.GaloisProP

end ProP

/-! ## The `m`-step solvable theory -/

section MStepSolvable

/-!
### Mixed-characteristic local fields are determined by their metabelian quotients

For mixed-characteristic local fields `K₀`, `K₁`, a filtered isomorphism
`SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2` forces `K₀` and `K₁` to be isomorphic
([Hyeon 2025, Thm. 1.4][Hyeon2025]).

#### Main statements

* `nonempty_ringEquiv_of_isFiltered`: `K₀` and `K₁` are isomorphic.

#### Implementation notes

* A mixed-characteristic local field is a field `K` with `[ValuativeRel K]`, `[TopologicalSpace K]`
  and `[IsNonarchimedeanLocalField K]`, and `ringChar K = 0`. The residue characteristics are not
  asked to agree: the source does not ask it.
* The filtered isomorphisms of the source respect the upper ramification groups of every index
  `v ≥ 0`, which is `IsFiltered`.
* The source asserts only that an isomorphism `K₀ ≃+* K₁` exists, with no relation to `α`, and so
  does the statement.

#### References

* [Hyeon2025] S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
-/

namespace LocalFieldReconstruction.MetabelianMixedChar

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Mixed-characteristic local fields `K₀`, `K₁` with a filtered isomorphism
`SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2` are isomorphic
([Hyeon 2025, Thm. 1.4][Hyeon2025]). -/
theorem nonempty_ringEquiv_of_isFiltered (h₀ : ringChar K₀ = 0) (h₁ : ringChar K₁ = 0)
    (α : SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2) (hα : IsFiltered α) :
    Nonempty (K₀ ≃+* K₁) :=
  sorry

end LocalFieldReconstruction.MetabelianMixedChar

/-!
### Reconstruction with a loss of two levels in mixed characteristic

For mixed-characteristic local fields `K₀`, `K₁`, every filtered isomorphism
`SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)` induces at level `m + 1` an
isomorphism realized by a field isomorphism `solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)`
mapping `K₀` onto `K₁`, unique for `1 ≤ m` and unique on `K₀` for `m = 0`
([Hyeon 2025, Thm. 1.5][Hyeon2025]).

#### Main statements

* `exists_realizes_of_isFiltered_of_ringChar_eq_zero`: the existence of the realizing isomorphism.
* `eq_of_realizes_of_realizes_of_ringChar_eq_zero`,
  `apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero`: its uniqueness, for `1 ≤ m`
  (part (i)) and on `K₀` for `m = 0` (part (ii)).

#### Implementation notes

* The statements share the namespace `LocalFieldReconstruction.MetabelianLossOfTwoLevels` with
  their equal-characteristic counterparts, stated below, and are those with `ringChar K = 0` in
  place of `ringChar K ≠ 0`, told apart by the suffixes `_of_ringChar_eq_zero` and
  `_of_ringChar_ne_zero`; the conventions recorded there apply.
* The source's identity between the isomorphism `α` induces at level `m + 1` and conjugation by `θ`
  is stated through `Realizes`, without forming the induced isomorphism
  (`LocalFieldReconstruction.Basic`).

#### References

* [Hyeon2025] S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
-/

namespace LocalFieldReconstruction.MetabelianLossOfTwoLevels

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Every filtered isomorphism `α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)`
between mixed-characteristic local fields has an isomorphism
`θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)` mapping `K₀` onto `K₁` and realizing the
isomorphism `α` induces at level `m + 1` ([Hyeon 2025, Thm. 1.5][Hyeon2025]). -/
theorem exists_realizes_of_isFiltered_of_ringChar_eq_zero (m : ℕ) (h₀ : ringChar K₀ = 0)
    (h₁ : ringChar K₁ = 0) (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

/-- For `1 ≤ m`, the isomorphism `θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)`
realizing a filtered `α` between mixed-characteristic local fields is unique
([Hyeon 2025, Thm. 1.5 (i)][Hyeon2025]). -/
theorem eq_of_realizes_of_realizes_of_ringChar_eq_zero (m : ℕ) (hm : 1 ≤ m) (h₀ : ringChar K₀ = 0)
    (h₁ : ringChar K₁ = 0) (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)}
    (hθ : Realizes α θ) (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

/-- For `m = 0`, two isomorphisms `θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1` realizing a
filtered `α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3` between mixed-characteristic local
fields agree on `K₀` ([Hyeon 2025, Thm. 1.5 (ii)][Hyeon2025]). -/
theorem apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
    (h₁ : ringChar K₁ = 0) (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

end LocalFieldReconstruction.MetabelianLossOfTwoLevels

/-!
### The surjectivity of ηᵐ

For a nonarchimedean local field `K` and a level `m`, ηᵐ goes from the continuous field
automorphisms of `K` to the filtered automorphisms of `SolvableQuotient K m` modulo inner ones. It
is not surjective at the levels `2` and `3`, and surjective from the level `4` on, for odd residue
characteristic. At the level `2` this answers in the negative
the question left open in [Hyeon 2025, p.5][Hyeon2025], whether a filtered isomorphism of the
metabelian quotients need be geometric.

#### Main statements

* `not_etaSurjective_two`: η² is not surjective, for every `K`.
* `not_etaSurjective_three`: η³ is not surjective, for every `K` of odd residue characteristic.
* `etaSurjective_of_four_le_of_ringChar_eq_zero`, `etaSurjective_of_four_le_of_ringChar_ne_zero`:
  ηᵐ is surjective for every `m ≥ 4`, in mixed and in equal characteristic, `p` odd.
* `etaSurjective_of_four_le`: the two cases together, proved from them.

#### Implementation notes

* Each statement is made for one field, `K₀ = K₁ = K`: between fields that are not isomorphic, ηᵐ
  has an empty domain, and its failure to be surjective says nothing of interest.
* η² is stated in no characteristic in particular: the automorphism is built on the tame quotient
  of `Field.absoluteGaloisGroup K` alike in both.
* η³ is stated for odd residue characteristic, written
  `ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2` in both
  characteristics; for residue characteristic `2` the question is open. The statement follows from
  part (a) of `LocalFieldReconstruction.FilteredWitnessEqualChar` and
  `LocalFieldReconstruction.FilteredWitnessMixedChar`, since a class that is not inner and induces
  the identity on `SolvableQuotient K 1` is not geometric.
* Only the surjectivity is stated. The injectivity of ηᵐ holds at every level, from local class
  field theory, but is not a target here.

#### References

* [Hyeon2025] S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
-/

namespace LocalFieldReconstruction.EtaSurjectivity

open LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- η², from the continuous field automorphisms of `K` to the filtered automorphisms of
`SolvableQuotient K 2` modulo inner ones, is not surjective, for every nonarchimedean local field
`K`. -/
theorem not_etaSurjective_two : ¬ EtaSurjective K K 2 :=
  sorry

/-- η³, from the continuous field automorphisms of `K` to the filtered automorphisms of
`SolvableQuotient K 3` modulo inner ones, is not surjective, for every nonarchimedean local field
`K` of odd residue characteristic. -/
theorem not_etaSurjective_three
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ¬ EtaSurjective K K 3 :=
  sorry

/-- For `4 ≤ m`, ηᵐ is surjective for every finite extension `K` of `ℚ_[p]` with `p` odd: every
filtered automorphism of `SolvableQuotient K m` has a geometric class. -/
theorem etaSurjective_of_four_le_of_ringChar_eq_zero (m : ℕ) (hm : 4 ≤ m) (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    EtaSurjective K K m :=
  sorry

/-- For `4 ≤ m`, ηᵐ is surjective for every equicharacteristic local field `K` of odd
characteristic: every filtered automorphism of `SolvableQuotient K m` has a geometric class. -/
theorem etaSurjective_of_four_le_of_ringChar_ne_zero (m : ℕ) (hm : 4 ≤ m) (h₀ : ringChar K ≠ 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    EtaSurjective K K m :=
  sorry

/-- For `4 ≤ m`, ηᵐ is surjective for every nonarchimedean local field `K` of odd residue
characteristic: the cases `etaSurjective_of_four_le_of_ringChar_eq_zero` and
`etaSurjective_of_four_le_of_ringChar_ne_zero` together. -/
theorem etaSurjective_of_four_le (m : ℕ) (hm : 4 ≤ m)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    EtaSurjective K K m := by
  by_cases h₀ : ringChar K = 0
  · exact etaSurjective_of_four_le_of_ringChar_eq_zero K m hm h₀ h₂
  · exact etaSurjective_of_four_le_of_ringChar_ne_zero K m hm h₀ h₂

end LocalFieldReconstruction.EtaSurjectivity

/-!
### A filtered witness on `SolvableQuotient K 3` in equal characteristic

For every equicharacteristic local field `K` of odd characteristic, the map sending a
filtration-preserving outer automorphism of `SolvableQuotient K 3` to the one it induces on
`SolvableQuotient K r` has a nontrivial kernel for `r = 1` (part (a)) and `r = 2` (part (c)).

#### Main statements

* `exists_isFiltered_not_isInner_inducesIdentityAt_one`: part (a).
* `exists_isFiltered_not_isInner_inducesIdentityAt_two`: part (c).

#### Implementation notes

* An equicharacteristic local field of odd characteristic is a field `K` with `[ValuativeRel K]`,
  `[TopologicalSpace K]` and `[IsNonarchimedeanLocalField K]`, `ringChar K ≠ 0` and
  `ringChar K ≠ 2`.
* Only parts (a) and (c) are stated. Part (b), and the clause of (c) beginning "in particular", are
  stated through a construction on the tame tower that has no Lean form here yet.
* The nontriviality of the kernel at level `r` is stated as the existence of a filtration-preserving
  automorphism of `SolvableQuotient K 3` that is not inner and induces the identity on
  `SolvableQuotient K r`. For `r = 1`, an automorphism of the abelian `SolvableQuotient K 1` is
  trivial in the outer automorphism group exactly when it is the identity. For `r = 2`, "induces the
  identity" and "induces an inner automorphism" agree: an inner automorphism of
  `SolvableQuotient K 2` lifts to an inner automorphism of `SolvableQuotient K 3`, by a lift of the
  conjugating element, and composing `α` with its inverse keeps `α` filtered (each
  `filtration K 3 v` is normal) and not inner.
-/

namespace LocalFieldReconstruction.FilteredWitnessEqualChar

open LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Part (a): the kernel at level `1` is nontrivial. For every equicharacteristic local field `K` of
odd characteristic, `SolvableQuotient K 3` carries a filtration-preserving automorphism that is not
inner and induces the identity on the abelianization `SolvableQuotient K 1`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_one (h₀ : ringChar K ≠ 0)
    (h₂ : ringChar K ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1 :=
  sorry

/-- Part (c): the kernel at level `2` is nontrivial. For every equicharacteristic local field `K` of
odd characteristic, `SolvableQuotient K 3` carries a filtration-preserving automorphism that is not
inner and induces the identity on `SolvableQuotient K 2`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_two (h₀ : ringChar K ≠ 0)
    (h₂ : ringChar K ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2 :=
  sorry

end LocalFieldReconstruction.FilteredWitnessEqualChar

/-!
### A filtered witness on `SolvableQuotient K 3` in mixed characteristic

For every finite extension `K` of `ℚ_[p]` with `p` odd, the map sending a filtration-preserving
outer automorphism of `SolvableQuotient K 3` to the one it induces on `SolvableQuotient K r` has a
nontrivial kernel for `r = 1` (part (a)) and `r = 2` (part (c)).

#### Main statements

* `exists_isFiltered_not_isInner_inducesIdentityAt_one`: part (a).
* `exists_isFiltered_not_isInner_inducesIdentityAt_two`: part (c).

#### Implementation notes

* A finite extension of `ℚ_[p]` with `p` odd is a field `K` with `[ValuativeRel K]`,
  `[TopologicalSpace K]` and `[IsNonarchimedeanLocalField K]`, `ringChar K = 0`, and odd residue
  characteristic. The residue field is written out as
  `IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))`.
* Only parts (a) and (c) are stated. Part (b), and the clause of (c) beginning "in particular", are
  stated through a construction on the tame tower that has no Lean form here yet.
* The nontriviality of the kernel at level `r` is stated as the existence of a filtration-preserving
  automorphism of `SolvableQuotient K 3` that is not inner and induces the identity on
  `SolvableQuotient K r`. For `r = 1`, an automorphism of the abelian `SolvableQuotient K 1` is
  trivial in the outer automorphism group exactly when it is the identity. For `r = 2`, "induces the
  identity" and "induces an inner automorphism" agree: an inner automorphism of
  `SolvableQuotient K 2` lifts to an inner automorphism of `SolvableQuotient K 3`, by a lift of the
  conjugating element, and composing `α` with its inverse keeps `α` filtered (each
  `filtration K 3 v` is normal) and not inner.
-/

namespace LocalFieldReconstruction.FilteredWitnessMixedChar

open LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Part (a): the kernel at level `1` is nontrivial. For every finite extension `K` of `ℚ_[p]` with
`p` odd, `SolvableQuotient K 3` carries a filtration-preserving automorphism that is not inner and
induces the identity on the abelianization `SolvableQuotient K 1`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_one (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1 :=
  sorry

/-- Part (c): the kernel at level `2` is nontrivial. For every finite extension `K` of `ℚ_[p]` with
`p` odd, `SolvableQuotient K 3` carries a filtration-preserving automorphism that is not inner and
induces the identity on `SolvableQuotient K 2`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_two (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2 :=
  sorry

end LocalFieldReconstruction.FilteredWitnessMixedChar

/-!
### Reconstruction with a loss of two levels

For equicharacteristic local fields `K₀`, `K₁`, every filtered isomorphism
`SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)` induces at level `m + 1` an
isomorphism realized by a field isomorphism `solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)`
mapping `K₀` onto `K₁`, unique for `1 ≤ m` and unique on `K₀` for `m = 0`: the equal-characteristic
counterpart of [Hyeon 2025, Thm. 1.5][Hyeon2025].

#### Main statements

* `exists_realizes_of_isFiltered_of_ringChar_ne_zero`: part (b), the existence of the realizing
  isomorphism.
* `eq_of_realizes_of_realizes_of_ringChar_ne_zero`,
  `apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero`: part (b), its uniqueness, for
  `1 ≤ m` and on `K₀` for `m = 0`.
* `exists_realizes_of_isFiltered`, `eq_of_realizes_of_realizes`,
  `apply_algebraMap_eq_of_realizes_of_realizes`: the same for local fields `K₀`, `K₁` both of
  characteristic zero or both of positive characteristic, with this case and Hyeon's together,
  proved from them.

#### Implementation notes

* The uniqueness clause of part (b) is split in two by the value of `m`; the case `m = 0` is stated
  at level `3`, that is, with `m + 3` and `m + 1` evaluated.

#### References

* [Hyeon2025] S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
-/

namespace LocalFieldReconstruction.MetabelianLossOfTwoLevels

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Part (b), first clause, for every `m`: every filtered isomorphism
`α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)` has an isomorphism
`θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)` mapping `K₀` onto `K₁` and realizing the
isomorphism `α` induces at level `m + 1`. -/
theorem exists_realizes_of_isFiltered_of_ringChar_ne_zero (m : ℕ) (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0) (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

/-- Part (b), second clause, for `1 ≤ m`: the isomorphism
`θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)` realizing a filtered `α` is unique. -/
theorem eq_of_realizes_of_realizes_of_ringChar_ne_zero (m : ℕ) (hm : 1 ≤ m) (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0) (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)}
    (hθ : Realizes α θ) (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

/-- Part (b), second clause, for `m = 0`: two isomorphisms
`θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1` realizing a filtered
`α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3` agree on `K₀`. -/
theorem apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
    (h₁ : ringChar K₁ ≠ 0) (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

/-- Part (b), first clause, for local fields `K₀`, `K₁` both of characteristic zero or both of
positive characteristic: the cases `exists_realizes_of_isFiltered_of_ringChar_eq_zero`
([Hyeon 2025, Thm. 1.5][Hyeon2025]) and `exists_realizes_of_isFiltered_of_ringChar_ne_zero`
together. -/
theorem exists_realizes_of_isFiltered (m : ℕ) (h : ringChar K₀ = 0 ↔ ringChar K₁ = 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ := by
  by_cases h₀ : ringChar K₀ = 0
  · exact exists_realizes_of_isFiltered_of_ringChar_eq_zero K₀ K₁ m h₀ (h.1 h₀) α hα
  · exact exists_realizes_of_isFiltered_of_ringChar_ne_zero K₀ K₁ m h₀ (mt h.2 h₀) α hα

/-- Part (b), second clause, for `1 ≤ m`, for local fields `K₀`, `K₁` both of characteristic zero
or both of positive characteristic: the cases `eq_of_realizes_of_realizes_of_ringChar_eq_zero`
([Hyeon 2025, Thm. 1.5 (i)][Hyeon2025]) and `eq_of_realizes_of_realizes_of_ringChar_ne_zero`
together. -/
theorem eq_of_realizes_of_realizes (m : ℕ) (hm : 1 ≤ m) (h : ringChar K₀ = 0 ↔ ringChar K₁ = 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)} (hθ : Realizes α θ)
    (hθ' : Realizes α θ') :
    θ = θ' := by
  by_cases h₀ : ringChar K₀ = 0
  · exact eq_of_realizes_of_realizes_of_ringChar_eq_zero K₀ K₁ m hm h₀ (h.1 h₀) α hα hθ hθ'
  · exact eq_of_realizes_of_realizes_of_ringChar_ne_zero K₀ K₁ m hm h₀ (mt h.2 h₀) α hα hθ hθ'

/-- Part (b), second clause, for `m = 0`, for local fields `K₀`, `K₁` both of characteristic zero
or both of positive characteristic: the cases
`apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero`
([Hyeon 2025, Thm. 1.5 (ii)][Hyeon2025]) and
`apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero` together. -/
theorem apply_algebraMap_eq_of_realizes_of_realizes (h : ringChar K₀ = 0 ↔ ringChar K₁ = 0)
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) := by
  by_cases h₀ : ringChar K₀ = 0
  · exact apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero K₀ K₁ h₀ (h.1 h₀) α hα
      hθ hθ' a
  · exact apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero K₀ K₁ h₀ (mt h.2 h₀) α
      hα hθ hθ' a

end LocalFieldReconstruction.MetabelianLossOfTwoLevels

end MStepSolvable
