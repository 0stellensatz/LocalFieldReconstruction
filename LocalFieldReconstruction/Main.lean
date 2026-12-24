module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import LocalFieldReconstruction.Basic
public import LocalFieldReconstruction.ProPTheorem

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

## References

* [Abrashkin2000] V. A. Abrashkin, *On a local analogue of the Grothendieck conjecture*, Internat.
  J. Math. **11** (2000), no. 2, 133–175.
* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Hoshi2021] Y. Hoshi, *Introduction to mono-anabelian geometry*, Publ. Math. Besançon Algèbre
  Théorie Nr. (2021), 5–44.
* [Hyeon2025] S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6.
* [Mochizuki1997] S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*,
  Internat. J. Math. **8** (1997), no. 4, 499–506.
* [NeukirchEtAl2008] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der Mathematischen Wissenschaften **323**, Springer, Berlin (2008).
-/

@[expose] public section

/-! ## Reconstruction from the absolute Galois group -/

section Absolute

/-!
### The absolute Galois group determines a local field: mixed characteristic

For finite extensions `K₀`, `K₁` of ℚ_p, the map from the field isomorphisms `K₀ ≃+* K₁` to the
outer isomorphisms `Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` that respect the
upper ramification groups of positive index is a bijection
([Mochizuki 1997, Thm. 4.2][Mochizuki1997]).

Main statements:

* `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`: the surjectivity, every filtered isomorphism
  being induced by a field isomorphism.
* `eq_of_conjugate_eq`: the injectivity, for any two local fields.

The namespace `LocalFieldReconstruction.Galois` is shared with the equal-characteristic statement,
below, and with `exists_ringEquiv_eq_conjugate`, the two cases together.

Implementation notes:

* A finite extension of ℚ_p is a field `K` with `[ValuativeRel K]`, `[TopologicalSpace K]` and
  `[IsNonarchimedeanLocalField K]`, and `ringChar K = 0`. Only `K₀` is asked to be one: that `K₁` is
  one too, over the same ℚ_p, as the source has it, is not assumed, since the absolute Galois group
  determines the characteristic and the residue characteristic p of a local field `K`. The
  abelianization of its maximal pro-ℓ quotient has ℤ_ℓ-rank 1 for every prime ℓ ≠ p, and for ℓ = p
  has ℤ_p-rank [K : ℚ_p] + 1 in characteristic zero and is not finitely generated in characteristic
  p ([Neukirch–Schmidt–Wingberg 2008, (7.5.9)–(7.5.11)][NeukirchEtAl2008];
  [Mochizuki 1997, §1][Mochizuki1997]).
* The injectivity asks nothing of `K₀` or `K₁`. It follows from the slimness of the absolute Galois
  group, which follows in turn from the injectivity and the Galois-equivariance of the reciprocity
  map ([Hoshi 2021, Lem. 1.8, Prop. 2.1][Hoshi2021]). The source states these for mixed
  characteristic, but the argument holds in every characteristic: an automorphism of the algebraic
  closure that commutes with `Field.absoluteGaloisGroup K₀` stabilizes every finite Galois
  extension `L` of `K₀`, and acts trivially on `Lˣ` through the reciprocity map of `L`, so on `L`.
* The isomorphisms of the source are the ℚ_p-algebra isomorphisms, which are all the field
  isomorphisms: every field isomorphism fixes ℚ and is continuous
  (`LocalFieldReconstruction.Basic`), so fixes ℚ_p.
* The filtration is asked to be respected at the indices `v` with `0 < (v : ℝ)`, as the source asks,
  not at `0` also: the inertia group is not required to be preserved, which the source recovers from
  the group alone [Mochizuki 1997, Cor. 1.3][Mochizuki1997].
* Outer isomorphisms are not formed as a quotient, as for ηᵐ (`LocalFieldReconstruction.Basic`): the
  inner automorphisms are absorbed by the choice of the extension `θ` of `f` to the algebraic
  closures, in the surjectivity as in the injectivity.
-/

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Every isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting
the upper ramification groups of positive index, from a mixed-characteristic local field `K₀` to a
local field `K₁`, is conjugation by an isomorphism `θ` of algebraic closures extending a field
isomorphism `f : K₀ ≃+* K₁` ([Mochizuki 1997, Thm. 4.2][Mochizuki1997]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ :=
  sorry

/-- Field isomorphisms `f f' : K₀ ≃+* K₁` between local fields, with extensions `θ`, `θ'` to the
algebraic closures by which they induce the same isomorphism of absolute Galois groups, are equal
([Hoshi 2021, Prop. 2.1][Hoshi2021]; [Mochizuki 1997, Thm. 4.2][Mochizuki1997]). -/
theorem eq_of_conjugate_eq
    {f f' : K₀ ≃+* K₁} {θ θ' : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
    (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))
    (hθ' : ∀ a : K₀, θ' (algebraMap K₀ _ a) = algebraMap K₁ _ (f' a))
    (h : ∀ σ, conjugate hθ σ = conjugate hθ' σ) :
    f = f' :=
  sorry

end LocalFieldReconstruction.Galois

/-!
### The absolute Galois group determines a local field: equal characteristic

For equicharacteristic local fields `K₀`, `K₁` of the same characteristic, every isomorphism
`Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` that respects the upper ramification
filtrations is induced by a field isomorphism `K₀ ≃+* K₁`: proved for p ≠ 2 in
[Abrashkin 2000, Thm. A][Abrashkin2000], and for every p deduced from
[Abrashkin 2010, Thm. A][Abrashkin2010], the statement for the maximal p-extensions, as remarked
there [Abrashkin 2010, p.2][Abrashkin2010].

Main statements:

* `exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero`: every filtered isomorphism is induced by a
  field isomorphism.
* `exists_ringEquiv_eq_conjugate`: the same for any two local fields, with this case and
  Mochizuki's together, proved from them.

Implementation notes:

* An equicharacteristic local field is a field `K` with `[ValuativeRel K]`, `[TopologicalSpace K]`
  and `[IsNonarchimedeanLocalField K]`, and `ringChar K ≠ 0`, its residue characteristic, the p of
  the source, being `ringChar K`. Only `K₀` is asked to be one: that `K₁` is one too, of the same
  characteristic, as the source has it, is read off the absolute Galois group, as in Mochizuki's
  theorem above.
* The filtration is asked to be respected at the indices `v` with `0 < (v : ℝ)`, not at `0` also,
  as the source asks: the inertia group is recovered from the group alone, by the argument of
  [Mochizuki 1997, Cor. 1.3][Mochizuki1997], which holds in characteristic p as well, the
  prime-to-p torsion of the abelianization `Ẑ × 𝔽_qˣ × U¹` being `𝔽_qˣ`, of order q - 1.
* The source asks the field isomorphism to be continuous, which every field isomorphism is
  (`LocalFieldReconstruction.Basic`).
* Only the existence is stated, as the source states it; the uniqueness of `f` is not.
* The theorem of the source for the maximal p-extensions, with their Galois groups, is stated in
  `LocalFieldReconstruction.GaloisProP`, below.
-/

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Every isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting
the upper ramification groups of positive index, from an equicharacteristic local field `K₀` to a
local field `K₁`, is conjugation by an isomorphism `θ` of algebraic closures extending a field
isomorphism `f : K₀ ≃+* K₁` ([Abrashkin 2010, p.2][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ :=
  exists_ringEquiv_eq_conjugate_of_proPTheorem proPTheorem K₀ K₁ h₀ α hα

/-- Every isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting
the upper ramification groups of positive index, between local fields `K₀`, `K₁`, is conjugation by
an isomorphism `θ` of algebraic closures extending a field isomorphism `f : K₀ ≃+* K₁`: the two
cases `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`
([Mochizuki 1997, Thm. 4.2][Mochizuki1997]) and
`exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero` ([Abrashkin 2010, p.2][Abrashkin2010])
together. -/
theorem exists_ringEquiv_eq_conjugate
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, α σ = conjugate hθ σ := by
  by_cases h₀ : ringChar K₀ = 0
  · exact exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero K₀ K₁ h₀ α hα
  · exact exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero K₀ K₁ h₀ α hα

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

Main statements:

* `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`: every filtered isomorphism is induced by an
  isomorphism of algebraic closures extending a field isomorphism, for `K₀` of characteristic zero,
  proved through the field-of-norms functor [Abrashkin 2010, §7][Abrashkin2010].
* `exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero`: the same for `K₀` of positive
  characteristic [Abrashkin 2010, §6][Abrashkin2010].
* `exists_ringEquiv_eq_conjugate`: the two cases together, proved from them.

Implementation notes:

* A local field of residue characteristic `p` is a field `K` with `[ValuativeRel K]`,
  `[TopologicalSpace K]` and `[IsNonarchimedeanLocalField K]` whose residue field
  `IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))` has characteristic `p`;
  `ringChar K` is not restricted, as in the source.
* Only `K₀` is asked to have residue characteristic `p`, and the two cases restrict the
  characteristic of `K₀` alone, as the source's §6 and §7 do. That `K₁` has the same residue
  characteristic and the same characteristic is read off the abelianizations, which have ℤ_p-rank 1
  for residue characteristic other than `p`, `[K : ℚ_p] + 1` in characteristic zero, and are not
  finitely generated in characteristic `p`
  ([Neukirch–Schmidt–Wingberg 2008, (7.5.9)–(7.5.11)][NeukirchEtAl2008]).
* The filtration is asked to be respected at the indices `v` with `0 < (v : ℝ)`, not at `0` also,
  as the source asks: the image of the inertia group in `ProPQuotient K p` is that of the wild
  inertia group, the tame quotient being of order prime to `p`, so it is the closure of the union of
  the `proPFiltration K p v` with `0 < (v : ℝ)`, which `g` respects.
* The source's isomorphism `μ` of the maximal `p`-extensions, mapping `K₀` onto `K₁` and inducing
  `g`, is stated as for the absolute Galois group: an isomorphism `θ` of algebraic closures
  extending a field isomorphism `f : K₀ ≃+* K₁`, with `g` mapping the image of each `σ` to that of
  `conjugate hθ σ`. The two agree. Such a `θ` maps the maximal `p`-extension of `K₀` onto that of
  `K₁`, which the field alone determines, and restricts there to such a `μ`; every such `μ` extends
  to the algebraic closures; and the image of an element in `ProPQuotient K₁ p` is determined by
  its restriction to the maximal `p`-extension.
* The source asks `μ` to be continuous, which it is: `f` is (`LocalFieldReconstruction.Basic`), and
  the valuation of `K₀` extends uniquely to its algebraic extensions.
* Only the existence is stated, as the source states it.
-/

namespace LocalFieldReconstruction.GaloisProP

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, between local fields `K₀`, `K₁` with `K₀` of residue characteristic `p`
and of characteristic zero, is induced by an isomorphism `θ` of algebraic closures extending a
field isomorphism `f : K₀ ≃+* K₁`: `g` maps the image of each `σ` to that of `conjugate hθ σ`
([Abrashkin 2010, Thm. A, §7][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero (p : ℕ) (hK : ringChar K₀ = 0)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  sorry

/-- Every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, between local fields `K₀`, `K₁` with `K₀` of residue characteristic `p`
and of positive characteristic, is induced by an isomorphism `θ` of algebraic closures extending
a field isomorphism `f : K₀ ≃+* K₁`: `g` maps the image of each `σ` to that of `conjugate hθ σ`
([Abrashkin 2010, Thm. A, §6][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero (p : ℕ) (hK : ringChar K₀ ≠ 0)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  proPTheorem K₀ K₁ p hK h₀ g hg

/-- Every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, between local fields `K₀`, `K₁` with `K₀` of residue characteristic `p`,
is induced by an isomorphism `θ` of algebraic closures extending a field isomorphism
`f : K₀ ≃+* K₁`: `g` maps the image of each `σ` to that of `conjugate hθ σ`
([Abrashkin 2010, Thm. A][Abrashkin2010]): the cases
`exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero` and
`exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero` together. -/
theorem exists_ringEquiv_eq_conjugate (p : ℕ)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) := by
  by_cases hK : ringChar K₀ = 0
  · exact exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero K₀ K₁ p hK h₀ g hg
  · exact exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero K₀ K₁ p hK h₀ g hg

end LocalFieldReconstruction.GaloisProP

end ProP

/-! ## The `m`-step solvable theory -/

section MStepSolvable

/-!
### Mixed-characteristic local fields are determined by their metabelian quotients

For mixed-characteristic local fields `K₀`, `K₁`, a filtered isomorphism
`SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2` forces `K₀` and `K₁` to be isomorphic
([Hyeon 2025, Thm. 1.4][Hyeon2025]).

Main statements:

* `nonempty_ringEquiv_of_isFiltered`: `K₀` and `K₁` are isomorphic.

Implementation notes:

* A mixed-characteristic local field is a field `K` with `[ValuativeRel K]`, `[TopologicalSpace K]`
  and `[IsNonarchimedeanLocalField K]`, and `ringChar K = 0`. Only `K₀` is asked to be one: that
  `K₁` is one too, as the source has it, is read off the abelianizations, between which `α` induces
  an isomorphism, as in `LocalFieldReconstruction.Galois`. The residue characteristics are not asked
  to agree: the source does not ask it.
* The filtered isomorphisms of the source respect the upper ramification groups of every index
  `v ≥ 0`, which is `IsFiltered`.
* The source asserts only that an isomorphism `K₀ ≃+* K₁` exists, with no relation to `α`, and so
  does the statement.
-/

namespace LocalFieldReconstruction.MetabelianMixedChar

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- A mixed-characteristic local field `K₀` and a local field `K₁` with a filtered isomorphism
`SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2` are isomorphic
([Hyeon 2025, Thm. 1.4][Hyeon2025]). -/
theorem nonempty_ringEquiv_of_isFiltered (h₀ : ringChar K₀ = 0)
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

Main statements:

* `exists_realizes_of_isFiltered_of_ringChar_eq_zero`: the existence of the realizing isomorphism.
* `eq_of_realizes_of_realizes_of_ringChar_eq_zero`,
  `apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero`: its uniqueness, for `1 ≤ m`
  (part (i)) and on `K₀` for `m = 0` (part (ii)).

Implementation notes:

* The statements share the namespace `LocalFieldReconstruction.MetabelianLossOfTwoLevels` with
  their equal-characteristic counterparts, stated below, and are those with `ringChar K = 0` in
  place of `ringChar K ≠ 0`, told apart by the suffixes `_of_ringChar_eq_zero` and
  `_of_ringChar_ne_zero`; the conventions recorded there apply.
* The source's identity between the isomorphism `α` induces at level `m + 1` and conjugation by `θ`
  is stated through `Realizes`, without forming the induced isomorphism
  (`LocalFieldReconstruction.Basic`).
-/

namespace LocalFieldReconstruction.MetabelianLossOfTwoLevels

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Every filtered isomorphism `α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)`
from a mixed-characteristic local field `K₀` has an isomorphism
`θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)` mapping `K₀` onto `K₁` and realizing the
isomorphism `α` induces at level `m + 1` ([Hyeon 2025, Thm. 1.5][Hyeon2025]). -/
theorem exists_realizes_of_isFiltered_of_ringChar_eq_zero (m : ℕ) (h₀ : ringChar K₀ = 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

/-- For `1 ≤ m`, the isomorphism `θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)`
realizing a filtered `α` from a mixed-characteristic local field `K₀` is unique
([Hyeon 2025, Thm. 1.5 (i)][Hyeon2025]). -/
theorem eq_of_realizes_of_realizes_of_ringChar_eq_zero (m : ℕ) (hm : 1 ≤ m) (h₀ : ringChar K₀ = 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)}
    (hθ : Realizes α θ) (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

/-- For `m = 0`, two isomorphisms `θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1` realizing a
filtered `α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3` from a mixed-characteristic local
field `K₀` agree on `K₀` ([Hyeon 2025, Thm. 1.5 (ii)][Hyeon2025]). -/
theorem apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

end LocalFieldReconstruction.MetabelianLossOfTwoLevels

/-!
### The surjectivity of ηᵐ

For a nonarchimedean local field `K` and a level `m`, ηᵐ goes from the field automorphisms of `K`
to the filtered automorphisms of `SolvableQuotient K m` modulo inner ones. It is not surjective at
the levels `2` and `3`, and surjective from the level `4` on, for odd residue characteristic. At the
level `2` this answers in the negative the question left open in [Hyeon 2025, p.5][Hyeon2025],
whether a filtered isomorphism of the metabelian quotients need be geometric.

Main statements:

* `not_etaSurjective_two`: η² is not surjective, for every `K`.
* `not_etaSurjective_three`: η³ is not surjective, for every `K` of odd residue characteristic.
* `etaSurjective_of_four_le_of_ringChar_eq_zero`, `etaSurjective_of_four_le_of_ringChar_ne_zero`: ηᵐ
  is surjective for every `m ≥ 4`, in mixed and in equal characteristic, p odd.
* `etaSurjective_of_four_le`: the two cases together, proved from them.

Implementation notes:

* Each statement is made for one field, `K₀ = K₁ = K`: between fields that are not isomorphic, ηᵐ
  has an empty domain, and its failure to be surjective says nothing of interest.
* η² is stated in no characteristic in particular: the automorphism is built on the tame quotient
  of `Field.absoluteGaloisGroup K` alike in both.
* η³ is stated for odd residue characteristic, written
  `ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2` in both
  characteristics. The statement follows from `exists_isFiltered_not_isInner_inducesIdentityAt_one`
  in `LocalFieldReconstruction.FilteredWitnessEqualChar` and
  `LocalFieldReconstruction.FilteredWitnessMixedChar`, since a class that is not inner and induces
  the identity on `SolvableQuotient K 1` is not geometric.
* Only the surjectivity is stated. The injectivity of ηᵐ holds at every level, from local class
  field theory, but is not a target here.
-/

namespace LocalFieldReconstruction.EtaSurjectivity

open LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- η², from the field automorphisms of `K` to the filtered automorphisms of `SolvableQuotient K 2`
modulo inner ones, is not surjective, for every nonarchimedean local field `K`. -/
theorem not_etaSurjective_two : ¬ EtaSurjective K K 2 :=
  sorry

/-- η³, from the field automorphisms of `K` to the filtered automorphisms of `SolvableQuotient K 3`
modulo inner ones, is not surjective, for every nonarchimedean local field `K` of odd residue
characteristic. -/
theorem not_etaSurjective_three
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ¬ EtaSurjective K K 3 :=
  sorry

/-- For `4 ≤ m`, ηᵐ is surjective for every finite extension `K` of ℚ_p with p odd: every filtered
automorphism of `SolvableQuotient K m` has a geometric class. -/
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
`SolvableQuotient K r` has a nontrivial kernel for `r = 1` and `r = 2`.

Main statements:

* `exists_isFiltered_not_isInner_inducesIdentityAt_one`: the kernel at level `1`.
* `exists_isFiltered_not_isInner_inducesIdentityAt_two`: the kernel at level `2`.

Implementation notes:

* An equicharacteristic local field of odd characteristic is a field `K` with `[ValuativeRel K]`,
  `[TopologicalSpace K]` and `[IsNonarchimedeanLocalField K]`, `ringChar K ≠ 0` and
  `ringChar K ≠ 2`.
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

/-- For every equicharacteristic local field `K` of odd characteristic, `SolvableQuotient K 3`
carries a filtration-preserving automorphism that is not inner and induces the identity on the
abelianization `SolvableQuotient K 1`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_one (h₀ : ringChar K ≠ 0)
    (h₂ : ringChar K ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1 :=
  sorry

/-- For every equicharacteristic local field `K` of odd characteristic, `SolvableQuotient K 3`
carries a filtration-preserving automorphism that is not inner and induces the identity on
`SolvableQuotient K 2`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_two (h₀ : ringChar K ≠ 0)
    (h₂ : ringChar K ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 2 :=
  sorry

end LocalFieldReconstruction.FilteredWitnessEqualChar

/-!
### A filtered witness on `SolvableQuotient K 3` in mixed characteristic

For every finite extension `K` of ℚ_p with p odd, the map sending a filtration-preserving outer
automorphism of `SolvableQuotient K 3` to the one it induces on `SolvableQuotient K r` has a
nontrivial kernel for `r = 1` and `r = 2`.

Main statements:

* `exists_isFiltered_not_isInner_inducesIdentityAt_one`: the kernel at level `1`.
* `exists_isFiltered_not_isInner_inducesIdentityAt_two`: the kernel at level `2`.

Implementation notes:

* A finite extension of ℚ_p with p odd is a field `K` with `[ValuativeRel K]`,
  `[TopologicalSpace K]` and `[IsNonarchimedeanLocalField K]`, `ringChar K = 0`, and odd residue
  characteristic. The residue field is written out as
  `IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))`.
* The nontriviality of the kernel at level `r` is stated as in
  `LocalFieldReconstruction.FilteredWitnessEqualChar`, above, and for the same reasons.
-/

namespace LocalFieldReconstruction.FilteredWitnessMixedChar

open LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- For every finite extension `K` of ℚ_p with p odd, `SolvableQuotient K 3` carries a
filtration-preserving automorphism that is not inner and induces the identity on the abelianization
`SolvableQuotient K 1`. -/
theorem exists_isFiltered_not_isInner_inducesIdentityAt_one (h₀ : ringChar K = 0)
    (h₂ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))) ≠ 2) :
    ∃ α : SolvableQuotient K 3 ≃ₜ* SolvableQuotient K 3,
      IsFiltered α ∧ ¬ IsInner α ∧ InducesIdentityAt α 1 :=
  sorry

/-- For every finite extension `K` of ℚ_p with p odd, `SolvableQuotient K 3` carries a
filtration-preserving automorphism that is not inner and induces the identity on
`SolvableQuotient K 2`. -/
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

Main statements:

* `exists_realizes_of_isFiltered_of_ringChar_ne_zero`: the existence of the realizing isomorphism.
* `eq_of_realizes_of_realizes_of_ringChar_ne_zero`,
  `apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero`: its uniqueness, for `1 ≤ m` and
  on `K₀` for `m = 0`.
* `exists_realizes_of_isFiltered`, `eq_of_realizes_of_realizes`,
  `apply_algebraMap_eq_of_realizes_of_realizes`: the same for any two local fields `K₀`, `K₁`, with
  this case and Hyeon's together, proved from them.

Implementation notes:

* The cases restrict the characteristic of `K₀` alone, and the statements for any two local fields
  restrict neither: that `K₁` has the characteristic of `K₀` is read off the abelianizations,
  between which `α` induces an isomorphism, as in `LocalFieldReconstruction.Galois`.
* The uniqueness is split in two by the value of `m`; the case `m = 0` is stated at level `3`, that
  is, with `m + 3` and `m + 1` evaluated.
-/

namespace LocalFieldReconstruction.MetabelianLossOfTwoLevels

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- For every `m`, every filtered isomorphism
`α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)` has an isomorphism
`θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)` mapping `K₀` onto `K₁` and realizing the
isomorphism `α` induces at level `m + 1`. -/
theorem exists_realizes_of_isFiltered_of_ringChar_ne_zero (m : ℕ) (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ :=
  sorry

/-- For `1 ≤ m`, the isomorphism `θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)`
realizing a filtered `α` is unique. -/
theorem eq_of_realizes_of_realizes_of_ringChar_ne_zero (m : ℕ) (hm : 1 ≤ m) (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3))
    (hα : IsFiltered α) {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)}
    (hθ : Realizes α θ) (hθ' : Realizes α θ') :
    θ = θ' :=
  sorry

/-- For `m = 0`, two isomorphisms `θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1` realizing a
filtered `α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3` agree on `K₀`. -/
theorem apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) :=
  sorry

/-- The existence of the realizing isomorphism, for any local fields `K₀`, `K₁`: the cases
`exists_realizes_of_isFiltered_of_ringChar_eq_zero` ([Hyeon 2025, Thm. 1.5][Hyeon2025]) and
`exists_realizes_of_isFiltered_of_ringChar_ne_zero` together. -/
theorem exists_realizes_of_isFiltered (m : ℕ)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α) :
    ∃ θ : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1), Realizes α θ := by
  by_cases h₀ : ringChar K₀ = 0
  · exact exists_realizes_of_isFiltered_of_ringChar_eq_zero K₀ K₁ m h₀ α hα
  · exact exists_realizes_of_isFiltered_of_ringChar_ne_zero K₀ K₁ m h₀ α hα

/-- The uniqueness of the realizing isomorphism for `1 ≤ m`, for any local fields `K₀`, `K₁`: the
cases `eq_of_realizes_of_realizes_of_ringChar_eq_zero` ([Hyeon 2025, Thm. 1.5 (i)][Hyeon2025])
and `eq_of_realizes_of_realizes_of_ringChar_ne_zero` together. -/
theorem eq_of_realizes_of_realizes (m : ℕ) (hm : 1 ≤ m)
    (α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ (m + 1) ≃+* solvableField K₁ (m + 1)} (hθ : Realizes α θ)
    (hθ' : Realizes α θ') :
    θ = θ' := by
  by_cases h₀ : ringChar K₀ = 0
  · exact eq_of_realizes_of_realizes_of_ringChar_eq_zero K₀ K₁ m hm h₀ α hα hθ hθ'
  · exact eq_of_realizes_of_realizes_of_ringChar_ne_zero K₀ K₁ m hm h₀ α hα hθ hθ'

/-- The uniqueness on `K₀` of the realizing isomorphism for `m = 0`, for any local fields `K₀`,
`K₁`: the cases `apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero`
([Hyeon 2025, Thm. 1.5 (ii)][Hyeon2025]) and
`apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero` together. -/
theorem apply_algebraMap_eq_of_realizes_of_realizes
    (α : SolvableQuotient K₀ 3 ≃ₜ* SolvableQuotient K₁ 3) (hα : IsFiltered α)
    {θ θ' : solvableField K₀ 1 ≃+* solvableField K₁ 1} (hθ : Realizes α θ) (hθ' : Realizes α θ')
    (a : K₀) :
    θ (algebraMap K₀ _ a) = θ' (algebraMap K₀ _ a) := by
  by_cases h₀ : ringChar K₀ = 0
  · exact apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_eq_zero K₀ K₁ h₀ α hα hθ hθ' a
  · exact apply_algebraMap_eq_of_realizes_of_realizes_of_ringChar_ne_zero K₀ K₁ h₀ α hα hθ hθ' a

end LocalFieldReconstruction.MetabelianLossOfTwoLevels

end MStepSolvable
