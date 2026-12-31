module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import LocalFieldReconstruction.Basic
public import LocalFieldReconstruction.EqualChar.ProP.Theorem
public import LocalFieldReconstruction.EqualChar.Solvable.Abelianization
public import LocalFieldReconstruction.EqualChar.Solvable.Theorem
public import LocalFieldReconstruction.MixedChar.Abelian.Counterexample
public import LocalFieldReconstruction.MixedChar.ProP

/-!
# Anabelian reconstruction of nonarchimedean local fields

The targets of the repository, documented, in three parts:

* *Reconstruction from the absolute Galois group*: the published theorems of Mochizuki in mixed
  characteristic and of Abrashkin in equal characteristic, for `Field.absoluteGaloisGroup K`, and
  the weak bi-anabelian theorems they give.
* *Reconstruction from the maximal pro-`p` quotient*: Abrashkin's theorem for `ProPQuotient K p`,
  and the weak bi-anabelian theorem it gives.
* *The `m`-step solvable theory*: for the maximal `m`-step solvable quotients
  `SolvableQuotient K m`, the determination of an equicharacteristic local field by its
  abelianization, the published theorems of Hyeon in mixed characteristic, and the reconstruction
  with a loss of two levels in equal characteristic.

## References

* [Abrashkin2000] V. A. Abrashkin, *On a local analogue of the Grothendieck conjecture*, Internat.
  J. Math. **11** (2000), no. 2, 133–175.
* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Hoshi2021] Y. Hoshi, *Introduction to mono-anabelian geometry*, Publ. Math. Besançon Algèbre
  Théorie Nr. (2021), 5–44.
* [Hyeon2025] S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local
  fields*, J. Lond. Math. Soc. (2) **112** (2025), no. 6, e70402.
* [JardenRitter1979] M. Jarden, J. Ritter, *On the characterization of local fields by their
  absolute Galois groups*, J. Number Theory **11** (1979), no. 1, 1–13.
* [Mochizuki1997] S. Mochizuki, *A version of the Grothendieck conjecture for p-adic local fields*,
  Internat. J. Math. **8** (1997), no. 4, 499–506.
* [NeukirchEtAl2008] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der Mathematischen Wissenschaften **323**, Springer, Berlin (2008).
* [Pagano2022] C. Pagano, *Jump sets in local fields*, J. Algebra **593** (2022), 398–476.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
* [Yamagata1976] S. Yamagata, *A counterexample for the local analogy of a theorem by Iwasawa and
  Uchida*, Proc. Japan Acad. **52** (1976), no. 6, 276–278.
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
  being induced by a field isomorphism, by Mochizuki's proof through Hodge–Tate theory.
* `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero'`: the same statement, deduced from the theorem
  for the maximal pro-`p` quotients below, which is proved through the field of norms
  ([Abrashkin 2010, Thm. A, §7][Abrashkin2010]), by the passage to absolute Galois groups remarked
  in [Abrashkin 2010, p.2][Abrashkin2010].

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
* Only the surjectivity is stated. The injectivity holds, by the slimness of the absolute Galois
  group ([Hoshi 2021, Lem. 1.8, Prop. 2.1][Hoshi2021]), but is not a target here.
* The isomorphisms of the source are the ℚ_p-algebra isomorphisms, which are all the field
  isomorphisms: every field isomorphism fixes ℚ and is continuous
  (`LocalFieldReconstruction.Basic`), so fixes ℚ_p.
* The filtration is asked to be respected at the indices `v` with `0 < (v : ℝ)`, as the source asks,
  not at `0` also: the inertia group is not required to be preserved, which the source recovers from
  the group alone [Mochizuki 1997, Cor. 1.3][Mochizuki1997].
* Outer isomorphisms are not formed as a quotient: the inner automorphisms are absorbed by the
  choice of the extension `θ` of `f` to the algebraic closures.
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

/-- The statement of
`LocalFieldReconstruction.Galois.exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`, proved a second
time: it follows from
`LocalFieldReconstruction.GaloisProP.exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`, the theorem
for the maximal pro-`p` quotients, which is proved through the field of norms
([Abrashkin 2010, Thm. A, §7][Abrashkin2010]), by the passage to absolute Galois groups remarked in
[Abrashkin 2010, p.2][Abrashkin2010]. -/
theorem exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero' :
    type_of% @exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero :=
  fun K₀ K₁ _ _ _ _ _ _ _ _ ↦
    MixedChar.exists_ringEquiv_eq_conjugate_of_proPTheorem₀ MixedChar.proPTheorem₀ K₀ K₁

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
* `exists_ringEquiv_eq_conjugate`: the same for any two local fields, with this case and Mochizuki's
  together, proved from them.

Implementation notes:

* An equicharacteristic local field is a field `K` with `[ValuativeRel K]`, `[TopologicalSpace K]`
  and `[IsNonarchimedeanLocalField K]`, and `ringChar K ≠ 0`, its residue characteristic, the p of
  the source, being `ringChar K`. Only `K₀` is asked to be one: that `K₁` is one too, of the same
  characteristic, as the source has it, is read off the absolute Galois group, as in Mochizuki's
  theorem above.
* The filtration is asked to be respected only at the indices `v` with `0 < (v : ℝ)`, while the
  source asks it at `0` as well: the inertia group is recovered from the group alone, by the
  argument of [Mochizuki 1997, Cor. 1.3][Mochizuki1997], which holds in characteristic p as well,
  the prime-to-p torsion of the abelianization Ẑ × 𝔽_qˣ × U¹ being 𝔽_qˣ, of order q - 1.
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
([Mochizuki 1997, Thm. 4.2][Mochizuki1997]) and `exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero`
([Abrashkin 2010, p.2][Abrashkin2010]) together. -/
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

/-!
### The weak bi-anabelian theorems

For local fields `K₀`, `K₁`, an isomorphism
`Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting the upper ramification
groups of positive index forces `K₀` and `K₁` to be isomorphic, with no isomorphism of fields asked
to induce it: the field isomorphism of the theorems of Mochizuki and Abrashkin, above, forgetting
that it induces `α`.

Main statements:

* `nonempty_ringEquiv`: `K₀` and `K₁` are isomorphic, proved from `exists_ringEquiv_eq_conjugate`.

Implementation notes:

* In mixed characteristic the filtration cannot be dropped:
  `exists_continuousMulEquiv_not_nonempty_ringEquiv`, below.
-/

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- Local fields `K₀`, `K₁` with an isomorphism
`Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` respecting the upper ramification
groups of positive index are isomorphic: by `exists_ringEquiv_eq_conjugate`. -/
theorem nonempty_ringEquiv
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    Nonempty (K₀ ≃+* K₁) :=
  ⟨(exists_ringEquiv_eq_conjugate K₀ K₁ α hα).choose⟩

end LocalFieldReconstruction.Galois

/-!
### The filtration cannot be dropped in mixed characteristic

There are mixed-characteristic local fields `K₀`, `K₁` that are not isomorphic but have isomorphic
absolute Galois groups ([Yamagata 1976, Thm.][Yamagata1976];
[Jarden–Ritter 1979, p.10][JardenRitter1979]): the weak bi-anabelian theorem `nonempty_ringEquiv`
fails without the condition on the upper ramification groups.

Main statements:

* `exists_continuousMulEquiv_not_nonempty_ringEquiv`: such `K₀` and `K₁` exist.

Implementation notes:

* The fields range over `Type` with their structures, all existentially quantified. Yamagata gives
  such fields over ℚ_p for every prime p. Jarden and Ritter show that, for a finite extension `K` of
  ℚ_p containing the pth roots of unity (the 4th for p = 2), a finite extension `L` of ℚ_p has
  absolute Galois group isomorphic to that of `K` exactly when it has the same degree and the same
  maximal abelian subextension over ℚ_p ([Jarden–Ritter 1979, Thm., p.9][JardenRitter1979]), and
  give further examples ([Jarden–Ritter 1979, p.10][JardenRitter1979]).
* The source states that the fields are not conjugate over ℚ_p. That is that they are not
  isomorphic: every field isomorphism fixes ℚ and is continuous (`LocalFieldReconstruction.Basic`),
  so is an isomorphism over ℚ_p.
-/

namespace LocalFieldReconstruction.Galois

open LocalFieldReconstruction

/-- There are mixed-characteristic local fields `K₀`, `K₁` with isomorphic absolute Galois groups
that are not isomorphic ([Yamagata 1976, Thm.][Yamagata1976];
[Jarden–Ritter 1979, p.10][JardenRitter1979]). -/
theorem exists_continuousMulEquiv_not_nonempty_ringEquiv :
    ∃ (K₀ K₁ : Type)
      (_ : Field K₀) (_ : ValuativeRel K₀) (_ : TopologicalSpace K₀)
      (_ : IsNonarchimedeanLocalField K₀)
      (_ : Field K₁) (_ : ValuativeRel K₁) (_ : TopologicalSpace K₁)
      (_ : IsNonarchimedeanLocalField K₁),
      ringChar K₀ = 0 ∧ ringChar K₁ = 0 ∧
        Nonempty (Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁) ∧
        ¬ Nonempty (K₀ ≃+* K₁) :=
  sorry

end LocalFieldReconstruction.Galois

end Absolute

/-! ## Reconstruction from the maximal pro-`p` quotient -/

section ProP

/-!
### The maximal pro-`p` quotient determines a local field

For local fields `K₀`, `K₁` of the same residue characteristic `p`, in any characteristic, every
isomorphism `ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` of the Galois groups of the maximal
`p`-extensions that respects the upper ramification filtrations is induced by an isomorphism of the
maximal `p`-extensions mapping `K₀` onto `K₁` ([Abrashkin 2010, Thm. A][Abrashkin2010]).

Main statements:

* `exists_ringEquiv_eq_conjugate_of_ringChar_eq_zero`: every filtered isomorphism is induced by an
  isomorphism of algebraic closures extending a field isomorphism, for `K₀` of characteristic zero,
  proved through the field-of-norms functor [Abrashkin 2010, §7][Abrashkin2010].
* `exists_ringEquiv_eq_conjugate_of_ringChar_ne_zero`: the same for `K₀` of positive characteristic
  [Abrashkin 2010, §6][Abrashkin2010].
* `exists_ringEquiv_eq_conjugate`: the two cases together, proved from them.
* `nonempty_ringEquiv`: the weak bi-anabelian theorem, that `K₀` and `K₁` are isomorphic, proved
  from `exists_ringEquiv_eq_conjugate`.

Implementation notes:

* A local field of residue characteristic `p` is a field `K` with `[ValuativeRel K]`,
  `[TopologicalSpace K]` and `[IsNonarchimedeanLocalField K]` whose residue field
  `IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K))` has characteristic `p`;
  `ringChar K` is not restricted, as in the source.
* Only `K₀` is asked to have residue characteristic `p`, and the two cases restrict the
  characteristic of `K₀` alone, as the source's §6 and §7 do. That `K₁` has the same residue
  characteristic and the same characteristic is read off the abelianizations, which have ℤ_p-rank 1
  for residue characteristic other than `p`, [K : ℚ_p] + 1 in characteristic zero, and are not
  finitely generated in characteristic `p`
  ([Neukirch–Schmidt–Wingberg 2008, (7.5.9)–(7.5.11)][NeukirchEtAl2008]).
* The filtration is asked to be respected at the indices `v` with `0 < (v : ℝ)`, not at `0` also, as
  the source asks: the image of the inertia group in `ProPQuotient K p` is that of the wild inertia
  group, the tame quotient being of order prime to `p`, so it is the closure of the union of the
  `proPFiltration K p v` with `0 < (v : ℝ)`, which `g` respects.
* The source's isomorphism `μ` of the maximal `p`-extensions, mapping `K₀` onto `K₁` and inducing
  `g`, is stated as for the absolute Galois group: an isomorphism `θ` of algebraic closures
  extending a field isomorphism `f : K₀ ≃+* K₁`, with `g` mapping the image of each `σ` to that of
  `conjugate hθ σ`. The two agree. Such a `θ` maps the maximal `p`-extension of `K₀` onto that of
  `K₁`, which the field alone determines, and restricts there to such a `μ`; every such `μ` extends
  to the algebraic closures; and the image of an element in `ProPQuotient K₁ p` is determined by its
  restriction to the maximal `p`-extension.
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
and of characteristic zero, is induced by an isomorphism `θ` of algebraic closures extending a field
isomorphism `f : K₀ ≃+* K₁`: `g` maps the image of each `σ` to that of `conjugate hθ σ`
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
  MixedChar.proPTheorem₀ K₀ K₁ p hK h₀ g hg

/-- Every isomorphism `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper
ramification filtrations, between local fields `K₀`, `K₁` with `K₀` of residue characteristic `p`
and of positive characteristic, is induced by an isomorphism `θ` of algebraic closures extending a
field isomorphism `f : K₀ ≃+* K₁`: `g` maps the image of each `σ` to that of `conjugate hθ σ`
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

/-- Local fields `K₀`, `K₁`, of residue characteristic `p` for `K₀`, with an isomorphism
`ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` respecting the upper ramification filtrations, are
isomorphic: by `exists_ringEquiv_eq_conjugate`. -/
theorem nonempty_ringEquiv (p : ℕ)
    (h₀ : ringChar (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K₀))) = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    Nonempty (K₀ ≃+* K₁) :=
  ⟨(exists_ringEquiv_eq_conjugate K₀ K₁ p h₀ g hg).choose⟩

end LocalFieldReconstruction.GaloisProP

end ProP

/-! ## The `m`-step solvable theory -/

section MStepSolvable

/-!
### The weak bi-anabelian theorems

The isomorphism class of a local field is determined by a quotient `SolvableQuotient K m` of its
absolute Galois group, with no isomorphism of fields asked to induce a given one of groups: in equal
characteristic by the abelianization `SolvableQuotient K 1`, with no condition on the filtrations,
and in mixed characteristic by the metabelian quotient `SolvableQuotient K 2`, with a filtered
isomorphism ([Hyeon 2025, Thm. 1.4][Hyeon2025]). The two together give the metabelian statement for
any two local fields.

Main statements:

* `nonempty_ringEquiv_of_ringChar_ne_zero`: an equicharacteristic local field `K₀` and a local field
  `K₁` with an isomorphism `SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1` are isomorphic.
* `exists_isFiltered_not_nonempty_ringEquiv`: in mixed characteristic it fails, even for a filtered
  isomorphism.
* `nonempty_ringEquiv_of_isFiltered_of_ringChar_eq_zero`: a mixed-characteristic local field `K₀`
  and a local field `K₁` with a filtered isomorphism
  `SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2` are isomorphic.
* `nonempty_ringEquiv_of_isFiltered`: the same for any two local fields, proved from the two above.

Implementation notes:

* An equicharacteristic, or a mixed-characteristic, local field is a field `K` with
  `[ValuativeRel K]`, `[TopologicalSpace K]` and `[IsNonarchimedeanLocalField K]`, and
  `ringChar K ≠ 0`, or `ringChar K = 0`. Only `K₀` is asked to be one: that `K₁` is one too, of the
  same characteristic, as the source has it in mixed characteristic, is read off the
  abelianizations, between which `α` induces an isomorphism, as in
  `LocalFieldReconstruction.Galois`. The residue characteristics are not asked to agree: the source
  does not ask it.
* In equal characteristic, the abelianization of a local field with residue field of q elements is
  Ẑ × 𝔽_qˣ × U¹, the profinite completion of `K₀ˣ` by the reciprocity map, with the principal units
  U¹ torsion-free, so its torsion is 𝔽_qˣ, of order q - 1, and `α` determines q. The proof reads q
  off `α` without the reciprocity map: for n prime to p, the continuous characters with values in
  ℤ/n factor through the tame quotient, presented by σ, τ and `σ⁻¹ τ σ = τ ^ q`, and are n * n
  exactly when n divides q - 1
  (`LocalFieldReconstruction.natCard_continuousMonoidHom_eq_mul_self_iff`). A complete discretely
  valued field of the characteristic of its perfect residue field k is isomorphic to k((T))
  ([Serre 1979, Chap. II, §4, Thm. 2][Serre1979]), so `K₀` and `K₁` are both 𝔽_q((T)). In mixed
  characteristic the abelianization does not determine the field, even with its filtration, which is
  why level `2` is asked there.
* `exists_isFiltered_not_nonempty_ringEquiv` follows from the structure of the principal units U¹ of
  a mixed-characteristic local field `K` as a filtered ℤ_p-module: when `K` has no primitive pth
  root of unity, U¹ is the free filtered module determined by the residue degree and the absolute
  ramification index of `K` alone ([Pagano 2022, Thm. 5.2][Pagano2022]). The reciprocity map
  identifies U¹ with the image of the wild inertia group in the abelianization, carrying the
  filtration of U¹ to the upper ramification filtration ([Pagano 2022, p.446][Pagano2022]). For
  p ≥ 5, the fields ℚ_p(√p) and ℚ_p(√(u p)), with u a unit that is not a square, have no primitive
  pth root of unity, the same residue degree 1 and the same ramification index 2, so their
  abelianizations, Ẑ × 𝔽_pˣ × U¹ through a choice of uniformizer, are isomorphic as filtered groups;
  they are not isomorphic.
* The proof takes p = 5 and u = 2, so `K₀` is ℚ₅(√5) and `K₁` is ℚ₅(√10)
  (`LocalFieldReconstruction.MixedChar.exists_isFiltered_not_nonempty_ringEquiv`), and does not
  need the classification of filtered modules: since the ramification index 2 is less than p - 1,
  the logarithm carries U(K, n) onto the nth power of the maximal ideal for every n ≥ 1, and the
  ℚ₅-linear map a + b√5 ↦ a + b√10 preserves the valuation. Local class field theory for the
  profinite completions of `K₀ˣ` and `K₁ˣ`, and the Hasse–Arf theorem for the upper filtration at
  non-integral indices, then give the filtered isomorphism of abelianizations. The two fields are
  not isomorphic since 5 is not a square in ℚ₅(√10).
* The filtered isomorphisms of the source respect the upper ramification groups of every index
  `v ≥ 0`, which `hα` asks. In equal characteristic the filtration is not used, and `α` enters only
  through the isomorphism `SolvableQuotient.lowerEquiv α` it induces at level `1`.
* Only the existence of an isomorphism `K₀ ≃+* K₁` is stated, with no relation to `α`, as the source
  asserts it.
-/

namespace LocalFieldReconstruction.WeakMStepSolvable

open LocalFieldReconstruction

variable (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- An equicharacteristic local field `K₀` and a local field `K₁` with an isomorphism
`SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1` are isomorphic: the case `m = 1` of
`LocalFieldReconstruction.nonempty_ringEquiv_of_continuousMulEquiv_solvableQuotient`. -/
theorem nonempty_ringEquiv_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
    (α : SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1) :
    Nonempty (K₀ ≃+* K₁) :=
  nonempty_ringEquiv_of_continuousMulEquiv_solvableQuotient h₀ le_rfl α

/-- There are mixed-characteristic local fields `K₀`, `K₁` with a filtered isomorphism
`SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1` that are not isomorphic: in mixed characteristic
`nonempty_ringEquiv_of_ringChar_ne_zero` fails, even with the filtration. -/
theorem exists_isFiltered_not_nonempty_ringEquiv :
    ∃ (K₀ K₁ : Type)
      (_ : Field K₀) (_ : ValuativeRel K₀) (_ : TopologicalSpace K₀)
      (_ : IsNonarchimedeanLocalField K₀)
      (_ : Field K₁) (_ : ValuativeRel K₁) (_ : TopologicalSpace K₁)
      (_ : IsNonarchimedeanLocalField K₁),
      ringChar K₀ = 0 ∧ ringChar K₁ = 0 ∧
        (∃ α : SolvableQuotient K₀ 1 ≃ₜ* SolvableQuotient K₁ 1,
          ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
            (solvableFiltration K₀ 1 v).map (α : SolvableQuotient K₀ 1 →* SolvableQuotient K₁ 1) =
              solvableFiltration K₁ 1 v) ∧
        ¬ Nonempty (K₀ ≃+* K₁) :=
  MixedChar.exists_isFiltered_not_nonempty_ringEquiv

/-- A mixed-characteristic local field `K₀` and a local field `K₁` with a filtered isomorphism
`SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2` are isomorphic
([Hyeon 2025, Thm. 1.4][Hyeon2025]). -/
theorem nonempty_ringEquiv_of_isFiltered_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
    (α : SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (solvableFiltration K₀ 2 v).map (α : SolvableQuotient K₀ 2 →* SolvableQuotient K₁ 2) =
        solvableFiltration K₁ 2 v) :
    Nonempty (K₀ ≃+* K₁) :=
  sorry

/-- Local fields `K₀`, `K₁` with a filtered isomorphism
`SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2` are isomorphic: the cases
`nonempty_ringEquiv_of_isFiltered_of_ringChar_eq_zero` and `nonempty_ringEquiv_of_ringChar_ne_zero`
together. -/
theorem nonempty_ringEquiv_of_isFiltered
    (α : SolvableQuotient K₀ 2 ≃ₜ* SolvableQuotient K₁ 2)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 ≤ (v : ℝ) →
      (solvableFiltration K₀ 2 v).map (α : SolvableQuotient K₀ 2 →* SolvableQuotient K₁ 2) =
        solvableFiltration K₁ 2 v) :
    Nonempty (K₀ ≃+* K₁) := by
  by_cases h₀ : ringChar K₀ = 0
  · exact nonempty_ringEquiv_of_isFiltered_of_ringChar_eq_zero K₀ K₁ h₀ α hα
  · exact nonempty_ringEquiv_of_ringChar_ne_zero K₀ K₁ h₀
      (SolvableQuotient.lowerEquiv α (by norm_num))

end LocalFieldReconstruction.WeakMStepSolvable

/-!
### The strong bi-anabelian theorems: mixed characteristic

For mixed-characteristic local fields `K₀`, `K₁`, the isomorphism
`SolvableQuotient K₀ (m + 1) ≃ₜ* SolvableQuotient K₁ (m + 1)` that a filtered isomorphism
`SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)` induces is induced in turn by an
isomorphism of the maximal `(m + 1)`-step solvable extensions mapping `K₀` onto `K₁`, unique for
`1 ≤ m` and unique on `K₀` for `m = 0` ([Hyeon 2025, Thm. 1.5][Hyeon2025]).

Main statements:

* `exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_eq_zero`: the existence of the
  isomorphism of fields.

Implementation notes:

* The statement shares the namespace `LocalFieldReconstruction.StrongMStepSolvable` with its
  equal-characteristic counterpart, stated below, and is the one with `ringChar K₀ = 0` in place of
  `ringChar K₀ ≠ 0`, the two told apart by the suffixes `_of_ringChar_eq_zero` and
  `_of_ringChar_ne_zero`; the conventions recorded there apply.
* The source's isomorphism θₘ₊₁ of the maximal `(m + 1)`-step solvable extensions is stated as for
  the absolute Galois group: an isomorphism `θ` of algebraic closures extending a field isomorphism
  `f : K₀ ≃+* K₁`. The two agree: such a `θ` maps the maximal `(m + 1)`-step solvable extension of
  `K₀`, which the field alone determines, onto that of `K₁`, and restricts there to such a θₘ₊₁;
  every such θₘ₊₁ extends to the algebraic closures; and the image of `conjugate hθ σ` at level
  `m + 1` is determined by the restriction.
* The isomorphism `α` induces at level `m + 1` is not formed: `conjugate hθ σ` and `τ` are asked to
  have the same image at level `m + 1` whenever `α` maps the image of `σ` to that of `τ`.
* Only the existence is stated. In this form the uniqueness of the source asks nothing of `α` but
  that two extensions `θ`, `θ'` induce the same isomorphism at level `m + 1`, and is not a target
  here.
-/

namespace LocalFieldReconstruction.StrongMStepSolvable

open LocalFieldReconstruction

variable (m : ℕ) (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- The isomorphism `SolvableQuotient K₀ (m + 1) ≃ₜ* SolvableQuotient K₁ (m + 1)` induced by a
filtered isomorphism `α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)`, from a
mixed-characteristic local field `K₀`, is induced by an isomorphism `θ` of algebraic closures
extending a field isomorphism `f : K₀ ≃+* K₁`: whenever `α` maps the image of `σ` to that of `τ`,
`conjugate hθ σ` and `τ` have the same image at level `m + 1`
([Hyeon 2025, Thm. 1.5][Hyeon2025]). -/
theorem exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_eq_zero (h₀ : ringChar K₀ = 0)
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
              QuotientGroup.mk τ :=
  sorry

end LocalFieldReconstruction.StrongMStepSolvable

/-!
### The strong bi-anabelian theorems: equal characteristic

For equicharacteristic local fields `K₀`, `K₁`, the isomorphism
`SolvableQuotient K₀ (m + 1) ≃ₜ* SolvableQuotient K₁ (m + 1)` that a filtered isomorphism
`SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)` induces is induced in turn by an
isomorphism of the maximal `(m + 1)`-step solvable extensions mapping `K₀` onto `K₁`: the
equal-characteristic counterpart of [Hyeon 2025, Thm. 1.5][Hyeon2025].

Main statements:

* `exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_ne_zero`: the existence of the
  isomorphism of fields.
* `exists_ringEquiv_eq_conjugate_of_isFiltered`: the same for any two local fields `K₀`, `K₁`, with
  this case and Hyeon's together, proved from them.

Implementation notes:

* The cases restrict the characteristic of `K₀` alone, and the statement for any two local fields
  restricts neither: that `K₁` has the characteristic of `K₀` is read off the abelianizations,
  between which `α` induces an isomorphism, as in `LocalFieldReconstruction.Galois`.
-/

namespace LocalFieldReconstruction.StrongMStepSolvable

open LocalFieldReconstruction

variable (m : ℕ) (K₀ K₁ : Type)
    [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- The isomorphism `SolvableQuotient K₀ (m + 1) ≃ₜ* SolvableQuotient K₁ (m + 1)` induced by a
filtered isomorphism `α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)`, from an
equicharacteristic local field `K₀`, is induced by an isomorphism `θ` of algebraic closures
extending a field isomorphism `f : K₀ ≃+* K₁`: whenever `α` maps the image of `σ` to that of `τ`,
`conjugate hθ σ` and `τ` have the same image at level `m + 1`. The result appears in no
publication; the proof here is original. It adapts the method of
[Abrashkin 2010, §§3, 5, 6][Abrashkin2010] to the class-two quotients of the finite levels: the
results on one field give, for each finite Galois extension fixed at level `m + 1`, an isomorphism
onto its corresponding field that is equivariant with respect to `α`, and these glue by
compactness. -/
theorem exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_ne_zero (h₀ : ringChar K₀ ≠ 0)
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
              QuotientGroup.mk τ :=
  strongSolvableTheorem m K₀ K₁ h₀ α hα

/-- The isomorphism `SolvableQuotient K₀ (m + 1) ≃ₜ* SolvableQuotient K₁ (m + 1)` induced by a
filtered isomorphism `α : SolvableQuotient K₀ (m + 3) ≃ₜ* SolvableQuotient K₁ (m + 3)`, between
local fields `K₀`, `K₁`, is induced by an isomorphism `θ` of algebraic closures extending a field
isomorphism `f : K₀ ≃+* K₁`: the cases
`exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_eq_zero`
([Hyeon 2025, Thm. 1.5][Hyeon2025]) and
`exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_ne_zero` together. -/
theorem exists_ringEquiv_eq_conjugate_of_isFiltered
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
  by_cases h₀ : ringChar K₀ = 0
  · exact exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_eq_zero m K₀ K₁ h₀ α hα
  · exact exists_ringEquiv_eq_conjugate_of_isFiltered_of_ringChar_ne_zero m K₀ K₁ h₀ α hα

end LocalFieldReconstruction.StrongMStepSolvable

end MStepSolvable
