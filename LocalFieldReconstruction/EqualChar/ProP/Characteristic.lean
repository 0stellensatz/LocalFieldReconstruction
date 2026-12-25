module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.ProP.Rank
public import LocalFieldReconstruction.EqualChar.Reduction
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Rank
public import LocalFieldReconstruction.EqualChar.ProP.Automorphism

/-!
# The characteristic of a local field from its maximal pro-`p` quotient

Let `K₀` and `K₁` be nonarchimedean local fields, `K₀` of positive characteristic and of residue
characteristic `p`, and `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` an isomorphism of their
maximal pro-`p` quotients mapping `proPFiltration K₀ p v` onto `proPFiltration K₁ p v` for every
`0 < (v : ℝ)`. These are the hypotheses of the theorem for maximal pro-`p` quotients,
`LocalFieldReconstruction.ProPTheorem`. This file draws their first consequences, as
[Abrashkin 2010, §6, p.44][Abrashkin2010] does, and reduces that theorem to the case where `K₁` is
`K₀`.

The field `K₀` has the characteristic `p` of its residue field, and `p` is prime, as the
characteristic of a finite field. The field `K₁` has characteristic `p` as well, "because the
topological groups" are isomorphic, the source says. The reason is that the maximal pro-`p` quotient
of the absolute Galois group of a local field is topologically finitely generated when `p` is not
zero in the field (`TauCeti.isTopologicallyFinitelyGenerated_absoluteGaloisGroupProP`), and is not
when the field has characteristic `p`
(`LocalFieldReconstruction.not_isTopologicallyFinitelyGenerated_proPQuotient`). The ramification
filtrations then show that the residue fields of `K₀` and `K₁` have the same order
(`LocalFieldReconstruction.natCard_residueField_eq`), so the two fields are isomorphic
(`LocalFieldReconstruction.nonempty_ringEquiv_of_natCard_residueField_eq`), and the theorem for `g`
follows from its case for the filtration-preserving automorphisms of `ProPQuotient K₀ p`
(`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_natCard_residueField_eq`).

## Main definitions

* `LocalFieldReconstruction.ProPAutomorphismTheorem`: the theorem for maximal pro-`p` quotients for
  the automorphisms of the maximal pro-`p` quotient of one local field of characteristic `p`, as a
  proposition.

## Main statements

* `LocalFieldReconstruction.charP_of_ringChar_ne_zero`,
  `LocalFieldReconstruction.fact_prime_of_ringChar_residueField`: a local field of positive
  characteristic and of residue characteristic `p` has characteristic `p`, and `p` is prime.
* `LocalFieldReconstruction.isTopologicallyFinitelyGenerated_proPQuotient`: `ProPQuotient K p` is
  topologically finitely generated when `p` is not zero in `K`.
* `LocalFieldReconstruction.charP_of_continuousMulEquiv`: if `K₀` has characteristic `p` and
  `ProPQuotient K₀ p` and `ProPQuotient K₁ p` are isomorphic topological groups, then `K₁` has
  characteristic `p`.
* `LocalFieldReconstruction.proPTheorem_of_automorphism`: the theorem for maximal pro-`p` quotients
  follows from its case for automorphisms.

## Implementation notes

* The source reads the characteristic off the abelianizations of the maximal pro-`p` quotients. Here
  it is read off the maximal pro-`p` quotients themselves, through topological finite generation,
  which an isomorphism of topological groups preserves
  (`TauCeti.isTopologicallyFinitelyGenerated_congr`).
* `ProPQuotient K p` and `TauCeti.absoluteGaloisGroupProP p K` are the quotients of
  `Field.absoluteGaloisGroup K` by two subgroups that
  `LocalFieldReconstruction.proPKernel_eq_tauCeti` proves equal. Finite generation is carried from
  the second to the first along the continuous surjection `proPQuotientOfTauCeti K p` that the
  identity of `Field.absoluteGaloisGroup K` induces, which is private to this file. An isomorphism
  of topological groups is not needed.
* `LocalFieldReconstruction.ProPAutomorphismTheorem` quantifies over a field in `Type`, as
  `LocalFieldReconstruction.ProPTheorem` does over its two fields, so that it applies to the first
  of them.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open ValuativeRel

namespace LocalFieldReconstruction

/-! ## The characteristic of a local field of residue characteristic `p` -/

section Characteristic

variable (K : Type*) [Field K] [ValuativeRel K] (p : ℕ)

/-- A field `K` with a valuation, of positive characteristic, as `hK` says, and whose residue field
has characteristic `p`, as `h₀` says, has characteristic `p`: the residue field of a field of
positive characteristic has the same characteristic
(`LocalFieldReconstruction.ringChar_residueField_eq_ringChar`). -/
theorem charP_of_ringChar_ne_zero (hK : ringChar K ≠ 0) (h₀ : ringChar 𝓀[K] = p) : CharP K p :=
  ringChar.of_eq ((ringChar_residueField_eq_ringChar K hK).symm.trans h₀)

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- If the residue field of a nonarchimedean local field `K` has characteristic `p`, as `h₀` says,
then `p` is prime: the residue field is a finite field (`CharP.prime_ringChar`). -/
theorem fact_prime_of_ringChar_residueField (h₀ : ringChar 𝓀[K] = p) : Fact p.Prime :=
  ⟨h₀ ▸ CharP.prime_ringChar 𝓀[K]⟩

end Characteristic

/-! ## Finite generation of the maximal pro-`p` quotient -/

section Comparison

variable (K : Type*) [Field K] (p : ℕ)

/-- The homomorphism from the maximal pro-`p` quotient `TauCeti.absoluteGaloisGroupProP p K` of Tau
Ceti to `ProPQuotient K p` that the identity of `Field.absoluteGaloisGroup K` induces: the two
groups are the quotients of `Field.absoluteGaloisGroup K` by two subgroups that
`LocalFieldReconstruction.proPKernel_eq_tauCeti` proves equal. -/
noncomputable def proPQuotientOfTauCeti :
    TauCeti.absoluteGaloisGroupProP p K →* ProPQuotient K p :=
  QuotientGroup.map _ _ (MonoidHom.id _)
    (le_of_eq (by rw [Subgroup.comap_id, proPKernel_eq_tauCeti]))

/-- `proPQuotientOfTauCeti K p` is continuous: its composite with the quotient map of
`Field.absoluteGaloisGroup K` is the quotient map to `ProPQuotient K p`. -/
private theorem continuous_proPQuotientOfTauCeti : Continuous (proPQuotientOfTauCeti K p) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk

/-- `proPQuotientOfTauCeti K p` is surjective: it maps the class of an element of
`Field.absoluteGaloisGroup K` to the class of the same element. -/
private theorem surjective_proPQuotientOfTauCeti :
    Function.Surjective (proPQuotientOfTauCeti K p) :=
  fun x ↦ QuotientGroup.induction_on x fun σ ↦ ⟨QuotientGroup.mk σ, rfl⟩

end Comparison

section FiniteGeneration

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {K₀ K₁ : Type*}
  [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
  [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
  (p : ℕ) [Fact p.Prime]

/-- For a prime `p` that is not zero in a nonarchimedean local field `K`, the maximal pro-`p`
quotient `ProPQuotient K p` is topologically finitely generated: it is the image of
`TauCeti.absoluteGaloisGroupProP p K`, which is topologically finitely generated
(`TauCeti.isTopologicallyFinitelyGenerated_absoluteGaloisGroupProP`), by the continuous surjection
`proPQuotientOfTauCeti K p`. -/
theorem isTopologicallyFinitelyGenerated_proPQuotient [NeZero (p : K)] :
    TauCeti.IsTopologicallyFinitelyGenerated (ProPQuotient K p) :=
  (TauCeti.isTopologicallyFinitelyGenerated_absoluteGaloisGroupProP p K).of_surjective
    (continuous_proPQuotientOfTauCeti K p) (surjective_proPQuotientOfTauCeti K p)

/-- Let `p` be a prime, `K₀` a nonarchimedean local field of characteristic `p`, and `K₁` a
nonarchimedean local field whose maximal pro-`p` quotient `ProPQuotient K₁ p` is isomorphic, as a
topological group, to `ProPQuotient K₀ p`, by `g`. Then `K₁` has characteristic `p`. Otherwise `p`
would not be zero in `K₁`, and `ProPQuotient K₁ p` would be topologically finitely generated
(`LocalFieldReconstruction.isTopologicallyFinitelyGenerated_proPQuotient`), while
`ProPQuotient K₀ p` is not
(`LocalFieldReconstruction.not_isTopologicallyFinitelyGenerated_proPQuotient`). The residue field of
`K₁` then has characteristic `p` as well, `ringChar 𝓀[K₁] = p`, by
`LocalFieldReconstruction.ringChar_residueField_of_charP`
([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
theorem charP_of_continuousMulEquiv [CharP K₀ p] (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p) :
    CharP K₁ p := by
  by_contra h
  have : NeZero (p : K₁) := ⟨fun h0 ↦ h ((CharP.charP_iff_prime_eq_zero Fact.out).mpr h0)⟩
  exact not_isTopologicallyFinitelyGenerated_proPQuotient K₀ p
    ((TauCeti.isTopologicallyFinitelyGenerated_congr g).mpr
      (isTopologicallyFinitelyGenerated_proPQuotient K₁ p))

end FiniteGeneration

/-! ## Reduction to automorphisms -/

/-- The theorem for maximal pro-`p` quotients in the case of one field, as a proposition: for a
nonarchimedean local field `E` of characteristic a prime `p`, every automorphism `g` of the
topological group `ProPQuotient E p` mapping `proPFiltration E p v` onto itself for every
`0 < (v : ℝ)` is induced by an automorphism `θ` of `AlgebraicClosure E` extending a field
automorphism `f` of `E`. It is `LocalFieldReconstruction.ProPTheorem` for two equal fields, the case
to which the source reduces when it identifies the maximal `p`-extensions of its two fields
([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
def ProPAutomorphismTheorem : Prop :=
  ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (p : ℕ) [Fact p.Prime] [CharP E p] (g : ProPQuotient E p ≃ₜ* ProPQuotient E p),
    (∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) =
        proPFiltration E p v) →
    ∃ f : E ≃+* E, ∃ θ : AlgebraicClosure E ≃+* AlgebraicClosure E,
      ∃ hθ : ∀ a : E, θ (algebraMap E _ a) = algebraMap E _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ)

/-- The theorem for maximal pro-`p` quotients follows from its case for one field, `hAut`. Under the
hypotheses of `LocalFieldReconstruction.ProPTheorem`, the residue characteristic of the first field
is prime and is the characteristic of that field
(`LocalFieldReconstruction.fact_prime_of_ringChar_residueField`,
`LocalFieldReconstruction.charP_of_ringChar_ne_zero`), hence of the second field
(`LocalFieldReconstruction.charP_of_continuousMulEquiv`), and the two residue fields have the same
order (`LocalFieldReconstruction.natCard_residueField_eq`), so
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_natCard_residueField_eq` applies
([Abrashkin 2010, §6, p.44][Abrashkin2010]). -/
theorem proPTheorem_of_automorphism (hAut : ProPAutomorphismTheorem) : ProPTheorem := by
  intro K₀ K₁ _ _ _ _ _ _ _ _ p hK h₀ g hg
  have := fact_prime_of_ringChar_residueField K₀ p h₀
  have := charP_of_ringChar_ne_zero K₀ p hK h₀
  have := charP_of_continuousMulEquiv p g
  exact exists_ringEquiv_eq_conjugate_of_natCard_residueField_eq p (natCard_residueField_eq g hg)
    (fun g' hg' ↦ hAut K₀ p g' hg') g hg

end LocalFieldReconstruction
