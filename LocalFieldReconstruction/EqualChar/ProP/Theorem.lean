module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ProP.Characteristic
public import LocalFieldReconstruction.EqualChar.ProP.MuGluing

/-!
# The theorem for maximal pro-`p` quotients in characteristic `p`

Let `E` be a nonarchimedean local field of characteristic a prime `p`, and `g` an automorphism of
the topological group `ProPQuotient E p` that maps `proPFiltration E p v` onto itself for every
`0 < (v : ℝ)`. The ring automorphism `muMax E p g hg` of `maximalPExtension E p` intertwines the
action of each `σ` with that of any element whose class is `g` of the class of `σ`
(`LocalFieldReconstruction.muMax_spec`), so it extends to an automorphism of `AlgebraicClosure E`
that induces `g` (`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_maximalPExtension`)
([Abrashkin 2010, §6][Abrashkin2010]). This is `LocalFieldReconstruction.ProPAutomorphismTheorem`,
and with `LocalFieldReconstruction.proPTheorem_of_automorphism` it gives
`LocalFieldReconstruction.ProPTheorem`, the theorem for the maximal pro-`p` quotients of two local
fields of which the first has positive characteristic ([Abrashkin 2010, Thm. A][Abrashkin2010]).

## Main statements

* `LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_automorphism`: an automorphism of
  `ProPQuotient E p` respecting the ramification filtration at the positive indices is induced by
  an automorphism of `AlgebraicClosure E` extending a field automorphism of `E`.
* `LocalFieldReconstruction.proPAutomorphismTheorem`: the proposition
  `LocalFieldReconstruction.ProPAutomorphismTheorem` holds.
* `LocalFieldReconstruction.proPTheorem`: the proposition `LocalFieldReconstruction.ProPTheorem`
  holds.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction

/-- For a nonarchimedean local field `E` of characteristic a prime `p`, every automorphism `g` of
the topological group `ProPQuotient E p` mapping `proPFiltration E p v` onto itself for every
`0 < (v : ℝ)` is induced by an automorphism `θ` of `AlgebraicClosure E` extending a field
automorphism `f` of `E`: `θ` extends the automorphism `muMax E p g hg` of `maximalPExtension E p`
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem exists_ringEquiv_eq_conjugate_of_automorphism (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (p : ℕ) [Fact p.Prime] [CharP E p]
    (g : ProPQuotient E p ≃ₜ* ProPQuotient E p)
    (hg : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration E p v).map (g : ProPQuotient E p →* ProPQuotient E p) =
        proPFiltration E p v) :
    ∃ f : E ≃+* E, ∃ θ : AlgebraicClosure E ≃+* AlgebraicClosure E,
      ∃ hθ : ∀ a : E, θ (algebraMap E _ a) = algebraMap E _ (f a),
        ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ) :=
  exists_ringEquiv_eq_conjugate_of_maximalPExtension p g (muMax E p g hg) (muMax_spec E p g hg)

/-- The theorem for maximal pro-`p` quotients holds in the case of one field
([Abrashkin 2010, §6][Abrashkin2010]). -/
theorem proPAutomorphismTheorem : ProPAutomorphismTheorem :=
  fun E _ _ _ _ p _ _ g hg ↦ exists_ringEquiv_eq_conjugate_of_automorphism E p g hg

/-- The theorem for maximal pro-`p` quotients in positive characteristic: for local fields `K₀`,
`K₁` with `K₀` of positive characteristic and of residue characteristic `p`, every isomorphism of
`ProPQuotient K₀ p` onto `ProPQuotient K₁ p` respecting the ramification filtrations at the
positive indices is induced by an isomorphism of algebraic closures extending a field isomorphism
`K₀ ≃+* K₁` ([Abrashkin 2010, Thm. A][Abrashkin2010]). The absolute form follows by
`LocalFieldReconstruction.exists_ringEquiv_eq_conjugate_of_proPTheorem`. -/
theorem proPTheorem : ProPTheorem :=
  proPTheorem_of_automorphism proPAutomorphismTheorem

end LocalFieldReconstruction
