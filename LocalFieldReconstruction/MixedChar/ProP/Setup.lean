module

public import Mathlib
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction
public import LocalFieldReconstruction.EqualChar.ProP.Theorem
public import LocalFieldReconstruction.MixedChar.ClassFieldTower
public import LocalFieldReconstruction.MixedChar.NormField.Field
public import LocalFieldReconstruction.MixedChar.NormField.Filtration

/-!
# Fields of norms for the theorem for maximal pro-`p` quotients in characteristic `0`

Let `K₀`, `K₁` be nonarchimedean local fields, `K₀` of characteristic `0` and residue
characteristic `p`, and `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` an isomorphism respecting the
filtrations at the positive indices. This file sets up the fields of norms through which
[Abrashkin 2010, §7][Abrashkin2010] reduces the theorem for maximal pro-`p` quotients in
characteristic `0` to the one in characteristic `p`, and applies the latter to them.

The class-field tower of `K₀` (`LocalFieldReconstruction.MixedChar.exists_isUpperTower`) is an
upper tower of degree `Nat.card 𝓀[K₀]`, a positive power of `p`; its transport along `g`
(`LocalFieldReconstruction.MixedChar.transportTower`) is an upper tower of `K₁` of the same degree
(`LocalFieldReconstruction.MixedChar.IsUpperTower.transport`). With uniformizers of `K₀` and `K₁`,
these are data `D₀ : NormFieldData K₀ p` and `D₁ : NormFieldData K₁ p`. Their fields of norms
`D₀.normField ⊤` and `D₁.normField ⊤` are local fields of characteristic `p`, so of residue
characteristic `p`, and `g` induces a filtered isomorphism `g'` of their maximal pro-`p` quotients
(`LocalFieldReconstruction.MixedChar.exists_proPQuotient_normField_equiv`). The theorem in
characteristic `p`, `LocalFieldReconstruction.proPTheorem`, then gives a field isomorphism `f` of
the fields of norms and an isomorphism `θ` of their algebraic closures extending it, whose
conjugation induces `g'`.

## Main statements

* `LocalFieldReconstruction.MixedChar.exists_normFieldData_pair`: the towers `D₀` and `D₁`, of the
  same degree, the groups of `D₁` being the transport along `g` of those of `D₀`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.ringChar_normField_top_ne_zero`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.ringChar_residueField_normField_top`: the field
  of norms of `⊤` has positive characteristic, and residue characteristic `p`.
* `LocalFieldReconstruction.MixedChar.exists_normField_equiv_of_proP`: the theorem in
  characteristic `p`, applied to the fields of norms.

## Implementation notes

* The structure of local field on `D.normField ⊤` is a theorem,
  `LocalFieldReconstruction.MixedChar.NormFieldData.isNonarchimedeanLocalField_top`, not an
  instance, as in `LocalFieldReconstruction.MixedChar.NormField.Field`; the statements that need
  it take it as an instance argument, to be supplied with `haveI`.
* `LocalFieldReconstruction.MixedChar.exists_normFieldData_pair` needs neither `Fact p.Prime` nor
  a `ℚ_[p]`-algebra structure on `K₀` or `K₁`, which `NormFieldData` does not mention.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open TauCeti TauCeti.LocalFieldsRamification ValuativeRel

namespace LocalFieldReconstruction.MixedChar

/-! ## The two towers -/

section Pair

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] {p : ℕ}

/-- For `K₀` of characteristic `0` and residue characteristic `p`, and `g` respecting the
filtrations at the positive indices, there are data `D₀ : NormFieldData K₀ p` and
`D₁ : NormFieldData K₁ p` of the same degree, the groups of `D₁` being the transport along `g` of
those of `D₀`: `D₀.H` is the class-field tower of `K₀`, of degree `Nat.card 𝓀[K₀]`, a positive
power of `p` ([Abrashkin 2010, §7][Abrashkin2010]). -/
theorem exists_normFieldData_pair (hK : ringChar K₀ = 0) (h₀ : ringChar 𝓀[K₀] = p)
    (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ∃ (D₀ : NormFieldData K₀ p) (D₁ : NormFieldData K₁ p),
      D₁.d = D₀.d ∧ D₁.H = transportTower g D₀.H := by
  have : CharP K₀ 0 := ringChar.of_eq hK
  have : CharZero K₀ := CharP.charP_to_charZero K₀
  -- step 1: the class-field tower of `K₀`, of degree `p ^ f` with `0 < f`
  obtain ⟨H, hH, hker, -⟩ := exists_isUpperTower K₀ h₀
  obtain ⟨-, f, hf⟩ := exists_natCard_residueField_eq_pow h₀
  have hf0 : 0 < f := Nat.pos_of_ne_zero fun h ↦
    (Finite.one_lt_card (α := 𝓀[K₀])).ne' (by rw [hf, h, pow_zero])
  -- step 2: uniformizers, and the transported tower
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K₀]
  obtain ⟨π₁, hπ₁⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K₁]
  exact ⟨⟨_, f, hf, hf0, H, hH, π₀, hπ₀⟩,
    ⟨_, f, hf, hf0, transportTower g H, (hH.transport g hg hker).1, π₁, hπ₁⟩, rfl, rfl⟩

end Pair

/-! ## The field of norms of `⊤` as a local field of characteristic `p` -/

namespace NormFieldData

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

/-- The field of norms of `⊤` is a nonarchimedean local field
(`LocalFieldReconstruction.MixedChar.NormFieldData.isNonarchimedeanLocalField`). Use
`haveI := D.isNonarchimedeanLocalField_top` to activate it. -/
theorem isNonarchimedeanLocalField_top : IsNonarchimedeanLocalField (D.normField ⊤) :=
  D.isNonarchimedeanLocalField isOpen_univ

/-- The field of norms of `⊤` has characteristic `p`, by the instance it inherits from the tilt
field. -/
theorem charP_normField_top : CharP (D.normField ⊤) p :=
  inferInstance

/-- The field of norms of `⊤` has positive characteristic. -/
theorem ringChar_normField_top_ne_zero : ringChar (D.normField ⊤) ≠ 0 := by
  rw [D.ringChar_normField]
  exact (Fact.out : p.Prime).ne_zero

/-- The residue field of the field of norms of `⊤` has characteristic `p`, that of the field
(`LocalFieldReconstruction.ringChar_residueField_of_charP`). -/
theorem ringChar_residueField_normField_top :
    ringChar (IsLocalRing.ResidueField
      (Valuation.integer (ValuativeRel.valuation (D.normField ⊤)))) = p :=
  ringChar_residueField_of_charP _ p (Fact.out : p.Prime).ne_zero

end NormFieldData

/-! ## The theorem in characteristic `p` on the fields of norms -/

section CharP

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K₀ p]
  [FinitePadicExtension K₁ p] {D₀ : NormFieldData K₀ p} {D₁ : NormFieldData K₁ p}
  {g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p}

/-- Let `g` respect the filtrations at the positive indices, and `D₁` have the degree of `D₀`, its
groups being the transport along `g` of those of `D₀`. Then `g` maps the image of the group of `D₀`
onto that of `D₁`, and there are an isomorphism `g'` of the maximal pro-`p` quotients of the fields
of norms of `⊤`, a field isomorphism `f` of the fields of norms, and an isomorphism `θ` of their
algebraic closures extending it, such that `g'` maps the class of `γ` to the class of
`conjugate hθ γ`, and maps the class of `D₀.galoisNormEquiv σ₀` to the class of
`D₁.galoisNormEquiv σ₁` whenever `g` maps the class of `σ₀` to that of `σ₁`: `g'` is the filtered
isomorphism of `LocalFieldReconstruction.MixedChar.exists_proPQuotient_normField_equiv`, to which
the theorem in characteristic `p`, `LocalFieldReconstruction.proPTheorem`, applies
([Abrashkin 2010, §7][Abrashkin2010]). -/
theorem exists_normField_equiv_of_proP [PerfectField K₀] [PerfectField K₁]
    [IsNonarchimedeanLocalField (D₀.normField ⊤)] [IsNonarchimedeanLocalField (D₁.normField ⊤)]
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v)
    (hd : D₁.d = D₀.d) (hH : D₁.H = transportTower g D₀.H) :
    ((⨅ n, D₀.H n).map (QuotientGroup.mk' (proPKernel K₀ p))).map
        (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
      (⨅ n, D₁.H n).map (QuotientGroup.mk' (proPKernel K₁ p)) ∧
    ∃ g' : ProPQuotient (D₀.normField ⊤) p ≃ₜ* ProPQuotient (D₁.normField ⊤) p,
    ∃ f : D₀.normField ⊤ ≃+* D₁.normField ⊤,
    ∃ θ : AlgebraicClosure (D₀.normField ⊤) ≃+* AlgebraicClosure (D₁.normField ⊤),
    ∃ hθ : ∀ a, θ (algebraMap _ _ a) = algebraMap _ _ (f a),
      (∀ γ, g' (QuotientGroup.mk γ) = QuotientGroup.mk (conjugate hθ γ)) ∧
      ∀ (σ₀ : ↥(⨅ n, D₀.H n)) (σ₁ : ↥(⨅ n, D₁.H n)),
        g (QuotientGroup.mk (σ₀ : Field.absoluteGaloisGroup K₀) : ProPQuotient K₀ p) =
            (QuotientGroup.mk (σ₁ : Field.absoluteGaloisGroup K₁) : ProPQuotient K₁ p) →
          g' (QuotientGroup.mk (D₀.galoisNormEquiv σ₀)) =
            QuotientGroup.mk (D₁.galoisNormEquiv σ₁) := by
  -- step 1: the filtered isomorphism of the maximal pro-`p` quotients of the fields of norms
  obtain ⟨hA, g', hg', hmk⟩ := exists_proPQuotient_normField_equiv hg hd hH
  -- step 2: the theorem in characteristic `p`
  obtain ⟨f, θ, hθ, hconj⟩ := proPTheorem (D₀.normField ⊤) (D₁.normField ⊤) p
    D₀.ringChar_normField_top_ne_zero D₀.ringChar_residueField_normField_top g' hg'
  exact ⟨hA, g', f, θ, hθ, hconj, hmk⟩

end CharP

end LocalFieldReconstruction.MixedChar
