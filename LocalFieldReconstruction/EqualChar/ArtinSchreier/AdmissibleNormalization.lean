module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Analytic.Normalization
public import LocalFieldReconstruction.EqualChar.Analytic.Rigidity
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Admissible
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Automorphism

/-!
# Substitutions act by admissible automorphisms

Let `k` be a field with `p ^ N0` elements. A formal coordinate `ψ` over `k` acts by `substDual p ψ`
on the quotient `ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)` of `k⸨X⸩` by the image of the
Artin–Schreier map and the power series. This quotient is the dual of the abelianized inertia group
modulo `p` of the maximal `p`-extension of `k⸨X⸩`, and `substDual p ψ` is the transpose of the
action η* on that group of the automorphism η of `k⸨X⸩` over `k` that sends the variable to `ψ`.
This file proves that `substDual p ψ` is admissible ([Abrashkin 2010, Prop. 2.4][Abrashkin2010]),
and that composing an endomorphism `φ` that is admissible below a bound `B` with `substDual p ψ` on
the right multiplies its matrix `analyticArray p hN φ` of coefficients of index `0`, in a range of
indices, by the matrix of the analytic coefficients of `ψ`.

Through this formula, statements on the arrays that `mulAnalyticCoeff` defines become statements on
endomorphisms of the quotient: the two steps that normalize the first rows of the matrix of an
admissible automorphism ([Abrashkin 2010, Prop. 2.5 and Prop. 2.6][Abrashkin2010]), and the
computation of the matrix of an endomorphism that a substitution normalizes to the identity matrix.
The local rigidity of the automorphisms of `k⸨X⸩` over `k`
([Abrashkin 2010, Prop. 2.7][Abrashkin2010]) follows from the corresponding statement on analytic
coefficients, since the coefficients of index `0` of `substDual p ψ` are analytic coefficients of
`ψ`.

## Main statements

* `LocalFieldReconstruction.isAdmissible_substDual`: `substDual p ψ` is admissible.
* `LocalFieldReconstruction.IsAdmissibleBelow.comp_substDual`: the composite of an endomorphism that
  is admissible below `B` with `substDual p ψ` on the right is admissible below `B`.
* `LocalFieldReconstruction.analyticArray_comp_substDual`: the entry of the matrix of this composite
  at `a` and `b` below `B`, with `b < a * p ^ N0`, is
  `mulAnalyticCoeff (analyticArray p hN φ) ψ.toPowerSeries a b`.
* `LocalFieldReconstruction.exists_substDual_normalize_rows_one_two`: for `p ≠ 2`, a formal
  coordinate that extends by one column the normalization of the rows `1` and `2` of the matrix.
* `LocalFieldReconstruction.exists_substDual_normalize_rows_one_three`: for `p = 2`, a formal
  coordinate that extends the normalization of the row `1` of the matrix by four columns and that of
  its row `3` by two.
* `LocalFieldReconstruction.X_pow_dvd_sub_of_artinSchreierCoeff_eq`,
  `LocalFieldReconstruction.X_pow_dvd_sub_of_artinSchreierCoeff_eq_of_charTwo`: two formal
  coordinates whose actions have the same coefficients of index `0` in a range of indices are
  congruent modulo a power of `PowerSeries.X`.
* `LocalFieldReconstruction.artinSchreierCoeff_eq_analyticCoeff_inv`: if the composite of `φ` with
  `substDual p ψ` on the right has the coefficients of index `0` of the identity in a range of
  indices, then those of `φ` in that range are the analytic coefficients of `ψ⁻¹`.

## Implementation notes

* The paper writes composites from left to right ([Abrashkin 2010, p.3][Abrashkin2010]), and
  transposition reverses them. For an automorphism f of the abelianized inertia group modulo `p`
  with transpose `φ`, and for the automorphism η of `k⸨X⸩` over `k` that sends the variable to `ψ`,
  the composite of `φ` with `substDual p ψ` on the right is the transpose of the paper's f η*. The
  paper chooses η through the expansion of η⁻¹; here `ψ` is the expansion of η itself, which changes
  the formal coordinates that the proofs choose and not the statements.
* `LocalFieldReconstruction.analyticArray_comp_substDual` relates the array of a composite with
  `substDual p ψ` to the matrices of analytic coefficients. The two normalization statements and
  `LocalFieldReconstruction.artinSchreierCoeff_eq_analyticCoeff_inv` are this formula applied to a
  statement on such matrices, with bounds on the indices. The two rigidity statements do not use
  it: they read the coefficients of index `0` of `substDual p ψ` as analytic coefficients of `ψ`, by
  `LocalFieldReconstruction.artinSchreierCoeff_substDual_zero`.
* The formula holds at `a` and `b` below `B` with `b < a * p ^ N0`. The paper states it for
  admissible automorphisms, at `a ≤ b` with `b < a * p ^ N0`
  ([Abrashkin 2010, Prop. 2.2][Abrashkin2010]), and applies it to automorphisms that are only known
  to be admissible below a bound ([Abrashkin 2010, Prop. 5.9][Abrashkin2010]). For such an
  endomorphism `φ`, nothing is known of the row `a` of its array when `B ≤ a`, hence the hypothesis
  `a < B`, which follows from `b < B` when `a ≤ b`.
* For the same reason, the two normalization statements assume that `φ` is admissible below a bound
  `B` larger than the columns they concern, where the paper assumes an admissible automorphism. The
  part of their conclusions that says which entries of the matrix of `φ` the composite keeps has the
  hypotheses `b < B` and `b < a * p ^ N0`, which the corresponding statements on arrays,
  `LocalFieldReconstruction.exists_formalCoordinate_normalize_rows_one_two` and
  `LocalFieldReconstruction.exists_formalCoordinate_normalize_rows_one_three`, do not have: outside
  this range the matrix of the composite is not the product of the two matrices.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open scoped LaurentSeries

namespace LocalFieldReconstruction

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] {N0 : ℕ} (hN : Nat.card k = p ^ N0) [NeZero N0]

local notation "V°" => ArtinSchreierPolarQuotient k⸨X⸩ p (integralPart k)

/-! ## Substitutions are admissible -/

/-- For a formal coordinate `ψ` over a field `k` with `p ^ N0` elements, `substDual p ψ` is
admissible. In the dual statement, an automorphism of `k⸨X⸩` over `k` acts on the abelianized
inertia group modulo `p` of the maximal `p`-extension of `k⸨X⸩` by an admissible automorphism
([Abrashkin 2010, Prop. 2.4][Abrashkin2010]). -/
theorem isAdmissible_substDual (ψ : TauCeti.FormalCoordinate k) :
    IsAdmissible p hN (substDual p ψ : V° →ₗ[ZMod p] V°) :=
  isAdmissible_iff.2 fun c b _ hm h ↦ artinSchreierCoeff_substDual_eq_zero p hN ψ c b hm h

/-- For a formal coordinate `ψ` over a field `k` with `p ^ N0` elements, `substDual p ψ` lies in the
group `admissibleSubgroup p hN` of the admissible linear automorphisms
([Abrashkin 2010, Prop. 2.4][Abrashkin2010]). -/
theorem substDual_mem_admissibleSubgroup (ψ : TauCeti.FormalCoordinate k) :
    substDual p ψ ∈ admissibleSubgroup p hN :=
  isAdmissible_substDual p hN ψ

variable {p hN}

/-- For an endomorphism `φ` that is admissible below `B` and a formal coordinate `ψ` over a field
`k` with `p ^ N0` elements, the composite of `φ` with `substDual p ψ` on the right is admissible
below `B`. -/
theorem IsAdmissibleBelow.comp_substDual {B : ℕ} {φ : V° →ₗ[ZMod p] V°}
    (hφ : IsAdmissibleBelow p hN B φ) (ψ : TauCeti.FormalCoordinate k) :
    IsAdmissibleBelow p hN B (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) :=
  hφ.comp ((isAdmissible_substDual p hN ψ).isAdmissibleBelow B) (mapsPoleFiltration_substDual p ψ)

/-! ## The matrix of a composite with a substitution -/

/-- Let `φ` be an endomorphism that is admissible below `B`, and let `ψ` be a formal coordinate over
a field `k` with `p ^ N0` elements. At `a` and `b` below `B` with `b < a * p ^ N0`, the entry of the
matrix `analyticArray p hN` of the composite of `φ` with `substDual p ψ` on the right is
`mulAnalyticCoeff (analyticArray p hN φ) ψ.toPowerSeries a b`: the sum, over `c` from `a` to `b`, of
the `analyticArray p hN φ a c * analyticCoeff ψ.toPowerSeries c b`. This is how the paper computes
the coefficients α_ab0(f η*) of the composite of an admissible automorphism f with the action of an
automorphism η of `k⸨X⸩` over `k`, from its formula for the coefficients of index `0` of a composite
and its formula for the action of η. The paper does so for admissible f; here `φ` is only admissible
below `B`, and the row `a` must be below `B` as well as the column `b`
([Abrashkin 2010, Prop. 2.5][Abrashkin2010]). -/
theorem analyticArray_comp_substDual {B : ℕ} {φ : V° →ₗ[ZMod p] V°}
    (hφ : IsAdmissibleBelow p hN B φ) (ψ : TauCeti.FormalCoordinate k) {a b : ℕ} (ha : a < B)
    (hb : b < B) (hab : b < a * p ^ N0) :
    analyticArray p hN (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) a b =
      mulAnalyticCoeff (analyticArray p hN φ) ψ.toPowerSeries a b := by
  rw [analyticArray_comp hφ ((isAdmissible_substDual p hN ψ).isAdmissibleBelow B)
    (mapsPoleFiltration_substDual p ψ) ha hb hab, mulAnalyticCoeff]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [analyticArray_substDual p hN ψ
    (hab.trans_le (Nat.mul_le_mul_right _ (Finset.mem_Icc.1 hc).1))]

/-! ## The two normalization steps -/

/-- Let `k` be a field with `p ^ N0` elements, where `p ≠ 2`, let `2 ≤ w₀` with `w₀ + 1 ≤ p ^ N0`,
and let `φ` be an endomorphism that is admissible below `B`, where `w₀ + 1 < B`. Suppose that the
matrix `analyticArray p hN φ` has a nonzero entry at `2`, `2`, that its row `1` is that of the
identity matrix at the columns `a < w₀` prime to `p`, and that its row `2` is zero at the columns
`a` from `2` to `w₀` congruent to `1` modulo `p`. Then for some formal coordinate `ψ`, congruent to
`PowerSeries.X` modulo `PowerSeries.X ^ w₀`, the matrix of the composite of `φ` with `substDual p ψ`
on the right has the last two properties for `w₀ + 1` in place of `w₀`, and it agrees with the
matrix of `φ` at the entries `a`, `b` with `a ≤ b`, `b < a + (w₀ - 1)`, `b` prime to `p`, `b < B`
and `b < a * p ^ N0`. The paper states this for an admissible automorphism f, whose transpose is
`φ`, and for f η*, where η is the automorphism of `k⸨X⸩` over `k` that sends the variable to `ψ`,
with three differences. It allows `w₀ = 1`, a case to which its proof does not apply. It does not
assume that the entry at `2`, `2` is nonzero: this holds for the admissible automorphisms, and it is
a hypothesis here because `φ` is not assumed to be injective. It does not state which entries are
kept ([Abrashkin 2010, Prop. 2.5][Abrashkin2010]). -/
theorem exists_substDual_normalize_rows_one_two (hp2 : p ≠ 2) (φ : V° →ₗ[ZMod p] V°)
    {B w₀ : ℕ} (hφ : IsAdmissibleBelow p hN B φ) (hw₀ : 2 ≤ w₀) (hwN : w₀ + 1 ≤ p ^ N0)
    (hwB : w₀ + 1 < B)
    (h1 : ∀ a, ¬ p ∣ a → 1 ≤ a → a < w₀ → analyticArray p hN φ 1 a = if a = 1 then 1 else 0)
    (h2 : ∀ a, a ≡ 1 [MOD p] → 2 ≤ a → a ≤ w₀ → analyticArray p hN φ 2 a = 0)
    (h22 : analyticArray p hN φ 2 2 ≠ 0) :
    ∃ ψ : TauCeti.FormalCoordinate k, PowerSeries.X ^ w₀ ∣ ψ.toPowerSeries - PowerSeries.X ∧
      (∀ a, ¬ p ∣ a → 1 ≤ a → a ≤ w₀ →
        analyticArray p hN (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) 1 a =
          if a = 1 then 1 else 0) ∧
      (∀ a, a ≡ 1 [MOD p] → 2 ≤ a → a ≤ w₀ + 1 →
        analyticArray p hN (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) 2 a = 0) ∧
      ∀ a b, a ≤ b → ¬ p ∣ b → b < a + (w₀ - 1) → b < B → b < a * p ^ N0 →
        analyticArray p hN (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) a b =
          analyticArray p hN φ a b := by
  obtain ⟨ψ, hψ, h1', h2', hkeep⟩ :=
    exists_formalCoordinate_normalize_rows_one_two p hp2 (analyticArray p hN φ) hw₀ h1 h2 h22
  refine ⟨ψ, hψ, fun a ha h1a haw ↦ ?_, fun a ha h2a haw ↦ ?_, fun a b hab hb hlt hbB hbN ↦ ?_⟩
  · rw [analyticArray_comp_substDual hφ ψ (by omega) (by omega) (by omega)]
    exact h1' a ha h1a haw
  · rw [analyticArray_comp_substDual hφ ψ (by omega) (by omega) (by omega)]
    exact h2' a ha h2a haw
  · rw [analyticArray_comp_substDual hφ ψ (by omega) hbB hbN]
    exact hkeep a b hab hb hlt

/-- Let `k` be a field with `p ^ N0` elements, where `p = 2`, let `1 ≤ M` with `4 * M + 1 < p ^ N0`,
and let `φ` be an endomorphism that is admissible below `B`, where `4 * M + 1 < B`. Suppose that the
row `1` of the matrix `analyticArray p hN φ` is that of the identity matrix at the odd columns
`a ≤ 4 * M - 3`, and that its row `3` is that of the identity matrix at the odd columns `a` from `3`
to `4 * M - 1`. Then for some formal coordinate `ψ`, congruent to `PowerSeries.X` modulo
`PowerSeries.X ^ (2 * M)`, the matrix of the composite of `φ` with `substDual p ψ` on the right has
these two properties up to the column `4 * M + 1`, and it agrees with the matrix of `φ` at the
entries `a`, `b` with `a ≤ b`, `b` odd, `b < a + (4 * M - 2)`, `b < B` and `b < a * p ^ N0`. The
paper states this for an admissible automorphism f, whose transpose is `φ`, and for f η*, where η is
the automorphism of `k⸨X⸩` over `k` that sends the variable to `ψ`, with w₀ for `4 * M`. It states
neither the congruence of `ψ` to `PowerSeries.X` nor which entries are kept
([Abrashkin 2010, Prop. 2.6][Abrashkin2010]). -/
theorem exists_substDual_normalize_rows_one_three (hp2 : p = 2) (φ : V° →ₗ[ZMod p] V°)
    {B M : ℕ} (hφ : IsAdmissibleBelow p hN B φ) (hM : 1 ≤ M) (hMN : 4 * M + 1 < p ^ N0)
    (hMB : 4 * M + 1 < B)
    (h1 : ∀ a, Odd a → a ≤ 4 * M - 3 → analyticArray p hN φ 1 a = if a = 1 then 1 else 0)
    (h3 : ∀ a, Odd a → 3 ≤ a → a ≤ 4 * M - 1 →
      analyticArray p hN φ 3 a = if a = 3 then 1 else 0) :
    ∃ ψ : TauCeti.FormalCoordinate k,
      (∀ a, Odd a → a ≤ 4 * M + 1 →
        analyticArray p hN (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) 1 a =
          if a = 1 then 1 else 0) ∧
      (∀ a, Odd a → 3 ≤ a → a ≤ 4 * M + 1 →
        analyticArray p hN (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) 3 a =
          if a = 3 then 1 else 0) ∧
      (∀ a b, a ≤ b → Odd b → b < a + (4 * M - 2) → b < B → b < a * p ^ N0 →
        analyticArray p hN (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) a b =
          analyticArray p hN φ a b) ∧
      PowerSeries.X ^ (2 * M) ∣ ψ.toPowerSeries - PowerSeries.X := by
  subst hp2
  obtain ⟨ψ, h1', h3', hkeep, hψ⟩ :=
    exists_formalCoordinate_normalize_rows_one_three (analyticArray 2 hN φ) hM h1 h3
  refine ⟨ψ, fun a ha haM ↦ ?_, fun a ha h3a haM ↦ ?_, fun a b hab hb hlt hbB hbN ↦ ?_, hψ⟩
  · rw [analyticArray_comp_substDual hφ ψ (by omega) (by omega) (by omega)]
    exact h1' a ha haM
  · rw [analyticArray_comp_substDual hφ ψ (by omega) (by omega) (by omega)]
    exact h3' a ha h3a haM
  · rw [analyticArray_comp_substDual hφ ψ (by omega) hbB hbN]
    exact hkeep a b hab hb hlt

/-! ## Local rigidity -/

/-- Two formal coordinates `ψ` and `ψ₁` over a field `k` with `p ^ N0` elements whose actions have
the same coefficients of index `0` at all `c ≤ b` with `a ≤ c` and `b < w₀`, where
`w₀ ≤ a * p ^ N0`, have the same analytic coefficients at all `c ≤ b` prime to `p` with `a ≤ c` and
`b < w₀`. -/
private theorem analyticCoeff_eq_of_artinSchreierCoeff_eq {ψ ψ₁ : TauCeti.FormalCoordinate k}
    {a w₀ : ℕ} (hwN : w₀ ≤ a * p ^ N0)
    (hα : ∀ c b : PrimeToPNat p, a ≤ (c : ℕ) → (c : ℕ) ≤ b → (b : ℕ) < w₀ →
      artinSchreierCoeff p hN (substDual p ψ : V° →ₗ[ZMod p] V°) c b 0 =
        artinSchreierCoeff p hN (substDual p ψ₁ : V° →ₗ[ZMod p] V°) c b 0)
    {c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) (hbw : b < w₀) (hc : ¬ p ∣ c) (hb : ¬ p ∣ b) :
    analyticCoeff ψ.toPowerSeries c b = analyticCoeff ψ₁.toPowerSeries c b := by
  have hbN : b < c * p ^ N0 := hbw.trans_le (hwN.trans (Nat.mul_le_mul_right _ hac))
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h ↦ hc (h ▸ dvd_zero p)
  exact (artinSchreierCoeff_substDual_zero p hN ψ ⟨c, hc0, hc⟩ ⟨b, hc0.trans_le hcb, hb⟩
    hbN).symm.trans ((hα _ _ hac hcb hbw).trans
      (artinSchreierCoeff_substDual_zero p hN ψ₁ ⟨c, hc0, hc⟩ ⟨b, hc0.trans_le hcb, hb⟩ hbN))

/-- Let `k` be a field with `p ^ N0` elements, where `p ≠ 2`, let `a` be prime to `p`, and let `w₀`
be a multiple of `p` with `a + 1 < w₀` and `w₀ ≤ a * p ^ N0`. If the actions `substDual p ψ` and
`substDual p ψ₁` of two formal coordinates over `k` have the same coefficients of index `0` at all
indices `c ≤ b` with `a ≤ c` and `b < w₀`, then `ψ` and `ψ₁` are congruent modulo
`PowerSeries.X ^ (w₀ - a + 1)`. In the dual statement, `ψ` and `ψ₁` are the images of the variable
under two automorphisms η and η₁ of `k⸨X⸩` over `k`, and the hypothesis is on the coefficients
α_cb0(η*) and α_cb0(η₁*). In the paper's remark after the proposition, the hypothesis is replaced by
the congruence modulo $M^{(w_0)}$ of the endomorphisms $f_{an}$ that these coefficients define, for
η* and η₁* as f, which implies it. To compare two ring automorphisms `ε` and `ε₁` of `k⸨X⸩` that fix
the constants, first write `polarAut p ε.symm` as `substDual p (coordOfRingEquiv ε)` by
`LocalFieldReconstruction.polarAut_symm_eq_substDual`, and likewise for `ε₁`
([Abrashkin 2010, Prop. 2.7][Abrashkin2010]). -/
theorem X_pow_dvd_sub_of_artinSchreierCoeff_eq (hp2 : p ≠ 2)
    {ψ ψ₁ : TauCeti.FormalCoordinate k} {a w₀ : ℕ} (ha : ¬ p ∣ a) (hw : p ∣ w₀)
    (haw : a + 1 < w₀) (hwN : w₀ ≤ a * p ^ N0)
    (hα : ∀ c b : PrimeToPNat p, a ≤ (c : ℕ) → (c : ℕ) ≤ b → (b : ℕ) < w₀ →
      artinSchreierCoeff p hN (substDual p ψ : V° →ₗ[ZMod p] V°) c b 0 =
        artinSchreierCoeff p hN (substDual p ψ₁ : V° →ₗ[ZMod p] V°) c b 0) :
    PowerSeries.X ^ (w₀ - a + 1) ∣ ψ.toPowerSeries - ψ₁.toPowerSeries :=
  X_pow_dvd_sub_of_analyticCoeff_eq p hp2 ha hw haw fun _ _ hac hcb hbw hc hb ↦
    analyticCoeff_eq_of_artinSchreierCoeff_eq hwN hα hac hcb hbw hc hb

/-- Let `k` be a field with `p ^ N0` elements, where `p = 2`, let `a` be odd, and let
`w₀ ≤ a * p ^ N0`. If the actions `substDual p ψ` and `substDual p ψ₁` of two formal coordinates
over `k` have the same coefficients of index `0` at all indices `c ≤ b` with `a ≤ c` and `b < w₀`,
then `ψ` and `ψ₁` are congruent modulo `PowerSeries.X ^ ((w₀ - a + 1) / 2)`. In the dual statement,
`ψ` and `ψ₁` are the images of the variable under two automorphisms η and η₁ of `k⸨X⸩` over `k`, and
the hypothesis is on the coefficients α_cb0(η*) and α_cb0(η₁*). The paper also assumes that `4`
divides `w₀` and that `a + 2 < w₀`; neither is assumed here. In the paper's remark after the
proposition, the hypothesis is replaced by the congruence modulo $M^{(w_0)}$ of the endomorphisms
$f_{an}$ that these coefficients define, for η* and η₁* as f, which implies it. To compare two ring
automorphisms `ε` and `ε₁` of `k⸨X⸩` that fix the constants, first write `polarAut p ε.symm` as
`substDual p (coordOfRingEquiv ε)` by `LocalFieldReconstruction.polarAut_symm_eq_substDual`, and
likewise for `ε₁` ([Abrashkin 2010, Prop. 2.7][Abrashkin2010]). -/
theorem X_pow_dvd_sub_of_artinSchreierCoeff_eq_of_charTwo (hp2 : p = 2)
    {ψ ψ₁ : TauCeti.FormalCoordinate k} {a w₀ : ℕ} (ha : Odd a) (hwN : w₀ ≤ a * p ^ N0)
    (hα : ∀ c b : PrimeToPNat p, a ≤ (c : ℕ) → (c : ℕ) ≤ b → (b : ℕ) < w₀ →
      artinSchreierCoeff p hN (substDual p ψ : V° →ₗ[ZMod p] V°) c b 0 =
        artinSchreierCoeff p hN (substDual p ψ₁ : V° →ₗ[ZMod p] V°) c b 0) :
    PowerSeries.X ^ ((w₀ - a + 1) / 2) ∣ ψ.toPowerSeries - ψ₁.toPowerSeries := by
  subst hp2
  exact X_pow_dvd_sub_of_analyticCoeff_eq_of_charTwo ha fun _ _ hac hcb hbw hc hb ↦
    analyticCoeff_eq_of_artinSchreierCoeff_eq hwN hα hac hcb hbw hc hb

/-! ## The matrix of an endomorphism normalized by a substitution -/

/-- Let `φ` be an endomorphism that is admissible below `B`, let `ψ` be a formal coordinate over a
field `k` with `p ^ N0` elements, and let `W ≤ B` with `W ≤ p ^ N0`. Suppose that the coefficients
of index `0` of the composite of `φ` with `substDual p ψ` on the right are those of the identity at
all indices `a ≤ c` below `W`. Then the coefficients of index `0` of `φ` at the indices `a ≤ b`
below `W` are analytic coefficients of the inverse of `ψ`:
`artinSchreierCoeff p hN φ a b 0 = analyticCoeff ψ⁻¹.toPowerSeries a b`. The paper constructs such a
`ψ` with `W = p ^ (N0 - 3)`, for the transposes `φ` of the automorphisms f that it normalizes
([Abrashkin 2010, Prop. 5.9][Abrashkin2010]), and announces this conclusion for them: in this range
the coefficients α_ab0(f) are the coefficients α_ab0(η*) of an automorphism η of `k⸨X⸩` over `k`
([Abrashkin 2010, §5, p.36][Abrashkin2010]). -/
theorem artinSchreierCoeff_eq_analyticCoeff_inv {B : ℕ} {φ : V° →ₗ[ZMod p] V°}
    (hφ : IsAdmissibleBelow p hN B φ) (ψ : TauCeti.FormalCoordinate k) {W : ℕ} (hWB : W ≤ B)
    (hWN : W ≤ p ^ N0)
    (hδ : ∀ a c : PrimeToPNat p, (a : ℕ) ≤ c → (c : ℕ) < W →
      artinSchreierCoeff p hN (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) a c 0 =
        if a = c then 1 else 0)
    (a b : PrimeToPNat p) (hab : (a : ℕ) ≤ b) (hb : (b : ℕ) < W) :
    artinSchreierCoeff p hN φ a b 0 = analyticCoeff ψ⁻¹.toPowerSeries a b := by
  -- `φ` is the composite of `φ ∘ₗ substDual p ψ` with `substDual p ψ⁻¹` on the right
  have hinv : substDual p ψ * substDual p ψ⁻¹ = 1 := by
    rw [← substDual_mul, mul_inv_cancel, substDual_one]
  have hcomp : (φ ∘ₗ (substDual p ψ : V° →ₗ[ZMod p] V°)) ∘ₗ
      (substDual p ψ⁻¹ : V° →ₗ[ZMod p] V°) = φ :=
    LinearMap.ext fun v ↦ congrArg φ (LinearEquiv.congr_fun hinv v)
  have key := analyticArray_comp_substDual (hφ.comp_substDual ψ) ψ⁻¹
    (hab.trans_lt (hb.trans_le hWB)) (hb.trans_le hWB)
    (hb.trans_le (hWN.trans (Nat.le_mul_of_pos_left _ a.coe_pos)))
  rw [hcomp, analyticArray_coe, mulAnalyticCoeff] at key
  rw [key, Finset.sum_eq_single (a : ℕ)]
  · rw [analyticArray_coe, hδ a a le_rfl (hab.trans_lt hb), ite_eq_left rfl, one_mul]
  · intro c hc hca
    by_cases hc0 : c = 0 ∨ p ∣ c
    · rw [analyticArray_eq_zero_of_right p hN _ _ hc0, zero_mul]
    · obtain ⟨c, rfl⟩ : ∃ c' : PrimeToPNat p, (c' : ℕ) = c :=
        ⟨⟨c, Nat.pos_of_ne_zero (not_or.1 hc0).1, (not_or.1 hc0).2⟩, rfl⟩
      rw [analyticArray_coe, hδ a c (Finset.mem_Icc.1 hc).1 ((Finset.mem_Icc.1 hc).2.trans_lt hb),
        ite_eq_right fun h : a = c ↦ hca (h ▸ rfl), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_Icc.2 ⟨le_rfl, hab⟩) h

end LocalFieldReconstruction
