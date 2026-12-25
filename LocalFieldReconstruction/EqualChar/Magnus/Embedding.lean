module

public import Mathlib
public import LocalFieldReconstruction.WittVector.CharP
public import LocalFieldReconstruction.WordSeries.Topology
public import LocalFieldReconstruction.WittVector.PadicInt
public import LocalFieldReconstruction.WordSeries.Letters
public import LocalFieldReconstruction.EqualChar.Magnus.Algebra

/-!
# The Magnus embedding attached to a solution of the Frobenius equation

Let `p` be a prime, `Ω` a field of characteristic `p`, `G` a group acting on `Ω` by ring
automorphisms, and `e : ι → 𝕎 Ω` a family of Witt vectors fixed by `G`. The element of
[Abrashkin 2010, §1.3][Abrashkin2010] that the paper writes $e$ is the word series
`magnusElement e`, with coefficient `1` at the empty word, `e x` at the letter `x` and `0` at the
longer words. A solution of the Frobenius equation is a word series `f` over `𝕎 Ω` with constant
coefficient `1` and `coeffFrobenius ι Ω f = f * magnusElement e`
(`LocalFieldReconstruction.IsMagnusSolution e f`): for every word `w` and letter `x`, the Frobenius
moves the coefficient of `f` at `w * FreeMonoid.of x` by its coefficient at `w` times `e x`. For the
paper's element, attached to a local field of characteristic `p`, a solution exists with
coefficients in the Witt-vector lifting of its maximal `p`-extension
([Abrashkin 2010, Prop. 1.1][Abrashkin2010]). This file does not construct one: it derives, from any
solution `f`, the homomorphism from `G` to the units of the word series over `ℤ_[p]`.

The group `G` acts on word series over `𝕎 Ω` coefficientwise (`wordSeriesAction G ι`), and this
action commutes with the Frobenius and fixes `magnusElement e`. So for `τ : G` the Frobenius fixes
`wordSeriesAction G ι τ f * ↑hf.unit⁻¹`, which is therefore the extension of coefficients of a
unique word series `magnusConstant he hf τ` over `ℤ_[p]`: `τ` multiplies `f` on the left by the
extension of coefficients of `magnusConstant he hf τ`. The map `magnusConstant he hf` reverses
products, and `magnusEmbedding he hf τ` is the unit `magnusConstant he hf τ⁻¹`, whose extension of
coefficients is `wordSeriesAction G ι τ⁻¹ f * ↑hf.unit⁻¹`: a homomorphism from `G` to the units of
word series over `ℤ_[p]` with constant coefficient `1` ([Abrashkin 2010, §1.3][Abrashkin2010]). An
element of `G` that fixes the coordinates of the coefficients of `f` lies in its kernel, so that it
descends to the quotient by a normal subgroup fixing them. The elements whose image is congruent to
`1` modulo an ideal form a subgroup, normal when the ideal is two-sided; for the preimage of a
two-sided ideal of the series over `𝕎 Ω`, it is the stabilizer of `f` modulo that ideal. Two
solutions differ by a series with coefficients in `ℤ_[p]` on the left, and their embeddings by the
conjugation by this series ([Abrashkin 2010, Prop. 1.2(c)][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.magnusElement e`: a word series supported on the words of length at most
  `1`.
* `LocalFieldReconstruction.IsMagnusSolution e f`: `f` solves the Frobenius equation
  `coeffFrobenius ι Ω f = f * magnusElement e`, with constant coefficient `1`.
* `LocalFieldReconstruction.wordSeriesAction G ι`: the action of `G` on word series over `𝕎 Ω`, by
  ring automorphisms, coefficientwise.
* `LocalFieldReconstruction.magnusConstant he hf τ`: the series over `ℤ_[p]` with
  `wordSeriesAction G ι τ f = extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) * f`.
* `LocalFieldReconstruction.magnusEmbedding he hf`: the homomorphism from `G` to the units of word
  series over `ℤ_[p]` sending `τ` to `magnusConstant he hf τ⁻¹`.
* `LocalFieldReconstruction.magnusKer he hf 𝔍`: the elements `τ` with
  `(magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) - 1` in the ideal `𝔍`.
* `LocalFieldReconstruction.magnusEmbeddingQuot he hf N hN`: the homomorphism induced on the
  quotient by a normal subgroup `N` fixing the coordinates of the coefficients of `f`.

## Main statements

* `LocalFieldReconstruction.coeff_mul_magnusElement`: the coefficient of `F * magnusElement e` at a
  word `w * FreeMonoid.of x` is that of `F` at `w * FreeMonoid.of x` plus that of `F` at `w` times
  `e x`.
* `LocalFieldReconstruction.isMagnusSolution_iff`: the Frobenius equation, coefficientwise.
* `LocalFieldReconstruction.wordSeriesAction_apply_eq_mul`,
  `LocalFieldReconstruction.magnusConstant_mul`: `τ` multiplies `f` on the left by the extension of
  coefficients of `magnusConstant he hf τ`, and
  `magnusConstant he hf (σ * τ) = magnusConstant he hf τ * magnusConstant he hf σ`.
* `LocalFieldReconstruction.extendCoeff_coe_magnusEmbedding`: the extension of coefficients of
  `magnusEmbedding he hf τ` is `wordSeriesAction G ι τ⁻¹ f * ↑hf.unit⁻¹`.
* `LocalFieldReconstruction.image_magnusEmbedding`,
  `LocalFieldReconstruction.coe_magnusEmbedding_inv_sub_one_mem_iff`,
  `LocalFieldReconstruction.mem_magnusKer_iff_wordSeriesAction`: a subgroup has the same image under
  the embedding as under `magnusConstant he hf`, the images of `τ` and `τ⁻¹` are congruent to `1`
  modulo the same ideals, and `τ` fixes `f` modulo a two-sided ideal of the series over `𝕎 Ω`
  exactly when its image is congruent to `1` modulo the preimage of that ideal.
* `LocalFieldReconstruction.wordSeriesAction_iterate_coeffFrobenius`: the same constants for the
  images of `f` under the iterates of the Frobenius.
* `LocalFieldReconstruction.IsMagnusSolution.exists_eq_extendCoeff_mul`,
  `LocalFieldReconstruction.wordSeriesAction_extendCoeff_mul_sub`,
  `LocalFieldReconstruction.coe_magnusEmbedding_extendCoeff_mul`: two solutions differ by a series
  over `ℤ_[p]` on the left, which multiplies the differences `wordSeriesAction G ι τ f - f` on the
  left and conjugates the embedding.
* `LocalFieldReconstruction.le_ker_magnusEmbedding`,
  `LocalFieldReconstruction.magnusEmbeddingQuot_mk`: the descent to a quotient of `G`.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* The solution `f` is a hypothesis `hf : IsMagnusSolution e f`, not a chosen series: the users of
  this file need every solution, for several base fields, and the images of a solution under the
  iterates of the Frobenius.
* The group `G` is any group acting on `Ω` by `MulSemiringAction`, such as the absolute Galois group
  of a field acting on its algebraic closure, rather than the Galois group of the maximal
  `p`-extension. The embedding descends to `G ⧸ N` for a normal subgroup `N` fixing the coordinates
  of the coefficients of `f` (`magnusEmbeddingQuot`), which for the maximal `p`-extension replaces
  the identification of its Galois group with the maximal pro-`p` quotient.
* The family `e` is arbitrary data. Its invariance under `G` is the hypothesis
  `he : ∀ τ x, WittVector.map (MulSemiringAction.toRingHom G Ω τ) (e x) = e x`.
* Composition in `G` is Mathlib's: `σ * τ` acts on `Ω` as `τ` followed by `σ` (`mul_smul`). The
  paper's $\psi_f (\tau)$ is `magnusConstant he hf τ`, which for this composition is an
  anti-homomorphism (`magnusConstant_mul`), and `magnusEmbedding he hf` is `magnusConstant he hf`
  composed with the inversion of `G`, a homomorphism. In both conventions the constant multiplies
  `f` on the left.
* The action of `G` on word series is the homomorphism `wordSeriesAction G ι` into their ring
  automorphisms, not a `MulSemiringAction` instance: word series are functions on words, and such an
  instance would compete with the pointwise scalar action on functions.
* The iterates of the Frobenius are `(coeffFrobenius ι Ω)^[M]`.
* The series over `ℤ_[p]` enter the series over `𝕎 Ω` through `extendCoeff ι (𝕎 Ω)`, the
  coefficientwise map by `algebraMap ℤ_[p] (𝕎 Ω)`, and the Frobenius is `coeffFrobenius ι Ω`, so
  that the description of the series fixed by the Frobenius,
  `LocalFieldReconstruction.exists_extendCoeff_eq_of_coeffFrobenius_eq_self`, applies directly.
* `magnusKer he hf 𝔍` is a subgroup for every ideal `𝔍`, Mathlib's ideals being left ideals, and is
  normal when `𝔍` is two-sided.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti (WordSeries)

/-! ## The element `e` -/

section MagnusElement

variable {ι R S : Type*} [Semiring R] [Semiring S]

/-- The word series attached to a family `e : ι → R`, with coefficient `1` at the empty word, `e x`
at the letter `x`, and `0` at the words of length at least `2`: the element $e$ of the paper's
Frobenius equation ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
def magnusElement (e : ι → R) : WordSeries ι R :=
  WordSeries.mk fun w ↦
    match w.toList with
    | [] => 1
    | [x] => e x
    | _ :: _ :: _ => 0

variable (e : ι → R)

/-- The coefficient of `magnusElement e` at the empty word is `1`. -/
@[simp]
theorem coeff_one_magnusElement : WordSeries.coeff 1 (magnusElement e) = 1 := by
  rw [magnusElement, WordSeries.coeff_mk, FreeMonoid.toList_one]

/-- The coefficient of `magnusElement e` at the letter `x` is `e x`. -/
@[simp]
theorem coeff_of_magnusElement (x : ι) :
    WordSeries.coeff (FreeMonoid.of x) (magnusElement e) = e x := by
  rw [magnusElement, WordSeries.coeff_mk, FreeMonoid.toList_of]

/-- The coefficients of `magnusElement e` at the words of length at least `2` are `0`. -/
theorem coeff_magnusElement_of_two_le {w : FreeMonoid ι} (hw : 2 ≤ w.toList.length) :
    WordSeries.coeff w (magnusElement e) = 0 := by
  rw [magnusElement, WordSeries.coeff_mk]
  split <;> simp_all

/-- The constant coefficient of `magnusElement e` is `1`. -/
@[simp]
theorem constantCoeff_magnusElement : WordSeries.constantCoeff (magnusElement e) = 1 := by
  rw [WordSeries.constantCoeff_apply, coeff_one_magnusElement]

/-- A coefficientwise map sends `magnusElement e` to the element of the image family. -/
theorem map_magnusElement (φ : R →+* S) :
    WordSeries.map φ (magnusElement e) = magnusElement (φ ∘ e) :=
  WordSeries.ext fun w ↦ by
    rw [WordSeries.coeff_map, magnusElement, magnusElement, WordSeries.coeff_mk,
      WordSeries.coeff_mk]
    split <;> simp

/-- The coefficient of `F * magnusElement e` at a word `w * FreeMonoid.of x` is that of `F` at
`w * FreeMonoid.of x` plus that of `F` at `w` times `e x`: only the factorizations of
`w * FreeMonoid.of x` whose right factor is `1` or `FreeMonoid.of x` meet the support of
`magnusElement e`. -/
theorem coeff_mul_magnusElement (F : WordSeries ι R) (w : FreeMonoid ι) (x : ι) :
    WordSeries.coeff (w * FreeMonoid.of x) (F * magnusElement e) =
      WordSeries.coeff (w * FreeMonoid.of x) F + WordSeries.coeff w F * e x := by
  have ha : (w * FreeMonoid.of x, (1 : FreeMonoid ι)) ∈
      Finset.HasMulAntidiagonal.mulAntidiagonal (w * FreeMonoid.of x) :=
    Finset.HasMulAntidiagonal.mem_mulAntidiagonal.2 (mul_one _)
  have hb : (w, FreeMonoid.of x) ∈
      Finset.HasMulAntidiagonal.mulAntidiagonal (w * FreeMonoid.of x) :=
    Finset.HasMulAntidiagonal.mem_mulAntidiagonal.2 rfl
  have hab : (w * FreeMonoid.of x, (1 : FreeMonoid ι)) ≠ (w, FreeMonoid.of x) :=
    fun h ↦ FreeMonoid.of_ne_one x (congrArg Prod.snd h).symm
  rw [WordSeries.coeff_mul, Finset.sum_eq_add_of_mem _ _ ha hb hab]
  · rw [coeff_one_magnusElement, coeff_of_magnusElement, mul_one]
  rintro ⟨u, v⟩ huv ⟨h₁, h₂⟩
  simp only [Finset.HasMulAntidiagonal.mem_mulAntidiagonal] at huv
  rw [coeff_magnusElement_of_two_le e, mul_zero]
  rcases hv : v.toList with _ | ⟨y, _ | ⟨z, l⟩⟩
  · rw [show v = 1 from FreeMonoid.ext hv, mul_one] at huv
    exact absurd (by rw [huv, show v = 1 from FreeMonoid.ext hv]) h₁
  · have hl := congrArg FreeMonoid.toList huv
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, hv] at hl
    obtain ⟨hu, hy⟩ := List.append_inj' hl rfl
    exact absurd (Prod.ext (FreeMonoid.ext hu) (FreeMonoid.ext (hv.trans hy))) h₂
  · simp

/-- The coefficient of `F * magnusElement e` at the empty word is that of `F`. -/
theorem coeff_one_mul_magnusElement (F : WordSeries ι R) :
    WordSeries.coeff 1 (F * magnusElement e) = WordSeries.coeff 1 F := by
  rw [← WordSeries.constantCoeff_apply, map_mul, constantCoeff_magnusElement, mul_one,
    WordSeries.constantCoeff_apply]

end MagnusElement

/-- A nonempty word ends with a letter. -/
private theorem eq_one_or_exists_eq_mul_of {ι : Type*} (w : FreeMonoid ι) :
    w = 1 ∨ ∃ (v : FreeMonoid ι) (x : ι), w = v * FreeMonoid.of x := by
  rcases List.eq_nil_or_concat w.toList with h | ⟨l, x, h⟩
  · exact Or.inl (FreeMonoid.ext h)
  · refine Or.inr ⟨FreeMonoid.ofList l, x, FreeMonoid.ext ?_⟩
    rw [h, List.concat_eq_append, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      FreeMonoid.toList_ofList]

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ## Solutions of the Frobenius equation -/

section Solution

variable {ι Ω : Type*} [Field Ω] [CharP Ω p]

/-- A solution of the Frobenius equation: a word series `f` over `𝕎 Ω` with constant coefficient `1`
whose image under the coefficientwise Frobenius is `f * magnusElement e`
([Abrashkin 2010, Prop. 1.1][Abrashkin2010]). -/
structure IsMagnusSolution (e : ι → 𝕎 Ω) (f : WordSeries ι (𝕎 Ω)) : Prop where
  /-- The constant coefficient of a solution is `1`. -/
  constantCoeff_eq_one : WordSeries.constantCoeff f = 1
  /-- The Frobenius sends a solution `f` to `f * magnusElement e`. -/
  coeffFrobenius_eq : coeffFrobenius ι Ω f = f * magnusElement e

variable {e : ι → WittVector p Ω} {f : WordSeries ι (WittVector p Ω)}

/-- The Frobenius equation, coefficientwise: `f` has constant coefficient `1`, and for every word
`w` and letter `x`, the Frobenius moves the coefficient of `f` at `w * FreeMonoid.of x` by its
coefficient at `w` times `e x` ([Abrashkin 2010, Prop. 1.1][Abrashkin2010]). -/
theorem isMagnusSolution_iff :
    IsMagnusSolution e f ↔ WordSeries.constantCoeff f = 1 ∧ ∀ (w : FreeMonoid ι) (x : ι),
      WittVector.frobenius (WordSeries.coeff (w * FreeMonoid.of x) f) -
        WordSeries.coeff (w * FreeMonoid.of x) f = WordSeries.coeff w f * e x := by
  refine ⟨fun hf ↦ ⟨hf.constantCoeff_eq_one, fun w x ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, ?_⟩⟩
  · rw [← coeff_coeffFrobenius, hf.coeffFrobenius_eq, coeff_mul_magnusElement,
      add_sub_cancel_left]
  · refine WordSeries.ext fun w ↦ ?_
    obtain rfl | ⟨w, x, rfl⟩ := eq_one_or_exists_eq_mul_of w
    · rw [coeff_coeffFrobenius, coeff_one_mul_magnusElement, ← WordSeries.constantCoeff_apply, h₁,
        map_one]
    · rw [coeff_coeffFrobenius, coeff_mul_magnusElement, ← h₂ w x, add_sub_cancel]

namespace IsMagnusSolution

variable (hf : IsMagnusSolution e f)
include hf

/-- A solution `f` of the Frobenius equation, as a unit of word series. -/
def unit : (WordSeries ι (𝕎 Ω))ˣ :=
  WordSeries.unitOfConstantCoeffEqOne f hf.constantCoeff_eq_one

/-- The unit `hf.unit` is `f`. -/
@[simp]
theorem coe_unit : (hf.unit : WordSeries ι (𝕎 Ω)) = f :=
  rfl

/-- `f` times its inverse is `1`. -/
theorem mul_unit_inv : f * ↑hf.unit⁻¹ = 1 :=
  hf.unit.mul_inv

/-- The inverse of `f` times `f` is `1`. -/
theorem unit_inv_mul : ↑hf.unit⁻¹ * f = 1 :=
  hf.unit.inv_mul

/-- The Frobenius moves the coefficient of a solution at a letter `x` by `e x`. -/
theorem frobenius_coeff_of (x : ι) :
    WittVector.frobenius (WordSeries.coeff (FreeMonoid.of x) f) =
      WordSeries.coeff (FreeMonoid.of x) f + e x := by
  have h := (isMagnusSolution_iff.1 hf).2 1 x
  rw [one_mul, ← WordSeries.constantCoeff_apply, hf.constantCoeff_eq_one, one_mul] at h
  exact sub_eq_iff_eq_add'.1 h

/-- The Frobenius sends the inverse of `f` to the inverse of `f * magnusElement e`:
`magnusElement e` times the image of the inverse of `f` is the inverse of `f`. -/
theorem magnusElement_mul_coeffFrobenius_inv :
    magnusElement e * coeffFrobenius ι Ω ↑hf.unit⁻¹ = ↑hf.unit⁻¹ := by
  have h : f * (magnusElement e * coeffFrobenius ι Ω ↑hf.unit⁻¹) = 1 := by
    rw [← mul_assoc, ← hf.coeffFrobenius_eq, ← map_mul, hf.mul_unit_inv, map_one]
  calc magnusElement e * coeffFrobenius ι Ω ↑hf.unit⁻¹
      = ↑hf.unit⁻¹ * (f * (magnusElement e * coeffFrobenius ι Ω ↑hf.unit⁻¹)) := by
        rw [← mul_assoc, hf.unit_inv_mul, one_mul]
    _ = ↑hf.unit⁻¹ := by rw [h, mul_one]

/-- A series over `ℤ_[p]` with constant coefficient `1` times a solution is a solution. -/
theorem extendCoeff_mul {c : WordSeries ι ℤ_[p]} (hc : WordSeries.constantCoeff c = 1) :
    IsMagnusSolution e (extendCoeff ι (𝕎 Ω) c * f) where
  constantCoeff_eq_one := by
    rw [map_mul, hf.constantCoeff_eq_one, mul_one, WordSeries.constantCoeff_apply,
      coeff_extendCoeff, ← WordSeries.constantCoeff_apply, hc, map_one]
  coeffFrobenius_eq := by
    rw [map_mul, coeffFrobenius_extendCoeff, hf.coeffFrobenius_eq, mul_assoc]

end IsMagnusSolution

/-- If `g'` and `g` have constant coefficient `1` and `g' = extendCoeff ι (𝕎 Ω) c * g`, then `c` has
constant coefficient `1`. -/
private theorem constantCoeff_eq_one_of_eq_extendCoeff_mul {c : WordSeries ι ℤ_[p]}
    {g g' : WordSeries ι (𝕎 Ω)} (hg : WordSeries.constantCoeff g = 1)
    (hg' : WordSeries.constantCoeff g' = 1) (h : g' = extendCoeff ι (𝕎 Ω) c * g) :
    WordSeries.constantCoeff c = 1 := by
  have h' := congrArg WordSeries.constantCoeff h
  rw [hg', map_mul, hg, mul_one, WordSeries.constantCoeff_apply, coeff_extendCoeff,
    ← WordSeries.constantCoeff_apply] at h'
  exact WittVector.algebraMap_injective (by rw [← h', map_one])

/-- Two solutions of the Frobenius equation differ by a series with coefficients in `ℤ_[p]` and
constant coefficient `1`, on the left: the Frobenius fixes `f' * ↑hf.unit⁻¹`. -/
theorem IsMagnusSolution.exists_eq_extendCoeff_mul {f' : WordSeries ι (𝕎 Ω)}
    (hf : IsMagnusSolution e f) (hf' : IsMagnusSolution e f') :
    ∃ c : WordSeries ι ℤ_[p], WordSeries.constantCoeff c = 1 ∧ f' = extendCoeff ι (𝕎 Ω) c * f := by
  have hg : coeffFrobenius ι Ω (f' * ↑hf.unit⁻¹) = f' * ↑hf.unit⁻¹ := by
    rw [map_mul, hf'.coeffFrobenius_eq, mul_assoc, hf.magnusElement_mul_coeffFrobenius_inv]
  obtain ⟨c, hc⟩ := exists_extendCoeff_eq_of_coeffFrobenius_eq_self hg
  have hc' : f' = extendCoeff ι (𝕎 Ω) c * f := by rw [hc, mul_assoc, hf.unit_inv_mul, mul_one]
  exact ⟨c, constantCoeff_eq_one_of_eq_extendCoeff_mul hf.constantCoeff_eq_one
    hf'.constantCoeff_eq_one hc', hc'⟩

end Solution

/-! ## The action on word series -/

section Action

variable {G ι Ω : Type*} [Group G] [Field Ω] [MulSemiringAction G Ω]

variable (G ι) in
/-- The action of `G` on the word series over `𝕎 Ω`, by ring automorphisms: `τ` acts on each
coefficient by `WittVector.map` of the automorphism `MulSemiringAction.toRingAut G Ω τ` of `Ω`. -/
def wordSeriesAction : G →* RingAut (WordSeries ι (𝕎 Ω)) where
  toFun τ := WordSeries.mapEquiv (WittVector.mapRingAut (MulSemiringAction.toRingAut G Ω τ))
  map_one' := by
    rw [map_one, map_one]
    exact WordSeries.mapEquiv_refl
  map_mul' σ τ := by
    rw [map_mul, map_mul]
    exact (WordSeries.mapEquiv_trans _ _).symm

/-- `τ` acts on word series over `𝕎 Ω` as the coefficientwise map by
`WittVector.map (MulSemiringAction.toRingHom G Ω τ)`. -/
theorem wordSeriesAction_apply (τ : G) (F : WordSeries ι (𝕎 Ω)) :
    wordSeriesAction G ι τ F =
      WordSeries.map (WittVector.map (MulSemiringAction.toRingHom G Ω τ)) F :=
  rfl

/-- The coefficients of the image of `F` under `τ` are the images of those of `F` under
`WittVector.map (MulSemiringAction.toRingHom G Ω τ)`. -/
@[simp]
theorem coeff_wordSeriesAction (τ : G) (F : WordSeries ι (𝕎 Ω)) (w : FreeMonoid ι) :
    WordSeries.coeff w (wordSeriesAction G ι τ F) =
      WittVector.map (MulSemiringAction.toRingHom G Ω τ) (WordSeries.coeff w F) := by
  rw [wordSeriesAction_apply, WordSeries.coeff_map]

/-- The constant coefficient of the image of `F` under `τ` is the image of that of `F`. -/
@[simp]
theorem constantCoeff_wordSeriesAction (τ : G) (F : WordSeries ι (𝕎 Ω)) :
    WordSeries.constantCoeff (wordSeriesAction G ι τ F) =
      WittVector.map (MulSemiringAction.toRingHom G Ω τ) (WordSeries.constantCoeff F) := by
  rw [wordSeriesAction_apply, WordSeries.constantCoeff_map]

/-- `τ` fixes a series over `𝕎 Ω` if it fixes the coordinates of its coefficients. -/
theorem wordSeriesAction_eq_self_of_forall {τ : G} {F : WordSeries ι (𝕎 Ω)}
    (hτ : ∀ w n, τ • (WordSeries.coeff w F).coeff n = (WordSeries.coeff w F).coeff n) :
    wordSeriesAction G ι τ F = F :=
  WordSeries.ext fun w ↦ WittVector.ext fun n ↦ by
    rw [coeff_wordSeriesAction, WittVector.map_coeff, MulSemiringAction.toRingHom_apply, hτ]

variable {e : ι → WittVector p Ω}

/-- If `G` fixes the family `e`, it fixes `magnusElement e`. -/
theorem wordSeriesAction_magnusElement
    (he : ∀ (τ : G) (x : ι), WittVector.map (MulSemiringAction.toRingHom G Ω τ) (e x) = e x)
    (τ : G) : wordSeriesAction G ι τ (magnusElement e) = magnusElement e := by
  rw [wordSeriesAction_apply, map_magnusElement]
  exact congrArg magnusElement (funext (he τ))

variable [CharP Ω p]

/-- `G` fixes the series with coefficients in `ℤ_[p]`. -/
@[simp]
theorem wordSeriesAction_extendCoeff (τ : G) (a : WordSeries ι ℤ_[p]) :
    wordSeriesAction G ι τ (extendCoeff ι (𝕎 Ω) a) = extendCoeff ι (𝕎 Ω) a := by
  rw [wordSeriesAction_apply, map_wittMap_extendCoeff]

/-- The action of `G` commutes with the coefficientwise Frobenius. -/
theorem wordSeriesAction_coeffFrobenius (τ : G) (F : WordSeries ι (𝕎 Ω)) :
    wordSeriesAction G ι τ (coeffFrobenius ι Ω F) =
      coeffFrobenius ι Ω (wordSeriesAction G ι τ F) := by
  rw [wordSeriesAction_apply, wordSeriesAction_apply, map_wittMap_coeffFrobenius]

/-- `τ` moves `extendCoeff ι (𝕎 Ω) c * F` by `extendCoeff ι (𝕎 Ω) c` times what it moves `F` by,
since it fixes `extendCoeff ι (𝕎 Ω) c`. -/
theorem wordSeriesAction_extendCoeff_mul_sub (τ : G) (c : WordSeries ι ℤ_[p])
    (F : WordSeries ι (𝕎 Ω)) :
    wordSeriesAction G ι τ (extendCoeff ι (𝕎 Ω) c * F) - extendCoeff ι (𝕎 Ω) c * F =
      extendCoeff ι (𝕎 Ω) c * (wordSeriesAction G ι τ F - F) := by
  rw [map_mul, wordSeriesAction_extendCoeff, mul_sub]

end Action

/-! ## The constants and the embedding -/

section Embedding

variable {G ι Ω : Type*} [Group G] [Field Ω] [CharP Ω p] [MulSemiringAction G Ω]
  {e : ι → WittVector p Ω} {f : WordSeries ι (WittVector p Ω)}

/-- For a solution `f` and a group `G` fixing `e`, the Frobenius fixes
`wordSeriesAction G ι τ f * ↑hf.unit⁻¹`: it multiplies `wordSeriesAction G ι τ f` on the right by
`magnusElement e`, which `τ` fixes, and the inverse of `f` on the left by the inverse of
`magnusElement e` ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
theorem coeffFrobenius_wordSeriesAction_mul_inv
    (he : ∀ (τ : G) (x : ι), WittVector.map (MulSemiringAction.toRingHom G Ω τ) (e x) = e x)
    (hf : IsMagnusSolution e f) (τ : G) :
    coeffFrobenius ι Ω (wordSeriesAction G ι τ f * ↑hf.unit⁻¹) =
      wordSeriesAction G ι τ f * ↑hf.unit⁻¹ := by
  rw [map_mul, ← wordSeriesAction_coeffFrobenius, hf.coeffFrobenius_eq, map_mul,
    wordSeriesAction_magnusElement he, mul_assoc, hf.magnusElement_mul_coeffFrobenius_inv]

variable (he : ∀ (τ : G) (x : ι), WittVector.map (MulSemiringAction.toRingHom G Ω τ) (e x) = e x)
  (hf : IsMagnusSolution e f)

/-- The paper's $\psi_f (\tau)$: the series over `ℤ_[p]` whose extension of coefficients to `𝕎 Ω` is
`wordSeriesAction G ι τ f * ↑hf.unit⁻¹` ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
def magnusConstant (τ : G) : WordSeries ι ℤ_[p] :=
  (exists_extendCoeff_eq_of_coeffFrobenius_eq_self
    (coeffFrobenius_wordSeriesAction_mul_inv he hf τ)).choose

/-- The extension of coefficients of `magnusConstant he hf τ` is
`wordSeriesAction G ι τ f * ↑hf.unit⁻¹`. -/
theorem extendCoeff_magnusConstant (τ : G) :
    extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) = wordSeriesAction G ι τ f * ↑hf.unit⁻¹ :=
  (exists_extendCoeff_eq_of_coeffFrobenius_eq_self
    (coeffFrobenius_wordSeriesAction_mul_inv he hf τ)).choose_spec

/-- `τ` multiplies a solution `f` on the left by the extension of coefficients of
`magnusConstant he hf τ`. -/
theorem wordSeriesAction_apply_eq_mul (τ : G) :
    wordSeriesAction G ι τ f = extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) * f := by
  rw [extendCoeff_magnusConstant, mul_assoc, hf.unit_inv_mul, mul_one]

/-- `magnusConstant he hf τ` is the series `c` over `ℤ_[p]` with
`extendCoeff ι (𝕎 Ω) c * f = wordSeriesAction G ι τ f`. -/
theorem magnusConstant_eq_iff {τ : G} {c : WordSeries ι ℤ_[p]} :
    magnusConstant he hf τ = c ↔ extendCoeff ι (𝕎 Ω) c * f = wordSeriesAction G ι τ f := by
  refine ⟨fun h ↦ h ▸ (wordSeriesAction_apply_eq_mul he hf τ).symm, fun h ↦ ?_⟩
  refine extendCoeff_injective (R := Ω) ?_
  rw [extendCoeff_magnusConstant, ← h, mul_assoc, hf.mul_unit_inv, mul_one]

/-- The constant coefficient of `magnusConstant he hf τ` is `1`. -/
@[simp]
theorem constantCoeff_magnusConstant (τ : G) :
    WordSeries.constantCoeff (magnusConstant he hf τ) = 1 :=
  constantCoeff_eq_one_of_eq_extendCoeff_mul hf.constantCoeff_eq_one
    (by rw [constantCoeff_wordSeriesAction, hf.constantCoeff_eq_one, map_one])
    (wordSeriesAction_apply_eq_mul he hf τ)

/-- The constant of the identity is `1`. -/
@[simp]
theorem magnusConstant_one : magnusConstant he hf 1 = 1 :=
  (magnusConstant_eq_iff he hf).2 (by rw [map_one, one_mul, map_one, RingAut.one_apply])

/-- `magnusConstant he hf` reverses products, since `σ` fixes the extension of coefficients of
`magnusConstant he hf τ`. -/
theorem magnusConstant_mul (σ τ : G) :
    magnusConstant he hf (σ * τ) = magnusConstant he hf τ * magnusConstant he hf σ := by
  rw [magnusConstant_eq_iff, map_mul, map_mul, RingAut.mul_apply,
    wordSeriesAction_apply_eq_mul he hf τ, map_mul, wordSeriesAction_extendCoeff,
    wordSeriesAction_apply_eq_mul he hf σ, mul_assoc]

/-- The homomorphism from `G` to the units of word series over `ℤ_[p]` attached to a solution `f` of
the Frobenius equation, sending `τ` to `magnusConstant he hf τ⁻¹`: the paper's embedding,
`magnusConstant he hf`, composed with the inversion of `G`
([Abrashkin 2010, §1.3][Abrashkin2010]). -/
def magnusEmbedding : G →* (WordSeries ι ℤ_[p])ˣ where
  toFun τ := WordSeries.unitOfConstantCoeffEqOne (magnusConstant he hf τ⁻¹)
    (constantCoeff_magnusConstant he hf τ⁻¹)
  map_one' := Units.ext (by simp)
  map_mul' σ τ := Units.ext (by simp [mul_inv_rev, magnusConstant_mul])

/-- The embedding sends `τ` to the constant of `τ⁻¹`. -/
@[simp]
theorem coe_magnusEmbedding (τ : G) :
    (magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) = magnusConstant he hf τ⁻¹ :=
  rfl

/-- The image of `τ` has extension of coefficients `wordSeriesAction G ι τ⁻¹ f * ↑hf.unit⁻¹`. -/
theorem extendCoeff_coe_magnusEmbedding (τ : G) :
    extendCoeff ι (𝕎 Ω) (magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) =
      wordSeriesAction G ι τ⁻¹ f * ↑hf.unit⁻¹ := by
  rw [coe_magnusEmbedding, extendCoeff_magnusConstant]

/-- The images of the embedding have constant coefficient `1`. -/
theorem constantCoeff_magnusEmbedding (τ : G) :
    WordSeries.constantCoeff (magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) = 1 := by
  rw [coe_magnusEmbedding, constantCoeff_magnusConstant]

/-- The inverse of the image of `τ` is the constant of `τ`. -/
@[simp]
theorem coe_magnusEmbedding_inv (τ : G) :
    (↑(magnusEmbedding he hf τ)⁻¹ : WordSeries ι ℤ_[p]) = magnusConstant he hf τ := by
  rw [← map_inv, coe_magnusEmbedding, inv_inv]

/-! ## Stabilizers -/

/-- A subgroup has the same image under the embedding as under `magnusConstant he hf`, since the
inversion of `G` permutes it. -/
theorem image_magnusEmbedding (H : Subgroup G) :
    (fun τ ↦ (magnusEmbedding he hf τ : WordSeries ι ℤ_[p])) '' H = magnusConstant he hf '' H := by
  ext a
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ⁻¹, H.inv_mem hτ, (coe_magnusEmbedding he hf τ).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ⁻¹, H.inv_mem hτ, by simp only [coe_magnusEmbedding, inv_inv]⟩

/-- `τ` fixes `f` modulo a two-sided ideal `𝔎` if and only if the extension of coefficients of
`magnusConstant he hf τ` is congruent to `1` modulo `𝔎`: `wordSeriesAction G ι τ f - f` is
`extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) - 1` times `f`, and `f` is a unit. -/
theorem wordSeriesAction_sub_mem_iff {𝔎 : Ideal (WordSeries ι (𝕎 Ω))} [𝔎.IsTwoSided] (τ : G) :
    wordSeriesAction G ι τ f - f ∈ 𝔎 ↔ extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) - 1 ∈ 𝔎 := by
  have h : wordSeriesAction G ι τ f - f =
      (extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) - 1) * f := by
    rw [sub_mul, one_mul, ← wordSeriesAction_apply_eq_mul]
  rw [h]
  refine ⟨fun h' ↦ ?_, fun h' ↦ Ideal.mul_mem_right _ _ h'⟩
  have h'' := Ideal.mul_mem_right (↑hf.unit⁻¹ : WordSeries ι (𝕎 Ω)) 𝔎 h'
  rwa [mul_assoc, hf.mul_unit_inv, mul_one] at h''

/-- If `(u : A) - 1` lies in a left ideal, so does `((u⁻¹ : Aˣ) : A) - 1`, which is
`-(((u⁻¹ : Aˣ) : A) * ((u : A) - 1))`. -/
private theorem units_inv_sub_one_mem {A : Type*} [Ring A] {I : Ideal A} {u : Aˣ}
    (h : (u : A) - 1 ∈ I) : ((u⁻¹ : Aˣ) : A) - 1 ∈ I := by
  have e : ((u⁻¹ : Aˣ) : A) - 1 = -(((u⁻¹ : Aˣ) : A) * ((u : A) - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
  rw [e]
  exact neg_mem (Ideal.mul_mem_left _ _ h)

/-- The image of `τ⁻¹` is congruent to `1` modulo an ideal if and only if that of `τ` is. -/
theorem coe_magnusEmbedding_inv_sub_one_mem_iff {𝔍 : Ideal (WordSeries ι ℤ_[p])} (τ : G) :
    (magnusEmbedding he hf τ⁻¹ : WordSeries ι ℤ_[p]) - 1 ∈ 𝔍 ↔
      (magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) - 1 ∈ 𝔍 := by
  rw [map_inv]
  exact ⟨fun h ↦ by simpa only [inv_inv] using units_inv_sub_one_mem h, units_inv_sub_one_mem⟩

/-- The elements `τ` of `G` whose image under the embedding is congruent to `1` modulo the ideal
`𝔍`, a subgroup, normal for a two-sided `𝔍`. For the preimage of a two-sided ideal of the series
over `𝕎 Ω`, it is the stabilizer of `f` modulo that ideal (`mem_magnusKer_iff_wordSeriesAction`). -/
def magnusKer (𝔍 : Ideal (WordSeries ι ℤ_[p])) : Subgroup G where
  carrier := {τ | (magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) - 1 ∈ 𝔍}
  one_mem' := by
    change ((magnusEmbedding he hf 1 : (WordSeries ι ℤ_[p])ˣ) : WordSeries ι ℤ_[p]) - 1 ∈ 𝔍
    rw [map_one, Units.val_one, sub_self]
    exact zero_mem _
  mul_mem' {σ τ} hσ hτ := by
    have e : (magnusEmbedding he hf (σ * τ) : WordSeries ι ℤ_[p]) - 1 =
        (magnusEmbedding he hf σ : WordSeries ι ℤ_[p]) *
          ((magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) - 1) +
            ((magnusEmbedding he hf σ : WordSeries ι ℤ_[p]) - 1) := by
      rw [map_mul, Units.val_mul, mul_sub, mul_one, sub_add_sub_cancel]
    change (magnusEmbedding he hf (σ * τ) : WordSeries ι ℤ_[p]) - 1 ∈ 𝔍
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ hτ) hσ
  inv_mem' {τ} hτ := (coe_magnusEmbedding_inv_sub_one_mem_iff he hf τ).2 hτ

/-- `τ` lies in `magnusKer he hf 𝔍` if and only if its image is congruent to `1` modulo `𝔍`. -/
theorem mem_magnusKer_iff {𝔍 : Ideal (WordSeries ι ℤ_[p])} {τ : G} :
    τ ∈ magnusKer he hf 𝔍 ↔ (magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) - 1 ∈ 𝔍 :=
  Iff.rfl

/-- For a two-sided ideal `𝔍`, `magnusKer he hf 𝔍` is normal: the image of a conjugate of `τ`, minus
`1`, is the image of `τ` minus `1` conjugated by the image of the conjugating element. -/
instance normal_magnusKer (𝔍 : Ideal (WordSeries ι ℤ_[p])) [𝔍.IsTwoSided] :
    (magnusKer he hf 𝔍).Normal where
  conj_mem τ hτ g := by
    rw [mem_magnusKer_iff] at hτ ⊢
    have e : (magnusEmbedding he hf (g * τ * g⁻¹) : WordSeries ι ℤ_[p]) - 1 =
        (magnusEmbedding he hf g : WordSeries ι ℤ_[p]) *
          ((magnusEmbedding he hf τ : WordSeries ι ℤ_[p]) - 1) *
            ((magnusEmbedding he hf g)⁻¹ : (WordSeries ι ℤ_[p])ˣ) := by
      rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one,
        Units.mul_inv]
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hτ)

/-- For a two-sided ideal `𝔎` of the series over `𝕎 Ω`, `τ` lies in `magnusKer` of the preimage of
`𝔎` if and only if it fixes `f` modulo `𝔎` ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
theorem mem_magnusKer_iff_wordSeriesAction (𝔎 : Ideal (WordSeries ι (𝕎 Ω))) [𝔎.IsTwoSided]
    (τ : G) : τ ∈ magnusKer he hf (𝔎.comap (extendCoeff ι (𝕎 Ω))) ↔
      wordSeriesAction G ι τ f - f ∈ 𝔎 := by
  rw [mem_magnusKer_iff, ← coe_magnusEmbedding_inv_sub_one_mem_iff, Ideal.mem_comap, map_sub,
    map_one, coe_magnusEmbedding, inv_inv]
  exact (wordSeriesAction_sub_mem_iff he hf τ).symm

/-! ## Frobenius twists and the choice of the solution -/

/-- The images of `f` under the iterates of the Frobenius have the same constants as `f`: `τ`
multiplies `(coeffFrobenius ι Ω)^[M] f` on the left by the extension of coefficients of
`magnusConstant he hf τ`. -/
theorem wordSeriesAction_iterate_coeffFrobenius (τ : G) (M : ℕ) :
    wordSeriesAction G ι τ ((coeffFrobenius ι Ω)^[M] f) =
      extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) * (coeffFrobenius ι Ω)^[M] f := by
  induction M with
  | zero => exact wordSeriesAction_apply_eq_mul he hf τ
  | succ M ih =>
    rw [Function.iterate_succ_apply', wordSeriesAction_coeffFrobenius, ih, map_mul,
      coeffFrobenius_extendCoeff]

/-- Replacing the solution `f` by `extendCoeff ι (𝕎 Ω) c * f`, for a series `c` over `ℤ_[p]` with
constant coefficient `1`, conjugates the constants by `c`. -/
theorem magnusConstant_extendCoeff_mul {c : WordSeries ι ℤ_[p]}
    (hc : WordSeries.constantCoeff c = 1) (τ : G) :
    magnusConstant he (hf.extendCoeff_mul hc) τ =
      c * magnusConstant he hf τ * ↑(WordSeries.unitOfConstantCoeffEqOne c hc)⁻¹ := by
  have hu : (↑(WordSeries.unitOfConstantCoeffEqOne c hc)⁻¹ : WordSeries ι ℤ_[p]) * c = 1 :=
    (WordSeries.unitOfConstantCoeffEqOne c hc).inv_mul
  rw [magnusConstant_eq_iff]
  calc extendCoeff ι (𝕎 Ω)
          (c * magnusConstant he hf τ * ↑(WordSeries.unitOfConstantCoeffEqOne c hc)⁻¹) *
        (extendCoeff ι (𝕎 Ω) c * f)
      = extendCoeff ι (𝕎 Ω) c * extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) *
          extendCoeff ι (𝕎 Ω) (↑(WordSeries.unitOfConstantCoeffEqOne c hc)⁻¹ * c) * f := by
        simp only [map_mul, mul_assoc]
    _ = extendCoeff ι (𝕎 Ω) c * (extendCoeff ι (𝕎 Ω) (magnusConstant he hf τ) * f) := by
        rw [hu, map_one, mul_one, mul_assoc]
    _ = wordSeriesAction G ι τ (extendCoeff ι (𝕎 Ω) c * f) := by
        rw [map_mul, wordSeriesAction_extendCoeff, wordSeriesAction_apply_eq_mul he hf τ]

/-- Replacing the solution `f` by `extendCoeff ι (𝕎 Ω) c * f`, for a series `c` over `ℤ_[p]` with
constant coefficient `1`, conjugates the embedding by `c`
([Abrashkin 2010, Prop. 1.2(c)][Abrashkin2010]). -/
theorem coe_magnusEmbedding_extendCoeff_mul {c : WordSeries ι ℤ_[p]}
    (hc : WordSeries.constantCoeff c = 1) (τ : G) :
    (magnusEmbedding he (hf.extendCoeff_mul hc) τ : WordSeries ι ℤ_[p]) =
      c * magnusEmbedding he hf τ * ↑(WordSeries.unitOfConstantCoeffEqOne c hc)⁻¹ := by
  rw [coe_magnusEmbedding, coe_magnusEmbedding, magnusConstant_extendCoeff_mul]

/-! ## Descent to a quotient of `G` -/

/-- An element of `G` that fixes the coordinates of the coefficients of `f` has constant `1`. -/
theorem magnusConstant_eq_one_of_forall {τ : G}
    (hτ : ∀ w n, τ • (WordSeries.coeff w f).coeff n = (WordSeries.coeff w f).coeff n) :
    magnusConstant he hf τ = 1 :=
  (magnusConstant_eq_iff he hf).2
    (by rw [map_one, one_mul, wordSeriesAction_eq_self_of_forall hτ])

/-- An element of `G` that fixes the coordinates of the coefficients of `f` lies in the kernel of
the embedding. -/
theorem magnusEmbedding_eq_one {τ : G}
    (hτ : ∀ w n, τ • (WordSeries.coeff w f).coeff n = (WordSeries.coeff w f).coeff n) :
    magnusEmbedding he hf τ = 1 := by
  rw [← inv_eq_one]
  exact Units.ext
    ((coe_magnusEmbedding_inv he hf τ).trans (magnusConstant_eq_one_of_forall he hf hτ))

/-- A subgroup fixing the coordinates of the coefficients of `f` lies in the kernel of the
embedding. -/
theorem le_ker_magnusEmbedding (N : Subgroup G)
    (hN : ∀ τ ∈ N, ∀ w n, τ • (WordSeries.coeff w f).coeff n = (WordSeries.coeff w f).coeff n) :
    N ≤ (magnusEmbedding he hf).ker :=
  fun τ hτ ↦ (MonoidHom.mem_ker).2 (magnusEmbedding_eq_one he hf (hN τ hτ))

/-- The homomorphism induced by `magnusEmbedding he hf` on the quotient of `G` by a normal subgroup
`N` fixing the coordinates of the coefficients of `f`. -/
def magnusEmbeddingQuot (N : Subgroup G) [N.Normal]
    (hN : ∀ τ ∈ N, ∀ w n, τ • (WordSeries.coeff w f).coeff n = (WordSeries.coeff w f).coeff n) :
    G ⧸ N →* (WordSeries ι ℤ_[p])ˣ :=
  QuotientGroup.lift N (magnusEmbedding he hf) (le_ker_magnusEmbedding he hf N hN)

/-- The homomorphism on the quotient sends the class of `τ` to the image of `τ`. -/
@[simp]
theorem magnusEmbeddingQuot_mk (N : Subgroup G) [N.Normal]
    (hN : ∀ τ ∈ N, ∀ w n, τ • (WordSeries.coeff w f).coeff n = (WordSeries.coeff w f).coeff n)
    (τ : G) : magnusEmbeddingQuot he hf N hN (τ : G ⧸ N) = magnusEmbedding he hf τ :=
  QuotientGroup.lift_mk _ _ _

end Embedding

end LocalFieldReconstruction
