module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.ExplicitGenerators
public import LocalFieldReconstruction.EqualChar.Magnus.QuotientCoefficients

/-!
# Abrashkin's explicit ideals A(v)

Let `p` be a prime and `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`. For a
real number `v`, Abrashkin's ideal A(v) of his algebra A, `explicitIdeal hN v`, is the least closed
two-sided ideal `𝔞` of `magnusAlgebra p N0` whose extension of scalars `extendIdeal hN 𝔞` to `𝕎 k`
contains the elements `explicitGen hN γ` for all rational `γ` with `v ≤ γ`
([Abrashkin 2010, §4.2][Abrashkin2010]). Its strict variant A(v+), `explicitIdealGT hN v`, asks this
only for `v < γ`. Both are instances of `explicitIdealOf hN s`, for a set `s` of rationals.

At a finite level, that is above a level ideal `magnusLevelIdeal C M n`, which is open, every ideal
is closed, and only the terms of level `(C, M)` of the elements matter. Since these terms have
values accumulating only from above, the ideals `explicitIdeal hN w ⊔ magnusLevelIdeal C M n` are
constant for `w` in a small interval to the left of a given `v > 0` (left continuity), and since the
quotient by the level ideal is finite, they are constant for `w` in a small interval to the right of
`v`, where they are `explicitIdealGT hN v ⊔ magnusLevelIdeal C M n`. Modulo `filtration 2`, the
ideal `explicitIdeal hN v` is described by the generators `D hN a n` times `p ^ s`, for
`v ≤ p ^ s * a` ([Abrashkin 2010, Prop. 4.2][Abrashkin2010]), and modulo `filtration 3` the
truncated elements `explicitGenTrunc hN v γ` give the same ideal as the elements `explicitGen hN γ`
([Abrashkin 2010, Prop. 4.3][Abrashkin2010]). The file ends with the least two-sided ideal stable
under the Frobenius containing given series over `𝕎 k`, `sigmaSpan S`, which descends to A.

## Main definitions

* `LocalFieldReconstruction.explicitIdealOf hN s`: the least closed two-sided ideal of A whose
  extension of scalars contains the `explicitGen hN γ` for `γ ∈ s`.
* `LocalFieldReconstruction.explicitIdeal hN v`: Abrashkin's ideal A(v).
* `LocalFieldReconstruction.explicitIdealGT hN v`: the ideal A(v+).
* `LocalFieldReconstruction.sigmaSpan S`: the least two-sided ideal of the word series over `𝕎 R`
  stable under `coeffFrobenius` and containing `S`.

## Main statements

* `LocalFieldReconstruction.explicitIdeal_le_iff`: `explicitIdeal hN v` lies in a closed two-sided
  ideal `𝔞` if and only if `extendIdeal hN 𝔞` contains `explicitGen hN γ` for `v ≤ γ`.
* `LocalFieldReconstruction.explicitIdeal_le_iff_explicitIdealGT`: A(v) is A(v+) together with the
  elements of value `v`.
* `LocalFieldReconstruction.explicitIdeal_eq_explicitIdeal_one`,
  `LocalFieldReconstruction.X_zero_mem_extendIdeal_explicitIdeal`: A(v) is A(1) for `0 < v ≤ 1`, and
  the extension of scalars of A(v) contains the paper's generator D₀, which is `explicitGen hN 0`,
  for `v ≤ 0`.
* `LocalFieldReconstruction.explicitGen_mem_extendIdeal_iff_of_level`,
  `LocalFieldReconstruction.explicitIdeal_le_magnusLevelIdeal`: above a level ideal only the terms
  of that level matter, and A(v) lies in the level ideal of level `(C, M + 1)` for
  `2 * p ^ M * C < v`.
* `LocalFieldReconstruction.exists_explicitIdeal_sup_eq_of_lt`,
  `LocalFieldReconstruction.exists_explicitIdeal_sup_eq_explicitIdealGT`: at a finite level, A(w) is
  constant for `w` to the left of `v > 0`, and is A(v+) for `w` to the right of `v`.
* `LocalFieldReconstruction.explicitIdeal_le_iff_of_filtration_two`,
  `LocalFieldReconstruction.C_p_pow_mul_D_mem`: A(v) modulo `filtration 2`
  ([Abrashkin 2010, Prop. 4.2][Abrashkin2010]).
* `LocalFieldReconstruction.explicitIdeal_le_iff_explicitGenTrunc`,
  `LocalFieldReconstruction.explicitGenTrunc_eq_sum_of_two_mul_le`: A(v) modulo `filtration 3` is
  described by the truncated elements, which for `2 * v ≤ γ` and `γ ≠ 0` are linear
  ([Abrashkin 2010, Prop. 4.3][Abrashkin2010]).
* `LocalFieldReconstruction.extendIdeal_comap_sigmaSpan`,
  `LocalFieldReconstruction.comap_sigmaSpan_le_iff`: `sigmaSpan S` is the extension of scalars of
  its intersection with A, the least ideal of A whose extension of scalars contains `S`.

## Implementation notes

* An ideal of the finite quotient B of A at level `(C, M)` is a two-sided ideal of A containing
  `magnusLevelIdeal C M n`; B is never a type of its own. Such an ideal is closed, by
  `LocalFieldReconstruction.isClosed_of_magnusLevelIdeal_le`, so the closedness hypothesis of
  `explicitIdeal_le_iff` is free at a finite level.
* "Closed ideal of the extension of scalars of A" means `extendIdeal hN 𝔞` for a closed `𝔞`: no
  topology is put on `𝕎 k` or on the word series over it. The paper's equivalent description of A(v)
  by the least closed ideal stable under σ is the descent of `EqualChar/Magnus/Descent.lean`.
* The stabilization to the right of `v` uses only that the quotient by a level ideal is finite, not
  that finitely many `γ` matter: the values of the commutator terms of a given level accumulate from
  above at each `p ^ n₁ * a₁`.
* The definition makes sense for every real `v`. For `v ≤ 0` its extension of scalars contains the
  paper's generator D₀, the element `explicitGen hN 0`; this is where the paper's statement that
  A(v) and the ramification ideal agree modulo `filtration 2` fails at `v = 0`.
* Two statements of the paper are corrected. Its Prop. 4.3 (b) gives the truncated element for
  `2 * v ≤ γ` as the linear term; this holds when `γ` is a natural number, and otherwise the
  truncated element is `0`. Its proof of Theorem B claims that no term of level `(C, M + 1)` has a
  value `γ` with `2 * p ^ M * C ≤ γ`; this fails at `γ = 2 * p ^ M * C`, where a quadratic term of
  that level survives when `p` does not divide `C`, so the bound `2 * p ^ M * C < v` of
  `explicitIdeal_le_magnusLevelIdeal` is strict.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open TauCeti.WordSeries
open scoped TauCeti.WordSeries.WithPiTopology

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ## Extension of scalars and the filtration -/

section Extend

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)
  {ι : Type*}

/-- The series over `𝕎 k` in `filtration n` lie in the extension of scalars of every ideal
containing `filtration n`. -/
theorem filtration_le_extendIdeal {𝔞 : Ideal (WordSeries ι ℤ_[p])} {n : ℕ}
    (h : filtration n ≤ 𝔞) : (filtration n : Ideal (WordSeries ι (𝕎 k))) ≤ extendIdeal hN 𝔞 :=
  fun _ hg _ ↦ h (component_mem_filtration hN hg)

/-- For a two-sided ideal `𝔞` containing `filtration 3`, the products of an element of
`𝔞 ⊔ filtration 2` with an element of `filtration 1`, on either side, lie in `𝔞`. -/
private theorem mul_mem_and_mem_of_mem_sup {𝔞 : Ideal (WordSeries ι ℤ_[p])} [𝔞.IsTwoSided]
    (h3 : filtration 3 ≤ 𝔞) {z d : WordSeries ι ℤ_[p]} (hz : z ∈ 𝔞 ⊔ filtration 2)
    (hd : d ∈ filtration 1) : z * d ∈ 𝔞 ∧ d * z ∈ 𝔞 := by
  obtain ⟨a, ha, f, hf, rfl⟩ := Submodule.mem_sup.1 hz
  rw [add_mul, mul_add]
  exact ⟨add_mem (Ideal.mul_mem_right d 𝔞 ha) (h3 (mul_mem_filtration hf hd)),
    add_mem (Ideal.mul_mem_left 𝔞 d ha) (h3 (mul_mem_filtration hd hf))⟩

/-- For a two-sided ideal `𝔞` containing `filtration 3`, the product of an element of the extension
of scalars of `𝔞 ⊔ filtration 2` with an element of `filtration 1` lies in the extension of scalars
of `𝔞`. -/
private theorem mul_mem_extendIdeal_of_mem_sup {𝔞 : Ideal (WordSeries ι ℤ_[p])} [𝔞.IsTwoSided]
    (h3 : filtration 3 ≤ 𝔞) {x y : WordSeries ι (𝕎 k)}
    (hx : x ∈ extendIdeal hN (𝔞 ⊔ filtration 2)) (hy : y ∈ filtration 1) :
    x * y ∈ extendIdeal hN 𝔞 := fun t ↦ by
  rw [component_mul]
  exact sum_mem fun r _ ↦ sum_mem fun s _ ↦ 𝔞.smul_of_tower_mem _
    (mul_mem_and_mem_of_mem_sup h3 (hx r) (component_mem_filtration hN hy)).1

/-- The mirror image of `mul_mem_extendIdeal_of_mem_sup`, with the factors swapped. -/
private theorem mul_mem_extendIdeal_of_mem_sup' {𝔞 : Ideal (WordSeries ι ℤ_[p])} [𝔞.IsTwoSided]
    (h3 : filtration 3 ≤ 𝔞) {x y : WordSeries ι (𝕎 k)}
    (hx : x ∈ extendIdeal hN (𝔞 ⊔ filtration 2)) (hy : y ∈ filtration 1) :
    y * x ∈ extendIdeal hN 𝔞 := fun t ↦ by
  rw [component_mul]
  exact sum_mem fun r _ ↦ sum_mem fun s _ ↦ 𝔞.smul_of_tower_mem _
    (mul_mem_and_mem_of_mem_sup h3 (hx s) (component_mem_filtration hN hy)).2

end Extend

/-! ## The definitions -/

section Ideal

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-- The least closed two-sided ideal `𝔞` of Abrashkin's algebra A whose extension of scalars
`extendIdeal hN 𝔞` contains `explicitGen hN γ` for every `γ ∈ s`. -/
def explicitIdealOf (s : Set ℚ) : Ideal (magnusAlgebra p N0) :=
  sInf {𝔞 | 𝔞.IsTwoSided ∧ IsClosed (𝔞 : Set (magnusAlgebra p N0)) ∧
    ∀ γ ∈ s, explicitGen hN γ ∈ extendIdeal hN 𝔞}

/-- `explicitIdealOf hN s` is two-sided. -/
instance instIsTwoSidedExplicitIdealOf (s : Set ℚ) : (explicitIdealOf hN s).IsTwoSided where
  mul_mem_of_left b ha := Submodule.mem_sInf.2 fun 𝔞 h𝔞 ↦
    haveI := h𝔞.1
    Ideal.mul_mem_right b 𝔞 (Submodule.mem_sInf.1 ha 𝔞 h𝔞)

/-- `explicitIdealOf hN s` is closed. -/
theorem isClosed_explicitIdealOf (s : Set ℚ) :
    IsClosed (explicitIdealOf hN s : Set (magnusAlgebra p N0)) := by
  rw [explicitIdealOf, Submodule.coe_sInf]
  exact isClosed_biInter fun _ h𝔞 ↦ h𝔞.2.1

/-- The extension of scalars of `explicitIdealOf hN s` contains `explicitGen hN γ` for `γ ∈ s`. -/
theorem explicitGen_mem_extendIdeal_explicitIdealOf {s : Set ℚ} {γ : ℚ} (hγ : γ ∈ s) :
    explicitGen hN γ ∈ extendIdeal hN (explicitIdealOf hN s) := fun r ↦
  Submodule.mem_sInf.2 fun _ h𝔞 ↦ h𝔞.2.2 γ hγ r

/-- `explicitIdealOf hN s` lies in every closed two-sided ideal whose extension of scalars contains
the `explicitGen hN γ` for `γ ∈ s`. -/
theorem explicitIdealOf_le {s : Set ℚ} {𝔞 : Ideal (magnusAlgebra p N0)} [𝔞.IsTwoSided]
    (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0)))
    (hF : ∀ γ ∈ s, explicitGen hN γ ∈ extendIdeal hN 𝔞) : explicitIdealOf hN s ≤ 𝔞 :=
  sInf_le ⟨inferInstance, hc, hF⟩

/-- `explicitIdealOf hN s` lies in a closed two-sided ideal `𝔞` if and only if the extension of
scalars of `𝔞` contains the `explicitGen hN γ` for `γ ∈ s`. -/
theorem explicitIdealOf_le_iff {s : Set ℚ} {𝔞 : Ideal (magnusAlgebra p N0)} [𝔞.IsTwoSided]
    (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0))) :
    explicitIdealOf hN s ≤ 𝔞 ↔ ∀ γ ∈ s, explicitGen hN γ ∈ extendIdeal hN 𝔞 :=
  ⟨fun h _ hγ ↦ extendIdeal_mono hN h (explicitGen_mem_extendIdeal_explicitIdealOf hN hγ),
    explicitIdealOf_le hN hc⟩

/-- `explicitIdealOf hN s` grows with `s`. -/
theorem explicitIdealOf_mono {s t : Set ℚ} (h : s ⊆ t) :
    explicitIdealOf hN s ≤ explicitIdealOf hN t :=
  explicitIdealOf_le hN (isClosed_explicitIdealOf hN t) fun _ hγ ↦
    explicitGen_mem_extendIdeal_explicitIdealOf hN (h hγ)

/-- Abrashkin's ideal A(v): the least closed two-sided ideal `𝔞` of his algebra A whose extension of
scalars `extendIdeal hN 𝔞` to `𝕎 k` contains `explicitGen hN γ` for every rational `γ` with `v ≤ γ`
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
def explicitIdeal (v : ℝ) : Ideal (magnusAlgebra p N0) :=
  explicitIdealOf hN {γ : ℚ | v ≤ γ}

/-- The ideal A(v+): the least closed two-sided ideal `𝔞` of Abrashkin's algebra A whose extension
of scalars contains `explicitGen hN γ` for every rational `γ` with `v < γ`. -/
def explicitIdealGT (v : ℝ) : Ideal (magnusAlgebra p N0) :=
  explicitIdealOf hN {γ : ℚ | v < γ}

/-- `explicitIdeal hN v` is two-sided. -/
instance instIsTwoSidedExplicitIdeal (v : ℝ) : (explicitIdeal hN v).IsTwoSided :=
  instIsTwoSidedExplicitIdealOf hN _

/-- `explicitIdealGT hN v` is two-sided. -/
instance instIsTwoSidedExplicitIdealGT (v : ℝ) : (explicitIdealGT hN v).IsTwoSided :=
  instIsTwoSidedExplicitIdealOf hN _

/-- `explicitIdeal hN v` is closed. -/
theorem isClosed_explicitIdeal (v : ℝ) :
    IsClosed (explicitIdeal hN v : Set (magnusAlgebra p N0)) :=
  isClosed_explicitIdealOf hN _

/-- `explicitIdealGT hN v` is closed. -/
theorem isClosed_explicitIdealGT (v : ℝ) :
    IsClosed (explicitIdealGT hN v : Set (magnusAlgebra p N0)) :=
  isClosed_explicitIdealOf hN _

/-- The extension of scalars of `explicitIdeal hN v` contains `explicitGen hN γ` for `v ≤ γ`. -/
theorem explicitGen_mem_extendIdeal {v : ℝ} {γ : ℚ} (hγ : v ≤ γ) :
    explicitGen hN γ ∈ extendIdeal hN (explicitIdeal hN v) :=
  explicitGen_mem_extendIdeal_explicitIdealOf hN hγ

/-- The extension of scalars of `explicitIdealGT hN v` contains `explicitGen hN γ` for `v < γ`. -/
theorem explicitGen_mem_extendIdeal_explicitIdealGT {v : ℝ} {γ : ℚ} (hγ : v < γ) :
    explicitGen hN γ ∈ extendIdeal hN (explicitIdealGT hN v) :=
  explicitGen_mem_extendIdeal_explicitIdealOf hN hγ

/-- `explicitIdeal hN v` lies in every closed two-sided ideal whose extension of scalars contains
the `explicitGen hN γ` for `v ≤ γ`. -/
theorem explicitIdeal_le {v : ℝ} {𝔞 : Ideal (magnusAlgebra p N0)} [𝔞.IsTwoSided]
    (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0)))
    (hF : ∀ γ : ℚ, v ≤ γ → explicitGen hN γ ∈ extendIdeal hN 𝔞) : explicitIdeal hN v ≤ 𝔞 :=
  explicitIdealOf_le hN hc hF

/-- `explicitIdealGT hN v` lies in every closed two-sided ideal whose extension of scalars contains
the `explicitGen hN γ` for `v < γ`. -/
theorem explicitIdealGT_le {v : ℝ} {𝔞 : Ideal (magnusAlgebra p N0)} [𝔞.IsTwoSided]
    (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0)))
    (hF : ∀ γ : ℚ, v < γ → explicitGen hN γ ∈ extendIdeal hN 𝔞) : explicitIdealGT hN v ≤ 𝔞 :=
  explicitIdealOf_le hN hc hF

/-- `explicitIdeal hN v` lies in a closed two-sided ideal `𝔞` if and only if the extension of
scalars of `𝔞` contains `explicitGen hN γ` for every `γ` with `v ≤ γ`
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem explicitIdeal_le_iff {v : ℝ} {𝔞 : Ideal (magnusAlgebra p N0)} [𝔞.IsTwoSided]
    (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0))) :
    explicitIdeal hN v ≤ 𝔞 ↔ ∀ γ : ℚ, v ≤ γ → explicitGen hN γ ∈ extendIdeal hN 𝔞 :=
  explicitIdealOf_le_iff hN hc

/-- `explicitIdealGT hN v` lies in a closed two-sided ideal `𝔞` if and only if the extension of
scalars of `𝔞` contains `explicitGen hN γ` for every `γ` with `v < γ`. -/
theorem explicitIdealGT_le_iff {v : ℝ} {𝔞 : Ideal (magnusAlgebra p N0)} [𝔞.IsTwoSided]
    (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0))) :
    explicitIdealGT hN v ≤ 𝔞 ↔ ∀ γ : ℚ, v < γ → explicitGen hN γ ∈ extendIdeal hN 𝔞 :=
  explicitIdealOf_le_iff hN hc

/-! ## Order -/

/-- `explicitIdeal hN v` shrinks as `v` grows. -/
theorem explicitIdeal_antitone : Antitone (explicitIdeal (p := p) hN) := fun _ _ h ↦
  explicitIdealOf_mono hN fun _ hγ ↦ le_trans h hγ

/-- `explicitIdealGT hN v` shrinks as `v` grows. -/
theorem explicitIdealGT_antitone : Antitone (explicitIdealGT (p := p) hN) := fun _ _ h ↦
  explicitIdealOf_mono hN fun _ hγ ↦ lt_of_le_of_lt h hγ

/-- A(v+) lies in A(v). -/
theorem explicitIdealGT_le_explicitIdeal (v : ℝ) : explicitIdealGT hN v ≤ explicitIdeal hN v :=
  explicitIdealOf_mono hN fun γ (hγ : v < (γ : ℝ)) ↦ (le_of_lt hγ : v ≤ (γ : ℝ))

/-- A(v) lies in A(w+) for `w < v`. -/
theorem explicitIdeal_le_explicitIdealGT {v w : ℝ} (h : w < v) :
    explicitIdeal hN v ≤ explicitIdealGT hN w :=
  explicitIdealOf_mono hN fun _ hγ ↦ lt_of_lt_of_le h hγ

/-- A(v) lies in a closed two-sided ideal `𝔞` if and only if A(v+) does and the extension of scalars
of `𝔞` contains the `explicitGen hN γ` of value `γ = v`. This is the decomposition of A(v) as A(v+)
plus the ideal generated by the elements of value `v`, used in the last step of the proof of Theorem
B ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem explicitIdeal_le_iff_explicitIdealGT {v : ℝ} {𝔞 : Ideal (magnusAlgebra p N0)}
    [𝔞.IsTwoSided] (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0))) :
    explicitIdeal hN v ≤ 𝔞 ↔ explicitIdealGT hN v ≤ 𝔞 ∧
      ∀ γ : ℚ, (γ : ℝ) = v → explicitGen hN γ ∈ extendIdeal hN 𝔞 := by
  rw [explicitIdeal_le_iff hN hc, explicitIdealGT_le_iff hN hc]
  refine ⟨fun h ↦ ⟨fun γ hγ ↦ h γ hγ.le, fun γ hγ ↦ h γ hγ.ge⟩, fun ⟨h1, h2⟩ γ hγ ↦ ?_⟩
  rcases hγ.lt_or_eq with h | h
  · exact h1 γ h
  · exact h2 γ h.symm

/-- For `0 < v ≤ 1`, A(v) is A(1): no `explicitGen hN γ` with `0 < γ < 1` is nonzero. -/
theorem explicitIdeal_eq_explicitIdeal_one {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) :
    explicitIdeal hN v = explicitIdeal hN 1 := by
  refine le_antisymm ?_ (explicitIdeal_antitone hN h1)
  refine explicitIdeal_le hN (isClosed_explicitIdeal hN 1) fun γ hγ ↦ ?_
  by_cases hγ1 : (1 : ℝ) ≤ γ
  · exact explicitGen_mem_extendIdeal hN hγ1
  · have hγ0 : (0 : ℚ) < γ := by exact_mod_cast h0.trans_le hγ
    have hγ1' : γ < 1 := by exact_mod_cast not_le.1 hγ1
    rw [explicitGen_eq_zero_of_lt_one hN hγ0 hγ1']
    exact zero_mem _

/-- For `v ≤ 0`, the extension of scalars of A(v) contains the paper's generator D₀, the element
`explicitGen hN 0`. -/
theorem X_zero_mem_extendIdeal_explicitIdeal {v : ℝ} (hv : v ≤ 0) :
    (X MagnusLetter.zero : WordSeries (MagnusLetter p N0) (𝕎 k)) ∈
      extendIdeal hN (explicitIdeal hN v) := by
  have h := explicitGen_mem_extendIdeal hN (v := v) (γ := 0) (by rw [Rat.cast_zero]; exact hv)
  rwa [explicitGen_zero] at h

/-! ## At a finite level -/

/-- Above a level ideal, `explicitIdeal hN v` lies in a two-sided ideal `𝔦` if and only if the
extension of scalars of `𝔦` contains the `explicitGen hN γ` for `v ≤ γ`: such an `𝔦` is closed. -/
theorem explicitIdeal_le_iff_of_level {C M n : ℕ} {v : ℝ} {𝔦 : Ideal (magnusAlgebra p N0)}
    [𝔦.IsTwoSided] (h : magnusLevelIdeal C M n ≤ 𝔦) :
    explicitIdeal hN v ≤ 𝔦 ↔ ∀ γ : ℚ, v ≤ γ → explicitGen hN γ ∈ extendIdeal hN 𝔦 :=
  explicitIdeal_le_iff hN (isClosed_of_magnusLevelIdeal_le h)

/-- The extension of scalars of an ideal above `magnusLevelIdeal C M n` contains the level ideal of
the series over `𝕎 k`. -/
private theorem levelIdeal_le_extendIdeal {C M n : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)}
    (h : magnusLevelIdeal C M n ≤ 𝔦) :
    (levelIdeal (levelLetters C) (WittVector.wittKer p k M) n :
        Ideal (WordSeries (MagnusLetter p N0) (𝕎 k))) ≤ extendIdeal hN 𝔦 := by
  rw [← extendIdeal_levelIdeal hN]
  exact extendIdeal_mono hN h

/-- Above `magnusLevelIdeal C M n`, the extension of scalars contains `explicitGen hN γ` if and only
if it contains its terms of level `(C, M)`, `explicitGenLevel hN C M γ`. -/
theorem explicitGen_mem_extendIdeal_iff_of_level {C M n : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)}
    (h : magnusLevelIdeal C M n ≤ 𝔦) (γ : ℚ) :
    explicitGen hN γ ∈ extendIdeal hN 𝔦 ↔ explicitGenLevel hN C M γ ∈ extendIdeal hN 𝔦 := by
  have hd := levelIdeal_le_extendIdeal hN h
    (explicitGen_sub_explicitGenLevel_mem_levelIdeal hN C M n γ)
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · have h' := sub_mem hF hd
    rwa [sub_sub_cancel] at h'
  · have h' := add_mem hd hF
    rwa [sub_add_cancel] at h'

/-- For `2 * p ^ M * C < v`, A(v) lies in the level ideal of level `(C, M + 1)`: no term of that
level has a value above `2 * p ^ M * C`. The inequality is strict: at `γ = 2 * p ^ M * C` a
quadratic term of level `(C, M + 1)` survives when `p` does not divide `C`, which corrects the bound
in the proof of Theorem B ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem explicitIdeal_le_magnusLevelIdeal {C M n : ℕ} {v : ℝ}
    (hv : 2 * (p : ℝ) ^ M * C < v) : explicitIdeal hN v ≤ magnusLevelIdeal C (M + 1) n := by
  refine (explicitIdeal_le_iff_of_level hN (le_refl (magnusLevelIdeal C (M + 1) n))).2
    fun γ hγ ↦ ?_
  have hγ' : 2 * (p : ℚ) ^ M * C < γ := by exact_mod_cast hv.trans_le hγ
  rw [explicitGen_mem_extendIdeal_iff_of_level hN (le_refl (magnusLevelIdeal C (M + 1) n)),
    explicitGenLevel_eq_zero_of_lt hN hγ']
  exact zero_mem _

/-- `explicitGenLevel hN C M γ` vanishes for `γ ≠ 0` when no term of level `(C, M)` has value
`γ`. -/
private theorem explicitGenLevel_eq_zero {C M : ℕ} {γ : ℚ} (hγ : γ ≠ 0)
    (h1 : ∀ x : FTerm1 p, x.IsLevel C M → x.value ≠ γ)
    (h2 : ∀ x : FTerm2 p, x.IsLevel C M → x.value ≠ γ)
    (h3 : ∀ x : FTerm3 p, x.IsLevel C M → x.value ≠ γ) :
    explicitGenLevel hN C M γ = 0 := by
  have e1 : (FTerm1.fiber p γ).filter (FTerm1.IsLevel C M) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦ h1 x hl (FTerm1.mem_fiber.1 hx)
  have e2 : (FTerm2.fiber p γ).filter (FTerm2.IsLevel C M) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦ h2 x hl (FTerm2.mem_fiber.1 hx)
  have e3 : (FTerm3.fiber p γ).filter (FTerm3.IsLevel C M) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦ h3 x hl (FTerm3.mem_fiber.1 hx)
  rw [explicitGenLevel, ite_eq_right hγ, e1, e2, e3, explicitGenOf]
  simp

/-- Left continuity at a finite level: for `0 < v`, there is `δ > 0` such that
`explicitIdeal hN w ⊔ magnusLevelIdeal C M n` is `explicitIdeal hN v ⊔ magnusLevelIdeal C M n` for
`v - δ < w ≤ v`, since no term of level `(C, M)` has a value in `[v - δ, v)`
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem exists_explicitIdeal_sup_eq_of_lt (C M n : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ δ > 0, ∀ w : ℝ, v - δ < w → w ≤ v →
      explicitIdeal hN w ⊔ magnusLevelIdeal C M n =
        explicitIdeal hN v ⊔ magnusLevelIdeal C M n := by
  obtain ⟨δ, hδ, hval⟩ := exists_pos_forall_value_of_isLevel p C M hv
  refine ⟨min δ (v / 2), lt_min hδ (half_pos hv), fun w hw hwv ↦ ?_⟩
  have hL : magnusLevelIdeal C M n ≤ explicitIdeal hN v ⊔ magnusLevelIdeal C M n := le_sup_right
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (explicitIdeal_antitone hN hwv) _)
  refine (explicitIdeal_le_iff_of_level hN hL).2 fun γ hγ ↦ ?_
  by_cases hγv : v ≤ γ
  · exact extendIdeal_mono hN le_sup_left (explicitGen_mem_extendIdeal hN hγv)
  · have hγδ : v - δ ≤ γ := by linarith [min_le_left δ (v / 2)]
    have hγ0 : (0 : ℝ) < γ := by linarith [min_le_right δ (v / 2)]
    obtain ⟨h1, h2, h3⟩ := hval γ hγδ (not_le.1 hγv)
    rw [explicitGen_mem_extendIdeal_iff_of_level hN hL,
      explicitGenLevel_eq_zero hN (by exact_mod_cast hγ0.ne') h1 h2 h3]
    exact zero_mem _

/-- Right stabilization at a finite level: there is `ε > 0` such that
`explicitIdeal hN w ⊔ magnusLevelIdeal C M n` is `explicitIdealGT hN v ⊔ magnusLevelIdeal C M n` for
`v < w ≤ v + ε`. The ideals `explicitIdeal hN w ⊔ magnusLevelIdeal C M n` take finitely many values,
the quotient by the level ideal being finite, so that they are constant near `v`. -/
theorem exists_explicitIdeal_sup_eq_explicitIdealGT (C M n : ℕ) (v : ℝ) :
    ∃ ε > 0, ∀ w : ℝ, v < w → w ≤ v + ε →
      explicitIdeal hN w ⊔ magnusLevelIdeal C M n =
        explicitIdealGT hN v ⊔ magnusLevelIdeal C M n := by
  -- the images of the ideals in the finite quotient, maximal at some `w₀`
  obtain ⟨w₀, ⟨hvw₀, hw₀⟩, hmax⟩ := Set.Finite.exists_maximalFor'
    (fun w : ℝ ↦ Ideal.Quotient.mk (magnusLevelIdeal (p := p) (N0 := N0) C M n) ''
      ((explicitIdeal hN w ⊔ magnusLevelIdeal C M n : Ideal (magnusAlgebra p N0)) :
        Set (magnusAlgebra p N0)))
    (Set.Ioc v (v + 1)) (Set.toFinite _) ⟨v + 1, by linarith, le_rfl⟩
  -- the ideals are constant on `(v, w₀]`
  have hconst : ∀ w, v < w → w ≤ w₀ →
      explicitIdeal hN w ⊔ magnusLevelIdeal C M n =
        explicitIdeal hN w₀ ⊔ magnusLevelIdeal C M n := by
    intro w hvw hww₀
    have hle := sup_le_sup_right (explicitIdeal_antitone hN hww₀) (magnusLevelIdeal C M n)
    refine le_antisymm (fun x hx ↦ ?_) hle
    obtain ⟨y, hy, hxy⟩ := hmax ⟨hvw, hww₀.trans hw₀⟩ (Set.image_mono hle) ⟨x, hx, rfl⟩
    have h' := sub_mem hy (Ideal.mem_sup_right (Ideal.Quotient.eq.1 hxy) :
      y - x ∈ explicitIdeal hN w₀ ⊔ magnusLevelIdeal C M n)
    rwa [sub_sub_cancel] at h'
  have hGT : explicitIdeal hN w₀ ⊔ magnusLevelIdeal C M n =
      explicitIdealGT hN v ⊔ magnusLevelIdeal C M n := by
    have hL : magnusLevelIdeal C M n ≤ explicitIdeal hN w₀ ⊔ magnusLevelIdeal C M n :=
      le_sup_right
    refine le_antisymm (sup_le_sup_right (explicitIdeal_le_explicitIdealGT hN hvw₀) _)
      (sup_le ?_ hL)
    refine (explicitIdealGT_le_iff hN (isClosed_of_magnusLevelIdeal_le hL)).2 fun γ hγ ↦ ?_
    by_cases hγw : w₀ ≤ γ
    · exact extendIdeal_mono hN le_sup_left (explicitGen_mem_extendIdeal hN hγw)
    · rw [← hconst γ hγ (not_le.1 hγw).le]
      exact extendIdeal_mono hN le_sup_left (explicitGen_mem_extendIdeal hN le_rfl)
  exact ⟨w₀ - v, sub_pos.2 hvw₀, fun w hvw hw ↦ (hconst w hvw (by linarith)).trans hGT⟩

/-! ## Modulo `filtration 2` -/

omit [Finite k] in
/-- The integers prime to `p` are units of `𝕎 k`. -/
private theorem isUnit_natCast_primeToPNat (a : PrimeToPNat p) : IsUnit ((a : ℕ) : 𝕎 k) := by
  have h : IsUnit ((a : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr a.not_dvd))
  simpa using h.map (algebraMap ℤ_[p] (𝕎 k))

/-- If the extension of scalars of an ideal `𝔟` containing `filtration 2` contains a series equal to
the linear term `C (p ^ s * a) * D hN a s` modulo `filtration 2`, then it contains
`C (p ^ s) * D hN a n` for every `n`: divide by the unit `a` and apply the Frobenius. -/
theorem C_p_pow_mul_D_mem_of_sub_mem {𝔟 : Ideal (magnusAlgebra p N0)} (h2 : filtration 2 ≤ 𝔟)
    {G : WordSeries (MagnusLetter p N0) (𝕎 k)} {a : PrimeToPNat p} {s : ℕ}
    (hG : G ∈ extendIdeal hN 𝔟)
    (hGD : G - C ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) * D hN a s ∈ filtration 2) (n : ZMod N0) :
    C ((p : 𝕎 k) ^ s) * D hN a n ∈ extendIdeal hN 𝔟 := by
  have := neZero_N0 hN
  have h1 : C ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) * D hN a s ∈ extendIdeal hN 𝔟 := by
    have h' := sub_mem hG (filtration_le_extendIdeal hN h2 hGD)
    rwa [sub_sub_cancel] at h'
  obtain ⟨u, hu⟩ := isUnit_natCast_primeToPNat (k := k) a
  have e : (↑u⁻¹ : 𝕎 k) * ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) = (p : 𝕎 k) ^ s := by
    rw [← hu, mul_left_comm, Units.inv_mul, mul_one]
  have h0 : C ((p : 𝕎 k) ^ s) * D hN a s ∈ extendIdeal hN 𝔟 := by
    have h' := C_mul_mem_extendIdeal hN (↑u⁻¹ : 𝕎 k) h1
    rwa [← mul_assoc, ← map_mul, e] at h'
  have hit : ∀ m : ℕ, C ((p : 𝕎 k) ^ s) * D hN a ((s : ZMod N0) + m) ∈ extendIdeal hN 𝔟 := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero, add_zero]; exact h0
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      have h' := coeffFrobenius_mem_extendIdeal hN ih
      rwa [map_mul, coeffFrobenius_C, coeffFrobenius_D, map_pow, map_natCast] at h'
  have h' := hit (n - s).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h'

/-- The extension of scalars of `explicitIdeal hN v ⊔ filtration 2` contains `C (p ^ s) * D hN a n`
for `v ≤ p ^ s * a` and every `n` ([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
theorem C_p_pow_mul_D_mem {v : ℝ} {a : PrimeToPNat p} {s : ℕ}
    (hv : v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ)) (n : ZMod N0) :
    C ((p : 𝕎 k) ^ s) * D hN a n ∈ extendIdeal hN (explicitIdeal hN v ⊔ filtration 2) :=
  C_p_pow_mul_D_mem_of_sub_mem hN le_sup_right
    (extendIdeal_mono hN le_sup_left
      (explicitGen_mem_extendIdeal hN (γ := (p : ℚ) ^ s * ((a : ℕ) : ℚ)) (by push_cast; exact hv)))
    (explicitGen_sub_mem_filtration_two hN rfl) n

/-- For `0 < v`, `explicitIdeal hN v` lies in a closed two-sided ideal `𝔞` containing `filtration 2`
if and only if the extension of scalars of `𝔞` contains `C (p ^ s) * D hN a n` for all `a`, `s` and
`n` with `v ≤ p ^ s * a`: modulo `filtration 2`, A(v) is generated by these elements
([Abrashkin 2010, Prop. 4.2][Abrashkin2010]). -/
theorem explicitIdeal_le_iff_of_filtration_two {v : ℝ} (hv : 0 < v)
    {𝔞 : Ideal (magnusAlgebra p N0)} [𝔞.IsTwoSided] (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0)))
    (h2 : filtration 2 ≤ 𝔞) :
    explicitIdeal hN v ≤ 𝔞 ↔ ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0),
      v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) → C ((p : 𝕎 k) ^ s) * D hN a n ∈ extendIdeal hN 𝔞 := by
  rw [explicitIdeal_le_iff hN hc]
  refine ⟨fun h a s n has ↦ C_p_pow_mul_D_mem_of_sub_mem hN h2
    (h ((p : ℚ) ^ s * ((a : ℕ) : ℚ)) (by push_cast; exact has))
    (explicitGen_sub_mem_filtration_two hN rfl) n, fun h γ hγ ↦ ?_⟩
  by_cases hγn : γ ∈ Set.range (Nat.cast : ℕ → ℚ)
  · obtain ⟨m, rfl⟩ := hγn
    have hm : m ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero, Rat.cast_zero] at hγ
      linarith
    obtain ⟨a, s, rfl⟩ := PrimeToPNat.exists_eq_mul_pow p m hm
    have hγ' : (((a : ℕ) * p ^ s : ℕ) : ℚ) = (p : ℚ) ^ s * ((a : ℕ) : ℚ) := by
      push_cast
      ring
    have hd := explicitGen_sub_mem_filtration_two hN (k := k) hγ'
    have has : v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) := by
      push_cast at hγ
      linarith
    have hD : C ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) * D hN a s ∈ extendIdeal hN 𝔞 := by
      rw [mul_comm ((p : 𝕎 k) ^ s), map_mul, mul_assoc]
      exact C_mul_mem_extendIdeal hN _ (h a s s has)
    have h' := add_mem (filtration_le_extendIdeal hN h2 hd) hD
    rwa [sub_add_cancel] at h'
  · exact filtration_le_extendIdeal hN h2 (explicitGen_mem_filtration_two_of_not_nat hN hγn)

/-! ## Modulo `filtration 3` -/

section Trunc

variable {v : ℝ} {𝔞 : Ideal (magnusAlgebra p N0)} [𝔞.IsTwoSided]

/-- A quadratic term `x` with `v ≤ p ^ x.n * x.a₁` or `v ≤ p ^ x.n * x.a₂` lies in the extension of
scalars of `𝔞`, if `𝔞` contains `filtration 3` and the extension of scalars of `𝔞 ⊔ filtration 2`
contains the `C (p ^ s) * D hN a n` with `v ≤ p ^ s * a`. -/
private theorem fTerm2_mem_extendIdeal (h3 : filtration 3 ≤ 𝔞)
    (H : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
      C ((p : 𝕎 k) ^ s) * D hN a n ∈ extendIdeal hN (𝔞 ⊔ filtration 2))
    (x : FTerm2 p)
    (hx : ¬((p : ℝ) ^ x.n * ((x.a₁ : ℕ) : ℝ) < v ∧ (p : ℝ) ^ x.n * ((x.a₂ : ℕ) : ℝ) < v)) :
    fTerm2 hN x ∈ extendIdeal hN 𝔞 := by
  rw [not_and_or, not_lt, not_lt] at hx
  rcases hx with h | h
  · have e : fTerm2 hN x = C ((x.a₁ : ℕ) : 𝕎 k) *
        ((C ((p : 𝕎 k) ^ x.n) * D hN x.a₁ x.n) * D hN x.a₂ x.n) := by
      simp only [fTerm2, ← algebraMap_eq_C, ← Algebra.smul_def, smul_mul_assoc, smul_smul, mul_comm]
    rw [e]
    exact C_mul_mem_extendIdeal hN _
      (mul_mem_extendIdeal_of_mem_sup hN h3 (H _ _ _ h) (D_mem_filtration_one hN _ _))
  · have e : fTerm2 hN x = C ((x.a₁ : ℕ) : 𝕎 k) *
        (D hN x.a₁ x.n * (C ((p : 𝕎 k) ^ x.n) * D hN x.a₂ x.n)) := by
      simp only [fTerm2, ← algebraMap_eq_C, ← Algebra.smul_def, mul_smul_comm, smul_smul]
    rw [e]
    exact C_mul_mem_extendIdeal hN _
      (mul_mem_extendIdeal_of_mem_sup' hN h3 (H _ _ _ h) (D_mem_filtration_one hN _ _))

/-- A commutator term `x` with `v ≤ p ^ x.n₁ * x.a₁` or `v ≤ p ^ x.n₁ * x.a₂` lies in the extension
of scalars of `𝔞`, under the hypotheses of `fTerm2_mem_extendIdeal`. -/
private theorem fTerm3_mem_extendIdeal (h3 : filtration 3 ≤ 𝔞)
    (H : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
      C ((p : 𝕎 k) ^ s) * D hN a n ∈ extendIdeal hN (𝔞 ⊔ filtration 2))
    (x : FTerm3 p)
    (hx : ¬((p : ℝ) ^ x.n₁ * ((x.a₁ : ℕ) : ℝ) < v ∧ (p : ℝ) ^ x.n₁ * ((x.a₂ : ℕ) : ℝ) < v)) :
    fTerm3 hN x ∈ extendIdeal hN 𝔞 := by
  rw [not_and_or, not_lt, not_lt] at hx
  rcases hx with h | h
  · have e : fTerm3 hN x = C ((x.a₁ : ℕ) : 𝕎 k) *
        ((C ((p : 𝕎 k) ^ x.n₁) * D hN x.a₁ x.n₁) * D hN x.a₂ x.n₂ -
          D hN x.a₂ x.n₂ * (C ((p : 𝕎 k) ^ x.n₁) * D hN x.a₁ x.n₁)) := by
      simp only [fTerm3, ← algebraMap_eq_C, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, mul_comm]
    rw [e]
    exact C_mul_mem_extendIdeal hN _ (sub_mem
      (mul_mem_extendIdeal_of_mem_sup hN h3 (H _ _ _ h) (D_mem_filtration_one hN _ _))
      (mul_mem_extendIdeal_of_mem_sup' hN h3 (H _ _ _ h) (D_mem_filtration_one hN _ _)))
  · have e : fTerm3 hN x = C ((x.a₁ : ℕ) : 𝕎 k) *
        (D hN x.a₁ x.n₁ * (C ((p : 𝕎 k) ^ x.n₁) * D hN x.a₂ x.n₂) -
          (C ((p : 𝕎 k) ^ x.n₁) * D hN x.a₂ x.n₂) * D hN x.a₁ x.n₁) := by
      simp only [fTerm3, ← algebraMap_eq_C, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, mul_comm]
    rw [e]
    exact C_mul_mem_extendIdeal hN _ (sub_mem
      (mul_mem_extendIdeal_of_mem_sup' hN h3 (H _ _ _ h) (D_mem_filtration_one hN _ _))
      (mul_mem_extendIdeal_of_mem_sup hN h3 (H _ _ _ h) (D_mem_filtration_one hN _ _)))

/-- Under the hypotheses of `fTerm2_mem_extendIdeal`, `explicitGen hN γ` and
`explicitGenTrunc hN v γ` agree modulo the extension of scalars of `𝔞`: they differ by quadratic and
commutator terms with `v ≤ p ^ n₁ * a₁` or `v ≤ p ^ n₁ * a₂`. -/
private theorem explicitGen_sub_explicitGenTrunc_mem (h3 : filtration 3 ≤ 𝔞)
    (H : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
      C ((p : 𝕎 k) ^ s) * D hN a n ∈ extendIdeal hN (𝔞 ⊔ filtration 2)) (γ : ℚ) :
    explicitGen hN γ - explicitGenTrunc hN v γ ∈ extendIdeal hN 𝔞 := by
  by_cases hγ : γ = 0
  · rw [explicitGen, explicitGenTrunc, ite_eq_left hγ, ite_eq_left hγ, sub_self]
    exact zero_mem _
  have key : ∀ A B B' E E' : WordSeries (MagnusLetter p N0) (𝕎 k),
      A - (B + B') - (E + E') - (A - B - E) = -B' - E' := fun _ _ _ _ _ ↦ by abel
  rw [explicitGen, explicitGenTrunc, ite_eq_right hγ, ite_eq_right hγ]
  simp only [explicitGenOf]
  rw [← Finset.sum_filter_add_sum_filter_not (FTerm2.fiber p γ) (fun x ↦
      (p : ℝ) ^ x.n * ((x.a₁ : ℕ) : ℝ) < v ∧ (p : ℝ) ^ x.n * ((x.a₂ : ℕ) : ℝ) < v),
    ← Finset.sum_filter_add_sum_filter_not (FTerm3.fiber p γ) (fun x ↦
      (p : ℝ) ^ x.n₁ * ((x.a₁ : ℕ) : ℝ) < v ∧ (p : ℝ) ^ x.n₁ * ((x.a₂ : ℕ) : ℝ) < v), key]
  refine sub_mem (neg_mem (sum_mem fun x hx ↦ ?_)) (sum_mem fun x hx ↦ ?_)
  · exact fTerm2_mem_extendIdeal hN h3 H x (Finset.mem_filter.1 hx).2
  · exact fTerm3_mem_extendIdeal hN h3 H x (Finset.mem_filter.1 hx).2

/-- `explicitIdeal hN v` lies in a closed two-sided ideal `𝔞` containing `filtration 3` if and only
if the extension of scalars of `𝔞` contains the truncated elements `explicitGenTrunc hN v γ` for
`v ≤ γ`: modulo `filtration 3`, A(v) is the least ideal whose extension of scalars contains them
([Abrashkin 2010, Prop. 4.3][Abrashkin2010]). -/
theorem explicitIdeal_le_iff_explicitGenTrunc (hc : IsClosed (𝔞 : Set (magnusAlgebra p N0)))
    (h3 : filtration 3 ≤ 𝔞) :
    explicitIdeal hN v ≤ 𝔞 ↔ ∀ γ : ℚ, v ≤ γ → explicitGenTrunc hN v γ ∈ extendIdeal hN 𝔞 := by
  rw [explicitIdeal_le_iff hN hc]
  constructor
  · intro h γ hγ
    have H : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
        C ((p : 𝕎 k) ^ s) * D hN a n ∈ extendIdeal hN (𝔞 ⊔ filtration 2) := fun a s n has ↦
      C_p_pow_mul_D_mem_of_sub_mem hN le_sup_right (extendIdeal_mono hN le_sup_left
        (h ((p : ℚ) ^ s * ((a : ℕ) : ℚ)) (by push_cast; exact has)))
        (explicitGen_sub_mem_filtration_two hN rfl) n
    have h' := sub_mem (h γ hγ) (explicitGen_sub_explicitGenTrunc_mem hN h3 H γ)
    rwa [sub_sub_cancel] at h'
  · intro h γ hγ
    have H : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
        C ((p : 𝕎 k) ^ s) * D hN a n ∈ extendIdeal hN (𝔞 ⊔ filtration 2) := fun a s n has ↦
      C_p_pow_mul_D_mem_of_sub_mem hN le_sup_right (extendIdeal_mono hN le_sup_left
        (h ((p : ℚ) ^ s * ((a : ℕ) : ℚ)) (by push_cast; exact has)))
        (explicitGenTrunc_sub_mem_filtration_two hN v rfl) n
    have h' := add_mem (explicitGen_sub_explicitGenTrunc_mem hN h3 H γ) (h γ hγ)
    rwa [sub_add_cancel] at h'

end Trunc

/-- For `γ ≠ 0` and `2 * v ≤ γ`, the truncated element `explicitGenTrunc hN v γ` is its linear part:
no quadratic or commutator term with both factors below `v` has value `γ`. The linear part is a
single term when `γ` is a natural number and is `0` otherwise
([Abrashkin 2010, Prop. 4.3 (b)][Abrashkin2010]). -/
theorem explicitGenTrunc_eq_sum_of_two_mul_le {v : ℝ} {γ : ℚ} (hγ : γ ≠ 0) (h : 2 * v ≤ γ) :
    explicitGenTrunc hN v γ = ∑ x ∈ FTerm1.fiber p γ, fTerm1 hN x := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have e2 : (FTerm2.fiber p γ).filter (fun x ↦
      (p : ℝ) ^ x.n * ((x.a₁ : ℕ) : ℝ) < v ∧ (p : ℝ) ^ x.n * ((x.a₂ : ℕ) : ℝ) < v) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦ by
      have hval : (γ : ℝ) =
          (p : ℝ) ^ x.n * ((x.a₁ : ℕ) : ℝ) + (p : ℝ) ^ x.n * ((x.a₂ : ℕ) : ℝ) := by
        rw [← FTerm2.mem_fiber.1 hx, FTerm2.value]
        push_cast
        ring
      linarith [hl.1, hl.2]
  have e3 : (FTerm3.fiber p γ).filter (fun x ↦
      (p : ℝ) ^ x.n₁ * ((x.a₁ : ℕ) : ℝ) < v ∧ (p : ℝ) ^ x.n₁ * ((x.a₂ : ℕ) : ℝ) < v) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦ by
      have hval : (γ : ℝ) =
          (p : ℝ) ^ x.n₁ * ((x.a₁ : ℕ) : ℝ) + (p : ℝ) ^ x.n₂ * ((x.a₂ : ℕ) : ℝ) := by
        rw [← FTerm3.mem_fiber.1 hx, FTerm3.value]
        push_cast
        ring
      have hpow : (p : ℝ) ^ x.n₂ ≤ (p : ℝ) ^ x.n₁ := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ hp1 x.lt.le
      have ha : (0 : ℝ) ≤ ((x.a₂ : ℕ) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hpow ha, hl.1, hl.2]
  rw [explicitGenTrunc, ite_eq_right hγ, e2, e3, explicitGenOf, Finset.sum_empty, Finset.sum_empty,
    sub_zero, sub_zero]

/-- For `2 * v ≤ p ^ s * a`, the truncated element of value `p ^ s * a` is the linear term
`C (p ^ s * a) * D hN a s` ([Abrashkin 2010, Prop. 4.3 (b)][Abrashkin2010]). -/
theorem explicitGenTrunc_pow_mul_of_two_mul_le {v : ℝ} {a : PrimeToPNat p} {s : ℕ}
    (h : 2 * v ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ)) :
    explicitGenTrunc hN v ((p : ℚ) ^ s * ((a : ℕ) : ℚ)) =
      C ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) * D hN a s := by
  have hγ : (p : ℚ) ^ s * ((a : ℕ) : ℚ) ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) (Nat.cast_ne_zero.2 a.coe_pos.ne')
  rw [explicitGenTrunc_eq_sum_of_two_mul_le hN hγ (by push_cast; exact h), FTerm1.fiber_pow_mul,
    Finset.sum_singleton, fTerm1]

/-- For `2 * v ≤ γ` and `γ` not a natural number, the truncated element `explicitGenTrunc hN v γ`
vanishes. The paper states only the case of a natural number `γ`
([Abrashkin 2010, Prop. 4.3 (b)][Abrashkin2010]). -/
theorem explicitGenTrunc_eq_zero_of_not_nat {v : ℝ} {γ : ℚ} (h : 2 * v ≤ γ)
    (hγ : γ ∉ Set.range (Nat.cast : ℕ → ℚ)) : explicitGenTrunc hN v γ = 0 := by
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ ⟨0, by rw [h0, Nat.cast_zero]⟩
  rw [explicitGenTrunc_eq_sum_of_two_mul_le hN hγ0 h, FTerm1.fiber_eq_empty_of_not_nat hγ,
    Finset.sum_empty]

end Ideal

/-! ## Ideals stable under the Frobenius -/

section SigmaSpan

variable {ι R : Type*} [CommRing R] [CharP R p]

/-- The least two-sided ideal of the word series over `𝕎 R` stable under the coefficientwise
Frobenius `coeffFrobenius ι R` and containing `S`: the paper's ideal generated by `S` as a σ-ideal
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
def sigmaSpan (S : Set (WordSeries ι (𝕎 R))) : Ideal (WordSeries ι (𝕎 R)) :=
  sInf {𝔑 | 𝔑.IsTwoSided ∧ (∀ g ∈ 𝔑, coeffFrobenius ι R g ∈ 𝔑) ∧ S ⊆ 𝔑}

/-- `sigmaSpan S` contains `S`. -/
theorem subset_sigmaSpan (S : Set (WordSeries ι (𝕎 R))) : S ⊆ sigmaSpan S := fun _ hg ↦
  Submodule.mem_sInf.2 fun _ h ↦ h.2.2 hg

/-- `sigmaSpan S` is two-sided. -/
instance instIsTwoSidedSigmaSpan (S : Set (WordSeries ι (𝕎 R))) : (sigmaSpan S).IsTwoSided where
  mul_mem_of_left b ha := Submodule.mem_sInf.2 fun 𝔑 h ↦
    haveI := h.1
    Ideal.mul_mem_right b 𝔑 (Submodule.mem_sInf.1 ha 𝔑 h)

/-- `sigmaSpan S` is stable under the coefficientwise Frobenius. -/
theorem coeffFrobenius_mem_sigmaSpan {S : Set (WordSeries ι (𝕎 R))} {g : WordSeries ι (𝕎 R)}
    (hg : g ∈ sigmaSpan S) : coeffFrobenius ι R g ∈ sigmaSpan S :=
  Submodule.mem_sInf.2 fun 𝔑 h ↦ h.2.1 g (Submodule.mem_sInf.1 hg 𝔑 h)

/-- `sigmaSpan S` lies in every two-sided ideal stable under the coefficientwise Frobenius and
containing `S`. -/
theorem sigmaSpan_le {S : Set (WordSeries ι (𝕎 R))} {𝔑 : Ideal (WordSeries ι (𝕎 R))}
    [𝔑.IsTwoSided] (hσ : ∀ g ∈ 𝔑, coeffFrobenius ι R g ∈ 𝔑) (hS : S ⊆ 𝔑) : sigmaSpan S ≤ 𝔑 :=
  sInf_le ⟨inferInstance, hσ, hS⟩

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-- `sigmaSpan S` is the extension of scalars of its intersection with the series over `ℤ_[p]`, by
the descent `LocalFieldReconstruction.extendIdeal_comap_extendCoeff`. This is the equivalence of the
two descriptions of A(v) ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem extendIdeal_comap_sigmaSpan (S : Set (WordSeries ι (𝕎 k))) :
    extendIdeal hN ((sigmaSpan S).comap (extendCoeff ι (𝕎 k))) = sigmaSpan S :=
  extendIdeal_comap_extendCoeff hN _ fun _ ↦ coeffFrobenius_mem_sigmaSpan

/-- The extension of scalars of the intersection of `sigmaSpan S` with the series over `ℤ_[p]`
contains `S`. -/
theorem subset_extendIdeal_comap_sigmaSpan (S : Set (WordSeries ι (𝕎 k))) :
    S ⊆ extendIdeal hN ((sigmaSpan S).comap (extendCoeff ι (𝕎 k))) := by
  rw [extendIdeal_comap_sigmaSpan]
  exact subset_sigmaSpan S

/-- The intersection of `sigmaSpan S` with the series over `ℤ_[p]` is the least two-sided ideal
whose extension of scalars contains `S`. -/
theorem comap_sigmaSpan_le_iff {S : Set (WordSeries ι (𝕎 k))} {𝔞 : Ideal (WordSeries ι ℤ_[p])}
    [𝔞.IsTwoSided] :
    (sigmaSpan S).comap (extendCoeff ι (𝕎 k)) ≤ 𝔞 ↔ S ⊆ extendIdeal hN 𝔞 :=
  ⟨fun h ↦ (subset_extendIdeal_comap_sigmaSpan hN S).trans (extendIdeal_mono hN h), fun h ↦
    (Ideal.comap_mono (sigmaSpan_le (fun _ ↦ coeffFrobenius_mem_extendIdeal hN) h)).trans
      (comap_extendCoeff_extendIdeal hN 𝔞).le⟩

end SigmaSpan

end LocalFieldReconstruction
