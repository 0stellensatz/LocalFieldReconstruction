module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Magnus.DGenerators

/-!
# Abrashkin's elements `explicitGen hN γ`

Let `p` be a prime and `k` a finite field with `p ^ N0` elements, `hN : Nat.card k = p ^ N0`. For a
rational number `γ`, Abrashkin's element `explicitGen hN γ`, the paper's $F_\gamma$, of the
extension of scalars `WordSeries (MagnusLetter p N0) (𝕎 k)` of his algebra A is the generator
`X MagnusLetter.zero` if `γ = 0`, and otherwise the sum of the linear term, `D hN a s` times
`p ^ s * a`, for `γ = p ^ s * a`, minus the quadratic terms, `D hN a₁ n * D hN a₂ n` times
`p ^ n * a₁`, for `γ = p ^ n * (a₁ + a₂)`, minus the commutator terms,
`D hN a₁ n₁ * D hN a₂ n₂ - D hN a₂ n₂ * D hN a₁ n₁` times `p ^ n₁ * a₁`, for `n₂ < n₁` and
`γ = p ^ n₁ * a₁ + p ^ n₂ * a₂` ([Abrashkin 2010, §4.2][Abrashkin2010]). The terms are indexed by
the structures `FTerm1 p`, `FTerm2 p` and `FTerm3 p`, whose values `FTerm1.value` and so on are the
rational numbers `γ` they contribute to. The file also defines the variants `explicitGenCut hN N γ`,
the paper's $F'_\gamma$, and `explicitGenTrunc hN v γ`, the paper's $\tilde F_\gamma (v)$, and the
sums `explicitGenLevel hN C M γ` of the terms of level `(C, M)`.

Each fibre of the values is finite, so that every `explicitGen hN γ` is a finite sum, with no
convergence to check. The values are at least `1`, and they accumulate only from above: below a
given `v`, the values of the terms of level `(C, M)` stay below `v - δ` for some `δ > 0`.

## Main definitions

* `LocalFieldReconstruction.FTerm1`, `LocalFieldReconstruction.FTerm2`,
  `LocalFieldReconstruction.FTerm3`: the indices of the three kinds of terms, with their values and
  levels.
* `LocalFieldReconstruction.fTerm1 hN x`, `LocalFieldReconstruction.fTerm2 hN x`,
  `LocalFieldReconstruction.fTerm3 hN x`: the terms.
* `LocalFieldReconstruction.explicitGen hN γ`: Abrashkin's elements.
* `LocalFieldReconstruction.explicitGenCut hN N γ`,
  `LocalFieldReconstruction.explicitGenTrunc hN v γ`: their variants with fewer terms.
* `LocalFieldReconstruction.explicitGenLevel hN C M γ`,
  `LocalFieldReconstruction.explicitGenCutLevel hN C M N γ`: their terms of level `(C, M)`.

## Main statements

* `LocalFieldReconstruction.finite_value1_eq`, `LocalFieldReconstruction.finite_value2_eq`,
  `LocalFieldReconstruction.finite_value3_eq`: the fibres of the values are finite.
* `LocalFieldReconstruction.explicitGen_eq_zero_of_lt_one`: `explicitGen hN γ = 0` for `0 < γ` and
  `γ < 1`.
* `LocalFieldReconstruction.explicitGen_eq_of_not_nat`: for `γ` not a natural number, only the
  commutator terms occur.
* `LocalFieldReconstruction.explicitGen_sub_mem_filtration_two`: modulo `filtration 2`,
  `explicitGen hN γ` is the linear term `fTerm1 hN ⟨a, s⟩` for `γ = p ^ s * a`.
* `LocalFieldReconstruction.explicitGen_sub_explicitGenLevel_mem_levelIdeal`,
  `LocalFieldReconstruction.explicitGenCut_sub_explicitGenCutLevel_mem_levelIdeal`: modulo the level
  ideal of level `(C, M)`, only the terms of that level remain.
* `LocalFieldReconstruction.exists_pos_forall_pow_mul_lt`,
  `LocalFieldReconstruction.exists_pos_forall_pow_mul_add_lt`,
  `LocalFieldReconstruction.exists_pos_forall_value_of_isLevel`: the values accumulate only from
  above.
* `LocalFieldReconstruction.explicitGenLevel_eq_zero_of_lt`: at level `(C, M + 1)`, nothing has
  value above `2 * p ^ M * C`.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* The elements live in the extension of scalars `WordSeries (MagnusLetter p N0) (𝕎 k)`, in the
  letters of A, and are built from the generators `D hN a n` of `EqualChar/Magnus/DGenerators.lean`.
  The index of a generator is read in `ZMod N0`: the exponent `s`, `n` or `n₁ : ℕ` and the exponent
  `n₂ : ℤ` are cast to it.
* The exponent `n₂` of the commutator terms ranges over all integers below `n₁`, negative ones
  included, as in the paper. This is why the values accumulate: as `n₂` goes to minus infinity, the
  values of the commutator terms decrease to `p ^ n₁ * a₁`.
* The case `γ = 0` is special: `explicitGen hN 0` is the generator `X MagnusLetter.zero`, and not
  the (empty) sum of terms of value `0`.
* Every sum is a `Finset` sum, over the fibres `FTerm1.fiber p γ` and so on, filtered for the
  variants. `explicitGenOf hN s₁ s₂ s₃` is the signed sum of the terms over three given finite sets.
* A term of level `(C, M)` has all its indices `a` at most `C` and its exponent `s`, `n` or `n₁`
  below `M`; the other terms lie in the level ideal
  `levelIdeal (levelLetters C) (WittVector.wittKer p k M) n`, as `D hN a m` does for `C < a` and
  `p ^ M` does for its coefficients. The exponent `n₂` is not bounded at a level.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open Filter Topology
open TauCeti (WordSeries)
open TauCeti.WordSeries

/-! ## The indices of the terms -/

/-- The index of a linear term of Abrashkin's elements, the generator `D` of index `a` and `s` times
`p ^ s * a`, for `a` in Z(p) and `s : ℕ` ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
@[ext]
structure FTerm1 (p : ℕ) where
  /-- The index `a` of the generator. -/
  a : PrimeToPNat p
  /-- The exponent of `p`, also the index `n` of the generator. -/
  s : ℕ

/-- The index of a quadratic term of Abrashkin's elements, the product of the generators `D` of
index `a₁` and `n` and of index `a₂` and `n` times `p ^ n * a₁`, for `a₁`, `a₂` in Z(p) and `n : ℕ`
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
@[ext]
structure FTerm2 (p : ℕ) where
  /-- The index of the first generator. -/
  a₁ : PrimeToPNat p
  /-- The index of the second generator. -/
  a₂ : PrimeToPNat p
  /-- The exponent of `p`, also the index `n` of both generators. -/
  n : ℕ

/-- The index of a commutator term of Abrashkin's elements, the commutator of the generators `D` of
index `a₁` and `n₁` and of index `a₂` and `n₂` times `p ^ n₁ * a₁`, for `a₁`, `a₂` in Z(p), `n₁ : ℕ`
and an integer `n₂ < n₁`, possibly negative ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
@[ext]
structure FTerm3 (p : ℕ) where
  /-- The index of the first generator. -/
  a₁ : PrimeToPNat p
  /-- The index of the second generator. -/
  a₂ : PrimeToPNat p
  /-- The exponent of `p`, also the index `n` of the first generator. -/
  n₁ : ℕ
  /-- The index `n` of the second generator. -/
  n₂ : ℤ
  /-- The second index is below the first. -/
  lt : n₂ < n₁

namespace FTerm1

variable {p : ℕ}

/-- The value `(p : ℚ) ^ x.s * x.a` of the linear term `x`. -/
def value (x : FTerm1 p) : ℚ :=
  (p : ℚ) ^ x.s * ((x.a : ℕ) : ℚ)

/-- The linear term `x` is of level `(C, M)` if `x.a ≤ C` and `x.s < M`. -/
def IsLevel (C M : ℕ) (x : FTerm1 p) : Prop :=
  (x.a : ℕ) ≤ C ∧ x.s < M

instance (C M : ℕ) : DecidablePred (IsLevel (p := p) C M) :=
  fun x ↦ inferInstanceAs (Decidable ((x.a : ℕ) ≤ C ∧ x.s < M))

end FTerm1

namespace FTerm2

variable {p : ℕ}

/-- The value `(p : ℚ) ^ x.n * (x.a₁ + x.a₂)` of the quadratic term `x`. -/
def value (x : FTerm2 p) : ℚ :=
  (p : ℚ) ^ x.n * (((x.a₁ : ℕ) : ℚ) + ((x.a₂ : ℕ) : ℚ))

/-- The quadratic term `x` is of level `(C, M)` if `x.a₁ ≤ C`, `x.a₂ ≤ C` and `x.n < M`. -/
def IsLevel (C M : ℕ) (x : FTerm2 p) : Prop :=
  (x.a₁ : ℕ) ≤ C ∧ (x.a₂ : ℕ) ≤ C ∧ x.n < M

instance (C M : ℕ) : DecidablePred (IsLevel (p := p) C M) :=
  fun x ↦ inferInstanceAs (Decidable ((x.a₁ : ℕ) ≤ C ∧ (x.a₂ : ℕ) ≤ C ∧ x.n < M))

end FTerm2

namespace FTerm3

variable {p : ℕ}

/-- The value `(p : ℚ) ^ x.n₁ * x.a₁ + (p : ℚ) ^ x.n₂ * x.a₂` of the commutator term `x`. -/
def value (x : FTerm3 p) : ℚ :=
  (p : ℚ) ^ x.n₁ * ((x.a₁ : ℕ) : ℚ) + (p : ℚ) ^ x.n₂ * ((x.a₂ : ℕ) : ℚ)

/-- The commutator term `x` is of level `(C, M)` if `x.a₁ ≤ C`, `x.a₂ ≤ C` and `x.n₁ < M`; the
exponent `x.n₂` is not bounded. -/
def IsLevel (C M : ℕ) (x : FTerm3 p) : Prop :=
  (x.a₁ : ℕ) ≤ C ∧ (x.a₂ : ℕ) ≤ C ∧ x.n₁ < M

instance (C M : ℕ) : DecidablePred (IsLevel (p := p) C M) :=
  fun x ↦ inferInstanceAs (Decidable ((x.a₁ : ℕ) ≤ C ∧ (x.a₂ : ℕ) ≤ C ∧ x.n₁ < M))

end FTerm3

/-! ## Finiteness of the fibres of the values -/

section Finite

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `p`-adic valuation of `(p : ℚ) ^ n * a`, for `a` in Z(p), is `n`. -/
private theorem padicValRat_zpow_mul (n : ℤ) (a : PrimeToPNat p) :
    padicValRat p ((p : ℚ) ^ n * ((a : ℕ) : ℚ)) = n := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ha0 : ((a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast a.coe_pos.ne'
  rw [padicValRat.mul (zpow_ne_zero _ hp0) ha0, padicValRat.zpow, padicValRat.self hp.out.one_lt,
    padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd a.not_dvd]
  simp

variable (p) in
/-- The map sending a pair `x` in `ℤ × PrimeToPNat p` to `(p : ℚ) ^ x.1 * ((x.2 : ℕ) : ℚ)` is
injective: `x.1` is the `p`-adic valuation. -/
theorem zpow_mul_injective :
    Function.Injective fun x : ℤ × PrimeToPNat p ↦ (p : ℚ) ^ x.1 * ((x.2 : ℕ) : ℚ) := by
  rintro ⟨n, a⟩ ⟨m, b⟩ h
  dsimp only at h
  have hnm : n = m := by rw [← padicValRat_zpow_mul n a, h, padicValRat_zpow_mul]
  subst hnm
  have hp0 : (p : ℚ) ^ n ≠ 0 := zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  exact Prod.ext rfl (PrimeToPNat.coe_injective (by exact_mod_cast mul_left_cancel₀ hp0 h))

/-- If `p ^ n * a ≤ γ`, then `n` and `a` are at most `⌈γ⌉₊`. -/
private theorem le_ceil_of_pow_mul_le {n : ℕ} {a : PrimeToPNat p} {γ : ℚ}
    (h : (p : ℚ) ^ n * ((a : ℕ) : ℚ) ≤ γ) : n ≤ ⌈γ⌉₊ ∧ (a : ℕ) ≤ ⌈γ⌉₊ := by
  have ha : (1 : ℚ) ≤ ((a : ℕ) : ℚ) := by exact_mod_cast a.coe_pos
  have hpn : (n : ℚ) < (p : ℚ) ^ n := by exact_mod_cast Nat.lt_pow_self hp.out.one_lt
  have hp1 : (1 : ℚ) ≤ (p : ℚ) ^ n := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
  have h1 : (p : ℚ) ^ n ≤ (p : ℚ) ^ n * ((a : ℕ) : ℚ) := le_mul_of_one_le_right (by positivity) ha
  have h2 : ((a : ℕ) : ℚ) ≤ (p : ℚ) ^ n * ((a : ℕ) : ℚ) := le_mul_of_one_le_left (by positivity) hp1
  have hc := Nat.le_ceil γ
  exact ⟨by exact_mod_cast (by linarith : (n : ℚ) ≤ ⌈γ⌉₊),
    by exact_mod_cast (by linarith : ((a : ℕ) : ℚ) ≤ ⌈γ⌉₊)⟩

/-- A linear term is determined by its value: `p ^ s * a` determines `s` and `a`. -/
theorem FTerm1.value_injective : Function.Injective (FTerm1.value (p := p)) := by
  intro x y hxy
  have h : ((x.a : ℕ) * p ^ x.s : ℕ) = ((y.a : ℕ) * p ^ y.s : ℕ) := by
    have : (((x.a : ℕ) * p ^ x.s : ℕ) : ℚ) = (((y.a : ℕ) * p ^ y.s : ℕ) : ℚ) := by
      push_cast
      rw [mul_comm, mul_comm ((y.a : ℕ) : ℚ)]
      exact hxy
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := PrimeToPNat.eq_of_mul_pow_eq h
  exact FTerm1.ext h1 h2

variable (p) in
/-- At most one linear term has a given value `γ`: `γ = p ^ s * a` determines `s` and `a`
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem finite_value1_eq (γ : ℚ) : {x : FTerm1 p | x.value = γ}.Finite :=
  Set.Subsingleton.finite fun x hx y hy ↦
    FTerm1.value_injective ((hx : x.value = γ).trans (hy : y.value = γ).symm)

variable (p) in
/-- Only finitely many quadratic terms have a given value `γ`: `p ^ n * (a₁ + a₂) = γ` bounds `n`,
`a₁` and `a₂` ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem finite_value2_eq (γ : ℚ) : {x : FTerm2 p | x.value = γ}.Finite := by
  set B := ⌈γ⌉₊
  have hfin : {x : FTerm2 p | (x.a₁ : ℕ) ≤ B ∧ (x.a₂ : ℕ) ≤ B ∧ x.n ≤ B}.Finite := by
    have := (PrimeToPNat.finite_setOf_le p B).prod
      ((PrimeToPNat.finite_setOf_le p B).prod (Set.finite_le_nat B))
    refine (this.preimage (f := fun x : FTerm2 p ↦ (x.a₁, x.a₂, x.n)) ?_).subset ?_
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact FTerm2.ext h.1 h.2.1 h.2.2
    · intro x hx
      exact ⟨hx.1, hx.2.1, hx.2.2⟩
  refine hfin.subset fun x hx ↦ ?_
  have hx : x.value = γ := hx
  have ha₁ : (0 : ℚ) ≤ ((x.a₁ : ℕ) : ℚ) := by positivity
  have ha₂ : (0 : ℚ) ≤ ((x.a₂ : ℕ) : ℚ) := by positivity
  have hpn : (0 : ℚ) ≤ (p : ℚ) ^ x.n := by positivity
  rw [FTerm2.value, mul_add] at hx
  have h1 := le_ceil_of_pow_mul_le (n := x.n) (a := x.a₁) (γ := γ) (by nlinarith)
  have h2 := le_ceil_of_pow_mul_le (n := x.n) (a := x.a₂) (γ := γ) (by nlinarith)
  exact ⟨h1.2, h2.2, h1.1⟩

/-- The value of the commutator term `x` exceeds `(p : ℚ) ^ x.n₁ * x.a₁`. -/
private theorem FTerm3.lt_value (x : FTerm3 p) :
    (p : ℚ) ^ x.n₁ * ((x.a₁ : ℕ) : ℚ) < x.value := by
  have : (0 : ℚ) < (p : ℚ) ^ x.n₂ * ((x.a₂ : ℕ) : ℚ) :=
    mul_pos (zpow_pos (by exact_mod_cast hp.out.pos) _) (by exact_mod_cast x.a₂.coe_pos)
  rw [FTerm3.value]
  linarith

variable (p) in
/-- Only finitely many commutator terms have a given value `γ`: `p ^ n₁ * a₁ < γ` leaves finitely
many `(n₁, a₁)`, and then `p ^ n₂ * a₂ = γ - p ^ n₁ * a₁` determines `n₂` and `a₂`. This makes every
`explicitGen` a finite sum ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem finite_value3_eq (γ : ℚ) : {x : FTerm3 p | x.value = γ}.Finite := by
  set B := ⌈γ⌉₊
  refine Set.Finite.of_finite_image (f := fun x : FTerm3 p ↦ (x.a₁, x.n₁)) ?_ ?_
  · refine ((PrimeToPNat.finite_setOf_le p B).prod (Set.finite_le_nat B)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx : x.value = γ := hx
    have := le_ceil_of_pow_mul_le (n := x.n₁) (a := x.a₁) (γ := γ) (hx ▸ x.lt_value.le)
    exact ⟨this.2, this.1⟩
  · intro x hx y hy h
    have hx : x.value = γ := hx
    have hy : y.value = γ := hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : (p : ℚ) ^ x.n₂ * ((x.a₂ : ℕ) : ℚ) = (p : ℚ) ^ y.n₂ * ((y.a₂ : ℕ) : ℚ) := by
      rw [FTerm3.value, h1, h2] at hx
      rw [FTerm3.value] at hy
      linarith
    have := @zpow_mul_injective p _ (x.n₂, x.a₂) (y.n₂, y.a₂) h3
    simp only [Prod.mk.injEq] at this
    exact FTerm3.ext h1 this.2 h2 this.1

/-- The linear terms of value `γ`, as a finite set. -/
def FTerm1.fiber (p : ℕ) [Fact p.Prime] (γ : ℚ) : Finset (FTerm1 p) :=
  (finite_value1_eq p γ).toFinset

/-- The quadratic terms of value `γ`, as a finite set. -/
def FTerm2.fiber (p : ℕ) [Fact p.Prime] (γ : ℚ) : Finset (FTerm2 p) :=
  (finite_value2_eq p γ).toFinset

/-- The commutator terms of value `γ`, as a finite set. -/
def FTerm3.fiber (p : ℕ) [Fact p.Prime] (γ : ℚ) : Finset (FTerm3 p) :=
  (finite_value3_eq p γ).toFinset

/-- `FTerm1.fiber p γ` consists of the linear terms of value `γ`. -/
@[simp]
theorem FTerm1.mem_fiber {γ : ℚ} {x : FTerm1 p} : x ∈ FTerm1.fiber p γ ↔ x.value = γ :=
  Set.Finite.mem_toFinset _

/-- `FTerm2.fiber p γ` consists of the quadratic terms of value `γ`. -/
@[simp]
theorem FTerm2.mem_fiber {γ : ℚ} {x : FTerm2 p} : x ∈ FTerm2.fiber p γ ↔ x.value = γ :=
  Set.Finite.mem_toFinset _

/-- `FTerm3.fiber p γ` consists of the commutator terms of value `γ`. -/
@[simp]
theorem FTerm3.mem_fiber {γ : ℚ} {x : FTerm3 p} : x ∈ FTerm3.fiber p γ ↔ x.value = γ :=
  Set.Finite.mem_toFinset _

/-- The only linear term of value `(p : ℚ) ^ s * ((a : ℕ) : ℚ)` is the one with parameters `a` and
`s`. -/
theorem FTerm1.fiber_pow_mul (a : PrimeToPNat p) (s : ℕ) :
    FTerm1.fiber p ((p : ℚ) ^ s * ((a : ℕ) : ℚ)) = {⟨a, s⟩} := by
  ext x
  rw [FTerm1.mem_fiber, Finset.mem_singleton]
  exact ⟨fun h ↦ FTerm1.value_injective h, fun h ↦ h ▸ rfl⟩

/-! ## The values are at least one -/

/-- The value of a linear term is at least `1`. -/
theorem FTerm1.one_le_value (x : FTerm1 p) : 1 ≤ x.value :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le))
    (by exact_mod_cast x.a.coe_pos)

/-- The value of a quadratic term is at least `1`. -/
theorem FTerm2.one_le_value (x : FTerm2 p) : 1 ≤ x.value := by
  have h1 : (1 : ℚ) ≤ (p : ℚ) ^ x.n := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
  have h2 : (1 : ℚ) ≤ ((x.a₁ : ℕ) : ℚ) := by exact_mod_cast x.a₁.coe_pos
  have h3 : (0 : ℚ) ≤ ((x.a₂ : ℕ) : ℚ) := by positivity
  rw [FTerm2.value]
  nlinarith

/-- The value of a commutator term is at least `1`. -/
theorem FTerm3.one_le_value (x : FTerm3 p) : 1 ≤ x.value := by
  have h1 : (1 : ℚ) ≤ (p : ℚ) ^ x.n₁ := one_le_pow₀ (by exact_mod_cast hp.out.one_lt.le)
  have h2 : (1 : ℚ) ≤ ((x.a₁ : ℕ) : ℚ) := by exact_mod_cast x.a₁.coe_pos
  have := x.lt_value
  nlinarith

/-- No linear term has a value below `1`. -/
theorem FTerm1.fiber_eq_empty_of_lt_one {γ : ℚ} (h : γ < 1) : FTerm1.fiber p γ = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx ↦
    (FTerm1.mem_fiber.1 hx ▸ x.one_le_value).not_gt h

/-- No quadratic term has a value below `1`. -/
theorem FTerm2.fiber_eq_empty_of_lt_one {γ : ℚ} (h : γ < 1) : FTerm2.fiber p γ = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx ↦
    (FTerm2.mem_fiber.1 hx ▸ x.one_le_value).not_gt h

/-- No commutator term has a value below `1`. -/
theorem FTerm3.fiber_eq_empty_of_lt_one {γ : ℚ} (h : γ < 1) : FTerm3.fiber p γ = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx ↦
    (FTerm3.mem_fiber.1 hx ▸ x.one_le_value).not_gt h

/-- No linear term has a value outside the natural numbers. -/
theorem FTerm1.fiber_eq_empty_of_not_nat {γ : ℚ} (h : γ ∉ Set.range (Nat.cast : ℕ → ℚ)) :
    FTerm1.fiber p γ = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx ↦ h ⟨p ^ x.s * x.a, by
    rw [← FTerm1.mem_fiber.1 hx, FTerm1.value]
    push_cast
    rfl⟩

/-- No quadratic term has a value outside the natural numbers. -/
theorem FTerm2.fiber_eq_empty_of_not_nat {γ : ℚ} (h : γ ∉ Set.range (Nat.cast : ℕ → ℚ)) :
    FTerm2.fiber p γ = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx ↦ h ⟨p ^ x.n * (x.a₁ + x.a₂), by
    rw [← FTerm2.mem_fiber.1 hx, FTerm2.value]
    push_cast
    rfl⟩

end Finite

/-! ## The values accumulate only from above -/

section Arithmetic

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `t < v`, then `t ≤ v - δ` for every small enough `δ > 0`. -/
private theorem eventually_le_sub {t v : ℝ} (h : t < v) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), t ≤ v - δ :=
  ((eventually_lt_nhds (sub_pos.2 h)).filter_mono nhdsWithin_le_nhds).mono fun δ hδ ↦ by linarith

/-- If the elements of `T` are below `v`, and only finitely many of them are at least some `u < v`,
then they are at most `v - δ` for every small enough `δ > 0`. -/
private theorem eventually_forall_le_sub {T : Set ℝ} {u v : ℝ} (huv : u < v)
    (hT : ∀ t ∈ T, t < v) (hfin : {t ∈ T | u ≤ t}.Finite) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ T, t ≤ v - δ := by
  filter_upwards [eventually_le_sub huv,
    hfin.eventually_all.2 fun t ht ↦ eventually_le_sub (hT t ht.1)] with δ hu hF t ht
  by_cases htu : u ≤ t
  · exact hF t ⟨ht, htu⟩
  · linarith [not_le.1 htu]

/-- Only finitely many integers `s` have `x ≤ p ^ s` and `p ^ s < y`, for `0 < x`. -/
private theorem finite_setOf_le_zpow_lt {x : ℝ} (hx : 0 < x) (y : ℝ) :
    {s : ℤ | x ≤ (p : ℝ) ^ s ∧ (p : ℝ) ^ s < y}.Finite := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨L, hL, -⟩ := exists_mem_Ico_zpow hx hp1
  obtain ⟨U, -, hU⟩ := exists_mem_Ico_zpow (lt_max_of_lt_left hx : 0 < max x y) hp1
  refine (Set.finite_Icc L U).subset fun s hs ↦ ⟨?_, ?_⟩
  · exact (zpow_le_zpow_iff_right₀ hp1).1 (hL.trans hs.1)
  · exact Int.lt_add_one_iff.1
      ((zpow_lt_zpow_iff_right₀ hp1).1 ((hs.2.trans_le (le_max_right x y)).trans hU))

variable (p) in
/-- The eventual form of `exists_pos_forall_pow_mul_lt`. -/
private theorem eventually_forall_pow_mul_lt (C : ℕ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a : ℕ, 1 ≤ a → a ≤ C → ∀ s : ℤ,
      (p : ℝ) ^ s * a < v → (p : ℝ) ^ s * a ≤ v - δ := by
  have h : ∀ a ∈ Finset.Icc 1 C, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s : ℤ,
      (p : ℝ) ^ s * a < v → (p : ℝ) ^ s * a ≤ v - δ := by
    intro a ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.1 ha).1
    set T := (fun s : ℤ ↦ (p : ℝ) ^ s * a) '' {s | (p : ℝ) ^ s * a < v}
    have hT : ∀ t ∈ T, t < v := by
      rintro _ ⟨s, hs, rfl⟩
      exact hs
    have hfin : {t ∈ T | v / 2 ≤ t}.Finite := by
      refine ((finite_setOf_le_zpow_lt (p := p) (x := v / (2 * a)) (div_pos hv (by linarith))
        v).image fun s : ℤ ↦ (p : ℝ) ^ s * a).subset ?_
      rintro _ ⟨⟨s, hs, rfl⟩, ht⟩
      have hs : (p : ℝ) ^ s * a < v := hs
      dsimp only at ht
      have hps := zpow_pos (by exact_mod_cast hp.out.pos : (0 : ℝ) < p) s
      refine ⟨s, ⟨?_, ?_⟩, rfl⟩
      · rw [div_le_iff₀ (by linarith)]
        linarith
      · nlinarith [mul_le_mul_of_nonneg_left ha1 hps.le]
    exact (eventually_forall_le_sub (half_lt_self hv) hT hfin).mono fun δ hδ s hs ↦
      hδ _ ⟨s, hs, rfl⟩
  filter_upwards [(Filter.eventually_all_finset _).2 h] with δ hδ a ha1 haC s hs
  exact hδ a (Finset.mem_Icc.2 ⟨ha1, haC⟩) s hs

variable (p) in
/-- For `0 < v`, there is `δ > 0` such that every `(p : ℝ) ^ s * a < v`, with `s : ℤ`, `1 ≤ a` and
`a ≤ C`, is at most `v - δ`: the paper's δ₁, which exists since for each `a` there is a largest `s`
with `(p : ℝ) ^ s * a < v` ([Abrashkin 2010, §4.3.4][Abrashkin2010]). -/
theorem exists_pos_forall_pow_mul_lt (C : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ δ > 0, ∀ a : ℕ, 1 ≤ a → a ≤ C → ∀ s : ℤ,
      (p : ℝ) ^ s * a < v → (p : ℝ) ^ s * a ≤ v - δ := by
  obtain ⟨δ, h, hδ⟩ := ((eventually_forall_pow_mul_lt p C hv).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, h⟩

variable (p) in
/-- The eventual form of `exists_pos_forall_pow_mul_add_lt`. -/
private theorem eventually_forall_pow_mul_add_lt (C : ℕ) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → a₁ ≤ C → 1 ≤ a₂ → a₂ ≤ C → ∀ s₁ s₂ : ℤ,
      (p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂ < v →
        (p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂ ≤ v - δ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  -- the pairs `(a, s)` with `v / 4 ≤ p ^ s * a < v` are finitely many
  set S : Set (ℕ × ℤ) :=
    {x | 1 ≤ x.1 ∧ x.1 ≤ C ∧ v / 4 ≤ (p : ℝ) ^ x.2 * x.1 ∧ (p : ℝ) ^ x.2 * x.1 < v}
  have hS : S.Finite := by
    refine ((Set.finite_Icc 1 C).prod (finite_setOf_le_zpow_lt (p := p)
      (x := v / (4 * (C + 1))) (by positivity) v)).subset ?_
    rintro ⟨a, s⟩ ⟨h1, h2, h3, h4⟩
    have hps := zpow_pos hp0 s
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have haC : (a : ℝ) ≤ C := by exact_mod_cast h2
    refine ⟨⟨h1, h2⟩, ?_, by nlinarith [mul_le_mul_of_nonneg_left ha1 hps.le]⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left haC hps.le]
  -- for each such pair, the sums `p ^ s * a + p ^ s₂ * a₂` below `v` stay below `v - δ`
  have hK : ∀ x ∈ S, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a₂ : ℕ, 1 ≤ a₂ → a₂ ≤ C → ∀ s₂ : ℤ,
      (p : ℝ) ^ x.2 * x.1 + (p : ℝ) ^ s₂ * a₂ < v →
        (p : ℝ) ^ x.2 * x.1 + (p : ℝ) ^ s₂ * a₂ ≤ v - δ := by
    intro x hx
    filter_upwards [eventually_forall_pow_mul_lt p C (sub_pos.2 hx.2.2.2)] with δ hδ a₂ h1 h2 s₂ hs
    have := hδ a₂ h1 h2 s₂ (by linarith)
    linarith
  filter_upwards [hS.eventually_all.2 hK, eventually_le_sub (half_lt_self hv)] with
    δ hδ hδ2 a₁ a₂ h1 h2 h3 h4 s₁ s₂ hs
  have ha1 : (1 : ℝ) ≤ a₁ := by exact_mod_cast h1
  have ha2 : (1 : ℝ) ≤ a₂ := by exact_mod_cast h3
  have q1 : 0 < (p : ℝ) ^ s₁ * a₁ := mul_pos (zpow_pos hp0 s₁) (by linarith)
  have q2 : 0 < (p : ℝ) ^ s₂ * a₂ := mul_pos (zpow_pos hp0 s₂) (by linarith)
  -- otherwise both summands are below `v / 4`
  by_cases hc1 : v / 4 ≤ (p : ℝ) ^ s₁ * a₁
  · exact hδ (a₁, s₁) ⟨h1, h2, hc1, by linarith⟩ a₂ h3 h4 s₂ hs
  by_cases hc2 : v / 4 ≤ (p : ℝ) ^ s₂ * a₂
  · have := hδ (a₂, s₂) ⟨h3, h4, hc2, by linarith⟩ a₁ h1 h2 s₁ (by linarith)
    linarith
  · linarith [not_le.1 hc1, not_le.1 hc2]

variable (p) in
/-- For `0 < v`, there is `δ > 0` such that every `(p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂ < v`, with
integers `s₁`, `s₂` and with `a₁`, `a₂` between `1` and `C`, is at most `v - δ`: the paper's δ₂. As
`s₂` goes to minus infinity, these values decrease to `(p : ℝ) ^ s₁ * a₁`, so that they accumulate
only from above ([Abrashkin 2010, §4.3.4][Abrashkin2010]). -/
theorem exists_pos_forall_pow_mul_add_lt (C : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ δ > 0, ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → a₁ ≤ C → 1 ≤ a₂ → a₂ ≤ C → ∀ s₁ s₂ : ℤ,
      (p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂ < v →
        (p : ℝ) ^ s₁ * a₁ + (p : ℝ) ^ s₂ * a₂ ≤ v - δ := by
  obtain ⟨δ, h, hδ⟩ := ((eventually_forall_pow_mul_add_lt p C hv).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, h⟩

omit hp in
/-- The value of a linear term, as a real number. -/
private theorem FTerm1.cast_value (x : FTerm1 p) :
    (x.value : ℝ) = (p : ℝ) ^ (x.s : ℤ) * ((x.a : ℕ) : ℝ) := by
  simp [FTerm1.value]

omit hp in
/-- The value of a quadratic term, as a real number. -/
private theorem FTerm2.cast_value (x : FTerm2 p) :
    (x.value : ℝ) =
      (p : ℝ) ^ (x.n : ℤ) * ((x.a₁ : ℕ) : ℝ) + (p : ℝ) ^ (x.n : ℤ) * ((x.a₂ : ℕ) : ℝ) := by
  simp [FTerm2.value, mul_add]

omit hp in
/-- The value of a commutator term, as a real number. -/
private theorem FTerm3.cast_value (x : FTerm3 p) :
    (x.value : ℝ) =
      (p : ℝ) ^ (x.n₁ : ℤ) * ((x.a₁ : ℕ) : ℝ) + (p : ℝ) ^ x.n₂ * ((x.a₂ : ℕ) : ℝ) := by
  simp [FTerm3.value]

variable (p) in
/-- For `0 < v`, there is `δ > 0` such that no term of level `(C, M)` has a value `γ` with
`v - δ ≤ γ` and `γ < v`: the values of the terms of a given level accumulate only from above
([Abrashkin 2010, §4.3.4][Abrashkin2010]). -/
theorem exists_pos_forall_value_of_isLevel (C M : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ δ > 0, ∀ γ : ℚ, v - δ ≤ γ → (γ : ℝ) < v →
      (∀ x : FTerm1 p, x.IsLevel C M → x.value ≠ γ) ∧
      (∀ x : FTerm2 p, x.IsLevel C M → x.value ≠ γ) ∧
      (∀ x : FTerm3 p, x.IsLevel C M → x.value ≠ γ) := by
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := (((eventually_forall_pow_mul_lt p C hv).and
    (eventually_forall_pow_mul_add_lt p C hv)).and self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ
  refine ⟨δ / 2, half_pos hδ, fun γ hγ hγv ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro x ⟨ha, -⟩ rfl
    rw [FTerm1.cast_value] at hγ hγv
    linarith [h1 _ x.a.coe_pos ha _ hγv]
  · rintro x ⟨ha₁, ha₂, -⟩ rfl
    rw [FTerm2.cast_value] at hγ hγv
    linarith [h2 _ _ x.a₁.coe_pos ha₁ x.a₂.coe_pos ha₂ _ _ hγv]
  · rintro x ⟨ha₁, ha₂, -⟩ rfl
    rw [FTerm3.cast_value] at hγ hγv
    linarith [h2 _ _ x.a₁.coe_pos ha₁ x.a₂.coe_pos ha₂ _ _ hγv]

/-- The value of a linear term of level `(C, M + 1)` is at most `2 * p ^ M * C`. -/
theorem FTerm1.value_le_of_isLevel {C M : ℕ} {x : FTerm1 p} (hx : x.IsLevel C (M + 1)) :
    x.value ≤ 2 * (p : ℚ) ^ M * C := by
  obtain ⟨ha, hs⟩ := hx
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h1 : (p : ℚ) ^ x.s ≤ (p : ℚ) ^ M := pow_le_pow_right₀ hp1 (Nat.lt_succ_iff.1 hs)
  have h2 : ((x.a : ℕ) : ℚ) ≤ C := by exact_mod_cast ha
  have h3 : (0 : ℚ) ≤ (p : ℚ) ^ M * C := by positivity
  rw [FTerm1.value]
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]

/-- The value of a quadratic term of level `(C, M + 1)` is at most `2 * p ^ M * C`. -/
theorem FTerm2.value_le_of_isLevel {C M : ℕ} {x : FTerm2 p} (hx : x.IsLevel C (M + 1)) :
    x.value ≤ 2 * (p : ℚ) ^ M * C := by
  obtain ⟨ha₁, ha₂, hn⟩ := hx
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h1 : (p : ℚ) ^ x.n ≤ (p : ℚ) ^ M := pow_le_pow_right₀ hp1 (Nat.lt_succ_iff.1 hn)
  have h2 : ((x.a₁ : ℕ) : ℚ) + ((x.a₂ : ℕ) : ℚ) ≤ C + C := by
    have : ((x.a₁ : ℕ) : ℚ) ≤ C := by exact_mod_cast ha₁
    have : ((x.a₂ : ℕ) : ℚ) ≤ C := by exact_mod_cast ha₂
    linarith
  rw [FTerm2.value]
  nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]

/-- The value of a commutator term of level `(C, M + 1)` is at most `2 * p ^ M * C`. -/
theorem FTerm3.value_le_of_isLevel {C M : ℕ} {x : FTerm3 p} (hx : x.IsLevel C (M + 1)) :
    x.value ≤ 2 * (p : ℚ) ^ M * C := by
  obtain ⟨ha₁, ha₂, hn⟩ := hx
  have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have h1 : (p : ℚ) ^ x.n₁ ≤ (p : ℚ) ^ M := pow_le_pow_right₀ hp1 (Nat.lt_succ_iff.1 hn)
  have h2 : (p : ℚ) ^ x.n₂ ≤ (p : ℚ) ^ M := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hp1 (by have := x.lt; omega)
  have h3 : ((x.a₁ : ℕ) : ℚ) ≤ C := by exact_mod_cast ha₁
  have h4 : ((x.a₂ : ℕ) : ℚ) ≤ C := by exact_mod_cast ha₂
  rw [FTerm3.value]
  nlinarith [mul_le_mul h1 h3 (by positivity) (by positivity),
    mul_le_mul h2 h4 (by positivity) (by positivity)]

end Arithmetic

/-! ## The elements -/

section Elements

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-- The linear term of index `x`, the generator `D hN x.a x.s` times `p ^ x.s * x.a`. -/
def fTerm1 (x : FTerm1 p) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  C ((p : 𝕎 k) ^ x.s * ((x.a : ℕ) : 𝕎 k)) * D hN x.a (x.s : ZMod N0)

/-- The quadratic term of index `x`, the product `D hN x.a₁ x.n * D hN x.a₂ x.n` times
`p ^ x.n * x.a₁`. -/
def fTerm2 (x : FTerm2 p) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  C ((p : 𝕎 k) ^ x.n * ((x.a₁ : ℕ) : 𝕎 k)) *
    (D hN x.a₁ (x.n : ZMod N0) * D hN x.a₂ (x.n : ZMod N0))

/-- The commutator term of index `x`, the commutator
`D hN x.a₁ x.n₁ * D hN x.a₂ x.n₂ - D hN x.a₂ x.n₂ * D hN x.a₁ x.n₁` times `p ^ x.n₁ * x.a₁`, with
the integer `x.n₂` read in `ZMod N0`. -/
def fTerm3 (x : FTerm3 p) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  C ((p : 𝕎 k) ^ x.n₁ * ((x.a₁ : ℕ) : 𝕎 k)) *
    (D hN x.a₁ (x.n₁ : ZMod N0) * D hN x.a₂ (x.n₂ : ZMod N0) -
      D hN x.a₂ (x.n₂ : ZMod N0) * D hN x.a₁ (x.n₁ : ZMod N0))

/-- The sum of the linear terms of `s₁`, minus the quadratic terms of `s₂` and the commutator terms
of `s₃`: the shape of Abrashkin's elements and of their variants. -/
def explicitGenOf (s₁ : Finset (FTerm1 p)) (s₂ : Finset (FTerm2 p)) (s₃ : Finset (FTerm3 p)) :
    WordSeries (MagnusLetter p N0) (𝕎 k) :=
  ∑ x ∈ s₁, fTerm1 hN x - ∑ x ∈ s₂, fTerm2 hN x - ∑ x ∈ s₃, fTerm3 hN x

/-- Abrashkin's element $F_\gamma$: the generator `X MagnusLetter.zero` if `γ = 0`, and otherwise
the linear term of value `γ`, minus the quadratic and the commutator terms of value `γ`. These are
finitely many, by `finite_value1_eq`, `finite_value2_eq` and `finite_value3_eq`
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
def explicitGen (γ : ℚ) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  if γ = 0 then X MagnusLetter.zero else
    explicitGenOf hN (FTerm1.fiber p γ) (FTerm2.fiber p γ) (FTerm3.fiber p γ)

/-- Abrashkin's element $F'_\gamma$: as `explicitGen hN γ`, with only the commutator terms whose
exponent `FTerm3.n₂` exceeds `N`; the paper's `N` is M − N*
([Abrashkin 2010, §4.7][Abrashkin2010]). -/
def explicitGenCut (N : ℤ) (γ : ℚ) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  if γ = 0 then X MagnusLetter.zero else
    explicitGenOf hN (FTerm1.fiber p γ) (FTerm2.fiber p γ)
      ((FTerm3.fiber p γ).filter fun x ↦ N < x.n₂)

/-- Abrashkin's element $\tilde F_\gamma (v)$: as `explicitGen hN γ`, with only the quadratic terms
`x` with `p ^ x.n * x.a₁ < v` and `p ^ x.n * x.a₂ < v`, and the commutator terms `x` with
`p ^ x.n₁ * x.a₁ < v` and `p ^ x.n₁ * x.a₂ < v` (the exponent is `x.n₁` in both, not `x.n₂`)
([Abrashkin 2010, §4.2][Abrashkin2010]). -/
def explicitGenTrunc (v : ℝ) (γ : ℚ) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  if γ = 0 then X MagnusLetter.zero else
    explicitGenOf hN (FTerm1.fiber p γ)
      ((FTerm2.fiber p γ).filter fun x ↦
        (p : ℝ) ^ x.n * ((x.a₁ : ℕ) : ℝ) < v ∧ (p : ℝ) ^ x.n * ((x.a₂ : ℕ) : ℝ) < v)
      ((FTerm3.fiber p γ).filter fun x ↦
        (p : ℝ) ^ x.n₁ * ((x.a₁ : ℕ) : ℝ) < v ∧ (p : ℝ) ^ x.n₁ * ((x.a₂ : ℕ) : ℝ) < v)

/-- The terms of level `(C, M)` of `explicitGen hN γ`. -/
def explicitGenLevel (C M : ℕ) (γ : ℚ) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  if γ = 0 then X MagnusLetter.zero else
    explicitGenOf hN ((FTerm1.fiber p γ).filter (FTerm1.IsLevel C M))
      ((FTerm2.fiber p γ).filter (FTerm2.IsLevel C M))
      ((FTerm3.fiber p γ).filter (FTerm3.IsLevel C M))

/-- The terms of level `(C, M)` of `explicitGenCut hN N γ`. -/
def explicitGenCutLevel (C M : ℕ) (N : ℤ) (γ : ℚ) : WordSeries (MagnusLetter p N0) (𝕎 k) :=
  if γ = 0 then X MagnusLetter.zero else
    explicitGenOf hN ((FTerm1.fiber p γ).filter (FTerm1.IsLevel C M))
      ((FTerm2.fiber p γ).filter (FTerm2.IsLevel C M))
      (((FTerm3.fiber p γ).filter fun x ↦ N < x.n₂).filter (FTerm3.IsLevel C M))

/-- `explicitGen hN 0` is the generator `X MagnusLetter.zero`. -/
@[simp]
theorem explicitGen_zero : explicitGen hN 0 = X MagnusLetter.zero :=
  ite_eq_left rfl

/-- For `γ ≠ 0`, `explicitGen hN γ` is the signed sum of the terms of value `γ`. -/
theorem explicitGen_of_ne_zero {γ : ℚ} (hγ : γ ≠ 0) :
    explicitGen hN γ =
      explicitGenOf hN (FTerm1.fiber p γ) (FTerm2.fiber p γ) (FTerm3.fiber p γ) :=
  ite_eq_right hγ

/-- `explicitGen hN γ` vanishes for `0 < γ` and `γ < 1`: every value is at least `1`. -/
theorem explicitGen_eq_zero_of_lt_one {γ : ℚ} (h0 : 0 < γ) (h1 : γ < 1) : explicitGen hN γ = 0 := by
  rw [explicitGen_of_ne_zero hN h0.ne', explicitGenOf, FTerm1.fiber_eq_empty_of_lt_one h1,
    FTerm2.fiber_eq_empty_of_lt_one h1, FTerm3.fiber_eq_empty_of_lt_one h1]
  simp

/-- For `γ` not a natural number, `explicitGen hN γ` is minus the sum of the commutator terms of
value `γ` ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem explicitGen_eq_of_not_nat {γ : ℚ} (hγ : γ ∉ Set.range (Nat.cast : ℕ → ℚ)) :
    explicitGen hN γ = -∑ x ∈ FTerm3.fiber p γ, fTerm3 hN x := by
  rw [explicitGen_of_ne_zero hN (fun h ↦ hγ ⟨0, by rw [h, Nat.cast_zero]⟩), explicitGenOf,
    FTerm1.fiber_eq_empty_of_not_nat hγ, FTerm2.fiber_eq_empty_of_not_nat hγ]
  simp

/-! ## The terms modulo the square of the augmentation ideal -/

/-- The quadratic terms lie in `filtration 2`. -/
theorem fTerm2_mem_filtration_two (x : FTerm2 p) : fTerm2 hN x ∈ filtration 2 :=
  Ideal.mul_mem_left _ _ (mul_mem_filtration (D_mem_filtration_one hN _ _)
    (D_mem_filtration_one hN _ _))

/-- The commutator terms lie in `filtration 2`. -/
theorem fTerm3_mem_filtration_two (x : FTerm3 p) : fTerm3 hN x ∈ filtration 2 :=
  Ideal.mul_mem_left _ _ (sub_mem
    (mul_mem_filtration (D_mem_filtration_one hN _ _) (D_mem_filtration_one hN _ _))
    (mul_mem_filtration (D_mem_filtration_one hN _ _) (D_mem_filtration_one hN _ _)))

/-- Modulo `filtration 2`, `explicitGenOf hN s₁ s₂ s₃` is the sum of its linear terms. -/
theorem explicitGenOf_sub_mem_filtration_two (s₁ : Finset (FTerm1 p)) (s₂ : Finset (FTerm2 p))
    (s₃ : Finset (FTerm3 p)) :
    explicitGenOf hN s₁ s₂ s₃ - ∑ x ∈ s₁, fTerm1 hN x ∈ filtration 2 := by
  rw [explicitGenOf, show ∀ a b c : WordSeries (MagnusLetter p N0) (𝕎 k),
    a - b - c - a = -(b + c) from fun a b c ↦ by abel]
  exact neg_mem (add_mem (sum_mem fun x _ ↦ fTerm2_mem_filtration_two hN x)
    (sum_mem fun x _ ↦ fTerm3_mem_filtration_two hN x))

/-- Modulo `filtration 2`, the shape `explicitGenOf hN (FTerm1.fiber p γ) s₂ s₃` of the elements of
value `γ = p ^ s * a` is the linear term `fTerm1 hN ⟨a, s⟩`. -/
private theorem explicitGenOf_fiber_sub_mem_filtration_two {γ : ℚ} {a : PrimeToPNat p} {s : ℕ}
    (hγ : γ = (p : ℚ) ^ s * ((a : ℕ) : ℚ)) (s₂ : Finset (FTerm2 p)) (s₃ : Finset (FTerm3 p)) :
    explicitGenOf hN (FTerm1.fiber p γ) s₂ s₃ - C ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) * D hN a s ∈
      filtration 2 := by
  have := explicitGenOf_sub_mem_filtration_two hN (FTerm1.fiber p γ) s₂ s₃
  rw [hγ, FTerm1.fiber_pow_mul, Finset.sum_singleton] at this
  rw [hγ, FTerm1.fiber_pow_mul]
  exact this

/-- The shape `explicitGenOf hN ∅ s₂ s₃`, with no linear term, lies in `filtration 2`. -/
private theorem explicitGenOf_empty_mem_filtration_two (s₂ : Finset (FTerm2 p))
    (s₃ : Finset (FTerm3 p)) : explicitGenOf hN ∅ s₂ s₃ ∈ filtration 2 := by
  simpa using explicitGenOf_sub_mem_filtration_two hN ∅ s₂ s₃

/-- The value `p ^ s * a` is not `0`. -/
private theorem pow_mul_ne_zero (a : PrimeToPNat p) (s : ℕ) : (p : ℚ) ^ s * ((a : ℕ) : ℚ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)) (by exact_mod_cast a.coe_pos.ne')

/-- Modulo `filtration 2`, `explicitGen hN γ` is the linear term `fTerm1 hN ⟨a, s⟩` for
`γ = p ^ s * a` ([Abrashkin 2010, §4.2][Abrashkin2010]). -/
theorem explicitGen_sub_mem_filtration_two {γ : ℚ} {a : PrimeToPNat p} {s : ℕ}
    (hγ : γ = (p : ℚ) ^ s * ((a : ℕ) : ℚ)) :
    explicitGen hN γ - C ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) * D hN a s ∈ filtration 2 := by
  rw [explicitGen, ite_eq_right (hγ ▸ pow_mul_ne_zero a s)]
  exact explicitGenOf_fiber_sub_mem_filtration_two hN hγ _ _

/-- For `γ` not a natural number, `explicitGen hN γ` lies in `filtration 2`. -/
theorem explicitGen_mem_filtration_two_of_not_nat {γ : ℚ}
    (hγ : γ ∉ Set.range (Nat.cast : ℕ → ℚ)) : explicitGen hN γ ∈ filtration 2 := by
  rw [explicitGen_eq_of_not_nat hN hγ]
  exact neg_mem (sum_mem fun x _ ↦ fTerm3_mem_filtration_two hN x)

/-- Modulo `filtration 2`, `explicitGenCut hN N γ` is the linear term `fTerm1 hN ⟨a, s⟩` for
`γ = p ^ s * a`. -/
theorem explicitGenCut_sub_mem_filtration_two (N : ℤ) {γ : ℚ} {a : PrimeToPNat p} {s : ℕ}
    (hγ : γ = (p : ℚ) ^ s * ((a : ℕ) : ℚ)) :
    explicitGenCut hN N γ - C ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) * D hN a s ∈ filtration 2 := by
  rw [explicitGenCut, ite_eq_right (hγ ▸ pow_mul_ne_zero a s)]
  exact explicitGenOf_fiber_sub_mem_filtration_two hN hγ _ _

/-- For `γ` not a natural number, `explicitGenCut hN N γ` lies in `filtration 2`. -/
theorem explicitGenCut_mem_filtration_two_of_not_nat (N : ℤ) {γ : ℚ}
    (hγ : γ ∉ Set.range (Nat.cast : ℕ → ℚ)) : explicitGenCut hN N γ ∈ filtration 2 := by
  rw [explicitGenCut, ite_eq_right (fun h ↦ hγ ⟨0, by rw [h, Nat.cast_zero]⟩),
    FTerm1.fiber_eq_empty_of_not_nat hγ]
  exact explicitGenOf_empty_mem_filtration_two hN _ _

/-- Modulo `filtration 2`, `explicitGenTrunc hN v γ` is the linear term `fTerm1 hN ⟨a, s⟩` for
`γ = p ^ s * a`. -/
theorem explicitGenTrunc_sub_mem_filtration_two (v : ℝ) {γ : ℚ} {a : PrimeToPNat p} {s : ℕ}
    (hγ : γ = (p : ℚ) ^ s * ((a : ℕ) : ℚ)) :
    explicitGenTrunc hN v γ - C ((p : 𝕎 k) ^ s * ((a : ℕ) : 𝕎 k)) * D hN a s ∈ filtration 2 := by
  rw [explicitGenTrunc, ite_eq_right (hγ ▸ pow_mul_ne_zero a s)]
  exact explicitGenOf_fiber_sub_mem_filtration_two hN hγ _ _

/-- For `γ` not a natural number, `explicitGenTrunc hN v γ` lies in `filtration 2`. -/
theorem explicitGenTrunc_mem_filtration_two_of_not_nat (v : ℝ) {γ : ℚ}
    (hγ : γ ∉ Set.range (Nat.cast : ℕ → ℚ)) : explicitGenTrunc hN v γ ∈ filtration 2 := by
  rw [explicitGenTrunc, ite_eq_right (fun h ↦ hγ ⟨0, by rw [h, Nat.cast_zero]⟩),
    FTerm1.fiber_eq_empty_of_not_nat hγ]
  exact explicitGenOf_empty_mem_filtration_two hN _ _

/-! ## The terms at a finite level -/

omit [Finite k] in
/-- A series `C (p ^ s * y) * g` with `M ≤ s` lies in every level ideal with coefficients in
`WittVector.wittKer p k M`. -/
theorem C_p_pow_mul_mul_mem_levelIdeal {ι : Type*} (S : Set ι) (n : ℕ) {M s : ℕ} (hs : M ≤ s)
    (y : 𝕎 k) (g : WordSeries ι (𝕎 k)) :
    C ((p : 𝕎 k) ^ s * y) * g ∈ levelIdeal S (WittVector.wittKer p k M) n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [mem_levelIdeal]
  intro w _ _
  rw [coeff_C_mul, pow_add, mul_assoc, mul_assoc]
  exact Ideal.mul_mem_right _ _ (WittVector.p_pow_mem_wittKer M)

/-- For `C < a`, the generator `D hN a m` lies in the level ideals in the letters of level at most
`C`: its letters are not of that level. -/
theorem D_mem_levelIdeal {C : ℕ} {a : PrimeToPNat p} (ha : C < (a : ℕ)) (m : ZMod N0)
    (I : Ideal (𝕎 k)) (n : ℕ) : D hN a m ∈ levelIdeal (levelLetters C) I n := by
  rw [← dEquiv_X_mk, ← RingEquiv.coe_toRingHom, ← Ideal.mem_comap, comap_dEquiv_levelIdeal,
    mem_levelIdeal]
  intro w _ hw
  rw [coeff_X]
  split_ifs with h
  · subst h
    exact absurd (mk_mem_dLevel.1 (hw (DLetter.mk a m) (by simp))) (not_le.2 ha)
  · exact I.zero_mem

/-- A linear term not of level `(C, M)` lies in the level ideal of level `(C, M)`. -/
theorem fTerm1_mem_levelIdeal_of_not_isLevel {C M : ℕ} {x : FTerm1 p} (hx : ¬x.IsLevel C M)
    (n : ℕ) : fTerm1 hN x ∈ levelIdeal (levelLetters C) (WittVector.wittKer p k M) n := by
  simp only [FTerm1.IsLevel, not_and_or, not_le, not_lt] at hx
  rcases hx with ha | hs
  · exact Ideal.mul_mem_left _ _ (D_mem_levelIdeal hN ha _ _ _)
  · exact C_p_pow_mul_mul_mem_levelIdeal _ _ hs _ _

/-- A quadratic term not of level `(C, M)` lies in the level ideal of level `(C, M)`. -/
theorem fTerm2_mem_levelIdeal_of_not_isLevel {C M : ℕ} {x : FTerm2 p} (hx : ¬x.IsLevel C M)
    (n : ℕ) : fTerm2 hN x ∈ levelIdeal (levelLetters C) (WittVector.wittKer p k M) n := by
  simp only [FTerm2.IsLevel, not_and_or, not_le, not_lt] at hx
  rcases hx with ha | ha | hs
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (D_mem_levelIdeal hN ha _ _ _))
  · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (D_mem_levelIdeal hN ha _ _ _))
  · exact C_p_pow_mul_mul_mem_levelIdeal _ _ hs _ _

/-- A commutator term not of level `(C, M)` lies in the level ideal of level `(C, M)`. -/
theorem fTerm3_mem_levelIdeal_of_not_isLevel {C M : ℕ} {x : FTerm3 p} (hx : ¬x.IsLevel C M)
    (n : ℕ) : fTerm3 hN x ∈ levelIdeal (levelLetters C) (WittVector.wittKer p k M) n := by
  simp only [FTerm3.IsLevel, not_and_or, not_le, not_lt] at hx
  rcases hx with ha | ha | hs
  · exact Ideal.mul_mem_left _ _ (sub_mem
      (Ideal.mul_mem_right _ _ (D_mem_levelIdeal hN ha _ _ _))
      (Ideal.mul_mem_left _ _ (D_mem_levelIdeal hN ha _ _ _)))
  · exact Ideal.mul_mem_left _ _ (sub_mem
      (Ideal.mul_mem_left _ _ (D_mem_levelIdeal hN ha _ _ _))
      (Ideal.mul_mem_right _ _ (D_mem_levelIdeal hN ha _ _ _)))
  · exact C_p_pow_mul_mul_mem_levelIdeal _ _ hs _ _

/-- Modulo the level ideal of level `(C, M)`, `explicitGenOf hN s₁ s₂ s₃` is the signed sum of its
terms of level `(C, M)`. -/
theorem explicitGenOf_sub_explicitGenOf_filter_mem_levelIdeal (C M n : ℕ)
    (s₁ : Finset (FTerm1 p)) (s₂ : Finset (FTerm2 p)) (s₃ : Finset (FTerm3 p)) :
    explicitGenOf hN s₁ s₂ s₃ - explicitGenOf hN (s₁.filter (FTerm1.IsLevel C M))
        (s₂.filter (FTerm2.IsLevel C M)) (s₃.filter (FTerm3.IsLevel C M)) ∈
      levelIdeal (levelLetters C) (WittVector.wittKer p k M) n := by
  have key : ∀ A A' B B' E E' : WordSeries (MagnusLetter p N0) (𝕎 k),
      A + A' - (B + B') - (E + E') - (A - B - E) = A' - B' - E' := fun _ _ _ _ _ _ ↦ by abel
  simp only [explicitGenOf]
  rw [← Finset.sum_filter_add_sum_filter_not s₁ (FTerm1.IsLevel C M),
    ← Finset.sum_filter_add_sum_filter_not s₂ (FTerm2.IsLevel C M),
    ← Finset.sum_filter_add_sum_filter_not s₃ (FTerm3.IsLevel C M), key]
  refine sub_mem (sub_mem ?_ ?_) ?_ <;> refine sum_mem fun x hx ↦ ?_
  · exact fTerm1_mem_levelIdeal_of_not_isLevel hN (Finset.mem_filter.1 hx).2 n
  · exact fTerm2_mem_levelIdeal_of_not_isLevel hN (Finset.mem_filter.1 hx).2 n
  · exact fTerm3_mem_levelIdeal_of_not_isLevel hN (Finset.mem_filter.1 hx).2 n

/-- Modulo the level ideal of level `(C, M)`, `explicitGen hN γ` is `explicitGenLevel hN C M γ`, the
signed sum of its terms of level `(C, M)`. -/
theorem explicitGen_sub_explicitGenLevel_mem_levelIdeal (C M n : ℕ) (γ : ℚ) :
    explicitGen hN γ - explicitGenLevel hN C M γ ∈
      levelIdeal (levelLetters C) (WittVector.wittKer p k M) n := by
  by_cases hγ : γ = 0
  · rw [explicitGen, explicitGenLevel, ite_eq_left hγ, ite_eq_left hγ, sub_self]
    exact zero_mem _
  · rw [explicitGen, explicitGenLevel, ite_eq_right hγ, ite_eq_right hγ]
    exact explicitGenOf_sub_explicitGenOf_filter_mem_levelIdeal hN C M n _ _ _

/-- Modulo the level ideal of level `(C, M)`, `explicitGenCut hN N γ` is
`explicitGenCutLevel hN C M N γ`, the signed sum of its terms of level `(C, M)`. -/
theorem explicitGenCut_sub_explicitGenCutLevel_mem_levelIdeal (C M n : ℕ) (N : ℤ) (γ : ℚ) :
    explicitGenCut hN N γ - explicitGenCutLevel hN C M N γ ∈
      levelIdeal (levelLetters C) (WittVector.wittKer p k M) n := by
  by_cases hγ : γ = 0
  · rw [explicitGenCut, explicitGenCutLevel, ite_eq_left hγ, ite_eq_left hγ, sub_self]
    exact zero_mem _
  · rw [explicitGenCut, explicitGenCutLevel, ite_eq_right hγ, ite_eq_right hγ]
    exact explicitGenOf_sub_explicitGenOf_filter_mem_levelIdeal hN C M n _ _ _

/-- At level `(C, M + 1)`, nothing has a value above `2 * p ^ M * C`: then
`explicitGenLevel hN C (M + 1) γ` vanishes. -/
theorem explicitGenLevel_eq_zero_of_lt {C M : ℕ} {γ : ℚ} (h : 2 * (p : ℚ) ^ M * C < γ) :
    explicitGenLevel hN C (M + 1) γ = 0 := by
  have hγ : γ ≠ 0 := (lt_of_le_of_lt (by positivity) h).ne'
  have e1 : (FTerm1.fiber p γ).filter (FTerm1.IsLevel C (M + 1)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦
      (x.value_le_of_isLevel hl).not_gt (FTerm1.mem_fiber.1 hx ▸ h)
  have e2 : (FTerm2.fiber p γ).filter (FTerm2.IsLevel C (M + 1)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦
      (x.value_le_of_isLevel hl).not_gt (FTerm2.mem_fiber.1 hx ▸ h)
  have e3 : (FTerm3.fiber p γ).filter (FTerm3.IsLevel C (M + 1)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦
      (x.value_le_of_isLevel hl).not_gt (FTerm3.mem_fiber.1 hx ▸ h)
  rw [explicitGenLevel, ite_eq_right hγ, e1, e2, e3, explicitGenOf]
  simp

/-- A product of an element of `filtration m` and an element of `filtration m'` lies in every level
ideal of level `n ≤ m + m'`; for instance a product of an element of `filtration 2` and an element
of `filtration 1` lies in the level ideals of level `3`. -/
theorem mul_mem_levelIdeal_of_mem_filtration {ι R : Type*} [CommRing R] {S : Set ι} {I : Ideal R}
    {f g : WordSeries ι R} {m m' n : ℕ} (hf : f ∈ filtration m) (hg : g ∈ filtration m')
    (h : n ≤ m + m') : f * g ∈ levelIdeal S I n :=
  filtration_le_levelIdeal S I n (filtration_antitone h (mul_mem_filtration hf hg))

end Elements

end LocalFieldReconstruction
