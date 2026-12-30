module

public import Mathlib

/-!
# The index set Z(p) and the letters of Abrashkin's algebra

The set Z(p) of positive integers prime to `p` indexes the generators of Abrashkin's algebra A
([Abrashkin 2010, §1.2][Abrashkin2010]), and the free generators of the abelianized inertia group of
the maximal `p`-extension of a local field of characteristic `p`, taken modulo `p` and with scalars
extended to the residue field ([Abrashkin 2010, §2.2][Abrashkin2010]). This file defines it as
`PrimeToPNat p`, as Mathlib defines `ℕ+`, and the type `MagnusLetter p N0` of the letters of A:
`MagnusLetter.mk a r` for `a` in Z(p) and `r : Fin N0`, and `MagnusLetter.zero`.

## Main statements

* `LocalFieldReconstruction.PrimeToPNat.finite_setOf_le`: Z(p) has finitely many elements below a
  bound.
* `LocalFieldReconstruction.PrimeToPNat.exists_eq_mul_pow`,
  `LocalFieldReconstruction.PrimeToPNat.eq_of_mul_pow_eq`: every positive integer is `a * p ^ s` for
  a unique `a` in Z(p) and a unique `s : ℕ`.

## Implementation notes

`PrimeToPNat p` is a `def`, as `ℕ+` is, whose coercion to `ℕ` is `Subtype.val`. `MagnusLetter p N0`
is an `abbrev` for `PrimeToPNat p × Fin N0 ⊕ Unit`, so that `DecidableEq` and `Countable` are found
through the sum, and its letters are `abbrev`s for `Sum.inl (a, r)` and `Sum.inr ()`, usable as
patterns. `N0` is an explicit natural number, not the dimension of a residue field, so that the
algebras of two local fields whose residue fields have the same number of elements are the same
type. The index `r : Fin N0` runs from `0` to `N0 - 1`, where the paper's runs from `1` to `N0`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction

/-- The set Z(p) of positive integers prime to `p` ([Abrashkin 2010, §1.2][Abrashkin2010]), which
indexes the generators of Abrashkin's algebra and the free generators of the abelianized inertia
group of the maximal `p`-extension modulo `p` ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
def PrimeToPNat (p : ℕ) : Type := {a : ℕ // 0 < a ∧ ¬p ∣ a}
deriving DecidableEq

deriving instance LinearOrder for PrimeToPNat

namespace PrimeToPNat

variable {p : ℕ}

/-- The value in `ℕ` of an element of Z(p). -/
instance : CoeOut (PrimeToPNat p) ℕ := ⟨Subtype.val⟩

/-- Z(p) is countable, as a subset of `ℕ`. -/
instance : Countable (PrimeToPNat p) := inferInstanceAs (Countable {a : ℕ // 0 < a ∧ ¬p ∣ a})

/-- The elements of Z(p) are positive. -/
theorem coe_pos (a : PrimeToPNat p) : 0 < (a : ℕ) := a.property.1

/-- `p` divides no element of Z(p). -/
theorem not_dvd (a : PrimeToPNat p) : ¬p ∣ (a : ℕ) := a.property.2

/-- An element of Z(p) is determined by its value in `ℕ`. -/
theorem coe_injective : Function.Injective ((↑) : PrimeToPNat p → ℕ) := Subtype.val_injective

/-- Two elements of Z(p) with the same value in `ℕ` are equal. -/
@[ext]
theorem ext {a b : PrimeToPNat p} (h : (a : ℕ) = b) : a = b := Subtype.ext h

/-- Two elements of Z(p) are equal if and only if their values in `ℕ` are. -/
@[simp, norm_cast]
theorem coe_inj {a b : PrimeToPNat p} : (a : ℕ) = b ↔ a = b := coe_injective.eq_iff

/-- Z(p) is ordered as a subset of `ℕ`. -/
@[simp, norm_cast]
theorem coe_le_coe (a b : PrimeToPNat p) : (a : ℕ) ≤ b ↔ a ≤ b := Iff.rfl

/-- Z(p) is strictly ordered as a subset of `ℕ`. -/
@[simp, norm_cast]
theorem coe_lt_coe (a b : PrimeToPNat p) : (a : ℕ) < b ↔ a < b := Iff.rfl

/-- For `p` prime, Z(p) is infinite: it contains the successors of the multiples of `p`. -/
instance [hp : Fact p.Prime] : Infinite (PrimeToPNat p) :=
  Infinite.of_injective
    (fun n : ℕ ↦ (⟨p * n + 1, (p * n).succ_pos,
      fun h ↦ hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p n)).mp h)⟩ : PrimeToPNat p))
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_right_cancel (congrArg Subtype.val h))

/-- The decomposition of a positive integer as `a * p ^ s`, with `a` in Z(p), is unique. -/
theorem eq_of_mul_pow_eq [hp : Fact p.Prime] {a b : PrimeToPNat p} {s t : ℕ}
    (h : (a : ℕ) * p ^ s = b * p ^ t) : a = b ∧ s = t := by
  have key (c : PrimeToPNat p) (u : ℕ) : multiplicity p ((c : ℕ) * p ^ u) = u := by
    rw [Nat.multiplicity_mul c.coe_pos.ne' (pow_ne_zero _ hp.out.ne_zero),
      multiplicity_eq_zero_of_not_dvd c.not_dvd, Nat.multiplicity_prime_pow, zero_add]
  obtain rfl : s = t := by rw [← key a s, h, key b t]
  exact ⟨coe_injective (Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos s) h), rfl⟩

variable (p)

/-- Only finitely many elements of Z(p) are at most `C`. -/
theorem finite_setOf_le (C : ℕ) : {a : PrimeToPNat p | (a : ℕ) ≤ C}.Finite :=
  (Set.finite_le_nat C).preimage coe_injective.injOn

/-- Every positive integer `n` is `a * p ^ s` for some `a` in Z(p) and some `s : ℕ`. -/
theorem exists_eq_mul_pow [hp : Fact p.Prime] (n : ℕ) (hn : n ≠ 0) :
    ∃ (a : PrimeToPNat p) (s : ℕ), n = a * p ^ s := by
  obtain ⟨s, a, ha, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  exact ⟨⟨a, Nat.pos_of_ne_zero (right_ne_zero_of_mul hn), ha⟩, s, mul_comm _ _⟩

end PrimeToPNat

/-- The letters of Abrashkin's algebra A for a residue field with `p ^ N0` elements: a letter
`MagnusLetter.mk a r` for each `a` in Z(p) and `r : Fin N0`, the pro-free generator $D_a^{(r)}$, and
the letter `MagnusLetter.zero`, the generator $D_0$ ([Abrashkin 2010, §1.2][Abrashkin2010]). -/
abbrev MagnusLetter (p N0 : ℕ) : Type := PrimeToPNat p × Fin N0 ⊕ Unit

namespace MagnusLetter

variable {p N0 : ℕ}

/-- The letter of Abrashkin's algebra of indices `a` in Z(p) and `r : Fin N0`. -/
@[match_pattern]
abbrev mk (a : PrimeToPNat p) (r : Fin N0) : MagnusLetter p N0 := Sum.inl (a, r)

/-- The letter of Abrashkin's algebra that carries no index. -/
@[match_pattern]
abbrev zero : MagnusLetter p N0 := Sum.inr ()

/-- The letters `MagnusLetter.mk a r` differ from `MagnusLetter.zero`. -/
@[simp]
theorem mk_ne_zero (a : PrimeToPNat p) (r : Fin N0) : mk a r ≠ zero := Sum.inl_ne_inr

/-- The letter `MagnusLetter.mk a r` determines `a` and `r`. -/
theorem mk_injective : Function.Injective2 (mk : PrimeToPNat p → Fin N0 → MagnusLetter p N0) :=
  fun _ _ _ _ h ↦ Prod.ext_iff.mp (Sum.inl_injective h)

/-- `MagnusLetter.mk a r = MagnusLetter.mk b s` if and only if `a = b` and `r = s`. -/
theorem mk_inj {a b : PrimeToPNat p} {r s : Fin N0} : mk a r = mk b s ↔ a = b ∧ r = s :=
  mk_injective.eq_iff

variable {motive : MagnusLetter p N0 → Sort*} (mk : ∀ a r, motive (MagnusLetter.mk a r))
  (zero : motive MagnusLetter.zero)

/-- To define a function on the letters, or to prove a statement about all of them, it suffices to
treat the letters `MagnusLetter.mk a r` and the letter `MagnusLetter.zero`. -/
@[elab_as_elim]
def rec' : ∀ x, motive x
  | Sum.inl (a, r) => mk a r
  | Sum.inr () => zero

/-- `MagnusLetter.rec'` takes the value `mk a r` at the letter `MagnusLetter.mk a r`. -/
@[simp]
theorem rec'_mk (a : PrimeToPNat p) (r : Fin N0) :
    rec' (motive := motive) mk zero (MagnusLetter.mk a r) = mk a r := rfl

/-- `MagnusLetter.rec'` takes the value `zero` at the letter `MagnusLetter.zero`. -/
@[simp]
theorem rec'_zero : rec' (motive := motive) mk zero MagnusLetter.zero = zero := rfl

end MagnusLetter

end LocalFieldReconstruction
