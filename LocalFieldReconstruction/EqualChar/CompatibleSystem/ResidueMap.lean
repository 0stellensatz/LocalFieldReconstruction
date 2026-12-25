module

public import Mathlib
public import TauCeti.RingTheory.PowerSeries.Cartier
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.SpecialCoeff

/-!
# The residue map of the module of special coefficients

Let `κ` be a perfect field of characteristic `p`. The paper attaches to the generator
`specialGen p a n` of its module $M_{K \infty}$, which `SpecialCoeff p κ` models, the monomial
differential of exponent `(a : ℕ) * p ^ n - 1` if `n` is a natural number, and `0` if `n < 0`, which
defines a map, its $\pi_{K \infty}$, from that module to the completed module of differentials of
the power series over `κ` ([Abrashkin 2010, §3.2][Abrashkin2010]). This file defines it on the
module `SpecialCoeff p κ` as the linear map `piInf p`: the coefficient of index
`(a : ℕ) * p ^ n - 1` of the power series `piInf p D` is `D a n`. Every `j : ℕ` is
`(a : ℕ) * p ^ n - 1` for exactly one pair `(a, n)`, which is `PrimeToPNat.succDecomp p j`.

The kernel of `piInf p` is `depthLT p κ 0`, and every power series is congruent to an element of its
range modulo any power of `PowerSeries.X`, but `piInf p` is not surjective. The shift `twistInt p 1`
of the second index becomes, under `piInf p`, the Cartier operator
`PowerSeries.cartier κ p (p - 1)`.

For a family `D` and a Laurent series `z`, the additive map that sends `y : κ` to the value of
`evalPolar p D` at the class of `HahnSeries.C y * z` is a combination of the powers of the Frobenius
of `κ`, with coefficients `evalCoeff p D z`. Its coefficient of index `0` is the residue of the
product of `z` and the differential `piInf p D`, that is, the coefficient of index `-1` of
`z * (piInf p D : κ⸨X⸩)`, and replacing `z` by `z ^ p` shifts the coefficients by `1`.

A column array `A` defines a linear endomorphism `arrayInf p A` of `κ⟦X⟧` such that `piInf p`
intertwines `arrayMap p A` and `arrayInf p A`. This is the map on the differentials that the paper
attaches to an admissible system, its $f_{K K' \infty}$ ([Abrashkin 2010, §3.3][Abrashkin2010]). For
a special admissible map `F`, it is `infMap p F`.

## Main statements

* `LocalFieldReconstruction.coeff_piInf`: the coefficients of `piInf p D`.
* `LocalFieldReconstruction.ker_piInf`, `LocalFieldReconstruction.exists_X_pow_dvd_sub_piInf`,
  `LocalFieldReconstruction.not_surjective_piInf`: the kernel of `piInf p`, the density of its
  range, and its failure to be surjective.
* `LocalFieldReconstruction.piInf_twistInt`: `piInf p` turns the shifts into the iterates of the
  Cartier operator.
* `LocalFieldReconstruction.sigmaPoly_evalCoeff`, `LocalFieldReconstruction.evalCoeff_zero`,
  `LocalFieldReconstruction.evalCoeff_pow_char`: the coefficients `evalCoeff p D z`, the one of
  index `0` as a residue, and their shift when `z` is replaced by `z ^ p`.
* `LocalFieldReconstruction.piInf_arrayMap`, `LocalFieldReconstruction.X_pow_dvd_arrayInf`,
  `LocalFieldReconstruction.IsSpecialArray.arrayInf_bijective`,
  `LocalFieldReconstruction.cartier_arrayInf`: `arrayInf p A` is compatible with `arrayMap p A`,
  preserves the divisibility by the powers of `PowerSeries.X` when `A` is triangular, is bijective
  when `A` is special, and commutes with the Cartier operator up to the Frobenius of the entries.
* `LocalFieldReconstruction.IsSpecialAdmissible.piInf_apply`,
  `LocalFieldReconstruction.eq_infMap_of_forall`: `infMap p F` is the only linear map compatible
  with a special admissible `F` that preserves the divisibility by the powers of `PowerSeries.X`.

## Implementation notes

* A differential is recorded by its coefficient `f : κ⟦X⟧` against the differential of the variable;
  no module of differentials is introduced. The residue of the product of a Laurent series `z` and
  that differential is then `(z * (f : κ⸨X⸩)).coeff (-1)`.
* The Cartier operator of the paper is semilinear for the inverse of the Frobenius of `κ`
  ([Abrashkin 2010, §3.3][Abrashkin2010]). The operator `PowerSeries.cartier κ p (p - 1)`, which
  sends a series to the one whose coefficient of index `j` is the coefficient of index
  `p * j + (p - 1)` of the given series, is `κ`-linear: it is the operator of the paper followed by
  the Frobenius of `κ` on the coefficients.
* The paper states that its residue map, here `piInf p`, is a continuous epimorphism
  ([Abrashkin 2010, Prop. 3.2][Abrashkin2010]). On the module `SpecialCoeff p κ` it is not
  surjective: the series whose coefficients of index `p ^ n - 1` are `1`, the others being `0`, is
  not in its range. This file proves the part of the statement that holds, which is that the range
  is dense. No topology is put on `SpecialCoeff p κ`, and continuity is not stated.
* The paper defines its residue map as a limit of maps on the abelianized inertia groups of the
  finite unramified extensions of the local field ([Abrashkin 2010, §3.2][Abrashkin2010]). These
  maps are not formalized. A family `D` acts on the classes of Laurent series through
  `evalPolar p D`, and `LocalFieldReconstruction.evalCoeff_zero` relates the differential
  `piInf p D` to that action.
* The type `PrimeToPNat p` carries no instance of `One`; its element of value `1` is
  `PrimeToPNat.one`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-!
## The decomposition of the indices

Throughout the file, `p` is a prime number. The sections on the residue of a family against a
Laurent series and on the map that a column array defines assume that `κ` is a perfect field of
characteristic `p`; the section on the residue map assumes only that `κ` is a field.
-/

namespace PrimeToPNat

variable {p : ℕ} [hp : Fact p.Prime]

/-- The integer `1`, as an element of Z(p). -/
def one : PrimeToPNat p := ⟨1, Nat.one_pos, hp.out.not_dvd_one⟩

/-- The value in `ℕ` of `PrimeToPNat.one` is `1`. -/
@[simp]
theorem coe_one : ((one : PrimeToPNat p) : ℕ) = 1 := rfl

variable (p)

private theorem mul_pow_pos (a : PrimeToPNat p) (n : ℕ) : 0 < (a : ℕ) * p ^ n :=
  Nat.mul_pos a.coe_pos (pow_pos hp.out.pos n)

theorem exists_mul_pow_eq_succ (j : ℕ) :
    ∃ x : PrimeToPNat p × ℕ, (x.1 : ℕ) * p ^ x.2 = j + 1 := by
  obtain ⟨a, s, h⟩ := exists_eq_mul_pow p (j + 1) j.succ_ne_zero
  exact ⟨(a, s), h.symm⟩

/-- A pair `(a, n)`, with `a` in Z(p) and `n : ℕ`, such that `(a : ℕ) * p ^ n = j + 1`. It is the
only one, by `LocalFieldReconstruction.PrimeToPNat.eq_of_mul_pow_eq`. -/
def succDecomp (j : ℕ) : PrimeToPNat p × ℕ := Classical.choose (exists_mul_pow_eq_succ p j)

/-- The pair `PrimeToPNat.succDecomp p j` decomposes `j + 1`. -/
theorem coe_succDecomp_mul (j : ℕ) :
    ((succDecomp p j).1 : ℕ) * p ^ (succDecomp p j).2 = j + 1 :=
  Classical.choose_spec (exists_mul_pow_eq_succ p j)

/-- The pair that decomposes `(a : ℕ) * p ^ n` is `(a, n)`. -/
theorem succDecomp_mul_pow_sub_one (a : PrimeToPNat p) (n : ℕ) :
    succDecomp p ((a : ℕ) * p ^ n - 1) = (a, n) := by
  have h := coe_succDecomp_mul p ((a : ℕ) * p ^ n - 1)
  rw [Nat.sub_add_cancel (mul_pow_pos p a n)] at h
  exact Prod.ext (eq_of_mul_pow_eq h).1 (eq_of_mul_pow_eq h).2

/-- Every `j : ℕ` is `(a : ℕ) * p ^ n - 1` for some `a` in Z(p) and some `n : ℕ`. -/
theorem exists_eq_mul_pow_sub_one (j : ℕ) :
    ∃ (a : PrimeToPNat p) (n : ℕ), j = (a : ℕ) * p ^ n - 1 :=
  ⟨_, _, by rw [coe_succDecomp_mul, Nat.add_sub_cancel]⟩

/-- The map that sends a pair `(a, n)`, with `a` in Z(p) and `n : ℕ`, to `(a : ℕ) * p ^ n - 1` is
injective. -/
theorem mul_pow_sub_one_injective :
    Function.Injective fun x : PrimeToPNat p × ℕ ↦ (x.1 : ℕ) * p ^ x.2 - 1 := fun x y h ↦
  (succDecomp_mul_pow_sub_one p x.1 x.2).symm.trans
    ((congrArg (succDecomp p) h).trans (succDecomp_mul_pow_sub_one p y.1 y.2))

omit hp in
private theorem mul_pow_add_le {a b : PrimeToPNat p} {m : ℕ} (h : (a : ℕ) * p ^ m ≤ b) (k : ℕ) :
    (a : ℕ) * p ^ (k + m) ≤ b * p ^ k := by
  rw [pow_add, mul_left_comm, mul_comm (b : ℕ)]
  exact Nat.mul_le_mul_left _ h

private theorem mul_pow_add_sub_one_lt {a b : PrimeToPNat p} {m : ℕ} (h : (a : ℕ) * p ^ m ≤ b)
    (hne : (a, m) ≠ (b, 0)) (k : ℕ) : (a : ℕ) * p ^ (k + m) - 1 < (b : ℕ) * p ^ k - 1 := by
  have h1 : (a : ℕ) * p ^ m < b := lt_of_le_of_ne h fun h' ↦ by
    have h2 : a = b ∧ m = 0 := eq_of_mul_pow_eq (by rw [h', pow_zero, mul_one])
    exact hne (Prod.ext h2.1 h2.2)
  have h2 : (a : ℕ) * p ^ (k + m) < b * p ^ k := by
    rw [pow_add, mul_left_comm, mul_comm (b : ℕ)]
    exact mul_lt_mul_of_pos_left h1 (pow_pos hp.out.pos k)
  have h3 := mul_pow_pos p a (k + m)
  omega

private theorem cartier_index (a : PrimeToPNat p) (n : ℕ) :
    p * ((a : ℕ) * p ^ n - 1) + (p - 1) = (a : ℕ) * p ^ (n + 1) - 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (mul_pow_pos p a n).ne'
  rw [pow_succ, ← mul_assoc, hm, Nat.succ_sub_one, Nat.succ_mul, Nat.add_sub_assoc hp.out.one_le,
    mul_comm]

theorem mem_finsetLE_product {a : PrimeToPNat p} {m M : ℕ} (h : (a : ℕ) * p ^ m ≤ M) :
    (a, m) ∈ finsetLE p M ×ˢ Finset.range (M + 1) :=
  Finset.mem_product.2 ⟨mem_finsetLE.2 ((Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos m)).trans h),
    Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.lt_pow_self hp.out.one_lt).le.trans
      ((Nat.le_mul_of_pos_left _ a.coe_pos).trans h)))⟩

end PrimeToPNat

/-! ## The residue map -/

section ResidueMap

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ]

/-- The residue map of the module of special coefficients: the linear map that sends a family `D` to
the power series whose coefficient of index `(a : ℕ) * p ^ n - 1` is `D a n`, for `a` in Z(p) and
`n : ℕ`. It is the map $\pi_{K \infty}$ of the paper, which sends the generator `specialGen p a n`
to the monomial differential of exponent `(a : ℕ) * p ^ n - 1` if `n` is a natural number, and to
`0` if `n < 0`, a differential being recorded by its coefficient against the differential of the
variable ([Abrashkin 2010, §3.2][Abrashkin2010]). -/
def piInf : SpecialCoeff p κ →ₗ[κ] κ⟦X⟧ where
  toFun D := PowerSeries.mk fun j ↦
    D (PrimeToPNat.succDecomp p j).1 (PrimeToPNat.succDecomp p j).2
  map_add' D E := by
    ext j
    simp
  map_smul' c D := by
    ext j
    simp

private theorem piInf_eq (D : SpecialCoeff p κ) : piInf p D = PowerSeries.mk fun j ↦
    D (PrimeToPNat.succDecomp p j).1 (PrimeToPNat.succDecomp p j).2 := rfl

/-- The coefficient of index `(a : ℕ) * p ^ n - 1` of `piInf p D` is `D a n`. -/
@[simp]
theorem coeff_piInf (D : SpecialCoeff p κ) (a : PrimeToPNat p) (n : ℕ) :
    PowerSeries.coeff ((a : ℕ) * p ^ n - 1) (piInf p D) = D a n := by
  rw [piInf_eq, PowerSeries.coeff_mk, PrimeToPNat.succDecomp_mul_pow_sub_one]

/-- The kernel of `piInf p` consists of the families `D` whose coefficients `D a n` with `0 ≤ n`
vanish. The paper describes it as the submodule that the generators `specialGen p a n` with `n < 0`
span topologically ([Abrashkin 2010, Prop. 3.2][Abrashkin2010]). -/
theorem ker_piInf : LinearMap.ker (piInf p (κ := κ)) = depthLT p κ 0 := by
  ext D
  rw [LinearMap.mem_ker, mem_depthLT_iff]
  refine ⟨fun h a n hn ↦ ?_, fun h ↦ PowerSeries.ext fun j ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [← coeff_piInf p D a k, h, map_zero]
  · obtain ⟨a, n, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
    rw [coeff_piInf, map_zero]
    exact h a n (Int.natCast_nonneg n)

/-- The range of `piInf p` is dense in `κ⟦X⟧`: for every power series `f` and every `N : ℕ`, some
`piInf p D` is congruent to `f` modulo `PowerSeries.X ^ N`. The paper states more, that the residue
map is an epimorphism, which `LocalFieldReconstruction.not_surjective_piInf` refutes; the density is
the part of its statement that holds ([Abrashkin 2010, Prop. 3.2][Abrashkin2010]). -/
theorem exists_X_pow_dvd_sub_piInf (f : κ⟦X⟧) (N : ℕ) :
    ∃ D : SpecialCoeff p κ, (PowerSeries.X : κ⟦X⟧) ^ N ∣ f - piInf p D := by
  have hc (a : PrimeToPNat p) (n : ℤ) (h : (if 0 ≤ n ∧ (a : ℕ) * p ^ n.toNat ≤ N then
      PowerSeries.coeff ((a : ℕ) * p ^ n.toNat - 1) f else 0) ≠ 0) :
      n ∈ (Finset.range (N + 1)).map (Nat.castEmbedding (R := ℤ)) := by
    have h1 : 0 ≤ n ∧ (a : ℕ) * p ^ n.toNat ≤ N := not_not.1 fun h' ↦ h (ite_eq_right h')
    exact Finset.mem_map.2 ⟨n.toNat, Finset.mem_range.2 (Nat.lt_succ_of_le
      ((Nat.lt_pow_self hp.out.one_lt).le.trans ((Nat.le_mul_of_pos_left _ a.coe_pos).trans h1.2))),
      Int.toNat_of_nonneg h1.1⟩
  refine ⟨fun a ↦ Finsupp.onFinset _ _ (hc a), PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ ?_⟩
  obtain ⟨a, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
  have hk : (a : ℕ) * p ^ k ≤ N := by omega
  rw [map_sub, coeff_piInf, Finsupp.onFinset_apply, Int.toNat_natCast,
    ite_eq_left ⟨Int.natCast_nonneg k, hk⟩, sub_self]

/-- The map `piInf p` is not surjective: the power series whose coefficients of index `p ^ n - 1`,
for `n : ℕ`, are `1`, and whose other coefficients are `0`, is not in its range. This corrects the
paper, which states that the residue map is an epimorphism
([Abrashkin 2010, Prop. 3.2][Abrashkin2010]). -/
theorem not_surjective_piInf : ¬Function.Surjective (piInf p (κ := κ)) := fun h ↦ by
  obtain ⟨D, hD⟩ := h (PowerSeries.mk fun j ↦
    if (PrimeToPNat.succDecomp p j).1 = PrimeToPNat.one then 1 else 0)
  have h1 (n : ℕ) : D PrimeToPNat.one n = 1 := by
    rw [← coeff_piInf p D PrimeToPNat.one n, hD, PowerSeries.coeff_mk,
      PrimeToPNat.succDecomp_mul_pow_sub_one, ite_eq_left rfl]
  refine Set.infinite_of_injective_forall_mem (s := ((D PrimeToPNat.one).support : Set ℤ))
    Nat.cast_injective (fun n ↦ ?_) (Finset.finite_toSet _)
  rw [Finset.mem_coe, Finsupp.mem_support_iff, h1]
  exact one_ne_zero

private theorem piInf_twistInt_one (D : SpecialCoeff p κ) :
    piInf p (twistInt p 1 D) = PowerSeries.cartier κ p (p - 1) (piInf p D) := by
  ext j
  obtain ⟨a, n, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
  rw [PowerSeries.coeff_cartier, PrimeToPNat.cartier_index, coeff_piInf, coeff_piInf,
    twistInt_apply, Nat.cast_succ]

/-- The map `piInf p` turns the shift by `m : ℕ` of the second index into the `m`-th iterate of the
Cartier operator `PowerSeries.cartier κ p (p - 1)`. When `κ` is a perfect field of characteristic
`p`, this linear operator is the Cartier operator of the paper, which is semilinear for the inverse
of the Frobenius of `κ`, followed by the Frobenius of `κ` on the coefficients
([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem piInf_twistInt (m : ℕ) (D : SpecialCoeff p κ) :
    piInf p (twistInt p (m : ℤ) D) = (PowerSeries.cartier κ p (p - 1))^[m] (piInf p D) := by
  induction m with
  | zero => rw [Nat.cast_zero, twistInt_zero, LinearEquiv.refl_apply, Function.iterate_zero, id]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.cast_succ, twistInt_add, LinearEquiv.trans_apply,
      piInf_twistInt_one]

end ResidueMap

/-! ## The residue of a family against a Laurent series -/

section Residue

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]

theorem le_toNat_neg_order {z : κ⸨X⸩} {m : ℕ} (h : z.coeff (-(m : ℤ)) ≠ 0) :
    m ≤ (-z.order).toNat := by
  have h1 := not_lt.1 fun hlt ↦ h (HahnSeries.coeff_eq_zero_of_lt_order hlt)
  omega

private theorem frobeniusZPow_pow_char (n : ℤ) (c : κ) :
    frobeniusZPow κ p n (c ^ p) = frobeniusZPow κ p (n + 1) c := by
  have h := frobeniusZPow_natCast p 1 c
  rw [Nat.cast_one, pow_one] at h
  rw [frobeniusZPow_add, h]

/-- The column of a Laurent series `z`: the finitely supported function whose value at `(b, r)` is
the image under `frobeniusZPow κ p (-(r : ℤ))` of the coefficient of index `-((b * p ^ r : ℕ) : ℤ)`
of `z`. -/
def laurentColumn (z : κ⸨X⸩) : PrimeToPNat p × ℕ →₀ κ :=
  Finsupp.onFinset
    (PrimeToPNat.finsetLE p (-z.order).toNat ×ˢ Finset.range ((-z.order).toNat + 1))
    (fun br ↦ frobeniusZPow κ p (-(br.2 : ℤ)) (z.coeff (-((br.1 * p ^ br.2 : ℕ) : ℤ))))
    fun _ h ↦ PrimeToPNat.mem_finsetLE_product p
      (le_toNat_neg_order ((RingEquiv.map_ne_zero_iff _).1 h))

/-- The value at `br` of `laurentColumn p z` is the image under `frobeniusZPow κ p (-(br.2 : ℤ))` of
the coefficient of index `-((br.1 * p ^ br.2 : ℕ) : ℤ)` of `z`. -/
theorem laurentColumn_apply (z : κ⸨X⸩) (br : PrimeToPNat p × ℕ) :
    laurentColumn p z br =
      frobeniusZPow κ p (-(br.2 : ℤ)) (z.coeff (-((br.1 * p ^ br.2 : ℕ) : ℤ))) := rfl

private theorem support_laurentColumn_subset (z : κ⸨X⸩) : (laurentColumn p z).support ⊆
    PrimeToPNat.finsetLE p (-z.order).toNat ×ˢ Finset.range ((-z.order).toNat + 1) :=
  Finsupp.support_onFinset_subset

/-- The column of `0` is `0`. -/
theorem laurentColumn_zero : laurentColumn p (0 : κ⸨X⸩) = 0 := by
  ext br
  rw [laurentColumn_apply, HahnSeries.coeff_zero, map_zero, zero_apply]

/-- The column of a Laurent series is additive. -/
theorem laurentColumn_add (z w : κ⸨X⸩) :
    laurentColumn p (z + w) = laurentColumn p z + laurentColumn p w := by
  ext br
  rw [add_apply, laurentColumn_apply, laurentColumn_apply, laurentColumn_apply,
    HahnSeries.coeff_add, map_add]

/-- The column of a Laurent series that lies in `integralPart κ`, that is, of a power series, is
`0`. -/
theorem laurentColumn_eq_zero_of_mem {z : κ⸨X⸩} (hz : z ∈ integralPart κ) :
    laurentColumn p z = 0 := by
  ext br
  rw [laurentColumn_apply, mem_integralPart_iff.1 hz _
    (neg_lt_zero.2 (Int.natCast_pos.2 (PrimeToPNat.mul_pow_pos p br.1 br.2))), map_zero,
    zero_apply]

private theorem laurentColumn_pow_char (z : κ⸨X⸩) : laurentColumn p (z ^ p) =
    Finsupp.mapDomain (fun br : PrimeToPNat p × ℕ ↦ (br.1, br.2 + 1)) (laurentColumn p z) := by
  have he : Function.Injective fun br : PrimeToPNat p × ℕ ↦ (br.1, br.2 + 1) := fun x y h ↦
    Prod.ext (Prod.mk.inj h).1 (Nat.add_right_cancel (Prod.mk.inj h).2)
  ext ⟨b, r⟩
  cases r with
  | zero =>
    have hb : ¬(p : ℤ) ∣ -((b * p ^ 0 : ℕ) : ℤ) := by
      rw [pow_zero, mul_one, dvd_neg, Int.natCast_dvd_natCast]
      exact b.not_dvd
    rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨x, hx⟩ ↦
      Nat.succ_ne_zero _ (congrArg Prod.snd hx), laurentColumn_apply,
      coeff_pow_char_of_not_dvd p z hb, map_zero]
  | succ r =>
    refine Eq.trans ?_ (Finsupp.mapDomain_apply_of_injective he (laurentColumn p z) (b, r)).symm
    have hr : -((b * p ^ (r + 1) : ℕ) : ℤ) = (p : ℤ) * -((b * p ^ r : ℕ) : ℤ) := by
      push_cast
      ring
    rw [laurentColumn_apply, laurentColumn_apply]
    change frobeniusZPow κ p (-((r + 1 : ℕ) : ℤ)) ((z ^ p).coeff (-((b * p ^ (r + 1) : ℕ) : ℤ))) =
      frobeniusZPow κ p (-(r : ℤ)) (z.coeff (-((b * p ^ r : ℕ) : ℤ)))
    rw [hr, coeff_pow_char_mul, frobeniusZPow_pow_char, Nat.cast_succ, neg_add_rev,
      neg_add_cancel_comm]

/-- The coefficients of a family `D` against a Laurent series `z`: the finitely supported function
whose value at `n` is the sum, over the pairs `(b, r)`, of the products of the image under
`frobeniusZPow κ p n` of the coefficient of index `-((b * p ^ r : ℕ) : ℤ)` of `z` and of
`D b (n + r)`. They are the coefficients of the additive map that sends `y : κ` to the value of
`evalPolar p D` at the class of `HahnSeries.C y * z`, as a combination of the powers of the
Frobenius of `κ`. -/
def evalCoeff (D : SpecialCoeff p κ) (z : κ⸨X⸩) : ℤ →₀ κ := colMap p (laurentColumn p z) D

/-- The value at `n` of `evalCoeff p D z` is the sum, over the pairs `br`, of the products of the
image under `frobeniusZPow κ p n` of the coefficient of index `-((br.1 * p ^ br.2 : ℕ) : ℤ)` of `z`
and of `D br.1 (n + br.2)`. -/
theorem evalCoeff_apply (D : SpecialCoeff p κ) (z : κ⸨X⸩) (n : ℤ) :
    evalCoeff p D z n = (laurentColumn p z).sum fun br _ ↦
      frobeniusZPow κ p n (z.coeff (-((br.1 * p ^ br.2 : ℕ) : ℤ))) * D br.1 (n + br.2) := by
  rw [evalCoeff, colMap_apply]
  refine Finsupp.sum_congr fun br _ ↦ ?_
  rw [laurentColumn_apply, ← frobeniusZPow_add, add_neg_cancel_right]

/-- `evalCoeff p D z` is additive in `z`. -/
theorem evalCoeff_add (D : SpecialCoeff p κ) (z w : κ⸨X⸩) :
    evalCoeff p D (z + w) = evalCoeff p D z + evalCoeff p D w := by
  ext n
  rw [add_apply, evalCoeff, evalCoeff, evalCoeff, colMap_apply, colMap_apply, colMap_apply,
    laurentColumn_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by rw [map_zero, zero_mul])
    fun _ _ _ ↦ by rw [map_add, add_mul]

/-- `evalCoeff p D z` is additive in `D`. -/
theorem evalCoeff_add_left (D E : SpecialCoeff p κ) (z : κ⸨X⸩) :
    evalCoeff p (D + E) z = evalCoeff p D z + evalCoeff p E z :=
  map_add (colMap p (laurentColumn p z)) D E

/-- `evalCoeff p D z` commutes with the multiplication of `D` by `c : κ`. -/
theorem evalCoeff_smul_left (c : κ) (D : SpecialCoeff p κ) (z : κ⸨X⸩) :
    evalCoeff p (c • D) z = c • evalCoeff p D z :=
  map_smul (colMap p (laurentColumn p z)) c D

/-- For a family `D`, a Laurent series `z` and `y : κ`, the value of `evalPolar p D` at the class of
`HahnSeries.C y * z` is the value at `y` of the combination of the powers of the Frobenius of `κ`
with coefficients `evalCoeff p D z`. -/
theorem sigmaPoly_evalCoeff (D : SpecialCoeff p κ) (z : κ⸨X⸩) (y : κ) :
    sigmaPoly p (evalCoeff p D z) y =
      evalPolar p D (ArtinSchreierPolarQuotient.mk p (integralPart κ) (HahnSeries.C y * z)) := by
  have hw (i : ℤ) : (HahnSeries.C y * z).coeff i = y * z.coeff i := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hs : (coordFinsupp p (HahnSeries.C y * z)).support ⊆
      PrimeToPNat.finsetLE p (-z.order).toNat := fun a ha ↦ by
    rw [Finsupp.mem_support_iff, coordFinsupp_apply] at ha
    obtain ⟨s, hs⟩ := not_forall.1 fun h ↦ ha (artinSchreierCoord_eq_zero_of_forall p a h)
    rw [hw] at hs
    exact (Finset.mem_product.1 (PrimeToPNat.mem_finsetLE_product p
      (le_toNat_neg_order (right_ne_zero_of_mul hs)))).1
  rw [evalCoeff, sigmaPoly_colMap, evalPolar_mk]
  refine (Finsupp.sum_of_support_subset _ (support_laurentColumn_subset p z) _
    fun _ _ ↦ by rw [zero_mul, map_zero]).trans ?_
  refine ((Finset.sum_product _ _ _).trans (Finset.sum_congr rfl fun a _ ↦ ?_)).trans
    (Finsupp.sum_of_support_subset _ hs _ fun _ _ ↦ map_zero _).symm
  have hz (s : ℕ) (h : (-z.order).toNat + 1 ≤ s) :
      (HahnSeries.C y * z).coeff (-((a * p ^ s : ℕ) : ℤ)) = 0 := by
    rw [hw, coeff_neg_mul_pow_eq_zero_of_le p a z s h, mul_zero]
  rw [coordFinsupp_apply, artinSchreierCoord_eq_sum_of_forall p a hz, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [laurentColumn_apply, hw, ← frobeniusZPow_neg_natCast, map_mul (frobeniusZPow κ p _), mul_comm]

private theorem evalCoeff_single_zero (D : SpecialCoeff p κ) (b : PrimeToPNat p) (k : ℕ) (c : κ) :
    evalCoeff p D (HahnSeries.single (-((b * p ^ k : ℕ) : ℤ)) c) 0 = c * D b k := by
  rw [evalCoeff_apply, Finsupp.sum, Finset.sum_eq_single (b, k)]
  · rw [HahnSeries.coeff_single_same, frobeniusZPow_zero, RingEquiv.refl_apply, zero_add]
  · intro br _ hne
    have h1 : -((br.1 * p ^ br.2 : ℕ) : ℤ) ≠ -((b * p ^ k : ℕ) : ℤ) := fun h ↦ by
      have h2 := PrimeToPNat.eq_of_mul_pow_eq (Nat.cast_inj.1 (neg_inj.1 h))
      exact hne (Prod.ext h2.1 h2.2)
    rw [HahnSeries.coeff_single_of_ne h1, map_zero, zero_mul]
  · intro h
    have h0 := Finsupp.notMem_support_iff.1 h
    rw [laurentColumn_apply, HahnSeries.coeff_single_same] at h0
    rw [HahnSeries.coeff_single_same, (RingEquiv.map_eq_zero_iff _).1 h0, map_zero, zero_mul]

/-- The coefficient of index `0` of `evalCoeff p D z` is the residue of the product of the Laurent
series `z` and the differential `piInf p D`: the coefficient of index `-1` of the product of `z` and
the power series `piInf p D`. -/
theorem evalCoeff_zero (D : SpecialCoeff p κ) (z : κ⸨X⸩) :
    evalCoeff p D z 0 = (z * (piInf p D : κ⸨X⸩)).coeff (-1) := by
  -- the difference of the two sides is additive in `z`
  let Δ : κ⸨X⸩ →+ κ := AddMonoidHom.mk'
    (fun z ↦ evalCoeff p D z 0 - (z * (piInf p D : κ⸨X⸩)).coeff (-1)) fun z w ↦ by
      simp only [evalCoeff_add, add_apply, add_mul, HahnSeries.coeff_add, add_sub_add_comm]
  have hΔ (z : κ⸨X⸩) : Δ z = evalCoeff p D z 0 - (z * (piInf p D : κ⸨X⸩)).coeff (-1) := rfl
  suffices h : Δ z = 0 from sub_eq_zero.1 ((hΔ z).symm.trans h)
  -- it vanishes on the power series
  have h1 (g : κ⟦X⟧) : Δ (HahnSeries.ofPowerSeries ℤ κ g) = 0 := by
    rw [hΔ, evalCoeff_apply, laurentColumn_eq_zero_of_mem p (coe_mem_integralPart g),
      Finsupp.sum_zero_index, ← map_mul (HahnSeries.ofPowerSeries ℤ κ),
      mem_integralPart_iff.1 (coe_mem_integralPart _) (-1) (by norm_num), sub_zero]
  -- and on the monomials of negative degree
  have h2 (i : ℕ) (c : κ) : Δ (HahnSeries.single (-((i + 1 : ℕ) : ℤ)) c) = 0 := by
    obtain ⟨b, k, hbk⟩ := PrimeToPNat.exists_eq_mul_pow p (i + 1) i.succ_ne_zero
    have h3 : (-1 : ℤ) = (i : ℤ) + -((b * p ^ k : ℕ) : ℤ) := by
      rw [← hbk]
      push_cast
      ring
    have hi : i = b * p ^ k - 1 := by rw [← hbk, Nat.add_sub_cancel]
    rw [hΔ, hbk, evalCoeff_single_zero, h3, HahnSeries.coeff_single_mul_add,
      LaurentSeries.coeff_coe_powerSeries, hi, coeff_piInf, sub_self]
  -- and `z` is the sum of its polar part and of a power series
  rw [eq_sum_single_add_ofPowerSeries z, map_add, map_sum, h1, add_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = -((i + 1 : ℕ) : ℤ) :=
    ⟨(-j - 1).toNat, by have := (Finset.mem_Ico.1 hj).2; omega⟩
  exact h2 i _

/-- Replacing the Laurent series `z` by `z ^ p` shifts the coefficients `evalCoeff p D z` by `1`. -/
theorem evalCoeff_pow_char (D : SpecialCoeff p κ) (z : κ⸨X⸩) (k : ℤ) :
    evalCoeff p D (z ^ p) k = evalCoeff p D z (k + 1) := by
  rw [evalCoeff, evalCoeff, colMap_apply, colMap_apply, laurentColumn_pow_char]
  refine (Finsupp.sum_mapDomain_index (fun _ ↦ by rw [map_zero, zero_mul])
    fun _ _ _ ↦ by rw [map_add, add_mul]).trans (Finsupp.sum_congr fun br _ ↦ ?_)
  have h : k + ((br.2 + 1 : ℕ) : ℤ) = k + 1 + br.2 := by
    push_cast
    ring
  change frobeniusZPow κ p (k + ((br.2 + 1 : ℕ) : ℤ)) _ * D br.1 (k + ((br.2 + 1 : ℕ) : ℤ)) = _
  rw [h]

/-- Replacing the Laurent series `z` by `z ^ p ^ n` shifts the coefficients `evalCoeff p D z` by
`n`. -/
theorem evalCoeff_pow_char_pow (D : SpecialCoeff p κ) (z : κ⸨X⸩) (k : ℤ) (n : ℕ) :
    evalCoeff p D (z ^ p ^ n) k = evalCoeff p D z (k + n) := by
  induction n generalizing k with
  | zero => rw [pow_zero, pow_one, Nat.cast_zero, add_zero]
  | succ n ih =>
    rw [pow_succ, pow_mul, evalCoeff_pow_char, ih, Nat.cast_succ, add_assoc, add_comm (1 : ℤ)]

end Residue

/-! ## The map on differentials that a column array defines -/

section ArrayInf

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]

/-- The linear endomorphism of `κ⟦X⟧` that a column array `A` defines: the coefficient of index
`(b : ℕ) * p ^ k - 1` of `arrayInf p A f` is the sum, over the pairs `(a, m)`, of the products of
`frobeniusZPow κ p ((k + m : ℕ) : ℤ) (A b (a, m))` and of the coefficient of index
`(a : ℕ) * p ^ (k + m) - 1` of `f`. It is the map $f_{K K' \infty}$ of the paper on the
differentials, which formula (3.1) of the paper gives: it sends the monomial of exponent
`(a : ℕ) * p ^ n - 1` to the sum, over `b` and `m ≤ n`, of the monomials of exponent
`(b : ℕ) * p ^ (n - m) - 1` with coefficient `frobeniusZPow κ p n (A b (a, m))`, the entry
`A b (a, m)` being the paper's $\alpha_{a, b, -m}$ ([Abrashkin 2010, §3.3][Abrashkin2010]). -/
def arrayInf (A : ColArray p κ) : κ⟦X⟧ →ₗ[κ] κ⟦X⟧ where
  toFun f := PowerSeries.mk fun j ↦ (A (PrimeToPNat.succDecomp p j).1).sum fun am c ↦
    frobeniusZPow κ p (((PrimeToPNat.succDecomp p j).2 + am.2 : ℕ) : ℤ) c *
      PowerSeries.coeff ((am.1 : ℕ) * p ^ ((PrimeToPNat.succDecomp p j).2 + am.2) - 1) f
  map_add' f g := by
    ext j
    simp only [PowerSeries.coeff_mk, map_add, mul_add, Finsupp.sum_add]
  map_smul' r f := by
    ext j
    simp only [PowerSeries.coeff_mk, map_smul, smul_eq_mul, RingHom.id_apply, Finsupp.mul_sum,
      mul_left_comm]

private theorem arrayInf_eq (A : ColArray p κ) (f : κ⟦X⟧) :
    arrayInf p A f = PowerSeries.mk fun j ↦ (A (PrimeToPNat.succDecomp p j).1).sum fun am c ↦
      frobeniusZPow κ p (((PrimeToPNat.succDecomp p j).2 + am.2 : ℕ) : ℤ) c *
        PowerSeries.coeff ((am.1 : ℕ) * p ^ ((PrimeToPNat.succDecomp p j).2 + am.2) - 1) f := rfl

/-- The coefficient of index `(b : ℕ) * p ^ k - 1` of `arrayInf p A f` is the sum, over the pairs
`am`, of the products of `frobeniusZPow κ p ((k + am.2 : ℕ) : ℤ) (A b am)` and of the coefficient of
index `(am.1 : ℕ) * p ^ (k + am.2) - 1` of `f`. -/
theorem coeff_arrayInf (A : ColArray p κ) (b : PrimeToPNat p) (k : ℕ) (f : κ⟦X⟧) :
    PowerSeries.coeff ((b : ℕ) * p ^ k - 1) (arrayInf p A f) = (A b).sum fun am c ↦
      frobeniusZPow κ p ((k + am.2 : ℕ) : ℤ) c *
        PowerSeries.coeff ((am.1 : ℕ) * p ^ (k + am.2) - 1) f := by
  rw [arrayInf_eq, PowerSeries.coeff_mk, PrimeToPNat.succDecomp_mul_pow_sub_one]

/-- The map `piInf p` intertwines the endomorphism `arrayMap p A` of the module of special
coefficients and the endomorphism `arrayInf p A` of the power series. This is the first condition on
an admissible system in the paper, on the module that `SpecialCoeff p κ` models
([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem piInf_arrayMap (A : ColArray p κ) (D : SpecialCoeff p κ) :
    piInf p (arrayMap p A D) = arrayInf p A (piInf p D) := by
  ext j
  obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
  rw [coeff_piInf, coeff_arrayInf, arrayMap_apply, colMap_apply]
  refine Finsupp.sum_congr fun am _ ↦ ?_
  rw [coeff_piInf, Nat.cast_add]

/-- Let `A` be a column array whose entries `A b (a, m)` vanish unless `(a : ℕ) * p ^ m ≤ b`. If
`PowerSeries.X ^ r` divides `f`, then it divides `arrayInf p A f`. This is the third condition on an
admissible system in the paper ([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem X_pow_dvd_arrayInf {A : ColArray p κ}
    (hA : ∀ b a m, A b (a, m) ≠ 0 → (a : ℕ) * p ^ m ≤ b) {r : ℕ} {f : κ⟦X⟧}
    (h : (PowerSeries.X : κ⟦X⟧) ^ r ∣ f) : (PowerSeries.X : κ⟦X⟧) ^ r ∣ arrayInf p A f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro j hj
  obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
  rw [coeff_arrayInf, Finsupp.sum]
  refine Finset.sum_eq_zero fun am ham ↦ ?_
  rw [h _ (lt_of_le_of_lt (Nat.sub_le_sub_right (PrimeToPNat.mul_pow_add_le p
    (hA b am.1 am.2 (Finsupp.mem_support_iff.1 ham)) k) 1) hj), mul_zero]

/-- The endomorphism `arrayInf p A` commutes with the Cartier operator
`PowerSeries.cartier κ p (p - 1)`, up to the Frobenius of `κ` on the entries of `A`. Since the
kernel of this operator consists of the derivatives, `arrayInf p A` sends the derivatives to
derivatives. The commutation is the second condition on an admissible system in the paper, which
holds here for every column array `A` ([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem cartier_arrayInf (A : ColArray p κ) (f : κ⟦X⟧) :
    PowerSeries.cartier κ p (p - 1) (arrayInf p A f) =
      arrayInf p (fun b ↦ Finsupp.mapRange (frobeniusEquiv κ p) (map_zero _) (A b))
        (PowerSeries.cartier κ p (p - 1) f) := by
  ext j
  obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
  rw [PowerSeries.coeff_cartier, PrimeToPNat.cartier_index, coeff_arrayInf, coeff_arrayInf]
  refine Eq.trans (Finsupp.sum_congr fun am _ ↦ ?_)
    (Finsupp.sum_mapRange_index fun _ ↦ by rw [map_zero, zero_mul]).symm
  rw [PowerSeries.coeff_cartier, PrimeToPNat.cartier_index, frobeniusEquiv_def,
    frobeniusZPow_pow_char, add_right_comm k 1 am.2, Nat.cast_succ]

section Bijectivity

variable {p} {A : ColArray p κ} {F : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ}

/-- A map `T` from `κ⟦X⟧` to itself is bijective when the coefficient of index `j` of `T f` is the
sum of a nonzero multiple of that of `f` and of a term that depends only on the coefficients of `f`
of index below `j`. -/
private theorem bijective_of_triangular {T : κ⟦X⟧ → κ⟦X⟧} (d : ℕ → κ) (R : ℕ → κ⟦X⟧ → κ)
    (hd : ∀ j, d j ≠ 0)
    (hT : ∀ j f, PowerSeries.coeff j (T f) = d j * PowerSeries.coeff j f + R j f)
    (hR : ∀ j f g, (∀ i < j, PowerSeries.coeff i f = PowerSeries.coeff i g) → R j f = R j g) :
    Function.Bijective T := by
  refine ⟨fun f g h ↦ PowerSeries.ext fun j ↦ ?_, fun g ↦ ?_⟩
  · induction j using Nat.strong_induction_on with
    | _ j ih =>
      have hj := congrArg (PowerSeries.coeff j) h
      rw [hT, hT, hR j f g ih] at hj
      exact mul_left_cancel₀ (hd j) (add_right_cancel hj)
  · have wf : WellFounded fun i j : ℕ ↦ i < j := wellFounded_lt
    let F (j : ℕ) (r : ∀ i : ℕ, i < j → κ) : κ := (d j)⁻¹ *
      (PowerSeries.coeff j g - R j (PowerSeries.mk fun i ↦ if h : i < j then r i h else 0))
    have hF (j : ℕ) : wf.fix F j =
        (d j)⁻¹ * (PowerSeries.coeff j g - R j (PowerSeries.mk (wf.fix F))) := by
      rw [wf.fix_eq F j]
      refine congrArg (fun x ↦ (d j)⁻¹ * (PowerSeries.coeff j g - x)) (hR j _ _ fun i hi ↦ ?_)
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, dite_eq_left hi]
    refine ⟨PowerSeries.mk (wf.fix F), PowerSeries.ext fun j ↦ ?_⟩
    rw [hT, PowerSeries.coeff_mk, hF j, mul_inv_cancel_left₀ (hd j), sub_add_cancel]

/-- The endomorphism `arrayInf p A` of the power series that a special column array `A` defines is
bijective: the paper requires the map on the differentials of an admissible system to be an
isomorphism ([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem IsSpecialArray.arrayInf_bijective (hA : IsSpecialArray p A) :
    Function.Bijective (arrayInf p A) := by
  refine bijective_of_triangular
    (fun j ↦ frobeniusZPow κ p (PrimeToPNat.succDecomp p j).2
      (A (PrimeToPNat.succDecomp p j).1 ((PrimeToPNat.succDecomp p j).1, 0)))
    (fun j f ↦ ∑ am ∈ (A (PrimeToPNat.succDecomp p j).1).support.erase
        ((PrimeToPNat.succDecomp p j).1, 0),
      frobeniusZPow κ p (((PrimeToPNat.succDecomp p j).2 + am.2 : ℕ) : ℤ)
          (A (PrimeToPNat.succDecomp p j).1 am) *
        PowerSeries.coeff ((am.1 : ℕ) * p ^ ((PrimeToPNat.succDecomp p j).2 + am.2) - 1) f)
    (fun j ↦ (RingEquiv.map_ne_zero_iff _).2 (hA.2 _)) (fun j f ↦ ?_) fun j f g h ↦ ?_
  · obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
    rw [coeff_arrayInf, PrimeToPNat.succDecomp_mul_pow_sub_one, Finsupp.sum,
      ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.2 (hA.2 b))]
    rfl
  · obtain ⟨b, k, rfl⟩ := PrimeToPNat.exists_eq_mul_pow_sub_one p j
    rw [PrimeToPNat.succDecomp_mul_pow_sub_one]
    refine Finset.sum_congr rfl fun am ham ↦ ?_
    rw [h _ (PrimeToPNat.mul_pow_add_sub_one_lt p (hA.1 b am.1 am.2
      (Finsupp.mem_support_iff.1 (Finset.mem_erase.1 ham).2)) (Finset.mem_erase.1 ham).1 k)]

variable (p) in
/-- The linear endomorphism of `κ⟦X⟧` attached to a linear endomorphism `F` of the module of special
coefficients: the one that the column array of `F` defines. For a special admissible `F`, it is the
map $f_{K K' \infty}$ of the paper ([Abrashkin 2010, §3.3][Abrashkin2010]). -/
def infMap (F : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ) : κ⟦X⟧ →ₗ[κ] κ⟦X⟧ :=
  arrayInf p (arrayOf p F)

/-- For a special admissible endomorphism `F` of the module of special coefficients, the map
`piInf p` intertwines `F` and `infMap p F`. -/
theorem IsSpecialAdmissible.piInf_apply (h : IsSpecialAdmissible p F) (D : SpecialCoeff p κ) :
    piInf p (F D) = infMap p F (piInf p D) :=
  (congrArg (fun G ↦ piInf p (G D)) h.2).trans (piInf_arrayMap p _ D)

/-- For a special admissible endomorphism `F` of the module of special coefficients, the map
`infMap p F` is bijective. -/
theorem IsSpecialAdmissible.infMap_bijective (h : IsSpecialAdmissible p F) :
    Function.Bijective (infMap p F) :=
  h.1.arrayInf_bijective

/-- Let `F` be a special admissible endomorphism of the module of special coefficients, and let `g`
be a linear endomorphism of `κ⟦X⟧` such that `piInf p` intertwines `F` and `g`, and such that `g f`
is divisible by `PowerSeries.X ^ r` whenever `f` is. Then `g` is `infMap p F`: the map on the
differentials of an admissible system is determined by the system
([Abrashkin 2010, §3.3][Abrashkin2010]). -/
theorem eq_infMap_of_forall (h : IsSpecialAdmissible p F) (g : κ⟦X⟧ →ₗ[κ] κ⟦X⟧)
    (hg : ∀ D, piInf p (F D) = g (piInf p D))
    (hg3 : ∀ (r : ℕ) (f : κ⟦X⟧),
      (PowerSeries.X : κ⟦X⟧) ^ r ∣ f → (PowerSeries.X : κ⟦X⟧) ^ r ∣ g f) :
    g = infMap p F := by
  refine LinearMap.ext fun f ↦ sub_eq_zero.1 (PowerSeries.ext fun j ↦ ?_)
  obtain ⟨D, hD⟩ := exists_X_pow_dvd_sub_piInf p f (j + 1)
  have h1 : g f - infMap p F f = g (f - piInf p D) - infMap p F (f - piInf p D) := by
    rw [map_sub, map_sub, ← hg, ← h.piInf_apply, sub_sub_sub_cancel_right]
  rw [h1, map_zero]
  exact PowerSeries.X_pow_dvd_iff.1 (dvd_sub (hg3 _ _ hD) (X_pow_dvd_arrayInf p h.1.1 hD)) j
    (Nat.lt_succ_self j)

end Bijectivity

end ArrayInf

end LocalFieldReconstruction
