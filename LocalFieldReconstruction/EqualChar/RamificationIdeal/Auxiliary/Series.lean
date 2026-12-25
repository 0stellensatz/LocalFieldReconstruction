module

public import Mathlib

/-!
# The parameters and the auxiliary series of Abrashkin's auxiliary field

The ramification half of the local analogue of the Grothendieck conjecture compares a local field K
of characteristic `p` with an auxiliary field K₁, of degree `P.q` over K, whose Herbrand function
has a single corner point ([Abrashkin 2010, §4.3][Abrashkin2010]). This file holds the arithmetic of
its parameters, and the power series over `ℤ_[p]` that its construction and the computation of its
liftings use. It has no fields and no Witt vectors.

A term `P : AuxData p` records the parameters `P.Nstar` and `P.mstar` of the paper, with
`1 ≤ P.Nstar` and `P.mstar` positive and prime to `p`. From them come `P.q = p ^ P.Nstar`, the
greatest common divisor `P.d` of `P.mstar` and `P.q - 1`, the quotients `P.m = P.mstar / P.d` and
`P.n = (P.q - 1) / P.d`, and the corner point `P.rstar = P.m / P.n`, a rational number equal to
`(P.mstar : ℚ) / (P.q - 1)`. Above the corner point the inverse Herbrand function of K₁ over K is
`P.psiStar`, which sends `w` to `P.rstar + P.q * (w - P.rstar) = P.q * w - P.mstar`.

The integers `P.m` and `P.n` are prime to `p`, so `P.rstar` is a unit `P.rstarP` of `ℤ_[p]`. The
series `P.auxSeries`, called G below, is the binomial series of exponent minus the inverse of
`P.rstarP`, with `X` replaced by `C P.rstarP * X`: in a variable Y, with r the image of `P.rstar`,
the series (1+rY)^(−1/r). Its constant coefficient is `1` and its linear coefficient `-1`, and
`P.auxSeries ^ P.m * (1 + C P.rstarP * X) ^ P.n = 1`. Along a ring homomorphism to a ring `R` of
characteristic `p`, `P.rstarP` goes to `-(P.mstar : R)`. For `a : ℕ` the series `P.auxE a` is the
inverse of `P.auxSeries ^ a`, and the series `P.auxEs a s` are those of the paper
([Abrashkin 2010, §4.5][Abrashkin2010]): `P.auxE a - 1` for `s = 0`, and for `s ≥ 1` the difference
of `P.auxE a ^ p ^ s` and the `p ^ (s - 1)`-th power of `P.auxE a` with `X` replaced by `X ^ p`. The
power `P.auxE a ^ p ^ M - 1` is the sum over `s ≤ M` of the series `P.auxEs a s` with `X` replaced
by `X ^ p ^ (M - s)`, and every coefficient of `P.auxEs a s` lies in the ideal
`Ideal.span {(p : ℤ_[p]) ^ s}`, the constant one being `0` and the linear one `p ^ s * a`.

## Main definitions

* `LocalFieldReconstruction.AuxData`: the parameters `P.Nstar` and `P.mstar`, with the derived
  `P.q`, `P.d`, `P.m`, `P.n` and `P.rstar`.
* `LocalFieldReconstruction.AuxData.psiStar`: the inverse Herbrand function of K₁ over K above its
  corner point.
* `LocalFieldReconstruction.AuxData.rstarP`: `P.rstar` as a `p`-adic integer.
* `LocalFieldReconstruction.AuxData.auxSeries`: the series G.
* `LocalFieldReconstruction.AuxData.auxE`: the inverse of the `a`-th power of G.
* `LocalFieldReconstruction.AuxData.auxEs`: the series of the telescoping decomposition of
  `P.auxE a ^ p ^ M - 1`.

## Main statements

* `LocalFieldReconstruction.AuxData.q_sub_one_eq`, `LocalFieldReconstruction.AuxData.mstar_eq`,
  `LocalFieldReconstruction.AuxData.coprime_m_n` and
  `LocalFieldReconstruction.AuxData.m_add_mstar_mul_n`: the arithmetic of the parameters.
* `LocalFieldReconstruction.AuxData.rstar_mul`: `P.rstar * (P.q - 1) = P.mstar`.
* `LocalFieldReconstruction.AuxData.psiStar_eq`, `LocalFieldReconstruction.AuxData.psiStar_sub_self`
  and `LocalFieldReconstruction.AuxData.lt_psiStar`: the function `P.psiStar`.
* `LocalFieldReconstruction.AuxData.constantCoeff_auxSeries`,
  `LocalFieldReconstruction.AuxData.coeff_one_auxSeries`,
  `LocalFieldReconstruction.AuxData.auxSeries_pow_mul` and
  `LocalFieldReconstruction.AuxData.map_auxSeries_pow_mul`: the properties of G that the
  construction of K₁ uses.
* `LocalFieldReconstruction.AuxData.auxE_mul_auxSeries_pow`: `P.auxE a` is the inverse of
  `P.auxSeries ^ a`.
* `LocalFieldReconstruction.AuxData.auxE_pow_sub_one_eq_sum`: the telescoping identity.
* `LocalFieldReconstruction.AuxData.coeff_auxEs_mem`,
  `LocalFieldReconstruction.AuxData.pow_dvd_auxEs`,
  `LocalFieldReconstruction.AuxData.constantCoeff_auxEs` and
  `LocalFieldReconstruction.AuxData.coeff_one_auxEs`: the coefficients of `P.auxEs a s`.
* `LocalFieldReconstruction.pow_dvd_pow_pow_sub_expand_pow` and
  `LocalFieldReconstruction.coeff_pow_pow_sub_expand_pow_mem`: for every power series `h` over
  `ℤ_[p]`, `p ^ (s + 1)` divides the difference of `h ^ p ^ (s + 1)` and the `p ^ s`-th power of `h`
  with `X` replaced by `X ^ p`.

## Implementation notes

* The paper describes K₁ through the generalized Artin–Hasse exponential E(b, ·): a uniformizer t₁
  of K₁ satisfies t₁^q · E(−1, t₁^m) = t for the uniformizer t of K, where q is `P.q` and m is
  `P.mstar`, and the series E_s(a, ·) are built from E(a, ·), the inverse of the `a`-th power of
  E(−1, ·) ([Abrashkin 2010, §4.3.1][Abrashkin2010], [Abrashkin 2010, §4.5][Abrashkin2010]). Here
  E(−1, ·) is replaced by G, and E(a, ·) by `P.auxE a`. The later steps use only the properties of G
  stated here, the telescoping identity and the bounds on the coefficients of `P.auxEs a s`; the
  last two hold for every power series over `ℤ_[p]` with constant coefficient `1`. The advantage of
  G is that `AuxData.auxSeries_pow_mul` is a polynomial relation, which gives the minimal polynomial
  of a generator of K₁ over K.
* G is `PowerSeries.binomialSeries` over the binomial ring `ℤ_[p]` (`PadicInt.instBinomialRing`),
  rescaled by `PowerSeries.rescale`: the exponents are `p`-adic integers, and
  `PowerSeries.binomialSeries_add` turns their sums into products.
* `ℤ_[p]` has no `Inv` instance, so the inverses of the units `P.n` and `P.rstarP` of `ℤ_[p]` are
  written with `IsUnit.unit`.
* The series `P.auxEs a s` are indexed as in the paper, so that the identity
  `AuxData.auxE_pow_sub_one_eq_sum` telescopes. The paper gives the linear coefficient of E_s(b, ·)
  as p^s ([Abrashkin 2010, §4.5][Abrashkin2010]); it is p^s · b, as `AuxData.coeff_one_auxEs`
  states.
* The bound on the coefficients of `P.auxEs a s` is stated coefficientwise, by membership in
  `Ideal.span {(p : ℤ_[p]) ^ s}`, and as the divisibility `AuxData.pow_dvd_auxEs`. Both come from
  `pow_dvd_pow_pow_sub_expand_pow`, which holds for every power series over `ℤ_[p]` and so lives
  outside the namespace `AuxData`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open PowerSeries

namespace LocalFieldReconstruction

/-- The parameters of Abrashkin's auxiliary field: a positive integer `Nstar`, with `p ^ Nstar` the
degree of the field, and a positive integer `mstar` prime to `p`, which sets the corner point
`(mstar : ℚ) / (p ^ Nstar - 1)` of its Herbrand function
([Abrashkin 2010, §4.3.1][Abrashkin2010]). -/
structure AuxData (p : ℕ) where
  /-- The exponent of the degree `p ^ Nstar` of the auxiliary field. -/
  Nstar : ℕ
  /-- The numerator of the corner point `(mstar : ℚ) / (p ^ Nstar - 1)`. -/
  mstar : ℕ
  /-- The exponent `Nstar` is positive. -/
  one_le_Nstar : 1 ≤ Nstar
  /-- The numerator `mstar` is positive. -/
  mstar_pos : 0 < mstar
  /-- The numerator `mstar` is prime to `p`. -/
  not_dvd_mstar : ¬ p ∣ mstar

namespace AuxData

/-! ## The parameters -/

section Parameters

variable {p : ℕ} (P : AuxData p)

/-- The degree `p ^ P.Nstar` of the auxiliary field. -/
def q : ℕ := p ^ P.Nstar

/-- The greatest common divisor of `P.mstar` and `P.q - 1`. -/
def d : ℕ := Nat.gcd P.mstar (P.q - 1)

/-- The quotient `P.mstar / P.d`. -/
def m : ℕ := P.mstar / P.d

/-- The quotient `(P.q - 1) / P.d`. -/
def n : ℕ := (P.q - 1) / P.d

/-- The corner point `P.m / P.n`, equal to `(P.mstar : ℚ) / (P.q - 1)` (`AuxData.rstar_mul`). -/
def rstar : ℚ := (P.m : ℚ) / P.n

/-- `P.d` divides `P.q - 1`, with quotient `P.n`. -/
theorem q_sub_one_eq : P.q - 1 = P.d * P.n :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm

/-- `P.d` divides `P.mstar`, with quotient `P.m`. -/
theorem mstar_eq : P.mstar = P.d * P.m :=
  (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

/-- `P.d` is positive, since `P.mstar` is. -/
theorem d_pos : 0 < P.d :=
  Nat.gcd_pos_of_pos_left _ P.mstar_pos

/-- `P.m` and `P.n` are coprime. -/
theorem coprime_m_n : Nat.Coprime P.m P.n :=
  Nat.coprime_div_gcd_div_gcd P.d_pos

/-- `P.m` is positive, since `P.mstar` is. -/
theorem m_pos : 0 < P.m :=
  Nat.pos_of_ne_zero fun h ↦ P.mstar_pos.ne' (by rw [P.mstar_eq, h, mul_zero])

/-- `P.m` is prime to `p`, since it divides `P.mstar`. -/
theorem not_dvd_m : ¬ p ∣ P.m :=
  fun h ↦ P.not_dvd_mstar (P.mstar_eq ▸ dvd_mul_of_dvd_right h _)

/-- `P.d` is prime to `p`, since it divides `P.mstar`. -/
theorem not_dvd_d : ¬ p ∣ P.d :=
  fun h ↦ P.not_dvd_mstar (P.mstar_eq ▸ dvd_mul_of_dvd_left h _)

/-- The inverse Herbrand function of the auxiliary field above its corner point `P.rstar`, which
sends `w` to `P.rstar + P.q * (w - P.rstar)` ([Abrashkin 2010, §4.3.1][Abrashkin2010]). -/
def psiStar (w : ℝ) : ℝ := P.rstar + P.q * (w - P.rstar)

/-- `P.psiStar` moves `w` by `P.q - 1` times the distance from `w` to the corner point. -/
theorem psiStar_sub_self (w : ℝ) : P.psiStar w - w = (P.q - 1) * (w - P.rstar) := by
  unfold psiStar
  ring

/-- The corner point `P.rstar` is a fixed point of `P.psiStar`. -/
theorem psiStar_rstar : P.psiStar P.rstar = P.rstar := by
  simp [psiStar]

variable [hp : Fact p.Prime]

/-- The degree `P.q` is greater than `1`. -/
theorem one_lt_q : 1 < P.q :=
  Nat.one_lt_pow (by have := P.one_le_Nstar; omega) hp.out.one_lt

/-- `P.q = P.d * P.n + 1`. -/
theorem q_eq : P.q = P.d * P.n + 1 := by
  have := P.one_lt_q
  have := P.q_sub_one_eq
  omega

/-- `P.n` is positive, since `P.q - 1` is. -/
theorem n_pos : 0 < P.n :=
  Nat.pos_of_ne_zero fun h ↦ by
    have := P.one_lt_q
    have := P.q_sub_one_eq
    rw [h, mul_zero] at this
    omega

/-- `P.q - 1` is prime to `p`, since `p` divides `P.q`. -/
theorem not_dvd_q_sub_one : ¬ p ∣ P.q - 1 := by
  intro h
  have hq : p ∣ P.q := dvd_pow_self p (by have := P.one_le_Nstar; omega)
  rw [← Nat.sub_add_cancel P.one_lt_q.le] at hq
  exact hp.out.not_dvd_one ((Nat.dvd_add_right h).mp hq)

/-- `P.n` is prime to `p`, since it divides `P.q - 1`. -/
theorem not_dvd_n : ¬ p ∣ P.n :=
  fun h ↦ P.not_dvd_q_sub_one (P.q_sub_one_eq ▸ dvd_mul_of_dvd_right h _)

/-- `P.m + P.mstar * P.n = P.m * P.q`: with `P.mstar = P.d * P.m`, this is `P.q = 1 + P.d * P.n`. -/
theorem m_add_mstar_mul_n : P.m + P.mstar * P.n = P.m * P.q := by
  rw [P.mstar_eq, P.q_eq]
  ring

/-- `P.m` is coprime to the power `P.q` of `p`. -/
theorem coprime_m_q : Nat.Coprime P.m P.q :=
  Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr P.not_dvd_m).symm

/-- The corner point `P.rstar` is `(P.mstar : ℚ) / (P.q - 1)`. -/
theorem rstar_mul : P.rstar * (P.q - 1) = P.mstar := by
  have hn : (P.n : ℚ) ≠ 0 := by exact_mod_cast P.n_pos.ne'
  rw [rstar, P.mstar_eq, P.q_eq]
  push_cast
  field_simp
  ring

/-- The corner point `P.rstar` is positive. -/
theorem rstar_pos : 0 < P.rstar :=
  div_pos (by exact_mod_cast P.m_pos) (by exact_mod_cast P.n_pos)

/-- `P.psiStar w = P.q * w - P.mstar`, by `AuxData.rstar_mul`. -/
theorem psiStar_eq (w : ℝ) : P.psiStar w = P.q * w - P.mstar := by
  have h : (P.rstar : ℝ) * (P.q - 1) = P.mstar := by exact_mod_cast P.rstar_mul
  unfold psiStar
  linear_combination -h

/-- `P.psiStar` is strictly increasing. -/
theorem strictMono_psiStar : StrictMono P.psiStar := by
  intro x y hxy
  have hq : (0 : ℝ) < P.q := by exact_mod_cast P.one_lt_q.trans' zero_lt_one
  unfold psiStar
  gcongr

/-- Above the corner point, `P.psiStar` moves `w` up. -/
theorem lt_psiStar {w : ℝ} (h : (P.rstar : ℝ) < w) : w < P.psiStar w := by
  have hq : (1 : ℝ) < P.q := by exact_mod_cast P.one_lt_q
  have := P.psiStar_sub_self w
  nlinarith

end Parameters

end AuxData

/-! ## A congruence for power series over `ℤ_[p]` -/

section Congruence

variable {p : ℕ} [hp : Fact p.Prime]

/-- A power series over `ℤ_[p]` all of whose coefficients are divisible by `p` is divisible by
`p`. -/
private theorem natCast_dvd_of_forall_dvd_coeff {f : PowerSeries ℤ_[p]}
    (hf : ∀ i, (p : ℤ_[p]) ∣ coeff i f) : (p : PowerSeries ℤ_[p]) ∣ f := by
  have hf' : ∀ i, ∃ c, coeff i f = (p : ℤ_[p]) * c := hf
  choose c hc using hf'
  refine ⟨PowerSeries.mk c, ?_⟩
  ext i
  rw [← map_natCast (C (R := ℤ_[p])), coeff_C_mul, coeff_mk, hc i]

/-- The coefficients of a power series over `ℤ_[p]` divisible by `p ^ k` lie in the ideal
`Ideal.span {(p : ℤ_[p]) ^ k}`. -/
private theorem coeff_mem_span_of_dvd {f : PowerSeries ℤ_[p]} {k : ℕ}
    (hf : (p : PowerSeries ℤ_[p]) ^ k ∣ f) (i : ℕ) :
    coeff i f ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
  obtain ⟨g, rfl⟩ := hf
  rw [← map_natCast (C (R := ℤ_[p])), ← map_pow, coeff_C_mul]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

/-- For a power series `h` over `ℤ_[p]`, the difference of `h ^ p ^ (s + 1)` and the `p ^ s`-th
power of `h` with `X` replaced by `X ^ p` is divisible by `p ^ (s + 1)`: modulo `p`, the `p`-th
power of `h` is `h` with `X` replaced by `X ^ p`, and `dvd_sub_pow_of_dvd_sub` raises a congruence
modulo `p` to one modulo `p ^ (s + 1)` between `p ^ s`-th powers. -/
theorem pow_dvd_pow_pow_sub_expand_pow (h : PowerSeries ℤ_[p]) (s : ℕ) :
    (p : PowerSeries ℤ_[p]) ^ (s + 1) ∣
      h ^ p ^ (s + 1) - expand p hp.out.ne_zero h ^ p ^ s := by
  have h1 : (p : PowerSeries ℤ_[p]) ∣ h ^ p - expand p hp.out.ne_zero h := by
    have h0 : PowerSeries.map PadicInt.toZMod (h ^ p - expand p hp.out.ne_zero h) = 0 := by
      rw [map_sub, map_pow, map_expand,
        ← map_frobenius_expand (R := ZMod p) p hp.out.ne_zero, ZMod.frobenius_zmod, map_id,
        id_eq, sub_self]
    refine natCast_dvd_of_forall_dvd_coeff fun i ↦ ?_
    have hi := congrArg (coeff i) h0
    rw [coeff_map, map_zero] at hi
    have hk : coeff i (h ^ p - expand p hp.out.ne_zero h) ∈
        RingHom.ker (PadicInt.toZMod (p := p)) := RingHom.mem_ker.mpr hi
    rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
  have h2 := dvd_sub_pow_of_dvd_sub h1 s
  rwa [← pow_mul, ← pow_succ'] at h2

/-- For a power series `h` over `ℤ_[p]`, every coefficient of the difference of `h ^ p ^ (s + 1)`
and the `p ^ s`-th power of `h` with `X` replaced by `X ^ p` lies in the ideal
`Ideal.span {(p : ℤ_[p]) ^ (s + 1)}`. -/
theorem coeff_pow_pow_sub_expand_pow_mem (h : PowerSeries ℤ_[p]) (s i : ℕ) :
    coeff i (h ^ p ^ (s + 1) - expand p hp.out.ne_zero h ^ p ^ s) ∈
      Ideal.span {(p : ℤ_[p]) ^ (s + 1)} :=
  coeff_mem_span_of_dvd (pow_dvd_pow_pow_sub_expand_pow h s) i

end Congruence

namespace AuxData

/-! ## The series G -/

section Series

variable {p : ℕ} [hp : Fact p.Prime] (P : AuxData p)

private theorem isUnit_natCast_of_not_dvd {k : ℕ} (hk : ¬ p ∣ k) : IsUnit (k : ℤ_[p]) :=
  PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hk))

/-- `P.m` is a unit of `ℤ_[p]`, being prime to `p`. -/
theorem isUnit_natCast_m : IsUnit (P.m : ℤ_[p]) :=
  isUnit_natCast_of_not_dvd P.not_dvd_m

/-- `P.n` is a unit of `ℤ_[p]`, being prime to `p`. -/
theorem isUnit_natCast_n : IsUnit (P.n : ℤ_[p]) :=
  isUnit_natCast_of_not_dvd P.not_dvd_n

/-- The corner point `P.rstar = P.m / P.n` as a `p`-adic integer. -/
noncomputable def rstarP : ℤ_[p] := P.m * ↑(P.isUnit_natCast_n.unit⁻¹)

/-- `P.rstarP * P.n = P.m` in `ℤ_[p]`. -/
theorem rstarP_mul_n : P.rstarP * P.n = P.m := by
  rw [rstarP, mul_assoc, IsUnit.val_inv_mul, mul_one]

/-- `P.rstarP` is a unit of `ℤ_[p]`. -/
theorem isUnit_rstarP : IsUnit P.rstarP :=
  P.isUnit_natCast_m.mul P.isUnit_natCast_n.unit⁻¹.isUnit

/-- The product of `P.rstarP` and its inverse is `1`. -/
theorem rstarP_mul_inv : P.rstarP * ↑P.isUnit_rstarP.unit⁻¹ = 1 :=
  P.isUnit_rstarP.mul_val_inv

/-- The quotient of `P.m` by `P.rstarP` is `P.n`. -/
theorem natCast_m_mul_inv : (P.m : ℤ_[p]) * ↑P.isUnit_rstarP.unit⁻¹ = P.n := by
  rw [← P.rstarP_mul_n, mul_comm P.rstarP, mul_assoc, P.rstarP_mul_inv, mul_one]

/-- In a ring `R` of characteristic `p`, the image of `P.rstarP` is `-(P.mstar : R)`, since
`P.q - 1` maps to `-1`. -/
theorem map_rstarP {R : Type*} [CommRing R] [CharP R p] (φ : ℤ_[p] →+* R) :
    φ P.rstarP = -(P.mstar : R) := by
  have hdn : ((P.d * P.n : ℕ) : R) = -1 := by
    rw [← P.q_sub_one_eq, Nat.cast_sub P.one_lt_q.le, Nat.cast_one, q, Nat.cast_pow,
      CharP.cast_eq_zero R p, zero_pow (by have := P.one_le_Nstar; omega), zero_sub]
  have h0 : P.rstarP * ((P.d * P.n : ℕ) : ℤ_[p]) = P.mstar := by
    rw [P.mstar_eq, Nat.cast_mul, Nat.cast_mul, ← P.rstarP_mul_n]
    ring
  have h := congrArg φ h0
  rw [map_mul, map_natCast, map_natCast, hdn, mul_neg_one] at h
  rw [← h, neg_neg]

/-- The binomial series of exponent `j * r` is the `j`-th power of that of exponent `r`. -/
private theorem binomialSeries_natCast_mul {R : Type*} [CommRing R] [BinomialRing R] (j : ℕ)
    (r : R) : binomialSeries R ((j : R) * r) = binomialSeries R r ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, add_mul, one_mul, binomialSeries_add, ih, pow_succ]

/-- The series G: the binomial series of exponent minus the inverse of `P.rstarP`, with `X` replaced
by `C P.rstarP * X`. In a variable Y, with r the image of `P.rstar`, it is the series (1+rY)^(−1/r).
It takes the place of the inverse of the Artin–Hasse exponential in the construction of the
auxiliary field ([Abrashkin 2010, §4.3.1][Abrashkin2010]). -/
noncomputable def auxSeries : PowerSeries ℤ_[p] :=
  rescale P.rstarP (binomialSeries ℤ_[p] (-↑P.isUnit_rstarP.unit⁻¹ : ℤ_[p]))

/-- The constant coefficient of G is `1`. -/
@[simp]
theorem constantCoeff_auxSeries : constantCoeff P.auxSeries = 1 := by
  simp [auxSeries, ← coeff_zero_eq_constantCoeff_apply]

/-- The linear coefficient of G is `-1`. -/
@[simp]
theorem coeff_one_auxSeries : coeff 1 P.auxSeries = -1 := by
  rw [auxSeries, coeff_rescale, binomialSeries_coeff, Ring.choose_one_right, smul_eq_mul,
    mul_one, pow_one, mul_neg, P.rstarP_mul_inv]

/-- The `P.m`-th power of G is the inverse of the `P.n`-th power of `1 + C P.rstarP * X`: before
rescaling, both are binomial series, of exponents `-(P.n : ℤ_[p])` and `(P.n : ℤ_[p])`. -/
theorem auxSeries_pow_mul : P.auxSeries ^ P.m * (1 + C P.rstarP * X) ^ P.n = 1 := by
  have h1 : P.auxSeries ^ P.m = rescale P.rstarP (binomialSeries ℤ_[p] (-(P.n : ℤ_[p]))) := by
    rw [auxSeries, ← map_pow, ← binomialSeries_natCast_mul, mul_neg, P.natCast_m_mul_inv]
  have h2 : (1 + C P.rstarP * X) ^ P.n =
      rescale P.rstarP (binomialSeries ℤ_[p] (P.n : ℤ_[p])) := by
    rw [binomialSeries_nat, map_pow, map_add, map_one, rescale_X]
  rw [h1, h2, ← map_mul, ← binomialSeries_add, neg_add_cancel, binomialSeries_zero, map_one]

/-- Along a ring homomorphism `φ` to a ring `R` of characteristic `p`, which sends `P.rstarP` to
`-(P.mstar : R)`, the `P.m`-th power of the image of G is the inverse of the `P.n`-th power of
`1 + C (-(P.mstar : R)) * X`. -/
theorem map_auxSeries_pow_mul {R : Type*} [CommRing R] [CharP R p] (φ : ℤ_[p] →+* R) :
    PowerSeries.map φ P.auxSeries ^ P.m * (1 + C (-(P.mstar : R)) * X) ^ P.n = 1 := by
  have h := congrArg (PowerSeries.map φ) P.auxSeries_pow_mul
  simpa only [map_mul, map_pow, map_add, map_one, map_C, map_X, P.map_rstarP] using h

/-! ## The series E(a, ·) and E_s(a, ·) -/

/-- The inverse of the `a`-th power of G: the binomial series of exponent `a` divided by `P.rstarP`,
with `X` replaced by `C P.rstarP * X`. It takes the place of the generalized Artin–Hasse exponential
E(a, ·) of the paper ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
noncomputable def auxE (a : ℕ) : PowerSeries ℤ_[p] :=
  rescale P.rstarP (binomialSeries ℤ_[p] ((a : ℤ_[p]) * ↑P.isUnit_rstarP.unit⁻¹))

/-- `P.auxE a` is the inverse of `P.auxSeries ^ a`. -/
theorem auxE_mul_auxSeries_pow (a : ℕ) : P.auxE a * P.auxSeries ^ a = 1 := by
  rw [auxE, auxSeries, ← map_pow, ← binomialSeries_natCast_mul, ← map_mul, ← binomialSeries_add,
    mul_neg, add_neg_cancel, binomialSeries_zero, map_one]

/-- The constant coefficient of `P.auxE a` is `1`. -/
@[simp]
theorem constantCoeff_auxE (a : ℕ) : constantCoeff (P.auxE a) = 1 := by
  simp [auxE, ← coeff_zero_eq_constantCoeff_apply]

/-- The linear coefficient of `P.auxE a` is `a`. -/
@[simp]
theorem coeff_one_auxE (a : ℕ) : coeff 1 (P.auxE a) = a := by
  rw [auxE, coeff_rescale, binomialSeries_coeff, Ring.choose_one_right, smul_eq_mul, mul_one,
    pow_one, mul_left_comm, P.rstarP_mul_inv, mul_one]

/-- The inverse of the `0`-th power of G is `1`. -/
@[simp]
theorem auxE_zero : P.auxE 0 = 1 := by
  simp [auxE]

/-- The series E_s(a, ·) of the paper: `P.auxE a - 1` for `s = 0`, and for `s ≥ 1` the difference of
`P.auxE a ^ p ^ s` and the `p ^ (s - 1)`-th power of `P.auxE a` with `X` replaced by `X ^ p`
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
noncomputable def auxEs (a : ℕ) : ℕ → PowerSeries ℤ_[p]
  | 0 => P.auxE a - 1
  | s + 1 => P.auxE a ^ p ^ (s + 1) - expand p hp.out.ne_zero (P.auxE a) ^ p ^ s

/-- The series `P.auxEs a 0` is `P.auxE a - 1`. -/
@[simp]
theorem auxEs_zero (a : ℕ) : P.auxEs a 0 = P.auxE a - 1 := rfl

/-- The series `P.auxEs a (s + 1)` is the difference of `P.auxE a ^ p ^ (s + 1)` and the `p ^ s`-th
power of `P.auxE a` with `X` replaced by `X ^ p`. -/
theorem auxEs_succ (a s : ℕ) :
    P.auxEs a (s + 1) = P.auxE a ^ p ^ (s + 1) - expand p hp.out.ne_zero (P.auxE a) ^ p ^ s :=
  rfl

/-- Expansion by equal factors. -/
private theorem expand_congr {R : Type*} [CommRing R] {a b : ℕ} (h : a = b) (ha : a ≠ 0)
    (hb : b ≠ 0) (f : PowerSeries R) : expand a ha f = expand b hb f := by
  subst h
  rfl

/-- The telescoping identity: `P.auxE a ^ p ^ M - 1` is the sum over `s ≤ M` of the series
`P.auxEs a s` with `X` replaced by `X ^ p ^ (M - s)` ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem auxE_pow_sub_one_eq_sum (a M : ℕ) :
    P.auxE a ^ p ^ M - 1 = ∑ s ∈ Finset.range (M + 1),
      expand (p ^ (M - s)) (pow_ne_zero _ hp.out.ne_zero) (P.auxEs a s) := by
  induction M with
  | zero =>
    rw [zero_add, Finset.sum_range_one, Nat.sub_self, expand_congr (pow_zero p) _ one_ne_zero,
      expand_one_apply, auxEs_zero, pow_zero, pow_one]
  | succ M ih =>
    have key : ∀ s ∈ Finset.range (M + 1),
        expand (p ^ (M + 1 - s)) (pow_ne_zero _ hp.out.ne_zero) (P.auxEs a s) =
          expand p hp.out.ne_zero
            (expand (p ^ (M - s)) (pow_ne_zero _ hp.out.ne_zero) (P.auxEs a s)) := by
      intro s hs
      rw [← expand_mul]
      exact expand_congr (by rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.mp hs), pow_succ'])
        _ _ _
    rw [Finset.sum_range_succ, Finset.sum_congr rfl key, ← map_sum, ← ih, Nat.sub_self,
      expand_congr (pow_zero p) _ one_ne_zero, expand_one_apply, auxEs_succ, map_sub, map_pow,
      map_one]
    abel

/-- The series `P.auxEs a s` is divisible by `p ^ s`. -/
theorem pow_dvd_auxEs (a s : ℕ) : (p : PowerSeries ℤ_[p]) ^ s ∣ P.auxEs a s := by
  cases s with
  | zero =>
    rw [pow_zero]
    exact one_dvd _
  | succ s => exact pow_dvd_pow_pow_sub_expand_pow _ s

/-- Every coefficient of `P.auxEs a s` lies in the ideal `Ideal.span {(p : ℤ_[p]) ^ s}`
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem coeff_auxEs_mem (a s i : ℕ) :
    coeff i (P.auxEs a s) ∈ Ideal.span {(p : ℤ_[p]) ^ s} :=
  coeff_mem_span_of_dvd (P.pow_dvd_auxEs a s) i

/-- The constant coefficient of `P.auxEs a s` is `0`. -/
@[simp]
theorem constantCoeff_auxEs (a s : ℕ) : constantCoeff (P.auxEs a s) = 0 := by
  cases s with
  | zero => simp
  | succ s => simp [auxEs_succ]

/-- The linear coefficient of `P.auxEs a s` is `p ^ s * a`; the paper omits the factor `a`
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem coeff_one_auxEs (a s : ℕ) : coeff 1 (P.auxEs a s) = (p : ℤ_[p]) ^ s * a := by
  cases s with
  | zero => simp
  | succ s =>
    rw [auxEs_succ, map_sub, coeff_one_pow, coeff_one_pow,
      coeff_expand_of_not_dvd p hp.out.ne_zero _ hp.out.not_dvd_one]
    simp

end Series

end AuxData

end LocalFieldReconstruction
