module

public import Mathlib
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.Perfectoid.Padic

/-!
# Coordinates of the tilt of `𝓞_ℂ_[p]` and divisibility

Fix `P : PreTilt 𝓞_ℂ_[p] p` with `P.untilt = p` (`exists_untilt_eq_natCast`). The `n`-th
coordinate `coeff n z` of an element `z` of the tilt vanishes exactly when `P ^ p ^ n` divides `z`
(`coeff_eq_zero_iff_dvd`). So the inverse-limit topology of the tilt is its `P`-adic topology,
which is defined by divisibility alone. As the tilt is a valuation ring of rank one (every nonzero
element divides a power of every nonunit, `exists_dvd_pow_of_not_isUnit`), every ring
automorphism of the tilt is continuous for it, with no hypothesis
(`exists_pow_dvd_map_of_pow_dvd`). Agreement modulo `P ^ p ^ (n + j)` in the tilt gives agreement
modulo `p ^ (j + 1)` of the untilts of the `p ^ n`-th roots (`natCast_pow_dvd_untilt_sub`).
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open PreTilt

variable {p : ℕ} [hp : Fact p.Prime]

/-- `p` has a compatible system of `p`-power roots in `𝓞_ℂ_[p]`. -/
theorem exists_untilt_eq_natCast : ∃ P : PreTilt 𝓞_ℂ_[p] p, P.untilt = p := by
  refine untilt_surjective (fun a ↦ ?_) _
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ_[p]) hp.out.pos
  have hz1 : ‖z‖ ≤ 1 := by
    have h := PadicComplexInt.mem_iff_norm_le_one.mp a.property
    rw [← hz, norm_pow] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp h
  exact ⟨⟨z, PadicComplexInt.mem_iff_norm_le_one.mpr hz1⟩, Subtype.ext (by simpa using hz)⟩

/-- In `𝓞_ℂ_[p]`, `a` divides `b` as soon as `‖b‖ ≤ ‖a‖`. -/
theorem dvd_of_norm_le {a b : 𝓞_ℂ_[p]} (h : ‖(b : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖) : a ∣ b := by
  rcases eq_or_ne (a : ℂ_[p]) 0 with ha | ha
  · rw [ha, norm_zero] at h
    have hb : b = 0 := Subtype.ext (norm_le_zero_iff.mp h)
    rw [hb]
    exact dvd_zero a
  have hc : ‖(b : ℂ_[p]) / a‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  exact ⟨⟨(b : ℂ_[p]) / a, PadicComplexInt.mem_iff_norm_le_one.mpr hc⟩,
    Subtype.ext (by simp [mul_div_cancel₀ _ ha])⟩

/-- The `n`-th coordinate of `z` vanishes exactly when `P ^ p ^ n` divides `z`. -/
theorem coeff_eq_zero_iff_dvd {P : PreTilt 𝓞_ℂ_[p] p} (hP : P.untilt = p) (n : ℕ)
    (z : PreTilt 𝓞_ℂ_[p] p) : coeff n z = 0 ↔ P ^ p ^ n ∣ z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, pow_one, ← mk_untilt_eq_coeff_zero, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, ← hP, untilt_dvd_untilt_iff]
  | succ n ih =>
    let φ := frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p
    rw [← coeff_frobeniusEquiv_symm, ih, ← map_dvd_iff φ, RingEquiv.apply_symm_apply]
    have : φ (P ^ p ^ n) = P ^ p ^ (n + 1) := by
      rw [frobeniusEquiv_apply, frobenius_def, ← pow_mul, pow_succ]
    rw [this]

/-- Every nonzero element of the tilt divides a power of every nonunit. -/
theorem exists_dvd_pow_of_not_isUnit {c d : PreTilt 𝓞_ℂ_[p] p} (hc : ¬IsUnit c) (hd : d ≠ 0) :
    ∃ n, d ∣ c ^ n := by
  have hc' : ‖((c.untilt : 𝓞_ℂ_[p]) : ℂ_[p])‖ < 1 := by
    rw [← TauCeti.PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_untilt_iff]
    exact hc
  have hd' : 0 < ‖((d.untilt : 𝓞_ℂ_[p]) : ℂ_[p])‖ := by
    rw [norm_pos_iff, ne_eq, ZeroMemClass.coe_eq_zero]
    exact untilt_ne_zero_iff.mpr hd
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd' hc'
  refine ⟨n, untilt_dvd_untilt_iff.mp (dvd_of_norm_le ?_)⟩
  rw [map_pow, SubmonoidClass.coe_pow, norm_pow]
  exact hn.le

/-- A ring automorphism of the tilt is continuous for the `P`-adic topology. -/
theorem exists_pow_dvd_map_of_pow_dvd {P : PreTilt 𝓞_ℂ_[p] p} (hP : P.untilt = p)
    (J : PreTilt 𝓞_ℂ_[p] p ≃+* PreTilt 𝓞_ℂ_[p] p) (K : ℕ) :
    ∃ N, ∀ z, P ^ N ∣ z → P ^ K ∣ J z := by
  have hPu : ¬IsUnit P := by
    rw [← isUnit_untilt_iff, hP]
    exact Fact.out
  have hJP : ¬IsUnit (J P) := fun h ↦ hPu (by simpa using h.map J.symm)
  have hP0 : P ^ K ≠ 0 := by
    refine pow_ne_zero _ fun h ↦ ?_
    have h' := congrArg untilt h
    rw [hP, untilt_zero] at h'
    exact Nat.cast_ne_zero.mpr hp.out.ne_zero h'
  obtain ⟨N, hN⟩ := exists_dvd_pow_of_not_isUnit hJP hP0
  refine ⟨N, fun z hz ↦ hN.trans ?_⟩
  rw [← map_pow]
  exact map_dvd J hz

/-- If `P ^ p ^ (n + j)` divides `x - y`, the untilts of the `p ^ n`-th roots of `x` and `y` agree
modulo `p ^ (j + 1)`. -/
theorem natCast_pow_dvd_untilt_sub {P : PreTilt 𝓞_ℂ_[p] p} (hP : P.untilt = p)
    {x y : PreTilt 𝓞_ℂ_[p] p} (n j : ℕ) (h : P ^ p ^ (n + j) ∣ x - y) :
    (p : 𝓞_ℂ_[p]) ^ (j + 1) ∣ ((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[n] x).untilt -
      ((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[n] y).untilt := by
  have hc := (coeff_eq_zero_iff_dvd hP (n + j) (x - y)).mpr h
  rw [map_sub, sub_eq_zero, coeff_eq_mk_untilt_iterate, coeff_eq_mk_untilt_iterate,
    Ideal.Quotient.eq, Ideal.mem_span_singleton, add_comm, Function.iterate_add_apply,
    Function.iterate_add_apply] at hc
  have := dvd_sub_pow_of_dvd_sub hc j
  rwa [untilt_iterate_frobeniusEquiv_symm_pow, untilt_iterate_frobeniusEquiv_symm_pow] at this

/-- If `v - 1` is a nonunit of the tilt, then `v♯` is a principal unit of `ℂ_[p]`. -/
theorem norm_untilt_sub_one_lt_one {v : PreTilt 𝓞_ℂ_[p] p} (hv : ¬IsUnit (v - 1)) :
    ‖((v.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) - 1‖ < 1 := by
  have h1 : (v - 1).untilt ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_untilt_iff]
    exact hv
  have h2 : v.untilt - 1 - (v - 1).untilt ∈ Ideal.span {(p : 𝓞_ℂ_[p])} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_one, mk_untilt_eq_coeff_zero,
      mk_untilt_eq_coeff_zero, map_sub, map_one, sub_self]
  have h3 : Ideal.span {(p : 𝓞_ℂ_[p])} ≤ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact TauCeti.PadicComplexInt.natCast_mem_maximalIdeal p
  have h4 : v.untilt - 1 ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] := by
    simpa using Ideal.add_mem _ (h3 h2) h1
  simpa using TauCeti.PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one.mp h4

end LocalFieldReconstruction.MixedChar
