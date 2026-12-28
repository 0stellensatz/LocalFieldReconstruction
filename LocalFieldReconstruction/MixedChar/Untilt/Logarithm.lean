module

public import Mathlib
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Exp.Disc
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Ultrametric
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality

/-!
# The logarithm on the principal units of `ℂ_[p]`

Three facts about `NormedSpace.log` on the principal units `‖z - 1‖ < 1` of `ℂ_[p]`, used to show
that an element of `ℂ_[p]` on which the Galois group acts through the cyclotomic character, in a
limit sense, is a `p`-power root of unity.

* Its kernel consists of `p`-power roots of unity: the powers `z ^ p ^ k` tend to `1`, since
  `‖(1 + x) ^ p - 1‖ ≤ max (‖x‖ ^ p) ((p : ℝ)⁻¹ * ‖x‖)`, and on the disc of radius
  `TauCeti.amiceRadius p 0` the logarithm preserves norms (`TauCeti.norm_log_of_norm_sub_one_lt`).
  Tau Ceti proves the kernel only for finite extensions of `ℚ_[p]`
  (`TauCeti.log_eq_zero_iff_mem_pPowerRootsOfUnity`).
* It commutes with the Galois action on `ℂ_[p]` (`RingEquiv.map_log_of_continuous`).
* If `w` is the limit of the powers `z ^ a` where `a` runs through the truncations
  `(c.toZModPow k).val` of a `p`-adic integer `c`, then `log w = c * log z`.

## Main statements

* `LocalFieldReconstruction.MixedChar.exists_pow_eq_one_of_log_eq_zero`
* `LocalFieldReconstruction.MixedChar.algEquiv_smul_log`
* `LocalFieldReconstruction.MixedChar.log_eq_mul_log_of_approx`
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open NormedSpace Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `p`-th power map contracts the disc about `1`: for `‖x‖ ≤ 1`,
`‖(1 + x) ^ p - 1‖ ≤ max (‖x‖ ^ p) ((p : ℝ)⁻¹ * ‖x‖)`, since the inner binomial coefficients are
divisible by `p`. -/
theorem norm_one_add_pow_prime_sub_one_le {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    ‖(1 + x) ^ p - 1‖ ≤ max (‖x‖ ^ p) ((p : ℝ)⁻¹ * ‖x‖) := by
  have hS : ‖∑ k ∈ Finset.Ioo 0 p, 1 ^ k * x ^ (p - k) * ((p.choose k / p : ℕ) : ℂ_[p])‖ ≤
      ‖x‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k hk ↦ ?_
    have hk' := Finset.mem_Ioo.mp hk
    rw [one_pow, one_mul, norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (by positivity)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[p] _)).trans ?_
    calc ‖x‖ ^ (p - k) ≤ ‖x‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hx (by omega)
      _ = ‖x‖ := pow_one _
  rw [(Commute.one_left x).add_pow_prime_eq' hp.out, one_pow, add_sub_right_comm,
    add_sub_cancel_left]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [norm_pow]
  · rw [norm_mul, PadicComplex.norm_p]
    exact mul_le_mul_of_nonneg_left hS (by positivity)

/-- For `‖z - 1‖ < 1`, the powers `z ^ p ^ k` come arbitrarily close to `1`. -/
theorem exists_norm_pow_prime_pow_sub_one_lt {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) {r : ℝ}
    (hr : 0 < r) : ∃ k : ℕ, ‖z ^ p ^ k - 1‖ < r := by
  set r₀ := ‖z - 1‖
  set q : ℝ := max (r₀ ^ (p - 1)) (p : ℝ)⁻¹
  have hr₀ : 0 ≤ r₀ := norm_nonneg _
  have hq0 : 0 ≤ q := le_max_of_le_right (by positivity)
  have hq1 : q < 1 := max_lt (pow_lt_one₀ hr₀ hz (by have := hp.out.two_le; omega))
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  -- the distance to `1` shrinks geometrically
  have key (k : ℕ) : ‖z ^ p ^ k - 1‖ ≤ r₀ * q ^ k := by
    induction k with
    | zero => simp [r₀]
    | succ k ih =>
      have hxk : ‖z ^ p ^ k - 1‖ ≤ r₀ :=
        ih.trans (mul_le_of_le_one_right hr₀ (pow_le_one₀ hq0 hq1.le))
      have h := norm_one_add_pow_prime_sub_one_le (hxk.trans hz.le)
      rw [add_sub_cancel, ← pow_mul, ← pow_succ] at h
      refine h.trans ?_
      calc max (‖z ^ p ^ k - 1‖ ^ p) ((p : ℝ)⁻¹ * ‖z ^ p ^ k - 1‖)
          ≤ ‖z ^ p ^ k - 1‖ * q := by
            refine max_le ?_ ?_
            · have he : ‖z ^ p ^ k - 1‖ ^ p = ‖z ^ p ^ k - 1‖ * ‖z ^ p ^ k - 1‖ ^ (p - 1) := by
                rw [← pow_succ']
                congr 1
                have := hp.out.one_lt
                omega
              rw [he]
              exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hxk _).trans
                (le_max_left _ _)) (norm_nonneg _)
            · rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
        _ ≤ r₀ * q ^ k * q := mul_le_mul_of_nonneg_right ih hq0
        _ = r₀ * q ^ (k + 1) := by rw [pow_succ, mul_assoc]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hr (zero_lt_one.trans_le
    (le_max_right r₀ 1))) hq1
  refine ⟨k, (key k).trans_lt ?_⟩
  calc r₀ * q ^ k ≤ max r₀ 1 * q ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hq0 _)
    _ < max r₀ 1 * (r / max r₀ 1) :=
        mul_lt_mul_of_pos_left hk (zero_lt_one.trans_le (le_max_right _ _))
    _ = r := mul_div_cancel₀ _ (zero_lt_one.trans_le (le_max_right _ _)).ne'

/-- A principal unit of `ℂ_[p]` with logarithm `0` is a `p`-power root of unity. -/
theorem exists_pow_eq_one_of_log_eq_zero {z : ℂ_[p]} (hz : ‖z - 1‖ < 1) (h : log z = 0) :
    ∃ k : ℕ, z ^ p ^ k = 1 := by
  obtain ⟨k, hk⟩ := exists_norm_pow_prime_pow_sub_one_lt hz (TauCeti.amiceRadius_pos (p := p) 0)
  refine ⟨k, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  rw [← TauCeti.norm_log_of_norm_sub_one_lt hk, log_pow_of_norm_sub_one_lt_one hz, h, mul_zero,
    norm_zero]

/-- The Galois action on `ℂ_[p]` commutes with the logarithm. -/
theorem algEquiv_smul_log {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
    [IsScalarTower ℚ_[p] K (PadicAlgCl p)] (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (z : ℂ_[p]) :
    σ • log z = log (σ • z) := by
  let e := MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℂ_[p] σ
  have he (x : ℂ_[p]) : e x = σ • x := rfl
  have he' (x : ℂ_[p]) : e.symm x = σ⁻¹ • x := rfl
  have hc : Continuous e := (continuous_const_smul σ).congr fun x ↦ (he x).symm
  have hc' : Continuous e.symm := (continuous_const_smul σ⁻¹).congr fun x ↦ (he' x).symm
  rw [← he, ← he]
  exact e.map_log_of_continuous hc hc' z

/-- If `w` is approximated by the powers `z ^ a`, with `a` the truncations `(c.toZModPow k).val` of
a `p`-adic integer `c`, then `log w = c * log z`: the defect is `log (w / z ^ a) + (a - c) * log z`,
of norm at most `(p : ℝ)⁻¹ ^ j * max 1 ‖log z‖` for every large `j`. -/
theorem log_eq_mul_log_of_approx {z w : ℂ_[p]} (hz : ‖z - 1‖ < 1) (c : ℤ_[p])
    (h : ∀ j : ℕ, ∃ k, j ≤ k ∧ ‖w - z ^ (c.toZModPow k).val‖ ≤ (p : ℝ)⁻¹ ^ j) :
    log w = algebraMap ℚ_[p] ℂ_[p] c * log z := by
  set D := log w - algebraMap ℚ_[p] ℂ_[p] c * log z
  set M := max 1 ‖log z‖
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hz1 : ‖z‖ = 1 := TauCeti.norm_eq_one_of_norm_one_sub_lt_one (by rwa [norm_sub_rev])
  -- the defect is at most `p⁻¹ ^ j * M` for every large `j`
  have hbound (j : ℕ) (hj : (p : ℝ)⁻¹ ^ j < TauCeti.amiceRadius p 0) :
      ‖D‖ ≤ (p : ℝ)⁻¹ ^ j * M := by
    obtain ⟨k, hjk, hk⟩ := h j
    set a := (c.toZModPow k).val
    have hza : ‖z ^ a‖ = 1 := by rw [norm_pow, hz1, one_pow]
    have hza0 : z ^ a ≠ 0 := norm_ne_zero_iff.mp (by rw [hza]; exact one_ne_zero)
    set w' := w * (z ^ a)⁻¹
    have hw' : ‖w' - 1‖ = ‖w - z ^ a‖ := by
      rw [show w' - 1 = (w - z ^ a) * (z ^ a)⁻¹ by
        rw [sub_mul, mul_inv_cancel₀ hza0], norm_mul, norm_inv, hza, inv_one, mul_one]
    have hw'r : ‖w' - 1‖ < TauCeti.amiceRadius p 0 := by rw [hw']; exact hk.trans_lt hj
    have hlog : log w = log w' + a * log z := by
      rw [← log_pow_of_norm_sub_one_lt_one hz, ← log_mul_of_norm_sub_one_lt_one
        (hw'r.trans (TauCeti.amiceRadius_lt_one 0)) (TauCeti.norm_pow_sub_one_lt_one hz a),
        inv_mul_cancel_right₀ hza0]
    have hca : ‖(a : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] c‖ ≤ (p : ℝ)⁻¹ ^ j := by
      have hmem : ((a : ℤ_[p]) - c) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
          ZMod.natCast_zmod_val, sub_self]
      have hn := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr hmem
      rw [show (a : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] c =
          algebraMap ℚ_[p] ℂ_[p] (((a : ℤ_[p]) - c : ℤ_[p]) : ℚ_[p]) by
        rw [PadicInt.coe_sub, PadicInt.coe_natCast, map_sub, map_natCast],
        norm_algebraMap', PadicInt.norm_def.symm]
      refine hn.trans ?_
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by
        exact_mod_cast hp.out.one_lt.le)) hjk
    have hD : D = log w' + ((a : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] c) * log z := by
      simp only [D]
      rw [hlog]
      ring
    rw [hD]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [TauCeti.norm_log_of_norm_sub_one_lt hw'r, hw']
      exact hk.trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _))
    · rw [norm_mul]
      exact mul_le_mul hca (le_max_right _ _) (norm_nonneg _) (by positivity)
  -- letting `j` grow gives `D = 0`
  have ht : Tendsto (fun j : ℕ ↦ (p : ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  have ht' : Tendsto (fun j : ℕ ↦ (p : ℝ)⁻¹ ^ j * M) atTop (𝓝 0) := by
    simpa using ht.mul_const M
  have hle : ‖D‖ ≤ 0 := by
    refine ge_of_tendsto ht' ?_
    filter_upwards [ht.eventually (gt_mem_nhds (TauCeti.amiceRadius_pos (p := p) 0))] with j hj
    exact hbound j hj
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end LocalFieldReconstruction.MixedChar
