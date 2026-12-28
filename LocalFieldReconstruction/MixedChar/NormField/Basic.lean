module

public import Mathlib
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Untilt
public import TauCeti.RingTheory.Perfection
public import LocalFieldReconstruction.LocalField.PadicStructure.Norm

/-!
# The projections of the tilt of `𝓞_ℂ_[p]` attached to an upper tower

Let `K` be a finite extension of `ℚ_[p]`, embedded in `ℂ_[p]` through
`LocalFieldReconstruction.padicComplexEmbedding K p`, and `D.H` an upper tower of `K` of degree
`D.d = p ^ D.f` (`LocalFieldReconstruction.MixedChar.IsUpperTower K D.d D.H`) with `0 < D.f`.
With a uniformizer `D.π` of `K`, these data are bundled in `D : NormFieldData K p`, the setting
of Wintenberger's field of norms of the tower realised inside the tilt `PreTilt 𝓞_ℂ_[p] p`.

Write `D.r` for the norm of `D.π` in `ℂ_[p]` and `D.ρ = D.r ^ (1 / D.d : ℝ)`; the ideal
`D.ideal` of `𝓞_ℂ_[p]` consists of the elements of norm at most `D.ρ`, and contains `p`. The
`n`-th projection `D.pr n : PreTilt 𝓞_ℂ_[p] p →+* 𝓞_ℂ_[p] ⧸ D.ideal` sends `x` to the class of
the untilt of its `D.d ^ n`-th root, that is to the coordinate of index `D.f * n` of `x` reduced
modulo `D.ideal`. These projections are compatible, `D.pr (n + 1) x ^ D.d = D.pr n x`, and they
present the tilt as the inverse limit of `𝓞_ℂ_[p] ⧸ D.ideal` along `D.d`-th powers: every
compatible sequence from some index on is the sequence of projections of exactly one element.
The kernel of `D.pr n` is cut out by the norm of the untilt: `D.pr n x = 0` if and only if
`‖(x.untilt : ℂ_[p])‖ ≤ D.ρ ^ D.d ^ n`.

## Main definitions

* `LocalFieldReconstruction.MixedChar.NormFieldData K p`: an upper tower of `K` of degree
  a power of `p`, and a uniformizer of `K`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.ideal`: the ideal of `𝓞_ℂ_[p]` of elements of
  norm at most `D.ρ`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.pr`: the projections
  `PreTilt 𝓞_ℂ_[p] p →+* 𝓞_ℂ_[p] ⧸ D.ideal`.

## Main statements

* `LocalFieldReconstruction.MixedChar.NormFieldData.pr_succ_pow`:
  `D.pr (n + 1) x ^ D.d = D.pr n x`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.pr_eq_zero_iff`: `D.pr n x = 0` if and only if
  the untilt of `x` has norm at most `D.ρ ^ D.d ^ n`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.eq_of_forall_pr_eq`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.exists_pr_eq`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.existsUnique_pr_eq`: the tilt is the inverse
  limit of `𝓞_ℂ_[p] ⧸ D.ideal` along `D.d`-th powers.

## Implementation notes

* The tower, its degree and the uniformizer are bundled in a structure, so that the constants
  `D.r`, `D.ρ`, the ideal `D.ideal` and the projections `D.pr n` depend on one argument `D`. The
  open subgroup `U` cutting out a finite Galois extension, with which the tower is composed, is
  not part of the structure: the norm ring of `U`
  (`LocalFieldReconstruction.MixedChar.NormFieldData.normRing`) is defined for every `U`.
* `D.pr n` is defined as the coordinate `PreTilt.coeff (D.f * n)` followed by the reduction
  `Ideal.Quotient.factor` from `𝓞_ℂ_[p]` modulo `p` to `𝓞_ℂ_[p]` modulo `D.ideal`, so that it is a
  ring homomorphism by construction; `NormFieldData.pr_apply` expresses it through the untilt.
* The inverse limit is built by hand: an element of `D.ideal` raised to a large enough power
  `p ^ k` is divisible by `p`, so that congruences modulo `D.ideal` become congruences modulo `p`
  after raising to the `p ^ k`-th power. The coordinate of index `j` of the limit is then the
  class modulo `p` of a lift of the term of index `n₀ + j + k` of the sequence, raised to the
  power that brings it down to index `j`. Tau Ceti's change of ideal in perfections
  (`Perfection.quotientRingEquiv`) would need `𝓞_ℂ_[p]` complete for `D.ideal`.

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open ValuativeRel TauCeti PreTilt

namespace LocalFieldReconstruction.MixedChar

/-- The data from which the field of norms of an upper tower is built inside the tilt of
`𝓞_ℂ_[p]`: an upper tower `H` of `K` of degree `d = p ^ f` with `0 < f`, and a uniformizer `π` of
`K`. -/
structure NormFieldData (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (p : ℕ) where
  /-- The degree of each layer of the tower. -/
  d : ℕ
  /-- The exponent of `d` as a power of `p`. -/
  f : ℕ
  d_eq : d = p ^ f
  f_pos : 0 < f
  /-- The subgroups of the absolute Galois group fixing the fields of the tower. -/
  H : ℕ → Subgroup (Field.absoluteGaloisGroup K)
  isUpperTower : IsUpperTower K d H
  /-- A uniformizer of `K`. -/
  π : 𝒪[K]
  irreducible : Irreducible π

/-- In `𝓞_ℂ_[p]`, `a` divides `b` as soon as `‖b‖ ≤ ‖a‖`. -/
private theorem dvd_of_norm_le_norm {p : ℕ} [Fact p.Prime] {a b : 𝓞_ℂ_[p]}
    (h : ‖(b : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖) : a ∣ b := by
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

/-- The `(m + k)`-th coordinate of an element of the tilt, raised to the `p ^ k`-th power, is its
`m`-th coordinate. -/
theorem coeff_add_pow_pow {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]
    (x : PreTilt O p) (m k : ℕ) : PreTilt.coeff (m + k) x ^ p ^ k = PreTilt.coeff m x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, PreTilt.coeff_pow_p, ih]

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

/-- The norm in `ℂ_[p]` of the uniformizer `D.π`. -/
noncomputable def r : ℝ :=
  ‖padicComplexEmbedding K p (algebraMap K (AlgebraicClosure K) D.π)‖

/-- `D.r ^ (1 / D.d)`, the norm of a uniformizer of each layer of the tower over the previous one,
measured in `ℂ_[p]`: the precision of the projections `D.pr n`. -/
noncomputable def ρ : ℝ := D.r ^ (1 / D.d : ℝ)

omit [FinitePadicExtension K p] in
theorem one_lt_d : 1 < D.d := by
  rw [D.d_eq]
  exact Nat.one_lt_pow D.f_pos.ne' (Fact.out : p.Prime).one_lt

omit [FinitePadicExtension K p] in
theorem d_pos : 0 < D.d := by
  rw [D.d_eq]
  exact pow_pos (Fact.out : p.Prime).pos _

theorem r_pos : 0 < D.r := by
  have h : (D.π : K) ≠ 0 := fun h ↦ D.irreducible.ne_zero (Subtype.ext h)
  exact norm_pos_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 h))

/-- The uniformizer lies in the maximal ideal. -/
theorem r_lt_one : D.r < 1 := by
  have hπ : D.π ∈ 𝓂[K] := (IsLocalRing.mem_maximalIdeal _).2 D.irreducible.not_isUnit
  have hv := (valuation K).mem_maximalIdeal_iff.mp hπ
  have h := (norm_padicComplexEmbedding_algebraMap_le_iff (p := p) (1 : K) (D.π : K)).not
  rw [not_le, not_le, map_one, map_one, map_one, norm_one] at h
  exact h.2 hv

/-- `p` is divisible by the uniformizer: `‖p‖ = p⁻¹ ≤ D.r`. -/
theorem inv_natCast_le_r : (p : ℝ)⁻¹ ≤ D.r := by
  have hp := natCast_mem_maximalIdeal (ringChar_residueField_of_finitePadicExtension K p)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer D.π).1 D.irreducible,
    Ideal.mem_span_singleton] at hp
  have h := (Valuation.integer.integers (valuation K)).dvd_iff_le.1 hp
  have h' := (norm_padicComplexEmbedding_algebraMap_le_iff (p := p) _ _).2 h
  rw [map_natCast, map_natCast, map_natCast, PadicComplex.norm_p] at h'
  exact h' 

theorem ρ_nonneg : 0 ≤ D.ρ := Real.rpow_nonneg D.r_pos.le _

theorem ρ_pos : 0 < D.ρ := Real.rpow_pos_of_pos D.r_pos _

theorem ρ_pow_d : D.ρ ^ D.d = D.r := by
  rw [ρ, ← Real.rpow_natCast, ← Real.rpow_mul D.r_pos.le, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 D.d_pos.ne'), Real.rpow_one]

theorem ρ_lt_one : D.ρ < 1 :=
  Real.rpow_lt_one D.r_pos.le D.r_lt_one (by have := D.d_pos; positivity)

theorem r_le_ρ : D.r ≤ D.ρ := by
  conv_lhs => rw [← Real.rpow_one D.r]
  refine Real.rpow_le_rpow_of_exponent_ge D.r_pos D.r_lt_one.le ?_
  rw [div_le_one (Nat.cast_pos.2 D.d_pos)]
  exact_mod_cast D.d_pos

theorem inv_natCast_le_ρ : (p : ℝ)⁻¹ ≤ D.ρ := D.inv_natCast_le_r.trans D.r_le_ρ

/-- The ideal of `𝓞_ℂ_[p]` of elements of norm at most `D.ρ`. -/
def ideal : Ideal 𝓞_ℂ_[p] where
  carrier := {a | ‖(a : ℂ_[p])‖ ≤ D.ρ}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    push_cast
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp [D.ρ_nonneg]
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    push_cast
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (PadicComplexInt.mem_iff_norm_le_one.1 c.property)).trans ha

theorem mem_ideal {a : 𝓞_ℂ_[p]} : a ∈ D.ideal ↔ ‖(a : ℂ_[p])‖ ≤ D.ρ := Iff.rfl

/-- `p` lies in `D.ideal`. -/
theorem span_le_ideal : Ideal.span {(p : 𝓞_ℂ_[p])} ≤ D.ideal := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_ideal]
  push_cast
  rw [PadicComplex.norm_p]
  exact D.inv_natCast_le_ρ

/-- The `n`-th projection of the tilt: `x` goes to the untilt of its `D.d ^ n`-th root modulo
`D.ideal` (`LocalFieldReconstruction.MixedChar.NormFieldData.pr_apply`), defined as the coordinate
of index `D.f * n` reduced modulo `D.ideal`. -/
noncomputable def pr (n : ℕ) : PreTilt 𝓞_ℂ_[p] p →+* 𝓞_ℂ_[p] ⧸ D.ideal :=
  (Ideal.Quotient.factor D.span_le_ideal).comp (PreTilt.coeff (D.f * n))

/-- `D.pr n x` is the class of the untilt of the `p ^ (D.f * n)`-th root of `x`. -/
theorem pr_apply (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) :
    D.pr n x = Ideal.Quotient.mk D.ideal
      (untilt (((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[D.f * n]) x)) := by
  rw [pr, RingHom.comp_apply, coeff_eq_mk_untilt_iterate, Ideal.Quotient.factor_mk]

/-- The projections are compatible: `D.pr n x` is the `D.d`-th power of `D.pr (n + 1) x`. -/
theorem pr_succ_pow (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) : D.pr (n + 1) x ^ D.d = D.pr n x := by
  rw [pr, pr, RingHom.comp_apply, RingHom.comp_apply, ← map_pow, D.d_eq, mul_add, mul_one,
    coeff_add_pow_pow]

/-- `D.pr n x` vanishes exactly when the untilt of `x` has norm at most `D.ρ ^ D.d ^ n`: the
untilt of the `D.d ^ n`-th root of `x` has norm `‖x.untilt‖ ^ (1 / D.d ^ n)`. -/
theorem pr_eq_zero_iff (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) :
    D.pr n x = 0 ↔ ‖(x.untilt : ℂ_[p])‖ ≤ D.ρ ^ D.d ^ n := by
  rw [pr_apply, Ideal.Quotient.eq_zero_iff_mem, mem_ideal,
    ← untilt_iterate_frobeniusEquiv_symm_pow x (D.f * n), SubmonoidClass.coe_pow, norm_pow,
    D.d_eq, ← pow_mul, pow_le_pow_iff_left₀ (norm_nonneg _) D.ρ_nonneg
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

/-- Congruent elements modulo `D.ideal` have congruent `p ^ m`-th powers modulo `p`, for `m` large:
`D.ρ ^ p ^ k ≤ ‖p‖` for some `k`. -/
theorem exists_mk_pow_eq : ∃ k, ∀ u v : 𝓞_ℂ_[p], u - v ∈ D.ideal → ∀ m, k ≤ m →
    Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (u ^ p ^ m) =
      Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (v ^ p ^ m) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (Nat.cast_pos.2 hp.pos)) D.ρ_lt_one
  refine ⟨k, fun u v huv m hm ↦ ?_⟩
  have : CharP (𝓞_ℂ_[p] ⧸ Ideal.span {(p : 𝓞_ℂ_[p])}) p :=
    (inferInstance : CharP (ModP 𝓞_ℂ_[p] p) p)
  rw [← sub_eq_zero, map_pow, map_pow, ← sub_pow_char_pow, ← map_sub, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine dvd_of_norm_le_norm ?_
  rw [SubmonoidClass.coe_pow, norm_pow]
  push_cast
  rw [PadicComplex.norm_p]
  calc ‖(u : ℂ_[p]) - v‖ ^ p ^ m ≤ D.ρ ^ p ^ m := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
        have := (D.mem_ideal).1 huv
        push_cast at this
        exact this
    _ ≤ D.ρ ^ k := pow_le_pow_of_le_one D.ρ_nonneg D.ρ_lt_one.le
        (hm.trans (Nat.lt_pow_self hp.one_lt).le)
    _ ≤ _ := hk.le

/-- An element of the tilt is determined by its projections from any index on: the untilt of the
difference has norm at most `D.ρ ^ D.d ^ n` for all large `n`. -/
theorem eq_of_forall_pr_eq {x y : PreTilt 𝓞_ℂ_[p] p} {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n → D.pr n x = D.pr n y) : x = y := by
  rw [← sub_eq_zero, ← untilt_eq_zero_iff]
  by_contra hne
  have hpos : 0 < ‖(((x - y).untilt : 𝓞_ℂ_[p]) : ℂ_[p])‖ :=
    norm_pos_iff.2 fun h0 ↦ hne (Subtype.ext h0)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hpos D.ρ_lt_one
  have h₁ := (D.pr_eq_zero_iff (max m n₀) (x - y)).1
    (by rw [map_sub, h _ (le_max_right _ _), sub_self])
  have h₂ : D.ρ ^ D.d ^ max m n₀ ≤ D.ρ ^ m :=
    pow_le_pow_of_le_one D.ρ_nonneg D.ρ_lt_one.le
      ((le_max_left m n₀).trans (Nat.lt_pow_self D.one_lt_d).le)
  linarith

/-- Every sequence in `𝓞_ℂ_[p] ⧸ D.ideal` compatible for `D.d`-th powers from the index `n₀` on is
the sequence of projections of an element of the tilt, from `n₀` on. -/
theorem exists_pr_eq (a : ℕ → 𝓞_ℂ_[p] ⧸ D.ideal) (n₀ : ℕ)
    (ha : ∀ n, n₀ ≤ n → a (n + 1) ^ D.d = a n) : ∃ x, ∀ n, n₀ ≤ n → D.pr n x = a n := by
  obtain ⟨k, hk⟩ := D.exists_mk_pow_eq
  choose α hα using fun n ↦ Ideal.Quotient.mk_surjective (a n)
  have hpow : ∀ n, n₀ ≤ n → ∀ m, a (n + m) ^ D.d ^ m = a n := by
    intro n hn m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, ha _ (by omega), ih]
  let N : ℕ → ℕ := fun j ↦ n₀ + j + k
  have hN : ∀ j, n₀ + j + k ≤ D.f * N j := fun j ↦ Nat.le_mul_of_pos_left _ D.f_pos
  let c : ℕ → ModP 𝓞_ℂ_[p] p := fun j ↦
    Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (α (N j) ^ p ^ (D.f * N j - j))
  have hc : ∀ j, c (j + 1) ^ p = c j := by
    intro j
    have hN1 : N (j + 1) = N j + 1 := by simp only [N]; omega
    have he : D.f * N (j + 1) - (j + 1) + 1 = D.f + (D.f * N j - j) := by
      rw [hN1, mul_add, mul_one]
      have h1 : n₀ + j + k ≤ D.f * N j := hN j
      have h2 := D.f_pos
      generalize D.f * N j = E at h1 ⊢
      omega
    simp only [c]
    rw [← map_pow, ← pow_mul, ← pow_succ, he, pow_add, pow_mul, hN1]
    refine hk _ _ ((Ideal.Quotient.eq).1 ?_) _ ?_
    swap
    · have h1 : n₀ + j + k ≤ D.f * N j := hN j
      generalize D.f * N j = E at h1 ⊢
      omega
    rw [map_pow, hα, hα, ← D.d_eq, ha _ (by simp only [N]; omega)]
  let y : Perfection (ModP 𝓞_ℂ_[p] p) p := ⟨c, hc⟩
  refine ⟨PreTilt.equivPerfection.symm y, fun n hn ↦ ?_⟩
  rw [pr, RingHom.comp_apply, PreTilt.coeff_equivPerfection_symm, Perfection.coeff_mk]
  simp only [c]
  have hNn : n ≤ N (D.f * n) := (Nat.le_mul_of_pos_left _ D.f_pos).trans (by simp only [N]; omega)
  rw [Ideal.Quotient.factor_mk, map_pow, hα, ← Nat.mul_sub, pow_mul, ← D.d_eq,
    ← hpow n hn (N (D.f * n) - n), Nat.add_sub_cancel' hNn]

/-- The tilt is the inverse limit of `𝓞_ℂ_[p] ⧸ D.ideal` along `D.d`-th powers: a sequence
compatible from the index `n₀` on is the sequence of projections of exactly one element of the
tilt, from `n₀` on. -/
theorem existsUnique_pr_eq (a : ℕ → 𝓞_ℂ_[p] ⧸ D.ideal) (n₀ : ℕ)
    (ha : ∀ n, n₀ ≤ n → a (n + 1) ^ D.d = a n) :
    ∃! x : PreTilt 𝓞_ℂ_[p] p, ∀ n, n₀ ≤ n → D.pr n x = a n := by
  obtain ⟨x, hx⟩ := D.exists_pr_eq a n₀ ha
  exact ⟨x, hx, fun y hy ↦ D.eq_of_forall_pr_eq fun n hn ↦ (hy n hn).trans (hx n hn).symm⟩

end NormFieldData

end LocalFieldReconstruction.MixedChar
