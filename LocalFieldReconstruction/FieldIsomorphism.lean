module

public import Mathlib

/-!
# Field isomorphisms of local fields preserve the valuation

Every ring isomorphism `e : K₀ ≃+* K₁` of nonarchimedean local fields maps the valuation ring
`𝒪[K₀]` onto `𝒪[K₁]`, so it preserves the valuative relation and is continuous. The valuation ring
is cut out by the ring structure alone: for a prime `ℓ` larger than the cardinality of the residue
field, a nonzero element is a unit of `𝒪[K]` exactly when it has an `ℓ ^ n`th root for every `n`
(`LocalFieldReconstruction.valuation_eq_one_iff_hasAllRootsPow`). A unit `x` has these roots
by Hensel's lemma, the `ℓ ^ n`th power map being a bijection of the residue field's units, of
order prime to `ℓ`; an element of nonzero valuation `k` has none once `ℓ ^ n` does not divide `k`.
The maximal ideal is then the set of the nonzero `x` that are not units but with `1 + x` a unit.
This is a special case of F. K. Schmidt's theorem that a field which is not separably closed is
henselian for at most one rank-one valuation up to equivalence
([Engler–Prestel 2005, Thm. 4.4.1][EnglerPrestel2005]), proved here directly.

## Main statements

* `LocalFieldReconstruction.valuation_le_one_iff_isIntegralByRoots`: the valuation ring of `K`
  described through the ring structure.
* `LocalFieldReconstruction.valuation_map_le_one_iff`: a ring isomorphism `e : K₀ ≃+* K₁` maps
  `𝒪[K₀]` onto `𝒪[K₁]`.
* `LocalFieldReconstruction.vle_map_iff`: a ring isomorphism `e : K₀ ≃+* K₁` satisfies
  `e x ≤ᵥ e y ↔ x ≤ᵥ y`.
* `LocalFieldReconstruction.continuous_ringEquiv`: every ring isomorphism of nonarchimedean local
  fields is continuous.

## References

* [EnglerPrestel2005] A. J. Engler, A. Prestel, *Valued Fields*, Springer Monographs in
  Mathematics, Springer, Berlin (2005).
-/

@[expose] public section

open ValuativeRel Polynomial

namespace LocalFieldReconstruction

section Roots

variable {R : Type*} [CommRing R]

/-- `x` is nonzero and has an `ℓ ^ n`th root for every `n`. -/
def HasAllRootsPow (ℓ : ℕ) (x : R) : Prop :=
  x ≠ 0 ∧ ∀ n : ℕ, ∃ y : R, y ^ ℓ ^ n = x

/-- `x` lies in the valuation ring, as the ring structure sees it through the prime `ℓ`: it is
`0`, or a unit (`HasAllRootsPow ℓ x`), or a nonzero non-unit `x` with `1 + x` a unit. -/
def IsIntegralByRoots (ℓ : ℕ) (x : R) : Prop :=
  x = 0 ∨ HasAllRootsPow ℓ x ∨ (x ≠ 0 ∧ ¬ HasAllRootsPow ℓ x ∧ HasAllRootsPow ℓ (1 + x))

variable {S : Type*} [CommRing S]

theorem hasAllRootsPow_map_iff (e : R ≃+* S) (ℓ : ℕ) (x : R) :
    HasAllRootsPow ℓ (e x) ↔ HasAllRootsPow ℓ x := by
  unfold HasAllRootsPow
  refine and_congr (by simp) (forall_congr' fun n => ⟨fun ⟨y, hy⟩ => ⟨e.symm y, ?_⟩,
    fun ⟨y, hy⟩ => ⟨e y, by rw [← map_pow, hy]⟩⟩)
  rw [← e.injective.eq_iff, map_pow, RingEquiv.apply_symm_apply, hy]

theorem isIntegralByRoots_map_iff (e : R ≃+* S) (ℓ : ℕ) (x : R) :
    IsIntegralByRoots ℓ (e x) ↔ IsIntegralByRoots ℓ x := by
  unfold IsIntegralByRoots
  have h1 : (1 : S) + e x = e (1 + x) := by simp
  rw [h1, hasAllRootsPow_map_iff, hasAllRootsPow_map_iff]
  simp

end Roots

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

open IsLocalRing in
/-- A unit of the valuation ring has an `ℓ ^ n`th root for every `n`, when `ℓ` is a prime other
than the residue characteristic and prime to the order of the residue field's units. -/
theorem exists_pow_eq_of_valuation_eq_one {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓk : ((ℓ : 𝓀[K]) ≠ 0)) (hcop : Nat.Coprime ℓ (Nat.card 𝓀[K]ˣ))
    {x : K} (hx : valuation K x = 1) (n : ℕ) : ∃ y : K, y ^ ℓ ^ n = x := by
  have hxO : x ∈ 𝒪[K] := (Valuation.mem_integer_iff _ _).2 hx.le
  set x' : 𝒪[K] := ⟨x, hxO⟩
  have hx'u : IsUnit x' := (Valuation.integer.integers _).isUnit_iff_valuation_eq_one.2 hx
  set N := ℓ ^ n with hN
  have hcopN : Nat.Coprime (Nat.card 𝓀[K]ˣ) N := (Nat.Coprime.pow_left n hcop).symm
  -- the residue of `x'` has an `N`th root in the residue field
  have hres : residue 𝒪[K] x' ≠ 0 := (residue_ne_zero_iff_isUnit _).2 hx'u
  obtain ⟨ybar, hybar⟩ : ∃ ybar : 𝓀[K]ˣ, ybar ^ N = Units.mk0 _ hres :=
    ⟨(powCoprime hcopN).symm (Units.mk0 _ hres), (powCoprime hcopN).apply_symm_apply _⟩
  obtain ⟨y₀, hy₀⟩ := residue_surjective (R := 𝒪[K]) (ybar : 𝓀[K])
  -- Hensel's lemma for `X ^ N - x'`
  set f : 𝒪[K][X] := X ^ N - C x'
  have hN0 : N ≠ 0 := pow_ne_zero _ hℓ.ne_zero
  have hmonic : f.Monic := monic_X_pow_sub_C _ hN0
  have heval : f.eval y₀ ∈ maximalIdeal 𝒪[K] := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change residue 𝒪[K] (f.eval y₀) = 0
    simp only [f, eval_sub, eval_pow, eval_X, eval_C, map_sub, map_pow, hy₀]
    rw [← Units.val_pow_eq_pow_val, hybar, Units.val_mk0, sub_self]
  have hderiv : IsUnit (f.derivative.eval y₀) := by
    rw [← residue_ne_zero_iff_isUnit]
    simp only [f, derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
      eval_pow, eval_X, eval_natCast, map_mul, map_pow, map_natCast, hy₀, hN, Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ hℓk) (pow_ne_zero _ ybar.ne_zero)
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  obtain ⟨y, hy, -⟩ := HenselianRing.is_henselian (I := maximalIdeal 𝒪[K]) f hmonic y₀ heval
    (hderiv.map _)
  refine ⟨(y : K), ?_⟩
  have : y ^ N = x' := by
    have := hy.eq_zero
    simp only [f, eval_sub, eval_pow, eval_X, eval_C] at this
    exact sub_eq_zero.1 this
  rw [← Subring.coe_pow, this]

/-- An element of `K` with an `ℓ ^ n`th root for every `n` has valuation one, if nonzero. -/
theorem valuation_eq_one_of_forall_exists_pow_eq {ℓ : ℕ} (hℓ : ℓ.Prime) {x : K} (hx0 : x ≠ 0)
    (h : ∀ n : ℕ, ∃ y : K, y ^ ℓ ^ n = x) : valuation K x = 1 := by
  set φ := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  have hv0 : φ (valuation K x) ≠ 0 := by simpa using hx0
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.1 hv0
  suffices hk0 : k = 1 by
    apply φ.injective
    change φ (valuation K x) = φ 1
    rw [← hk, hk0, map_one]
    rfl
  have hdvd : ∀ n : ℕ, (ℓ : ℤ) ^ n ∣ Multiplicative.toAdd k := by
    intro n
    obtain ⟨y, hy⟩ := h n
    have hy0 : y ≠ 0 := by rintro rfl; simp [hℓ.ne_zero] at hy; exact hx0 hy.symm
    have hvy0 : φ (valuation K y) ≠ 0 := by simpa using hy0
    obtain ⟨j, hj⟩ := WithZero.ne_zero_iff_exists.1 hvy0
    have : φ (valuation K x) = φ (valuation K y) ^ ℓ ^ n := by rw [← hy]; simp
    rw [← hk, ← hj, ← WithZero.coe_pow, WithZero.coe_inj] at this
    refine ⟨Multiplicative.toAdd j, ?_⟩
    rw [this, toAdd_pow, nsmul_eq_mul, mul_comm]
    push_cast
    ring
  have : Multiplicative.toAdd k = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := hdvd (Multiplicative.toAdd k).natAbs
    have h1 : ((ℓ : ℤ) ^ (Multiplicative.toAdd k).natAbs).natAbs ≤
        (Multiplicative.toAdd k).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero ⟨m, hm⟩ hne
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    exact absurd h1 (not_le.2 (Nat.lt_pow_self hℓ.one_lt))
  simpa using this

/-- For a prime `ℓ` other than the residue characteristic and prime to the order of the residue
field's units, a nonzero element of `K` is a unit of the valuation ring exactly when it has an
`ℓ ^ n`th root for every `n`. -/
theorem valuation_eq_one_iff_hasAllRootsPow {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓk : ((ℓ : 𝓀[K]) ≠ 0))
    (hcop : Nat.Coprime ℓ (Nat.card 𝓀[K]ˣ)) (x : K) :
    valuation K x = 1 ↔ HasAllRootsPow ℓ x := by
  refine ⟨fun hx => ⟨?_, exists_pow_eq_of_valuation_eq_one K hℓ hℓk hcop hx⟩,
    fun ⟨hx0, h⟩ => valuation_eq_one_of_forall_exists_pow_eq K hℓ hx0 h⟩
  rintro rfl
  simp at hx

/-- The valuation ring of `K`, described through the ring structure of `K` and a prime `ℓ` larger
than the cardinality of the residue field. -/
theorem valuation_le_one_iff_isIntegralByRoots {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓq : Nat.card 𝓀[K] < ℓ) (x : K) :
    valuation K x ≤ 1 ↔ IsIntegralByRoots ℓ x := by
  have hq1 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hcard : Nat.card 𝓀[K]ˣ < ℓ := by
    rw [Nat.card_units]; omega
  have hcop : Nat.Coprime ℓ (Nat.card 𝓀[K]ˣ) :=
    Nat.coprime_of_lt_prime Nat.card_pos.ne' hcard hℓ
  have hℓk : ((ℓ : 𝓀[K]) ≠ 0) := by
    intro h
    obtain ⟨p, hp⟩ := CharP.exists 𝓀[K]
    have hpℓ : p ∣ ℓ := (CharP.cast_eq_zero_iff 𝓀[K] p ℓ).1 h
    have hpprime : p.Prime := (CharP.char_is_prime_or_zero 𝓀[K] p).resolve_right
      (fun h0 => by subst h0; exact CharP.ringChar_ne_zero_of_finite 𝓀[K] (ringChar.eq 𝓀[K] 0))
    have hpq : p ≤ Nat.card 𝓀[K] := by
      have := Fintype.ofFinite 𝓀[K]
      have : Fact p.Prime := ⟨hpprime⟩
      obtain ⟨m, -, hm⟩ := FiniteField.card 𝓀[K] p
      rw [Nat.card_eq_fintype_card, hm]
      exact Nat.le_self_pow m.property.ne' p
    rcases (Nat.prime_dvd_prime_iff_eq hpprime hℓ).1 hpℓ with rfl
    omega
  have hiff := valuation_eq_one_iff_hasAllRootsPow K hℓ hℓk hcop
  unfold IsIntegralByRoots
  rw [← hiff, ← hiff]
  constructor
  · intro hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    rcases hx.lt_or_eq with hlt | heq
    · refine Or.inr (Or.inr ⟨hx0, hlt.ne, ?_⟩)
      rw [add_comm]
      exact Valuation.map_add_eq_of_lt_right _ (by simpa using hlt) |>.trans (by simp)
    · exact Or.inr (Or.inl heq)
  · rintro (rfl | h | ⟨hx0, hne, h1⟩)
    · simp
    · exact h.le
    · by_contra hgt
      push Not at hgt
      have : valuation K (1 + x) = valuation K x :=
        Valuation.map_add_eq_of_lt_right _ (by simpa using hgt)
      rw [this] at h1
      exact hgt.ne' h1

section Isomorphism

variable {K₀ K₁ : Type*}
  [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
  [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- A ring isomorphism of nonarchimedean local fields maps the valuation ring onto the valuation
ring. -/
theorem valuation_map_le_one_iff (e : K₀ ≃+* K₁) (x : K₀) :
    valuation K₁ (e x) ≤ 1 ↔ valuation K₀ x ≤ 1 := by
  obtain ⟨ℓ, hℓle, hℓ⟩ := Nat.exists_infinite_primes (Nat.card 𝓀[K₀] + Nat.card 𝓀[K₁] + 1)
  rw [valuation_le_one_iff_isIntegralByRoots K₁ hℓ (by omega),
    valuation_le_one_iff_isIntegralByRoots K₀ hℓ (by omega), isIntegralByRoots_map_iff]

/-- A ring isomorphism of nonarchimedean local fields preserves the valuative relation. -/
theorem vle_map_iff (e : K₀ ≃+* K₁) (x y : K₀) : e x ≤ᵥ e y ↔ x ≤ᵥ y := by
  rw [(valuation K₁).vle_iff_le, (valuation K₀).vle_iff_le]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hey : e y ≠ 0 := by simpa using hy
  have h1 : valuation K₁ (e x) ≤ valuation K₁ (e y) ↔ valuation K₁ (e (x / y)) ≤ 1 := by
    rw [map_div₀, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using hey))]
  have h0 : valuation K₀ x ≤ valuation K₀ y ↔ valuation K₀ (x / y) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using hy))]
  rw [h1, h0, valuation_map_le_one_iff]

/-- Every ring isomorphism of nonarchimedean local fields is continuous. -/
theorem continuous_ringEquiv (e : K₀ ≃+* K₁) : Continuous e := by
  refine continuous_of_continuousAt_zero e ?_
  rw [ContinuousAt, map_zero, (IsValuativeTopology.hasBasis_nhds_zero K₀).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero K₁)]
  intro γ _
  obtain ⟨b, hb⟩ := valuation_surjective (γ : ValueGroupWithZero K₁)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact γ.ne_zero (by simpa using hb.symm)
  refine ⟨Units.mk0 (valuation K₀ (e.symm b)) (by simpa using hb0), trivial, fun x hx => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
  rw [← hb]
  by_contra h
  rw [not_lt, ← (valuation K₁).vle_iff_le, ← e.apply_symm_apply b, vle_map_iff,
    (valuation K₀).vle_iff_le] at h
  exact (not_le.2 hx) h

end Isomorphism

end LocalFieldReconstruction
