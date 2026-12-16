import Mathlib

/-!
# The shifts of the symbol connect every coset

A function `lam` on the positive rationals invariant under each shift
`fun v ↦ v + p ^ padicValRat p v / (p ^ f - 1)` is constant on each coset of the subgroup of the
rationals `(m / ((p ^ f - 1) * p ^ k) : ℚ)`, for `m` an integer and `k` a natural number:
`shifts_connect`. It is the arithmetic step in the symbol of a filtered class of
`SolvableQuotient K 3` over `SolvableQuotient K 2`, for `K` of equal characteristic.
-/

namespace LocalFieldReconstruction

/-- The denominator `(p : ℚ) ^ f - 1` is positive and has `p`-adic valuation zero. -/
private lemma shifts_aux_den (p : ℕ) [Fact p.Prime] (f : ℕ) (hf : 0 < f) :
    0 < (p : ℚ) ^ f - 1 ∧ padicValRat p ((p : ℚ) ^ f - 1) = 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpf : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp1
  have hcast : ((p : ℚ) ^ f - 1) = ((p ^ f - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub hpf.le]; push_cast; ring
  constructor
  · rw [hcast]; exact_mod_cast Nat.sub_pos_of_lt hpf
  · rw [hcast, padicValRat.of_nat]
    norm_cast
    apply multiplicity_eq_zero_of_not_dvd
    intro hdvd
    have h1 : p ∣ p ^ f := dvd_pow_self p hf.ne'
    have h2 : p ∣ 1 := by
      have := Nat.dvd_sub h1 hdvd
      rwa [Nat.sub_sub_self hpf.le] at this
    exact hp1.ne' (Nat.dvd_one.mp h2)

/-- The shift `p ^ k / d` has `p`-adic valuation `k` when `d` has valuation zero. -/
private lemma shifts_aux_val_shift (p : ℕ) [Fact p.Prime] (d : ℚ) (hd : 0 < d)
    (hvd : padicValRat p d = 0) (k : ℤ) : padicValRat p ((p : ℚ) ^ k / d) = k := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [padicValRat.div (zpow_ne_zero _ hp0) hd.ne', padicValRat.zpow,
    padicValRat.self (Fact.out : p.Prime).one_lt, hvd]
  ring

/-- A multiple `j * (p ^ k / d)` with `0 < j` and `j < p` also has `p`-adic valuation `k`. -/
private lemma shifts_aux_val_mul_shift (p : ℕ) [Fact p.Prime] (d : ℚ) (hd : 0 < d)
    (hvd : padicValRat p d = 0) (k : ℤ) (j : ℕ) (hj0 : 0 < j) (hjp : j < p) :
    padicValRat p ((j : ℚ) * ((p : ℚ) ^ k / d)) = k := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : (0 : ℚ) < (p : ℚ) ^ k / d := div_pos (zpow_pos hp0 k) hd
  rw [padicValRat.mul (by exact_mod_cast hj0.ne') hs.ne', padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hj0 hjp),
    shifts_aux_val_shift p d hd hvd k]
  simp

/-- `lam` is constant along `j` shifts by `p ^ w / d` from `u > 0` at points of valuation `w`. -/
private lemma shifts_aux_chain (p : ℕ) {X : Type*} (lam : ℚ → X) (d : ℚ) (hd : 0 < d)
    (h : ∀ v : ℚ, 0 < v → lam (v + (p : ℚ) ^ (padicValRat p v) / d) = lam v)
    (u : ℚ) (hu : 0 < u) (w : ℤ) (j : ℕ)
    (hj : ∀ i : ℕ, i < j → padicValRat p (u + i * ((p : ℚ) ^ w / d)) = w) :
    lam (u + j * ((p : ℚ) ^ w / d)) = lam u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : 0 ≤ (p : ℚ) ^ w / d := div_nonneg (zpow_nonneg (Nat.cast_nonneg p) w) hd.le
    have hpos : 0 < u + j * ((p : ℚ) ^ w / d) :=
      add_pos_of_pos_of_nonneg hu (mul_nonneg (Nat.cast_nonneg j) hs)
    have hstep := h _ hpos
    rw [hj j (Nat.lt_succ_self j)] at hstep
    rw [← ih (fun i hi => hj i (Nat.lt_succ_of_lt hi)), ← hstep]
    congr 1
    push_cast
    ring

/-- The shift by `p ^ k / d` at `v > 0` of valuation at least `k` preserves `lam`. -/
private lemma shifts_aux_le (p : ℕ) [Fact p.Prime] {X : Type*} (lam : ℚ → X) (d : ℚ)
    (hd : 0 < d) (hvd : padicValRat p d = 0)
    (h : ∀ v : ℚ, 0 < v → lam (v + (p : ℚ) ^ (padicValRat p v) / d) = lam v) :
    ∀ (n : ℕ) (v : ℚ), 0 < v → ∀ k : ℤ, padicValRat p v = k + n →
      lam (v + (p : ℚ) ^ k / d) = lam v := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro n
  induction n with
  | zero =>
    intro v hv k hk
    simp only [Nat.cast_zero, add_zero] at hk
    rw [← hk]
    exact h v hv
  | succ n ih =>
    intro v hv k hk
    have h1 := ih v hv (k + 1) (by rw [hk]; push_cast; ring)
    have hs : 0 < (p : ℚ) ^ k / d := div_pos (zpow_pos hp0 k) hd
    have hchain := shifts_aux_chain p lam d hd h (v + (p : ℚ) ^ k / d) (add_pos hv hs) k
      (p - 1) (by
        intro i hi
        have e : v + (p : ℚ) ^ k / d + i * ((p : ℚ) ^ k / d)
            = ((i + 1 : ℕ) : ℚ) * ((p : ℚ) ^ k / d) + v := by
          push_cast; ring
        have hv1 := shifts_aux_val_mul_shift p d hd hvd k (i + 1) (by omega) (by omega)
        have hne : ((i + 1 : ℕ) : ℚ) * ((p : ℚ) ^ k / d) ≠ 0 :=
          mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero i)) hs.ne'
        have hpos : 0 < ((i + 1 : ℕ) : ℚ) * ((p : ℚ) ^ k / d) + v :=
          add_pos (mul_pos (by exact_mod_cast Nat.succ_pos i) hs) hv
        rw [e, padicValRat.add_eq_of_lt hpos.ne' hne hv.ne' (by rw [hv1, hk]; push_cast; omega),
          hv1])
    have e2 : v + (p : ℚ) ^ k / d + ((p - 1 : ℕ) : ℚ) * ((p : ℚ) ^ k / d)
        = v + (p : ℚ) ^ (k + 1) / d := by
      rw [Nat.cast_sub hp1.le, zpow_add_one₀ hp0.ne']
      push_cast
      ring
    rw [e2] at hchain
    rw [← hchain]
    exact h1

/-- Shifts by `p ^ w / d` from `v > 0` of valuation `w` stay at valuation `w`, then exceed it. -/
private lemma shifts_aux_jump (p : ℕ) [Fact p.Prime] (d : ℚ) (hd : 0 < d)
    (hvd : padicValRat p d = 0) (v : ℚ) (hv : 0 < v) :
    ∃ j : ℕ, (∀ i : ℕ, i < j →
        padicValRat p (v + i * ((p : ℚ) ^ (padicValRat p v) / d)) = padicValRat p v) ∧
      padicValRat p v < padicValRat p (v + j * ((p : ℚ) ^ (padicValRat p v) / d)) := by
  classical
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w := padicValRat p v with hw
  set t := (p : ℚ) ^ w / d with ht
  have htpos : 0 < t := div_pos (zpow_pos hp0 w) hd
  have htne : t ≠ 0 := htpos.ne'
  have hvt : padicValRat p t = w := shifts_aux_val_shift p d hd hvd w
  set y := v / t with hy
  have hypos : 0 < y := div_pos hv htpos
  have hvy : padicValRat p y = 0 := by
    rw [hy, padicValRat.div hv.ne' htpos.ne', hvt, ← hw, sub_self]
  -- the valuation of `v + i * t` is `w` plus that of `y + i`
  have key : ∀ i : ℕ, padicValRat p (v + i * t) = w + padicValRat p (y + i) := by
    intro i
    have e : v + i * t = t * (y + i) := by
      rw [hy]; field_simp
    have hyi : 0 < y + i := add_pos_of_pos_of_nonneg hypos (Nat.cast_nonneg i)
    rw [e, padicValRat.mul htpos.ne' hyi.ne', hvt]
  -- the denominator of `y` is prime to `p`
  have hb0 : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hbp : ¬ p ∣ y.den := by
    intro hdvd
    have h1 : 1 ≤ multiplicity p y.den := one_le_multiplicity_of_dvd y.den_nz hdvd
    have h2 : padicValInt p y.num = 0 := by
      rcases Rat.num_or_den_zero_padicVal y (Fact.out : p.Prime) with h | h
      · exact h
      · omega
    have h3 := padicValRat_def p y
    rw [hvy, h2] at h3
    omega
  -- the valuation of `y + i` is that of the integer `y.num + i * y.den`
  have hne : ∀ i : ℕ, (y.num + i * y.den : ℤ) ≠ 0 := by
    intro i
    have e : (((y.num + i * y.den : ℤ)) : ℚ) = (y + i) * y.den := by
      push_cast; rw [add_mul, Rat.mul_den_eq_num]
    have hpos : (0 : ℚ) < ((y.num + i * y.den : ℤ) : ℚ) := by
      rw [e]
      exact mul_pos (add_pos_of_pos_of_nonneg hypos (Nat.cast_nonneg i))
        (by exact_mod_cast y.den_pos)
    exact_mod_cast hpos.ne'
  have hval : ∀ i : ℕ, padicValRat p (y + i) = (padicValInt p (y.num + i * y.den) : ℤ) := by
    intro i
    have e : y + i = (((y.num + i * y.den : ℤ)) : ℚ) / (y.den : ℚ) := by
      rw [eq_div_iff hb0]; push_cast; rw [add_mul, Rat.mul_den_eq_num]
    rw [e, padicValRat.div (by exact_mod_cast hne i) hb0, padicValRat.of_int,
      padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hbp]
    simp
  -- some `j` makes `p` divide `y.num + j * y.den`
  have hex : ∃ j : ℕ, (p : ℤ) ∣ y.num + j * y.den := by
    have hbz : ((y.den : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hbp
    refine ⟨((-(y.num : ZMod p)) * ((y.den : ZMod p))⁻¹).val, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    ring
  refine ⟨Nat.find hex, fun i hi => ?_, ?_⟩
  · have hnd := Nat.find_min hex hi
    rw [key, hval, padicValInt.eq_zero_of_not_dvd hnd]
    simp
  · have hdv := Nat.find_spec hex
    rw [key, hval]
    have h1 : 1 ≤ padicValInt p (y.num + (Nat.find hex) * y.den) := by
      rcases (padicValInt_dvd_iff (p := p) 1 (y.num + (Nat.find hex) * y.den)).mp
          (by rw [pow_one]; exact hdv) with h | h
      · exact absurd h (hne _)
      · exact h
    omega

/-- The shift by `p ^ k / d` at any `v > 0` preserves `lam`, for every integer `k`. -/
private lemma shifts_aux_shift (p : ℕ) [Fact p.Prime] {X : Type*} (lam : ℚ → X) (d : ℚ)
    (hd : 0 < d) (hvd : padicValRat p d = 0)
    (h : ∀ v : ℚ, 0 < v → lam (v + (p : ℚ) ^ (padicValRat p v) / d) = lam v) (k : ℤ) :
    ∀ (n : ℕ) (v : ℚ), 0 < v → k - padicValRat p v ≤ n → lam (v + (p : ℚ) ^ k / d) = lam v := by
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsk : 0 < (p : ℚ) ^ k / d := div_pos (zpow_pos hp0 k) hd
  have hvsk : padicValRat p ((p : ℚ) ^ k / d) = k := shifts_aux_val_shift p d hd hvd k
  intro n
  induction n with
  | zero =>
    intro v hv hk
    exact shifts_aux_le p lam d hd hvd h (padicValRat p v - k).toNat v hv k (by omega)
  | succ n ih =>
    intro v hv hk
    by_cases hkv : k ≤ padicValRat p v
    · exact shifts_aux_le p lam d hd hvd h (padicValRat p v - k).toNat v hv k (by omega)
    · rw [not_le] at hkv
      obtain ⟨j, hj1, hj2⟩ := shifts_aux_jump p d hd hvd v hv
      have ht : 0 ≤ (p : ℚ) ^ (padicValRat p v) / d :=
        div_nonneg (zpow_nonneg (Nat.cast_nonneg p) _) hd.le
      -- `j` shifts at `v`
      have c1 := shifts_aux_chain p lam d hd h v hv (padicValRat p v) j hj1
      -- the same `j` shifts at `v + p ^ k / d`
      have c2 := shifts_aux_chain p lam d hd h (v + (p : ℚ) ^ k / d) (add_pos hv hsk)
        (padicValRat p v) j (by
          intro i hi
          have e : v + (p : ℚ) ^ k / d + i * ((p : ℚ) ^ (padicValRat p v) / d)
              = (v + i * ((p : ℚ) ^ (padicValRat p v) / d)) + (p : ℚ) ^ k / d := by ring
          have hpos : 0 < v + i * ((p : ℚ) ^ (padicValRat p v) / d) :=
            add_pos_of_pos_of_nonneg hv (mul_nonneg (Nat.cast_nonneg i) ht)
          rw [e, padicValRat.add_eq_of_lt (add_pos hpos hsk).ne' hpos.ne' hsk.ne'
            (by rw [hj1 i hi, hvsk]; exact hkv), hj1 i hi])
      have e2 : v + (p : ℚ) ^ k / d + j * ((p : ℚ) ^ (padicValRat p v) / d)
          = (v + j * ((p : ℚ) ^ (padicValRat p v) / d)) + (p : ℚ) ^ k / d := by ring
      rw [e2] at c2
      have hpos : 0 < v + j * ((p : ℚ) ^ (padicValRat p v) / d) :=
        add_pos_of_pos_of_nonneg hv (mul_nonneg (Nat.cast_nonneg j) ht)
      have c3 := ih _ hpos (by omega)
      rw [← c2, c3, c1]

/-- The arithmetic of the shifts in the symbol of a filtered class of `SolvableQuotient K 3` over
`SolvableQuotient K 2`: let `p` be an odd prime, `0 < f`, and `lam` a function on the rationals with
`lam (v + p ^ padicValRat p v / (p ^ f - 1)) = lam v` for every `0 < v`. Then `lam v' = lam v` for
all positive `v`, `v'` whose difference is `m / ((p ^ f - 1) * p ^ k)` for an integer `m` and a
natural number `k`. -/
theorem shifts_connect (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (f : ℕ) (hf : 0 < f) {X : Type*}
    (lam : ℚ → X)
    (h : ∀ v : ℚ, 0 < v →
      lam (v + (p : ℚ) ^ (padicValRat p v) / ((p : ℚ) ^ f - 1)) = lam v) :
    ∀ v v' : ℚ, 0 < v → 0 < v' →
      (∃ (m : ℤ) (k : ℕ), v' - v = (m : ℚ) / (((p : ℚ) ^ f - 1) * (p : ℚ) ^ k)) →
      lam v' = lam v := by
  -- the proof does not use the hypothesis `hp` that `p` is odd
  obtain ⟨hdpos, hvd⟩ := shifts_aux_den p f hf
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0' : (p : ℚ) ≠ 0 := hp0.ne'
  have hdne : (p : ℚ) ^ f - 1 ≠ 0 := hdpos.ne'
  -- every shift by `p ^ k / d`, at every positive point
  have hQ : ∀ (k : ℤ) (v : ℚ), 0 < v → lam (v + (p : ℚ) ^ k / ((p : ℚ) ^ f - 1)) = lam v :=
    fun k v hv => shifts_aux_shift p lam _ hdpos hvd h k (k - padicValRat p v).toNat v hv
      (by omega)
  -- every positive multiple of `1 / (d * p ^ K)`
  have hR : ∀ (K n : ℕ) (v : ℚ), 0 < v →
      lam (v + n * ((p : ℚ) ^ (-(K : ℤ)) / ((p : ℚ) ^ f - 1))) = lam v := by
    intro K n
    induction n with
    | zero => intro v hv; simp
    | succ n ih =>
      intro v hv
      have ht : 0 ≤ (p : ℚ) ^ (-(K : ℤ)) / ((p : ℚ) ^ f - 1) :=
        div_nonneg (zpow_nonneg (Nat.cast_nonneg p) _) hdpos.le
      have hpos : 0 < v + n * ((p : ℚ) ^ (-(K : ℤ)) / ((p : ℚ) ^ f - 1)) :=
        add_pos_of_pos_of_nonneg hv (mul_nonneg (Nat.cast_nonneg n) ht)
      have hstep := hQ (-(K : ℤ)) _ hpos
      rw [← ih v hv, ← hstep]
      congr 1
      push_cast
      ring
  rintro v v' hv hv' ⟨m, K, hm⟩
  have he : (m : ℚ) / (((p : ℚ) ^ f - 1) * (p : ℚ) ^ K)
      = m * ((p : ℚ) ^ (-(K : ℤ)) / ((p : ℚ) ^ f - 1)) := by
    rw [zpow_neg, zpow_natCast]
    field_simp
  rw [he] at hm
  rcases le_or_gt 0 m with hm0 | hm0
  · have e : v' = v + (m.toNat : ℕ) * ((p : ℚ) ^ (-(K : ℤ)) / ((p : ℚ) ^ f - 1)) := by
      have hc : ((m.toNat : ℕ) : ℚ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0
      rw [hc]; linarith
    rw [e]
    exact hR K _ v hv
  · have e : v = v' + ((-m).toNat : ℕ) * ((p : ℚ) ^ (-(K : ℤ)) / ((p : ℚ) ^ f - 1)) := by
      have hc : (((-m).toNat : ℕ) : ℚ) = -m := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hc]; linarith
    rw [e]
    exact (hR K _ v' hv').symm

end LocalFieldReconstruction
