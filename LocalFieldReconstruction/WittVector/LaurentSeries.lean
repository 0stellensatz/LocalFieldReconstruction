module

public import Mathlib
public import TauCeti.RingTheory.HahnSeries.Map
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import LocalFieldReconstruction.WittVector.CharP

/-!
# Laurent series over the Witt vectors

Let `p` be a prime, `k` a commutative ring and `φ : k⸨X⸩ →+* Ω` a ring homomorphism, typically the
embedding of a local field of characteristic `p`, with residue field `k` and uniformizer
`φ (HahnSeries.single 1 1)`, into a field `Ω` of characteristic `p`. This file constructs, without
any topology, the ring homomorphism `laurentSeriesLift p φ : (𝕎 k)⸨X⸩ →+* 𝕎 Ω` that is
`WittVector.map (φ.comp HahnSeries.C)` on the constants and sends `X` to the Teichmüller
representative of the uniformizer. It is through this map that the lifting of the local field modulo
`p ^ M` is the ring of Laurent series in the Teichmüller representative of the uniformizer over the
Witt vectors of length `M` of `k` ([Abrashkin 2010, §1.1][Abrashkin2010]).

The map is `WittVector.map φ` composed with one universal ring homomorphism
`laurentSeriesWittLift p k : (𝕎 k)⸨X⸩ →+* 𝕎 (k⸨X⸩)`, the extension to the localization at the powers
of `X` of `WittVector.powerSeriesWittLift p k : (𝕎 k)⟦X⟧ →+* 𝕎 (k⟦X⟧)`. The latter is a limit,
coordinate by coordinate and `X`-adically, of the evaluation `WittVector.polynomialWittLift p k` of
polynomials at the Teichmüller representative of `PowerSeries.X`, taken on the truncations
`PowerSeries.trunc m f`. The limit is formed by hand: the coefficient of `X ^ j` in the `n`-th
coordinate of `WittVector.powerSeriesWittLift p k f` is read off the truncation at `j + 1`, and the
evaluations at two truncations are congruent modulo the ideal
`WittVector.coeffIdeal p (Ideal.span {PowerSeries.X ^ m})` of Witt vectors whose coordinates are all
divisible by `PowerSeries.X ^ m`; these ideals meet in `0`, which makes the limit a ring
homomorphism and unique.

The map so obtained sends constants and monomials where it should; when `k` has characteristic `p`,
it commutes with the Frobenius, which acts on `(𝕎 k)⸨X⸩` as the Frobenius of the coefficients
followed by the substitution of `X ^ p` for `X`; its zeroth coordinate is `φ` of the reduction of
the coefficients; its coordinates lie in the image of `φ`; and it is functorial in `Ω`. The file
closes with the facts about these Laurent series that the comparison of liftings in
[Abrashkin 2010, §4][Abrashkin2010] uses: the Artin–Schreier type equations
`w j - PowerSeries.expandMap p ψ (w (π.symm j)) = g j` are solved exactly in power series, and over
a ring of characteristic `p` a Witt vector raised to the power `p ^ M` is congruent, modulo the Witt
vectors whose first `M + 1` coordinates vanish, to the Teichmüller representative of its zeroth
coordinate raised to the same power.

## Main definitions

* `LocalFieldReconstruction.WittVector.coeffIdeal p J`: the Witt vectors all of whose coordinates
  lie in the ideal `J`.
* `LocalFieldReconstruction.WittVector.powerSeriesWittLift p k`: the ring homomorphism
  `(𝕎 k)⟦X⟧ →+* 𝕎 (k⟦X⟧)` sending `X` to the Teichmüller representative of `PowerSeries.X`.
* `LocalFieldReconstruction.laurentSeriesWittLift p k`: its extension `(𝕎 k)⸨X⸩ →+* 𝕎 (k⸨X⸩)` to
  Laurent series.
* `LocalFieldReconstruction.laurentSeriesLift p φ`: the ring homomorphism `(𝕎 k)⸨X⸩ →+* 𝕎 Ω`
  attached to `φ : k⸨X⸩ →+* Ω`.
* `LocalFieldReconstruction.PowerSeries.expandMap p ψ`: the ring endomorphism `ψ` on the
  coefficients of power series followed by the substitution of `X ^ p` for `X`.
* `LocalFieldReconstruction.laurentFrobenius p k`: the Frobenius `WittVector.frobenius` on the
  coefficients of `(𝕎 k)⸨X⸩` followed by the substitution of `X ^ p` for `X`.

## Main statements

* `LocalFieldReconstruction.PowerSeries.ringHom_ext_of_iInf_eq_bot`: a ring homomorphism out of
  `R⟦X⟧` is determined by the constants and the image of `X`, when the powers of the latter lie in
  ideals meeting in `0`.
* `LocalFieldReconstruction.laurentSeriesLift_C`,
  `LocalFieldReconstruction.laurentSeriesLift_single_one`,
  `LocalFieldReconstruction.laurentSeriesLift_single`: constants and monomials.
* `LocalFieldReconstruction.frobenius_laurentSeriesLift`,
  `LocalFieldReconstruction.iterate_frobenius_laurentSeriesLift`,
  `LocalFieldReconstruction.iterate_laurentFrobenius`: compatibility with the Frobenius, and its
  iterates on `(𝕎 k)⸨X⸩`.
* `LocalFieldReconstruction.coeff_zero_laurentSeriesLift`: the zeroth coordinate.
* `LocalFieldReconstruction.laurentSeriesLift_mem_wittSubring`,
  `LocalFieldReconstruction.map_laurentSeriesLift_of_forall`: the coordinates lie in the image of
  `φ`, and the ring endomorphisms of `Ω` fixing that image fix `laurentSeriesLift p φ f`.
* `LocalFieldReconstruction.laurentSeriesLift_comp`,
  `LocalFieldReconstruction.laurentSeriesLift_iterateFrobenius`: functoriality in `Ω`.
* `LocalFieldReconstruction.PowerSeries.exists_sub_expandMap_eq`,
  `LocalFieldReconstruction.PowerSeries.eq_sum_add_iterate_of_sub_expandMap_eq`,
  `LocalFieldReconstruction.exists_laurentSeriesLift_sub_frobenius_eq`: the Artin–Schreier type
  equations, for families indexed by `ι` and permuted by `π`.
* `LocalFieldReconstruction.WittVector.teichmuller_coeff_zero_pow_sub_pow_mem_wittKer`,
  `LocalFieldReconstruction.val_zpow_sub_val_zpow_mem`: congruences of powers.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* No topology is put on `𝕎 Ω` or on `𝕎 (k⟦X⟧)`. The only limit, the `X`-adic one coordinate by
  coordinate in `𝕎 (k⟦X⟧)`, is formed by truncations, and its continuity is replaced by
  `LocalFieldReconstruction.PowerSeries.ringHom_ext_of_iInf_eq_bot` with the ideals
  `WittVector.coeffIdeal p (Ideal.span {PowerSeries.X ^ m})`: the identities that hold on `X` and on
  the constants hold everywhere, which proves the compatibility with the Frobenius and the formula
  for the zeroth coordinate.
* `laurentSeriesLift p φ` is defined as `(WittVector.map φ).comp (laurentSeriesWittLift p k)`, so
  that its functoriality in `Ω` holds by definition (`LocalFieldReconstruction.WittVector.map_comp`
  is proved by `rfl`).
* `laurentSeriesWittLift p k` is `IsLocalization.lift` for the localization
  `LaurentSeries.of_powerSeries_localization`; it is computed through `IsLocalization.lift_eq`, and
  ring homomorphisms out of `(𝕎 k)⸨X⸩` are compared through `IsLocalization.ringHom_ext`, on power
  series only.
* When `k` is a perfect field and `Ω` a field, both of characteristic `p`, the image of
  `laurentSeriesLift p φ` lies in the lifting of the image of `φ` modulo `p ^ M` for every `M`,
  hence in the absolute lifting, their intersection, of which it is a proper subring. That statement
  needs the liftings themselves and is not made here. Of it, this file proves the ingredients: the
  coordinates lie in the image of `φ`, and the Frobenius and its iterates are computed on
  `(𝕎 k)⸨X⸩`.
* The expansion of Laurent series is Tau Ceti's `LaurentSeries.expand`, by the positive integer
  `p.toPNat hp.out.pos`. Laurent series carry two propositionally but not definitionally equal
  algebra structures over their coefficients, and only the underlying ring homomorphism of
  `LaurentSeries.expand` is used.
* Mathlib has no instance `CharP (k⟦X⟧) p`; it is supplied locally by
  `charP_of_injective_ringHom PowerSeries.C_injective p` where it is needed.
* `LocalFieldReconstruction.PowerSeries.exists_sub_expandMap_eq` is stated for any ring endomorphism
  `ψ` of the coefficients and for families indexed by `ι` and permuted by `π`, so that it applies
  where the Frobenius both acts on the coefficients and shifts an index.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Function
open scoped Polynomial PowerSeries LaurentSeries

namespace LocalFieldReconstruction

/-! ## Power series -/

namespace PowerSeries

open _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- In `R⟦X⟧`, the ideals `Ideal.span {X ^ m}` meet in `0`. -/
theorem iInf_span_X_pow : ⨅ m, Ideal.span {(X : R⟦X⟧) ^ m} = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ Ideal.mem_bot.2 (ext fun j ↦ ?_)
  have h := Ideal.mem_span_singleton.1 (Ideal.mem_iInf.1 hf (j + 1))
  rw [X_pow_dvd_iff] at h
  rw [h j j.lt_succ_self, map_zero]

/-- A power series divisible by every power of `X` is `0`. -/
theorem eq_zero_of_forall_X_pow_dvd {f : R⟦X⟧} (h : ∀ m, X ^ m ∣ f) : f = 0 := by
  rw [← Ideal.mem_bot, ← iInf_span_X_pow]
  exact Ideal.mem_iInf.2 fun m ↦ Ideal.mem_span_singleton.2 (h m)

/-- Two ring homomorphisms `Ψ₁ Ψ₂ : R⟦X⟧ →+* S` that agree on the constants and on `X` are equal,
provided that the powers `Ψ₁ X ^ m` lie in ideals `I m` of `S` meeting in `0`. This stands in for
the continuity of `Ψ₁` and `Ψ₂` for the `X`-adic topology. -/
theorem ringHom_ext_of_iInf_eq_bot {S : Type*} [CommRing S] {I : ℕ → Ideal S}
    (hI : ⨅ m, I m = ⊥) {Ψ₁ Ψ₂ : R⟦X⟧ →+* S} (hC : Ψ₁.comp C = Ψ₂.comp C) (hX : Ψ₁ X = Ψ₂ X)
    (hpow : ∀ m, Ψ₁ X ^ m ∈ I m) : Ψ₁ = Ψ₂ := by
  have hpoly : Ψ₁.comp Polynomial.coeToPowerSeries.ringHom =
      Ψ₂.comp Polynomial.coeToPowerSeries.ringHom :=
    Polynomial.ringHom_ext (fun a ↦ by simpa using congr($hC a)) (by simpa using hX)
  refine RingHom.ext fun f ↦ ?_
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← hI]
  refine Ideal.mem_iInf.2 fun m ↦ ?_
  have ht : Ψ₁ (f.trunc m) = Ψ₂ (f.trunc m) := congr($hpoly (f.trunc m))
  rw [eq_X_pow_mul_shift_add_trunc m f, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
    ← hX, ht, add_sub_add_right_eq_sub, ← mul_sub]
  exact Ideal.mul_mem_right _ _ (hpow m)

variable (p : ℕ) [hp : Fact p.Prime]

/-- The ring endomorphism of `R⟦X⟧` that applies `ψ` to the coefficients and then substitutes
`X ^ p` for `X`. When `R` is a ring of Witt vectors and `ψ` is its Frobenius `WittVector.frobenius`,
this is the Frobenius of the power series over `R` ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
def expandMap (ψ : R →+* R) : R⟦X⟧ →+* R⟦X⟧ :=
  (expand p hp.out.ne_zero).toRingHom.comp (map ψ)

variable (ψ : R →+* R)

/-- `expandMap p ψ f` is `PowerSeries.expand` applied to `PowerSeries.map ψ f`. -/
theorem expandMap_apply (f : R⟦X⟧) : expandMap p ψ f = expand p hp.out.ne_zero (map ψ f) :=
  rfl

/-- `expandMap p ψ` sends the constant `a` to the constant `ψ a`. -/
@[simp]
theorem expandMap_C (a : R) : expandMap p ψ (C a) = C (ψ a) := by
  rw [expandMap_apply, map_C, expand_C]

/-- `expandMap p ψ` sends `X` to `X ^ p`. -/
@[simp]
theorem expandMap_X : expandMap p ψ X = X ^ p := by
  rw [expandMap_apply, map_X, expand_X]

/-- If `X ^ c` divides `f`, then `X ^ (p * c)` divides `expandMap p ψ f`. -/
theorem X_pow_mul_dvd_expandMap {c : ℕ} {f : R⟦X⟧} (h : X ^ c ∣ f) :
    X ^ (p * c) ∣ expandMap p ψ f := by
  obtain ⟨g, rfl⟩ := h
  rw [map_mul, map_pow, expandMap_X, ← pow_mul]
  exact dvd_mul_right _ _

/-- If `X ^ c` divides `f`, then it divides `expandMap p ψ f`. -/
theorem X_pow_dvd_expandMap {c : ℕ} {f : R⟦X⟧} (h : X ^ c ∣ f) : X ^ c ∣ expandMap p ψ f :=
  (pow_dvd_pow X (Nat.le_mul_of_pos_left c hp.out.pos)).trans (X_pow_mul_dvd_expandMap p ψ h)

end PowerSeries

/-! ## The lift of power series -/

namespace WittVector

open _root_.WittVector

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

section CoeffIdeal

variable {R : Type*} [CommRing R]

variable (p) in
/-- The ideal of the Witt vectors all of whose coordinates lie in an ideal `J` of `R`: the kernel of
the reduction `WittVector.map (Ideal.Quotient.mk J)` of the coordinates modulo `J`. -/
def coeffIdeal (J : Ideal R) : Ideal (𝕎 R) :=
  RingHom.ker (map (Ideal.Quotient.mk J))

/-- A Witt vector lies in `coeffIdeal p J` if and only if all its coordinates lie in `J`. -/
theorem mem_coeffIdeal_iff {J : Ideal R} {x : 𝕎 R} :
    x ∈ coeffIdeal p J ↔ ∀ n, x.coeff n ∈ J := by
  simp only [coeffIdeal, RingHom.mem_ker, WittVector.ext_iff, map_coeff, zero_coeff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Two Witt vectors are congruent modulo `coeffIdeal p J` if and only if their coordinates are, one
by one, congruent modulo `J`. Witt vectors are not subtracted coordinatewise, so this is not
`mem_coeffIdeal_iff` applied to `x - y`. -/
theorem sub_mem_coeffIdeal_iff {J : Ideal R} {x y : 𝕎 R} :
    x - y ∈ coeffIdeal p J ↔ ∀ n, x.coeff n - y.coeff n ∈ J := by
  simp only [coeffIdeal, RingHom.sub_mem_ker_iff, WittVector.ext_iff, map_coeff,
    Ideal.Quotient.eq]

/-- The Teichmüller representative of an element of `J`, times any Witt vector, lies in
`coeffIdeal p J`. -/
theorem teichmuller_mul_mem_coeffIdeal {J : Ideal R} {a : R} (ha : a ∈ J) (y : 𝕎 R) :
    teichmuller p a * y ∈ coeffIdeal p J := by
  rw [coeffIdeal, RingHom.mem_ker, _root_.map_mul, map_teichmuller,
    Ideal.Quotient.eq_zero_iff_mem.2 ha, teichmuller_zero, zero_mul]

/-- The Teichmüller representative of an element of `J` lies in `coeffIdeal p J`. -/
theorem teichmuller_mem_coeffIdeal {J : Ideal R} {a : R} (ha : a ∈ J) :
    teichmuller p a ∈ coeffIdeal p J := by
  simpa using teichmuller_mul_mem_coeffIdeal (p := p) ha 1

end CoeffIdeal

section PowerSeries

variable {k : Type*} [CommRing k]

/-- In `𝕎 (k⟦X⟧)`, the ideals `coeffIdeal p (Ideal.span {X ^ m})` meet in `0`. -/
theorem iInf_coeffIdeal_span_X_pow :
    ⨅ m, coeffIdeal p (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ m}) = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ Ideal.mem_bot.2 (WittVector.ext fun n ↦ ?_)
  rw [zero_coeff]
  exact PowerSeries.eq_zero_of_forall_X_pow_dvd fun m ↦ Ideal.mem_span_singleton.1
    (mem_coeffIdeal_iff.1 (Ideal.mem_iInf.1 hx m) n)

variable (p k) in
/-- The ring homomorphism `(𝕎 k)[X] →+* 𝕎 (k⟦X⟧)` that is `WittVector.map PowerSeries.C` on the
constants and sends `X` to the Teichmüller representative of `PowerSeries.X`. -/
def polynomialWittLift : (𝕎 k)[X] →+* 𝕎 (k⟦X⟧) :=
  Polynomial.eval₂RingHom (map PowerSeries.C) (teichmuller p PowerSeries.X)

/-- `polynomialWittLift p k` sends the constant `w` to `WittVector.map PowerSeries.C w`. -/
@[simp]
theorem polynomialWittLift_C (w : 𝕎 k) :
    polynomialWittLift p k (Polynomial.C w) = map PowerSeries.C w :=
  Polynomial.eval₂_C _ _

/-- `polynomialWittLift p k` sends `X` to the Teichmüller representative of `PowerSeries.X`. -/
@[simp]
theorem polynomialWittLift_X :
    polynomialWittLift p k Polynomial.X = teichmuller p PowerSeries.X :=
  Polynomial.eval₂_X _ _

/-- `polynomialWittLift p k` sends the multiples of `X ^ m` into
`coeffIdeal p (Ideal.span {PowerSeries.X ^ m})`. -/
theorem polynomialWittLift_mem_coeffIdeal {Q : (𝕎 k)[X]} {m : ℕ} (h : Polynomial.X ^ m ∣ Q) :
    polynomialWittLift p k Q ∈ coeffIdeal p (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ m}) := by
  obtain ⟨Q', rfl⟩ := h
  rw [_root_.map_mul, _root_.map_pow, polynomialWittLift_X, ← _root_.map_pow]
  exact teichmuller_mul_mem_coeffIdeal (Ideal.mem_span_singleton_self _) _

/-- Polynomials with the same coefficients below degree `m` have images under
`polynomialWittLift p k` congruent modulo `coeffIdeal p (Ideal.span {PowerSeries.X ^ m})`. -/
theorem polynomialWittLift_sub_mem_coeffIdeal {Q Q' : (𝕎 k)[X]} {m : ℕ}
    (h : ∀ d < m, Q.coeff d = Q'.coeff d) :
    polynomialWittLift p k Q - polynomialWittLift p k Q' ∈
      coeffIdeal p (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ m}) := by
  rw [← _root_.map_sub]
  exact polynomialWittLift_mem_coeffIdeal <| Polynomial.X_pow_dvd_iff.2 fun d hd ↦ by
    rw [Polynomial.coeff_sub, h d hd, sub_self]

/-- The Witt vector whose `n`-th coordinate has, as coefficient of `X ^ j`, the coefficient of
`X ^ j` in the `n`-th coordinate of `polynomialWittLift p k (PowerSeries.trunc (j + 1) f)`. -/
def powerSeriesWittLiftAux (f : (𝕎 k)⟦X⟧) : 𝕎 (k⟦X⟧) :=
  WittVector.mk p fun n ↦ PowerSeries.mk fun j ↦
    PowerSeries.coeff j ((polynomialWittLift p k (PowerSeries.trunc (j + 1) f)).coeff n)

private theorem powerSeriesWittLiftAux_sub_mem (f : (𝕎 k)⟦X⟧) (m : ℕ) :
    powerSeriesWittLiftAux f - polynomialWittLift p k (PowerSeries.trunc m f) ∈
      coeffIdeal p (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ m}) := by
  refine sub_mem_coeffIdeal_iff.2 fun n ↦ Ideal.mem_span_singleton.2 <|
    PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ ?_
  have h := Ideal.mem_span_singleton.1 <| sub_mem_coeffIdeal_iff.1
    (polynomialWittLift_sub_mem_coeffIdeal (p := p) (m := j + 1)
      (Q := PowerSeries.trunc m f) (Q' := PowerSeries.trunc (j + 1) f) fun d hd ↦ by
        rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (by omega),
          ite_eq_left hd]) n
  have hj' := PowerSeries.X_pow_dvd_iff.1 h j j.lt_succ_self
  rw [_root_.map_sub, sub_eq_zero] at hj' ⊢
  rw [hj']
  simp only [powerSeriesWittLiftAux, coeff_mk, PowerSeries.coeff_mk]

private theorem eq_powerSeriesWittLiftAux {x : 𝕎 (k⟦X⟧)} {f : (𝕎 k)⟦X⟧}
    (h : ∀ m, x - polynomialWittLift p k (PowerSeries.trunc m f) ∈
      coeffIdeal p (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ m})) :
    x = powerSeriesWittLiftAux f := by
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← iInf_coeffIdeal_span_X_pow (p := p) (k := k)]
  refine Ideal.mem_iInf.2 fun m ↦ ?_
  rw [← sub_sub_sub_cancel_right x _ (polynomialWittLift p k (PowerSeries.trunc m f))]
  exact Ideal.sub_mem _ (h m) (powerSeriesWittLiftAux_sub_mem f m)

private theorem powerSeriesWittLiftAux_coe (Q : (𝕎 k)[X]) :
    powerSeriesWittLiftAux (Q : (𝕎 k)⟦X⟧) = polynomialWittLift p k Q :=
  (eq_powerSeriesWittLiftAux fun _ ↦ polynomialWittLift_sub_mem_coeffIdeal fun d hd ↦ by
    rw [PowerSeries.coeff_trunc, ite_eq_left hd, Polynomial.coeff_coe]).symm

variable (p k) in
/-- The ring homomorphism `(𝕎 k)⟦X⟧ →+* 𝕎 (k⟦X⟧)` that is `WittVector.map PowerSeries.C` on the
constants and sends `X` to the Teichmüller representative of `PowerSeries.X`. It is the limit,
coordinate by coordinate and `X`-adically, of `polynomialWittLift p k` on the truncations. -/
def powerSeriesWittLift : (𝕎 k)⟦X⟧ →+* 𝕎 (k⟦X⟧) where
  toFun := powerSeriesWittLiftAux
  map_one' := by rw [← Polynomial.coe_one, powerSeriesWittLiftAux_coe, _root_.map_one]
  map_zero' := by rw [← Polynomial.coe_zero, powerSeriesWittLiftAux_coe, _root_.map_zero]
  map_add' f g := by
    refine (eq_powerSeriesWittLiftAux fun m ↦ ?_).symm
    rw [_root_.map_add, _root_.map_add, add_sub_add_comm]
    exact Ideal.add_mem _ (powerSeriesWittLiftAux_sub_mem f m)
      (powerSeriesWittLiftAux_sub_mem g m)
  map_mul' f g := by
    refine (eq_powerSeriesWittLiftAux fun m ↦ ?_).symm
    have key : ∀ a b c d e : 𝕎 (k⟦X⟧),
        a * b - e = (a - c) * b + c * (b - d) + (c * d - e) := fun _ _ _ _ _ ↦ by ring
    rw [key _ _ (polynomialWittLift p k (PowerSeries.trunc m f))
      (polynomialWittLift p k (PowerSeries.trunc m g)), ← _root_.map_mul]
    refine Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (powerSeriesWittLiftAux_sub_mem f m))
      (Ideal.mul_mem_left _ _ (powerSeriesWittLiftAux_sub_mem g m)))
      (polynomialWittLift_sub_mem_coeffIdeal fun d hd ↦ ?_)
    rw [PowerSeries.coeff_trunc, ite_eq_left hd, ← Polynomial.coeff_coe, Polynomial.coe_mul,
      ← PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ hd]

/-- `powerSeriesWittLift p k f` is congruent to the image of the truncation `PowerSeries.trunc m f`
under `polynomialWittLift p k`, modulo `coeffIdeal p (Ideal.span {PowerSeries.X ^ m})`. -/
theorem powerSeriesWittLift_sub_trunc_mem (f : (𝕎 k)⟦X⟧) (m : ℕ) :
    powerSeriesWittLift p k f - polynomialWittLift p k (PowerSeries.trunc m f) ∈
      coeffIdeal p (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ m}) :=
  powerSeriesWittLiftAux_sub_mem f m

/-- `powerSeriesWittLift p k f` is the only Witt vector congruent to
`polynomialWittLift p k (PowerSeries.trunc m f)` modulo
`coeffIdeal p (Ideal.span {PowerSeries.X ^ m})` for every `m`. -/
theorem eq_powerSeriesWittLift_of_forall {x : 𝕎 (k⟦X⟧)} {f : (𝕎 k)⟦X⟧}
    (h : ∀ m, x - polynomialWittLift p k (PowerSeries.trunc m f) ∈
      coeffIdeal p (Ideal.span {(PowerSeries.X : k⟦X⟧) ^ m})) :
    x = powerSeriesWittLift p k f :=
  eq_powerSeriesWittLiftAux h

/-- On polynomials, `powerSeriesWittLift p k` is `polynomialWittLift p k`. -/
theorem powerSeriesWittLift_coe (Q : (𝕎 k)[X]) :
    powerSeriesWittLift p k Q = polynomialWittLift p k Q :=
  powerSeriesWittLiftAux_coe Q

/-- `powerSeriesWittLift p k` sends the constant `w` to `WittVector.map PowerSeries.C w`. -/
@[simp]
theorem powerSeriesWittLift_C (w : 𝕎 k) :
    powerSeriesWittLift p k (PowerSeries.C w) = map PowerSeries.C w := by
  rw [← Polynomial.coe_C, powerSeriesWittLift_coe, polynomialWittLift_C]

/-- `powerSeriesWittLift p k` sends `X` to the Teichmüller representative of `PowerSeries.X`. -/
@[simp]
theorem powerSeriesWittLift_X :
    powerSeriesWittLift p k PowerSeries.X = teichmuller p PowerSeries.X := by
  rw [← Polynomial.coe_X, powerSeriesWittLift_coe, polynomialWittLift_X]

/-- The Frobenius commutes with `powerSeriesWittLift p k`, acting on `(𝕎 k)⟦X⟧` as
`PowerSeries.expandMap p WittVector.frobenius`, the Frobenius of the coefficients followed by the
substitution of `X ^ p` for `X` ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem frobenius_powerSeriesWittLift [CharP k p] (f : (𝕎 k)⟦X⟧) :
    WittVector.frobenius (powerSeriesWittLift p k f) =
      powerSeriesWittLift p k (PowerSeries.expandMap p WittVector.frobenius f) := by
  have : CharP (k⟦X⟧) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have h := PowerSeries.ringHom_ext_of_iInf_eq_bot (iInf_coeffIdeal_span_X_pow (p := p) (k := k))
    (Ψ₁ := WittVector.frobenius.comp (powerSeriesWittLift p k))
    (Ψ₂ := (powerSeriesWittLift p k).comp (PowerSeries.expandMap p WittVector.frobenius))
    (RingHom.ext fun w ↦ ?_) ?_ fun m ↦ ?_
  · exact congr($h f)
  · simp
  · simp
  · rw [RingHom.comp_apply, powerSeriesWittLift_X, frobenius_teichmuller, ← _root_.map_pow,
      ← _root_.map_pow, ← pow_mul]
    exact teichmuller_mem_coeffIdeal <| Ideal.mem_span_singleton.2 <|
      pow_dvd_pow _ (Nat.le_mul_of_pos_left m hp.out.pos)

/-- The zeroth coordinate of `powerSeriesWittLift p k f` is `f` with its coefficients reduced to
their zeroth coordinates. -/
theorem coeff_zero_powerSeriesWittLift (f : (𝕎 k)⟦X⟧) :
    (powerSeriesWittLift p k f).coeff 0 = PowerSeries.map WittVector.constantCoeff f := by
  have h := PowerSeries.ringHom_ext_of_iInf_eq_bot (PowerSeries.iInf_span_X_pow (R := k))
    (Ψ₁ := WittVector.constantCoeff.comp (powerSeriesWittLift p k))
    (Ψ₂ := PowerSeries.map WittVector.constantCoeff) (RingHom.ext fun w ↦ ?_) ?_ fun m ↦ ?_
  · exact congr($h f)
  · simp
  · simp
  · simp

end PowerSeries

section CharP

variable {R : Type*} [CommRing R] [CharP R p]

/-- Over a ring of characteristic `p`, `WittVector.map (iterateFrobenius R p n)` is the `n`-th
iterate of the Frobenius. -/
theorem map_iterateFrobenius (n : ℕ) (x : 𝕎 R) :
    map (iterateFrobenius R p n) x = WittVector.frobenius^[n] x := by
  ext i
  rw [map_coeff, iterateFrobenius_def]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', coeff_frobenius_charP, ← ih, ← pow_mul, ← pow_succ]

/-- Over a ring of characteristic `p`, `x ^ p ^ M` is congruent modulo `wittKer p R (M + 1)` to the
`p ^ M`-th power of the Teichmüller representative of the zeroth coordinate of `x`. -/
theorem teichmuller_coeff_zero_pow_sub_pow_mem_wittKer (x : 𝕎 R) (M : ℕ) :
    teichmuller p (x.coeff 0) ^ p ^ M - x ^ p ^ M ∈ wittKer p R (M + 1) := by
  refine pow_p_pow_sub_pow_p_pow_mem_wittKer ?_ M
  rw [← neg_sub]
  exact neg_mem (sub_teichmuller_coeff_zero_mem_wittKer_one x)

end CharP

end WittVector

/-! ## The lift of Laurent series -/

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕎" => WittVector p

open _root_.WittVector (teichmuller)

section LaurentSeries

/-- Ring homomorphisms out of `R⸨X⸩` that agree on the power series are equal: `R⸨X⸩` is the
localization of `R⟦X⟧` at the powers of `X`. -/
private theorem laurentSeries_ringHom_ext {R S : Type*} [CommRing R] [CommRing S]
    {Ψ₁ Ψ₂ : R⸨X⸩ →+* S}
    (h : ∀ f, Ψ₁ (HahnSeries.ofPowerSeries ℤ R f) = Ψ₂ (HahnSeries.ofPowerSeries ℤ R f)) :
    Ψ₁ = Ψ₂ :=
  IsLocalization.ringHom_ext (Submonoid.powers (PowerSeries.X : R⟦X⟧)) (RingHom.ext h)

private theorem isUnit_single_one {R : Type*} [CommRing R] :
    IsUnit (HahnSeries.single (1 : ℤ) (1 : R)) :=
  ⟨⟨HahnSeries.single 1 1, HahnSeries.single (-1) 1, by simp, by simp⟩, rfl⟩

variable {k : Type*} [CommRing k]

variable (p k) in
/-- The ring homomorphism `(𝕎 k)⸨X⸩ →+* 𝕎 (k⸨X⸩)` that is `WittVector.map HahnSeries.C` on the
constants and sends `X` to the Teichmüller representative of `X`: the extension of
`WittVector.powerSeriesWittLift p k` from `(𝕎 k)⟦X⟧` to its localization `(𝕎 k)⸨X⸩` at the powers of
`X`. -/
def laurentSeriesWittLift : (𝕎 k)⸨X⸩ →+* 𝕎 (k⸨X⸩) :=
  IsLocalization.lift (M := Submonoid.powers (PowerSeries.X : (𝕎 k)⟦X⟧))
    (g := (WittVector.map (HahnSeries.ofPowerSeries ℤ k)).comp
      (WittVector.powerSeriesWittLift p k)) <| by
    rintro ⟨_, n, rfl⟩
    simp only [RingHom.comp_apply, map_pow, WittVector.powerSeriesWittLift_X,
      WittVector.map_teichmuller, HahnSeries.ofPowerSeries_X]
    exact (isUnit_single_one.map (teichmuller p)).pow n

/-- `laurentSeriesWittLift p k` extends `WittVector.powerSeriesWittLift p k`. -/
theorem laurentSeriesWittLift_ofPowerSeries (f : (𝕎 k)⟦X⟧) :
    laurentSeriesWittLift p k (HahnSeries.ofPowerSeries ℤ (𝕎 k) f) =
      WittVector.map (HahnSeries.ofPowerSeries ℤ k) (WittVector.powerSeriesWittLift p k f) :=
  IsLocalization.lift_eq _ f

variable {Ω : Type*} [CommRing Ω] (φ : k⸨X⸩ →+* Ω)

variable (p) in
/-- The ring homomorphism `(𝕎 k)⸨X⸩ →+* 𝕎 Ω` attached to a ring homomorphism `φ : k⸨X⸩ →+* Ω`. It is
`WittVector.map (φ.comp HahnSeries.C)` on the constants and sends `X` to the Teichmüller
representative of `φ (HahnSeries.single 1 1)`. For a perfect field `k` and a field `Ω`, both of
characteristic `p`, the lifting of the image of `φ` modulo `p ^ M` is, modulo the Witt vectors whose
first `M` coordinates vanish, the image of this map: the Laurent series in that Teichmüller
representative over the Witt vectors of length `M` of `k`
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
def laurentSeriesLift : (𝕎 k)⸨X⸩ →+* 𝕎 Ω :=
  (WittVector.map φ).comp (laurentSeriesWittLift p k)

/-- `laurentSeriesLift p φ` is `laurentSeriesWittLift p k` followed by `φ` on the coordinates. -/
theorem laurentSeriesLift_apply (f : (𝕎 k)⸨X⸩) :
    laurentSeriesLift p φ f = WittVector.map φ (laurentSeriesWittLift p k f) :=
  rfl

/-- On power series, `laurentSeriesLift p φ` is `WittVector.powerSeriesWittLift p k` followed by `φ`
on the coordinates. -/
theorem laurentSeriesLift_ofPowerSeries (f : (𝕎 k)⟦X⟧) :
    laurentSeriesLift p φ (HahnSeries.ofPowerSeries ℤ (𝕎 k) f) =
      WittVector.map (φ.comp (HahnSeries.ofPowerSeries ℤ k))
        (WittVector.powerSeriesWittLift p k f) := by
  rw [laurentSeriesLift_apply, laurentSeriesWittLift_ofPowerSeries, WittVector.map_map]

/-- `laurentSeriesLift p φ` sends a constant `w` to `WittVector.map (φ.comp HahnSeries.C) w`. -/
theorem laurentSeriesLift_C (w : 𝕎 k) :
    laurentSeriesLift p φ (HahnSeries.C w) = WittVector.map (φ.comp HahnSeries.C) w := by
  rw [← HahnSeries.ofPowerSeries_C, laurentSeriesLift_ofPowerSeries,
    WittVector.powerSeriesWittLift_C, WittVector.map_map, RingHom.comp_assoc]
  have h : φ.comp ((HahnSeries.ofPowerSeries ℤ k).comp PowerSeries.C) = φ.comp HahnSeries.C :=
    RingHom.ext fun a ↦ congr_arg φ (HahnSeries.ofPowerSeries_C a)
  rw [h]

/-- `laurentSeriesLift p φ` sends the monomial `HahnSeries.single n 1` to the Teichmüller
representative of its image under `φ`, for every integer `n`. -/
theorem laurentSeriesLift_single_one (n : ℤ) :
    laurentSeriesLift p φ (HahnSeries.single n 1) = teichmuller p (φ (HahnSeries.single n 1)) := by
  have hnat (m : ℕ) : laurentSeriesLift p φ (HahnSeries.single (m : ℤ) 1) =
      teichmuller p (φ (HahnSeries.single (m : ℤ) 1)) := by
    rw [← HahnSeries.ofPowerSeries_X_pow, laurentSeriesLift_ofPowerSeries, map_pow,
      WittVector.powerSeriesWittLift_X, ← map_pow, WittVector.map_teichmuller, RingHom.comp_apply,
      HahnSeries.ofPowerSeries_X_pow]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · refine left_inv_eq_right_inv (a := teichmuller p (φ (HahnSeries.single (m : ℤ) 1))) ?_ ?_
    · rw [← hnat, ← map_mul, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
        HahnSeries.single_zero_one, map_one]
    · rw [← map_mul, ← map_mul, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
        HahnSeries.single_zero_one, map_one, map_one]

/-- `laurentSeriesLift p φ` sends the monomial `HahnSeries.single n w` to
`WittVector.map (φ.comp HahnSeries.C) w` times the Teichmüller representative of
`φ (HahnSeries.single n 1)`. -/
@[simp]
theorem laurentSeriesLift_single (n : ℤ) (w : 𝕎 k) :
    laurentSeriesLift p φ (HahnSeries.single n w) =
      WittVector.map (φ.comp HahnSeries.C) w * teichmuller p (φ (HahnSeries.single n 1)) := by
  rw [← laurentSeriesLift_C, ← laurentSeriesLift_single_one, ← map_mul, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

/-- The coordinates of `laurentSeriesLift p φ f` are the images under `φ` of those of
`laurentSeriesWittLift p k f`. -/
theorem coeff_laurentSeriesLift (f : (𝕎 k)⸨X⸩) (n : ℕ) :
    (laurentSeriesLift p φ f).coeff n = φ ((laurentSeriesWittLift p k f).coeff n) :=
  WittVector.map_coeff _ _ _

/-- All the coordinates of `laurentSeriesLift p φ f` lie in the image of `φ`. -/
theorem laurentSeriesLift_mem_wittSubring (f : (𝕎 k)⸨X⸩) :
    laurentSeriesLift p φ f ∈ WittVector.wittSubring p φ.range :=
  WittVector.mem_wittSubring_iff.2 fun n ↦ ⟨_, (coeff_laurentSeriesLift φ f n).symm⟩

/-- The zeroth coordinate of `laurentSeriesLift p φ f` is the image under `φ` of `f` with its
coefficients reduced to their zeroth coordinates ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem coeff_zero_laurentSeriesLift (f : (𝕎 k)⸨X⸩) :
    (laurentSeriesLift p φ f).coeff 0 = φ (HahnSeries.mapRingHom WittVector.constantCoeff f) := by
  have h : WittVector.constantCoeff.comp (laurentSeriesLift p φ) =
      φ.comp (HahnSeries.mapRingHom WittVector.constantCoeff) :=
    laurentSeries_ringHom_ext fun f ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply,
        laurentSeriesLift_ofPowerSeries, WittVector.map_coeff,
        WittVector.coeff_zero_powerSeriesWittLift, RingHom.comp_apply,
        HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]
  exact congr($h f)

/-- Composing `φ` with a ring homomorphism `ψ` composes `laurentSeriesLift p φ` with
`WittVector.map ψ`. -/
theorem laurentSeriesLift_comp {Ω' : Type*} [CommRing Ω'] (ψ : Ω →+* Ω') :
    laurentSeriesLift p (ψ.comp φ) = (WittVector.map ψ).comp (laurentSeriesLift p φ) :=
  rfl

/-- A ring endomorphism `τ` of `Ω` fixing the image of `φ` fixes `laurentSeriesLift p φ f`. -/
theorem map_laurentSeriesLift_of_forall {τ : Ω →+* Ω} (hτ : ∀ x, τ (φ x) = φ x)
    (f : (𝕎 k)⸨X⸩) : WittVector.map τ (laurentSeriesLift p φ f) = laurentSeriesLift p φ f := by
  rw [← RingHom.comp_apply, ← laurentSeriesLift_comp, show τ.comp φ = φ from RingHom.ext hτ]

/-- Composing `φ` with the `M`-th power of the Frobenius of `Ω` composes `laurentSeriesLift p φ`
with the `M`-th power of the Frobenius of `𝕎 Ω`. -/
theorem laurentSeriesLift_iterateFrobenius [CharP Ω p] (M : ℕ) (f : (𝕎 k)⸨X⸩) :
    laurentSeriesLift p ((iterateFrobenius Ω p M).comp φ) f =
      WittVector.frobenius^[M] (laurentSeriesLift p φ f) := by
  rw [laurentSeriesLift_comp, RingHom.comp_apply, WittVector.map_iterateFrobenius]

end LaurentSeries

section LaurentSeriesField

variable {k Ω : Type*} [Field k] [Field Ω] (φ : k⸨X⸩ →+* Ω)

/-- For fields `k` and `Ω`, all the coordinates of `laurentSeriesLift p φ f` lie in the subfield
`φ.fieldRange`. -/
theorem laurentSeriesLift_mem_wittSubring_fieldRange (f : (𝕎 k)⸨X⸩) :
    laurentSeriesLift p φ f ∈ WittVector.wittSubring p φ.fieldRange :=
  WittVector.mem_wittSubring_iff.2 fun _ ↦ φ.mem_fieldRange_self _

end LaurentSeriesField

/-! ## The Frobenius -/

section Frobenius

/-- A coefficientwise map sends `HahnSeries.single n r` to `HahnSeries.single n (g r)`. -/
private theorem mapRingHom_single {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (n : ℤ)
    (r : R) : HahnSeries.mapRingHom g (HahnSeries.single n r) = HahnSeries.single n (g r) := by
  ext m
  simp [HahnSeries.coeff_single]

/-- A coefficientwise map commutes with the expansion `LaurentSeries.expand`. -/
private theorem mapRingHom_expand {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (d : ℕ+) (f : R⸨X⸩) :
    HahnSeries.mapRingHom g (LaurentSeries.expand R d f) =
      LaurentSeries.expand S d (HahnSeries.mapRingHom g f) := by
  have h : (HahnSeries.mapRingHom g).comp (LaurentSeries.expand R d).toRingHom =
      (LaurentSeries.expand S d).toRingHom.comp (HahnSeries.mapRingHom g) :=
    laurentSeries_ringHom_ext fun f ↦ by
      change HahnSeries.mapRingHom g (LaurentSeries.expand R d (HahnSeries.ofPowerSeries ℤ R f)) =
        LaurentSeries.expand S d (HahnSeries.mapRingHom g (HahnSeries.ofPowerSeries ℤ R f))
      simp only [LaurentSeries.expand_coe, HahnSeries.mapRingHom_apply,
        HahnSeries.map_ofPowerSeries, PowerSeries.map_expand]
  exact congr($h f)

variable {k : Type*} [CommRing k]

variable (p k) in
/-- The Frobenius of the Laurent series over the Witt vectors: the Frobenius `WittVector.frobenius`
on the coefficients followed by the substitution of `X ^ p` for `X`
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
def laurentFrobenius : (𝕎 k)⸨X⸩ →+* (𝕎 k)⸨X⸩ :=
  (LaurentSeries.expand (𝕎 k) (p.toPNat hp.out.pos)).toRingHom.comp
    (HahnSeries.mapRingHom WittVector.frobenius)

/-- `laurentFrobenius p k` is `HahnSeries.mapRingHom WittVector.frobenius` followed by the expansion
`LaurentSeries.expand` by `p`. -/
theorem laurentFrobenius_apply (f : (𝕎 k)⸨X⸩) :
    laurentFrobenius p k f =
      LaurentSeries.expand (𝕎 k) (p.toPNat hp.out.pos)
        (HahnSeries.mapRingHom WittVector.frobenius f) :=
  rfl

/-- On power series, `laurentFrobenius p k` is `PowerSeries.expandMap p WittVector.frobenius`. -/
theorem laurentFrobenius_ofPowerSeries (f : (𝕎 k)⟦X⟧) :
    laurentFrobenius p k (HahnSeries.ofPowerSeries ℤ (𝕎 k) f) =
      HahnSeries.ofPowerSeries ℤ (𝕎 k) (PowerSeries.expandMap p WittVector.frobenius f) := by
  rw [laurentFrobenius_apply, HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]
  exact LaurentSeries.expand_coe _ _

/-- `laurentFrobenius p k` sends the monomial `HahnSeries.single n w` to
`HahnSeries.single (p * n) (WittVector.frobenius w)`. -/
@[simp]
theorem laurentFrobenius_single (n : ℤ) (w : 𝕎 k) :
    laurentFrobenius p k (HahnSeries.single n w) =
      HahnSeries.single ((p : ℤ) * n) (WittVector.frobenius w) := by
  rw [laurentFrobenius_apply, mapRingHom_single, LaurentSeries.expand_single]
  rfl

/-- The iterates of `laurentFrobenius p k` on monomials. -/
theorem iterate_laurentFrobenius_single (u : ℕ) (n : ℤ) (w : 𝕎 k) :
    (laurentFrobenius p k)^[u] (HahnSeries.single n w) =
      HahnSeries.single ((p : ℤ) ^ u * n) (WittVector.frobenius^[u] w) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [iterate_succ_apply', ih, laurentFrobenius_single, iterate_succ_apply', pow_succ',
      mul_assoc]

/-- The iterates of `laurentFrobenius p k` on power series. -/
theorem iterate_laurentFrobenius_ofPowerSeries (u : ℕ) (f : (𝕎 k)⟦X⟧) :
    (laurentFrobenius p k)^[u] (HahnSeries.ofPowerSeries ℤ (𝕎 k) f) =
      HahnSeries.ofPowerSeries ℤ (𝕎 k) ((PowerSeries.expandMap p WittVector.frobenius)^[u] f) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [iterate_succ_apply', ih, laurentFrobenius_ofPowerSeries,
      ← iterate_succ_apply' (f := ⇑(PowerSeries.expandMap p WittVector.frobenius))]

/-- The `u`-th iterate of `laurentFrobenius p k` is the `u`-th power of the Frobenius
`WittVector.frobenius` on the coefficients followed by the substitution of `X ^ p ^ u` for `X`. -/
theorem iterate_laurentFrobenius (u : ℕ) (f : (𝕎 k)⸨X⸩) :
    (laurentFrobenius p k)^[u] f =
      LaurentSeries.expand (𝕎 k) (p.toPNat hp.out.pos ^ u)
        (HahnSeries.mapRingHom (WittVector.frobenius ^ u) f) := by
  induction u with
  | zero => simp [RingHom.one_def]
  | succ u ih =>
    rw [iterate_succ_apply', ih, laurentFrobenius_apply, mapRingHom_expand,
      LaurentSeries.expand_expand, pow_succ', pow_succ', RingHom.mul_def,
      HahnSeries.mapRingHom_comp, RingHom.comp_apply]

variable {Ω : Type*} [CommRing Ω] (φ : k⸨X⸩ →+* Ω)

/-- The Frobenius commutes with `laurentSeriesLift p φ`, acting on `(𝕎 k)⸨X⸩` as
`laurentFrobenius p k` ([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem frobenius_laurentSeriesLift [CharP k p] (f : (𝕎 k)⸨X⸩) :
    WittVector.frobenius (laurentSeriesLift p φ f) =
      laurentSeriesLift p φ (laurentFrobenius p k f) := by
  have h : WittVector.frobenius.comp (laurentSeriesWittLift p k) =
      (laurentSeriesWittLift p k).comp (laurentFrobenius p k) :=
    laurentSeries_ringHom_ext fun f ↦ by
      rw [RingHom.comp_apply, RingHom.comp_apply, laurentSeriesWittLift_ofPowerSeries,
        laurentFrobenius_ofPowerSeries, laurentSeriesWittLift_ofPowerSeries,
        ← WittVector.map_frobenius_comm, WittVector.frobenius_powerSeriesWittLift]
  rw [laurentSeriesLift_apply, laurentSeriesLift_apply, ← WittVector.map_frobenius_comm]
  exact congr(WittVector.map φ ($h f))

/-- The iterates of the Frobenius commute with `laurentSeriesLift p φ`, acting on `(𝕎 k)⸨X⸩` as the
iterates of `laurentFrobenius p k`. -/
theorem iterate_frobenius_laurentSeriesLift [CharP k p] (u : ℕ) (f : (𝕎 k)⸨X⸩) :
    WittVector.frobenius^[u] (laurentSeriesLift p φ f) =
      laurentSeriesLift p φ ((laurentFrobenius p k)^[u] f) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [iterate_succ_apply', ih, frobenius_laurentSeriesLift,
      ← iterate_succ_apply' (f := ⇑(laurentFrobenius p k))]

end Frobenius

/-! ## Artin–Schreier type equations and congruences of powers -/

namespace PowerSeries

open _root_.PowerSeries

variable (p) {R : Type*} [CommRing R] (ψ : R →+* R) {ι : Type*} (π : ι ≃ ι)

/-- Let `π` be a permutation of a type `ι`, and `g` a family of power series without constant term
indexed by `ι`. Then the equations `w j - expandMap p ψ (w (π.symm j)) = g j` have a solution in a
family `w` of power series without constant term, divisible by `X ^ c` whenever all the terms of `g`
are: `w j` is the sum over `u` of `(expandMap p ψ)^[u] (g (π.symm^[u] j))`, which converges
`X`-adically ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem exists_sub_expandMap_eq {g : ι → R⟦X⟧} (hg : ∀ i, constantCoeff (g i) = 0) :
    ∃ w : ι → R⟦X⟧, (∀ j, w j - expandMap p ψ (w (π.symm j)) = g j) ∧
      (∀ i, constantCoeff (w i) = 0) ∧ ∀ c, (∀ i, X ^ c ∣ g i) → ∀ i, X ^ c ∣ w i := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ι → R⟦X⟧,
      ∀ u j, T u j = (expandMap p ψ)^[u] (g (π.symm^[u] j)) := ⟨_, fun _ _ ↦ rfl⟩
  have hT0 (j : ι) : T 0 j = g j := by rw [hT]; rfl
  have hTs (u : ℕ) (j : ι) : T (u + 1) j = expandMap p ψ (T u (π.symm j)) := by
    rw [hT, hT, iterate_succ_apply' (f := ⇑(expandMap p ψ)), iterate_succ_apply (f := ⇑π.symm)]
  have hdvd (c : ℕ) (hc : ∀ i, X ^ c ∣ g i) (u : ℕ) : ∀ j, X ^ c ∣ T u j := by
    induction u with
    | zero => exact fun j ↦ hT0 j ▸ hc j
    | succ u ih => exact fun j ↦ hTs u j ▸ X_pow_dvd_expandMap p ψ (ih _)
  have hord (u : ℕ) : ∀ j, X ^ p ^ u ∣ T u j := by
    induction u with
    | zero => exact fun j ↦ by rw [pow_zero, pow_one, hT0]; exact X_dvd_iff.2 (hg j)
    | succ u ih => exact fun j ↦ by rw [hTs, pow_succ']; exact X_pow_mul_dvd_expandMap p ψ (ih _)
  have hcoeff (u : ℕ) (j : ι) (d : ℕ) (hd : d < u) : coeff d (T u j) = 0 :=
    X_pow_dvd_iff.1 (hord u j) d (hd.trans (Nat.lt_pow_self hp.out.one_lt))
  obtain ⟨w, hw⟩ : ∃ w : ι → R⟦X⟧,
      ∀ j, w j = mk fun d ↦ ∑ u ∈ Finset.range (d + 1), coeff d (T u j) := ⟨_, fun _ ↦ rfl⟩
  have hwS (N : ℕ) (j : ι) : X ^ N ∣ w j - ∑ u ∈ Finset.range N, T u j := by
    refine X_pow_dvd_iff.2 fun d hd ↦ ?_
    rw [map_sub, map_sum, hw, coeff_mk, sub_eq_zero]
    refine Finset.sum_subset (Finset.range_subset_range.2 hd) fun u _ hu ↦ hcoeff u j d ?_
    simp only [Finset.mem_range, not_lt] at hu
    omega
  have hS (N : ℕ) (j : ι) : ∑ u ∈ Finset.range (N + 1), T u j =
      g j + expandMap p ψ (∑ u ∈ Finset.range N, T u (π.symm j)) := by
    rw [Finset.sum_range_succ', map_sum, hT0, add_comm]
    simp only [hTs]
  have heq (j : ι) : w j - expandMap p ψ (w (π.symm j)) = g j := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_X_pow_dvd fun N ↦ ?_
    have e : w j - expandMap p ψ (w (π.symm j)) - g j =
        (w j - ∑ u ∈ Finset.range (N + 1), T u j) -
          expandMap p ψ (w (π.symm j) - ∑ u ∈ Finset.range N, T u (π.symm j)) := by
      rw [hS, map_sub]
      ring
    rw [e]
    exact dvd_sub ((pow_dvd_pow X N.le_succ).trans (hwS _ _)) (X_pow_dvd_expandMap p ψ (hwS _ _))
  have hwdvd (c : ℕ) (hc : ∀ i, X ^ c ∣ g i) (i : ι) : X ^ c ∣ w i := by
    have := dvd_add (hwS c i) (Finset.dvd_sum (s := Finset.range c) fun u _ ↦ hdvd c hc u i)
    rwa [sub_add_cancel] at this
  refine ⟨w, heq, fun i ↦ X_dvd_iff.1 ?_, hwdvd⟩
  simpa using hwdvd 1 (fun i ↦ by simpa using X_dvd_iff.2 (hg i)) i

/-- If `w j - expandMap p ψ (w (π.symm j)) = g j` for all `j`, then `w j` is the sum of the first
`N` terms `(expandMap p ψ)^[u] (g (π.symm^[u] j))` plus the tail
`(expandMap p ψ)^[N] (w (π.symm^[N] j))`, for every `N`. -/
theorem eq_sum_add_iterate_of_sub_expandMap_eq {w g : ι → R⟦X⟧}
    (h : ∀ j, w j - expandMap p ψ (w (π.symm j)) = g j) (N : ℕ) (j : ι) :
    w j = ∑ u ∈ Finset.range N, (expandMap p ψ)^[u] (g (π.symm^[u] j)) +
      (expandMap p ψ)^[N] (w (π.symm^[N] j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc, sub_eq_iff_eq_add.1 (h (π.symm^[N] j)),
      ← RingHom.coe_pow, map_add, RingHom.coe_pow, iterate_succ_apply (f := ⇑(expandMap p ψ)),
      iterate_succ_apply' (f := ⇑π.symm)]

end PowerSeries

section ArtinSchreier

variable {k : Type*} [CommRing k] [CharP k p] {Ω : Type*} [CommRing Ω] (φ : k⸨X⸩ →+* Ω)

/-- Let `π` be a permutation of a type `ι`, and `g` a family of power series without constant term
indexed by `ι`. Then there is a family `w` of power series without constant term, divisible by
`PowerSeries.X ^ c` whenever all the terms of `g` are, such that for every `j` the image of `w j`
under `laurentSeriesLift p φ`, minus the Frobenius of the image of `w (π.symm j)`, is the image of
`g j`. The equations are solved exactly, and no completeness of `𝕎 Ω` is involved
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem exists_laurentSeriesLift_sub_frobenius_eq {ι : Type*} (π : ι ≃ ι) {g : ι → (𝕎 k)⟦X⟧}
    (hg : ∀ i, PowerSeries.constantCoeff (g i) = 0) :
    ∃ w : ι → (𝕎 k)⟦X⟧, (∀ i, PowerSeries.constantCoeff (w i) = 0) ∧
      (∀ c, (∀ i, PowerSeries.X ^ c ∣ g i) → ∀ i, PowerSeries.X ^ c ∣ w i) ∧ ∀ j,
        laurentSeriesLift p φ (HahnSeries.ofPowerSeries ℤ (𝕎 k) (w j)) -
            WittVector.frobenius
              (laurentSeriesLift p φ (HahnSeries.ofPowerSeries ℤ (𝕎 k) (w (π.symm j)))) =
          laurentSeriesLift p φ (HahnSeries.ofPowerSeries ℤ (𝕎 k) (g j)) := by
  obtain ⟨w, heq, h0, hdvd⟩ := PowerSeries.exists_sub_expandMap_eq p WittVector.frobenius π hg
  refine ⟨w, h0, hdvd, fun j ↦ ?_⟩
  rw [frobenius_laurentSeriesLift, laurentFrobenius_ofPowerSeries, ← map_sub, ← map_sub, heq]

end ArtinSchreier

/-- If two units of `R` are congruent modulo an ideal `I`, so are their `n`-th powers, for every
integer `n`. -/
theorem val_zpow_sub_val_zpow_mem {R : Type*} [CommRing R] {I : Ideal R} {u v : Rˣ}
    (h : (u : R) - v ∈ I) (n : ℤ) : ((u ^ n : Rˣ) : R) - ((v ^ n : Rˣ) : R) ∈ I := by
  have huv : Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) u =
      Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) v :=
    Units.ext (Ideal.Quotient.eq.2 h)
  rw [← Ideal.Quotient.eq]
  have := congr_arg (fun x : (R ⧸ I)ˣ ↦ ((x ^ n : (R ⧸ I)ˣ) : R ⧸ I)) huv
  simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_ofClass] using this

end LocalFieldReconstruction
