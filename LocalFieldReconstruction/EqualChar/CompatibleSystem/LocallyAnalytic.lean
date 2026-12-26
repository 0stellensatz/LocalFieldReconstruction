module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.AnalyticSystems

/-!
# Locally analytic compatible systems

Let `Ω` be an algebraically closed field of characteristic `p`, let `N0` be a positive integer, and
let `φ` be a compatible system of endomorphisms of the quotients attached to the levels of the
unramified tower. The limit coefficients `φ.infCoeff a b 0` of index `0` are the coefficients of the
analytic part of the limit of `φ`, its restriction to the exact differentials. For a formal
coordinate `ψ` they are, for the analytic system of `ψ`, the analytic coefficients
`analyticCoeff ψ.toPowerSeries a b`. This file defines the systems whose analytic part is, below
every bound, that of a formal coordinate over some level field, and proves that the analytic part of
such a system is that of a unique formal coordinate over the level field of level `0`
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]).

The proof follows the paper. Below `a * p ^ N0` the limit coefficients of index `0` of an eventually
admissible system are coefficients of level `0`, so they lie in the level field of level `0`. The
local rigidity of the analytic coefficients then shows that a formal coordinate over the level field
of level `s` which matches the analytic part on a long window is congruent, modulo a large power of
`X`, to its image under the Frobenius `fun x ↦ x ^ p ^ N0`, so that its first coefficients lie in
the level field of level `0`. Truncating gives formal coordinates over the level field of level `0`
that match the analytic part on longer and longer windows. They are congruent to each other modulo
growing powers of `X`, by the local rigidity again, and their limit is the formal coordinate sought.

## Main definitions

* `LocalFieldReconstruction.CompatibleSystem.LocallyAnalytic`: a compatible system is locally
  analytic if, for every bound `B`, its limit coefficients `φ.infCoeff a b 0` with `(b : ℕ) < B` are
  the analytic coefficients of a formal coordinate over some level field.
* `LocalFieldReconstruction.CompatibleSystem.descendCoordinate`: the truncation, as a formal
  coordinate over the level field of level `0`, of a formal coordinate over the level field of level
  `s` whose first coefficients lie in the level field of level `0`.

## Main statements

* `LocalFieldReconstruction.X_pow_dvd_sub_of_analyticCoeff_eq_window`: the local rigidity of the
  analytic coefficients, in one form for every prime.
* `LocalFieldReconstruction.exists_X_pow_dvd_sub_of_cauchy`: a sequence of power series in which
  each term is congruent to the next modulo `X ^ n` has a limit.
* `LocalFieldReconstruction.CompatibleSystem.EventuallyAdmissible.infCoeff_zero_mem`: the limit
  coefficients of index `0` below `a * p ^ N0` lie in the level field of level `0`.
* `LocalFieldReconstruction.CompatibleSystem.LocallyAnalytic.exists_levelZero`: the formal
  coordinates of the definition can be taken over the level field of level `0`.
* `LocalFieldReconstruction.CompatibleSystem.LocallyAnalytic.existsUnique_formalCoordinate`: the
  analytic part of a locally analytic, eventually admissible system is that of a unique formal
  coordinate over the level field of level `0`.

## Implementation notes

* The paper's identity between the analytic part of the system and the differential of a field
  isomorphism η, with η sending the uniformizer to the series `ψ` in the other uniformizer, is read
  on the exact differentials: it says that `φ.infCoeff a b 0` is
  `analyticCoeff ψ.toPowerSeries a b`. A congruence modulo a power of the uniformizer says this for
  `b` below the exponent. Formal coordinates stand for the field isomorphisms that are the identity
  on the residue field.
* The paper's definition asks for field isomorphisms of the fields of level `0`, but its proof
  conjugates them over these fields, which makes sense only for isomorphisms of the fields of level
  `s`. The definition here takes formal coordinates over the level field of level `s`. This is a
  weaker hypothesis, so the theorem is stronger, and it is the form in which locally analytic
  systems arise.
* The paper states that these isomorphisms are defined over the residue field modulo a power of the
  uniformizer whose exponent is $v_s (1 - p^{-N_s})$, with $N_s$ the integer `N0 * p ^ s`. The
  exponent is $v_s (1 - p^{-N_0})$ instead, the one of the congruence of the conjugates, since the
  limit coefficients are known to be in the level field of level `0` only for `b` below
  `a * p ^ N0`. Both tend to infinity, so the conclusion is unchanged. The windows on which the
  local rigidity is applied are chosen explicitly here.
* Only the eventual admissibility of the system is used, while the paper assumes it special. The
  uniqueness of the formal coordinate, which the paper does not state, is the rigidity of the
  analytic coefficients, `LocalFieldReconstruction.eq_of_analyticCoeff_eq`.
* The local rigidity in characteristic `2` is
  `LocalFieldReconstruction.X_pow_dvd_sub_of_analyticCoeff_eq_of_charTwo`, which replaces the
  paper's proof of that case. The exponent `(w - a + 1) / 2` of the form for every prime is the one
  of characteristic `2`; for odd primes it gives away a factor `2`, for which the windows leave
  room.
* In the namespace `LocalFieldReconstruction.CompatibleSystem` the variables `Ω`, `p` and `N0` are
  implicit. The level field of level `0` is written `powFixedSubfield Ω p (N0 * p ^ 0)`, as in
  `LocalFieldReconstruction.CompatibleSystem.analyticSystem`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Filter PowerSeries
open scoped PowerSeries

namespace LocalFieldReconstruction

/-! ## Local rigidity for every prime, and limits of power series -/

/-- Let `κ` be a field of prime characteristic `p`, let `a` be prime to `p`, and let `w` be a
multiple of `p` with `a + 2 < w`. If the formal coordinates `φ` and `φ₁` over `κ` have the same
analytic coefficients at all `c ≤ b` prime to `p` with `a ≤ c` and `b < w`, then `φ` and `φ₁` are
congruent modulo `X ^ ((w - a + 1) / 2)`. For `p ≠ 2` this is weaker than
`LocalFieldReconstruction.X_pow_dvd_sub_of_analyticCoeff_eq`, and for `p = 2` it is weaker than
`LocalFieldReconstruction.X_pow_dvd_sub_of_analyticCoeff_eq_of_charTwo`, which needs neither `p ∣ w`
nor `a + 2 < w`; the factor `2` of the paper is absorbed into the exponent
([Abrashkin 2010, Prop. 2.7][Abrashkin2010]). -/
theorem X_pow_dvd_sub_of_analyticCoeff_eq_window (p : ℕ) [Fact p.Prime] {κ : Type*} [Field κ]
    [CharP κ p] {φ φ₁ : TauCeti.FormalCoordinate κ} {a w : ℕ} (ha : ¬ p ∣ a) (hw : p ∣ w)
    (haw : a + 2 < w)
    (hA : ∀ c b, a ≤ c → c ≤ b → b < w → ¬ p ∣ c → ¬ p ∣ b →
      analyticCoeff φ.toPowerSeries c b = analyticCoeff φ₁.toPowerSeries c b) :
    X ^ ((w - a + 1) / 2) ∣ φ.toPowerSeries - φ₁.toPowerSeries := by
  by_cases hp2 : p = 2
  · subst hp2
    exact X_pow_dvd_sub_of_analyticCoeff_eq_of_charTwo
      (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ha)) hA
  · exact (pow_dvd_pow X (Nat.div_le_self _ 2)).trans
      (X_pow_dvd_sub_of_analyticCoeff_eq p hp2 ha hw (by omega) hA)

/-- A sequence `f` of power series over a commutative ring such that `f (n + 1)` is congruent to
`f n` modulo `X ^ n` for every `n` has a limit: a power series `g` congruent to `f n` modulo `X ^ n`
for every `n`. The paper takes such limits of formal coordinates without comment
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem exists_X_pow_dvd_sub_of_cauchy {R : Type*} [CommRing R] (f : ℕ → R⟦X⟧)
    (h : ∀ n, X ^ n ∣ f (n + 1) - f n) : ∃ g : R⟦X⟧, ∀ n, X ^ n ∣ g - f n := by
  -- the coefficient of `X ^ j` does not change from `f (j + 1)` on
  have hstab : ∀ j m, j + 1 ≤ m → coeff j (f m) = coeff j (f (j + 1)) := by
    intro j m hjm
    induction m, hjm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have h0 := X_pow_dvd_iff.mp (h m) j (by omega)
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, ih]
  refine ⟨PowerSeries.mk fun j ↦ coeff j (f (j + 1)), fun n ↦ X_pow_dvd_iff.mpr fun j hj ↦ ?_⟩
  rw [map_sub, coeff_mk, hstab j n hj, sub_self]

namespace CompatibleSystem

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ}
  [NeZero N0]

/-! ## Locally analytic systems -/

/-- A compatible system `φ` is locally analytic if, for every bound `B`, there are a level `s` and a
formal coordinate `ψ` over the level field of level `s` such that the limit coefficient
`φ.infCoeff a b 0` is the analytic coefficient `analyticCoeff ψ.toPowerSeries a b` for all `a` and
all `b` with `(b : ℕ) < B`. This is the paper's congruence between the analytic part of the system
and the differential of a field isomorphism, modulo a power of the uniformizer that tends to
infinity with `s`, for isomorphisms of the fields of level `s`. The paper asks for isomorphisms of
the fields of level `0`, but its proof needs those of level `s`; the definition here is the weaker
one ([Abrashkin 2010, §3.6][Abrashkin2010]). -/
def LocallyAnalytic (φ : CompatibleSystem Ω p N0) : Prop :=
  ∀ B : ℕ, ∃ s, ∃ ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ s)),
    ∀ a b : PrimeToPNat p, (b : ℕ) < B →
      φ.infCoeff a b 0 =
        ((analyticCoeff ψ.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ s)) : Ω)

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and a locally analytic compatible system `φ`,
every bound `B` is met at all large levels: for all large `s` there is a formal coordinate `ψ` over
the level field of level `s` whose analytic coefficients are the limit coefficients
`φ.infCoeff a b 0` for `(b : ℕ) < B`. -/
theorem LocallyAnalytic.eventually {φ : CompatibleSystem Ω p N0} (h : φ.LocallyAnalytic)
    (B : ℕ) :
    ∀ᶠ s in atTop, ∃ ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ s)),
      ∀ a b : PrimeToPNat p, (b : ℕ) < B →
        φ.infCoeff a b 0 =
          ((analyticCoeff ψ.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ s)) : Ω) := by
  obtain ⟨s, ψ, hψ⟩ := h B
  -- a coordinate of level `s` is one of every higher level
  refine eventually_atTop.2 ⟨s, fun s' hs' ↦ ⟨TauCeti.FormalCoordinate.map
    (Subfield.inclusion (powFixedSubfield_mul_pow_le p N0 hs')) ψ, fun a b hb ↦ ?_⟩⟩
  rw [analyticCoeff_formalCoordinate_map, hψ a b hb]
  rfl

/-- For an algebraically closed field `Ω` and `N0 ≠ 0`, the analytic system of a formal coordinate
over the level field of level `0` is locally analytic. -/
theorem locallyAnalytic_analyticSystem
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))) :
    (analyticSystem ψ).LocallyAnalytic :=
  fun _ ↦ ⟨0, ψ, fun a b _ ↦ infCoeff_analyticSystem_zero ψ a b⟩

/-! ## Rationality of the analytic part -/

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and an eventually admissible compatible system
`φ`, the limit coefficient `φ.infCoeff a b 0` lies in the level field of level `0` when
`(b : ℕ) < a * p ^ N0`: it is then the coefficient of level `0` of indices `a`, `b` and `0`. This is
the paper's first step, without its intermediate equalities
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem EventuallyAdmissible.infCoeff_zero_mem {φ : CompatibleSystem Ω p N0}
    (hφ : φ.EventuallyAdmissible) {a b : PrimeToPNat p} (hab : (b : ℕ) < a * p ^ N0) :
    φ.infCoeff a b 0 ∈ powFixedSubfield Ω p (N0 * p ^ 0) := by
  have h : φ.coeff 0 a b (-((0 : ℕ) : ZMod (N0 * p ^ 0))) = φ.infCoeff a b 0 :=
    hφ.coeff_neg_eq_infCoeff a b (NeZero.pos _) (by rwa [pow_zero, mul_one])
  rw [← h]
  exact φ.coeff_mem 0 a b _

/-! ## Descent of a formal coordinate to the level field of level `0` -/

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, `φ` an eventually admissible compatible system, and
`ψ` a formal coordinate over the level field of level `s` whose analytic coefficients are the limit
coefficients `φ.infCoeff c b 0` for `(b : ℕ) < B`. Let `a` be prime to `p` and `w` a multiple of `p`
with `a + 2 < w`, `w ≤ B` and `w ≤ a * p ^ N0`. Then the image of `ψ` under the Frobenius
`fun x ↦ x ^ p ^ N0` of the level field is congruent to `ψ` modulo `X ^ ((w - a + 1) / 2)`. This is
the paper's congruence of the conjugates of the isomorphisms of level `s`, the Frobenius generating
the Galois group of the level field over the one of level `0`
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem X_pow_dvd_map_sub_of_infCoeff {φ : CompatibleSystem Ω p N0}
    (hφ : φ.EventuallyAdmissible) {s : ℕ}
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ s))) {B a w : ℕ}
    (hψ : ∀ c b : PrimeToPNat p, (b : ℕ) < B →
      φ.infCoeff c b 0 =
        ((analyticCoeff ψ.toPowerSeries c b : powFixedSubfield Ω p (N0 * p ^ s)) : Ω))
    (ha : ¬ p ∣ a) (hw : p ∣ w) (haw : a + 2 < w) (hwB : w ≤ B) (hwa : w ≤ a * p ^ N0) :
    X ^ ((w - a + 1) / 2) ∣
      (TauCeti.FormalCoordinate.map (iterateFrobenius (powFixedSubfield Ω p (N0 * p ^ s)) p N0)
        ψ).toPowerSeries - ψ.toPowerSeries := by
  refine X_pow_dvd_sub_of_analyticCoeff_eq_window p ha hw haw fun c b hac hcb hbw hc hb ↦ ?_
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ hc (h0 ▸ dvd_zero p)
  have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ hb (h0 ▸ dvd_zero p)
  -- the analytic coefficient is a limit coefficient below `c * p ^ N0`, so it is fixed
  have hmem : φ.infCoeff ⟨c, hc0, hc⟩ ⟨b, hb0, hb⟩ 0 ∈ powFixedSubfield Ω p (N0 * p ^ 0) :=
    hφ.infCoeff_zero_mem (hbw.trans_le (hwa.trans (Nat.mul_le_mul_right _ hac)))
  rw [hψ ⟨c, hc0, hc⟩ ⟨b, hb0, hb⟩ (hbw.trans_le hwB), mem_powFixedSubfield_iff, pow_zero,
    mul_one] at hmem
  rw [analyticCoeff_formalCoordinate_map, iterateFrobenius_def]
  exact Subtype.ext ((SubmonoidClass.coe_pow _ _).trans hmem)

omit [IsAlgClosed Ω] [NeZero N0] in
/-- Let `Ω` be a field of characteristic `p`. If the image of a formal coordinate `ψ` over the level
field of level `s` under the Frobenius `fun x ↦ x ^ p ^ N0` is congruent to `ψ` modulo `X ^ n`, then
the coefficients of `ψ` of degree `j < n` lie in the level field of level `0`. -/
theorem coeff_mem_of_X_pow_dvd_map_sub {s : ℕ}
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ s))) {n : ℕ}
    (h : X ^ n ∣
      (TauCeti.FormalCoordinate.map (iterateFrobenius (powFixedSubfield Ω p (N0 * p ^ s)) p N0)
        ψ).toPowerSeries - ψ.toPowerSeries)
    {j : ℕ} (hj : j < n) :
    ((PowerSeries.coeff j ψ.toPowerSeries : powFixedSubfield Ω p (N0 * p ^ s)) : Ω) ∈
      powFixedSubfield Ω p (N0 * p ^ 0) := by
  have h0 := X_pow_dvd_iff.mp h j hj
  rw [map_sub, TauCeti.FormalCoordinate.toPowerSeries_map, PowerSeries.coeff_map,
    iterateFrobenius_def, sub_eq_zero] at h0
  rw [mem_powFixedSubfield_iff, pow_zero, mul_one, ← SubmonoidClass.coe_pow, h0]

/-- For a field `Ω` of characteristic `p`, `2 ≤ n` and a formal coordinate `ψ` over the level field
of level `s` whose coefficients of degree `j < n` lie in the level field of level `0`, the formal
coordinate over the level field of level `0` with these coefficients in degrees `j < n` and `0` in
the others. -/
def descendCoordinate {s : ℕ} (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ s)))
    (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ j < n, ((PowerSeries.coeff j ψ.toPowerSeries : powFixedSubfield Ω p (N0 * p ^ s)) : Ω) ∈
      powFixedSubfield Ω p (N0 * p ^ 0)) :
    TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0)) where
  toPowerSeries := PowerSeries.mk fun j ↦ if hj : j < n then ⟨_, h j hj⟩ else 0
  constantCoeff_toPowerSeries := by
    have h0 : 0 < n := by omega
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp only [h0, ↓reduceDIte]
    exact Subtype.ext (by simp)
  isUnit_coeff_one := by
    have h1 : 1 < n := by omega
    simp only [coeff_mk, h1, ↓reduceDIte]
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ψ.isUnit_coeff_one.ne_zero (Subtype.ext ?_)
    simpa using congrArg Subtype.val h0

omit [IsAlgClosed Ω] [NeZero N0] in
/-- For a field `Ω` of characteristic `p`, `2 ≤ n` and a formal coordinate `ψ` over the level field
of level `s` whose coefficients of degree `j < n` lie in the level field of level `0`, the
truncation `descendCoordinate ψ n hn h`, read over the level field of level `s`, is congruent to `ψ`
modulo `X ^ n`. -/
theorem X_pow_dvd_map_descendCoordinate_sub {s : ℕ}
    (ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ s))) (n : ℕ) (hn : 2 ≤ n)
    (h : ∀ j < n, ((PowerSeries.coeff j ψ.toPowerSeries : powFixedSubfield Ω p (N0 * p ^ s)) : Ω) ∈
      powFixedSubfield Ω p (N0 * p ^ 0)) :
    X ^ n ∣ (TauCeti.FormalCoordinate.map
      (Subfield.inclusion (powFixedSubfield_mul_pow_le p N0 (Nat.zero_le s)))
        (descendCoordinate ψ n hn h)).toPowerSeries - ψ.toPowerSeries := by
  refine X_pow_dvd_iff.mpr fun j hj ↦ ?_
  rw [map_sub, TauCeti.FormalCoordinate.toPowerSeries_map, PowerSeries.coeff_map, sub_eq_zero]
  simp only [descendCoordinate, coeff_mk, hj, ↓reduceDIte]
  rfl

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and an eventually admissible, locally analytic
compatible system `φ`, the formal coordinates of the definition can be taken over the level field of
level `0`: for every bound `B'` there is a formal coordinate `ψ'` over the level field of level `0`
whose analytic coefficients are the limit coefficients `φ.infCoeff a b 0` for `(b : ℕ) < B'`. The
paper proves the rationality of all the limit coefficients of index `0` on the way, with a
misprinted exponent; the windows used here are explicit
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem LocallyAnalytic.exists_levelZero {φ : CompatibleSystem Ω p N0}
    (hφ : φ.EventuallyAdmissible) (h : φ.LocallyAnalytic) (B' : ℕ) :
    ∃ ψ' : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0)),
      ∀ a b : PrimeToPNat p, (b : ℕ) < B' →
        φ.infCoeff a b 0 =
          ((analyticCoeff ψ'.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ 0)) : Ω) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨W, hW⟩ : ∃ W, W = p * (B' + 3) := ⟨_, rfl⟩
  have hW2 : 2 * (B' + 3) ≤ W := hW ▸ Nat.mul_le_mul_right _ hp2
  -- the window is `[a, 4 * W)`, with `a` the first integer prime to `p` above `4 * W / p ^ N0`
  obtain ⟨s, ψ, hψ⟩ := h (4 * W)
  have hpw : p ∣ 4 * W := hW ▸ Dvd.dvd.mul_left (dvd_mul_right p _) 4
  have hP : 2 ≤ p ^ N0 := hp2.trans (Nat.le_self_pow (NeZero.ne N0) p)
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * W / p ^ N0 := ⟨_, rfl⟩
  have hq2 : q ≤ 4 * W / 2 := hq ▸ Nat.div_le_div_left hP two_pos
  obtain ⟨a, ha, hqa, haq⟩ : ∃ a, ¬ p ∣ a ∧ q + 1 ≤ a ∧ a ≤ q + 2 := by
    by_cases h1 : p ∣ q + 1
    · exact ⟨q + 2, fun h2 ↦ hp.out.not_dvd_one ((Nat.dvd_add_right h1).mp h2), by omega, le_rfl⟩
    · exact ⟨q + 1, h1, le_rfl, by omega⟩
  have hwa : 4 * W ≤ a * p ^ N0 := by
    rw [mul_comm a]
    exact (hq ▸ Nat.lt_mul_div_succ (4 * W) (by omega)).le.trans (Nat.mul_le_mul_left _ hqa)
  have hdvd := X_pow_dvd_map_sub_of_infCoeff hφ ψ hψ ha hpw (by omega) le_rfl hwa
  -- the first coefficients of `ψ` lie in the level field of level `0`, so `ψ` descends
  have hmem := fun j (hj : j < (4 * W - a + 1) / 2) ↦ coeff_mem_of_X_pow_dvd_map_sub ψ hdvd hj
  have hn : 2 ≤ (4 * W - a + 1) / 2 := by omega
  refine ⟨descendCoordinate ψ _ hn hmem, fun c b hb ↦ ?_⟩
  have hA : analyticCoeff (TauCeti.FormalCoordinate.map
      (Subfield.inclusion (powFixedSubfield_mul_pow_le p N0 (Nat.zero_le s)))
        (descendCoordinate ψ _ hn hmem)).toPowerSeries c b =
      analyticCoeff ψ.toPowerSeries c b :=
    analyticCoeff_toPowerSeries_eq_of_X_pow_dvd_sub
      (X_pow_dvd_map_descendCoordinate_sub ψ _ hn hmem) (by have := c.coe_pos; omega)
  rw [analyticCoeff_formalCoordinate_map] at hA
  rw [hψ c b (by omega), ← hA]
  rfl

/-! ## The analytic part of a locally analytic system -/

/-- Let `Ω` be algebraically closed, `N0 ≠ 0`, and let `φ` be an eventually admissible, locally
analytic compatible system. Then there is a unique formal coordinate `ψ` over the level field of
level `0` whose analytic coefficients `analyticCoeff ψ.toPowerSeries a b` are the limit coefficients
`φ.infCoeff a b 0` for all `a` and `b`: the analytic part of the system is the differential of the
field isomorphism of coordinate `ψ`. The paper assumes the system special; only its eventual
admissibility is used. The uniqueness, which the paper does not state, is the rigidity of the
analytic coefficients ([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem LocallyAnalytic.existsUnique_formalCoordinate {φ : CompatibleSystem Ω p N0}
    (hφ : φ.EventuallyAdmissible) (h : φ.LocallyAnalytic) :
    ∃! ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0)),
      ∀ a b : PrimeToPNat p,
        φ.infCoeff a b 0 =
          ((analyticCoeff ψ.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ 0)) : Ω) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  choose ψ' hψ' using fun n ↦ h.exists_levelZero hφ (2 * p * (n + 2))
  -- consecutive coordinates agree on the window `[1, 2 * p * (n + 2))`
  have hstep : ∀ n, X ^ n ∣ (ψ' (n + 1)).toPowerSeries - (ψ' n).toPowerSeries := by
    intro n
    have h1 : X ^ ((2 * p * (n + 2) - 1 + 1) / 2) ∣
        (ψ' (n + 1)).toPowerSeries - (ψ' n).toPowerSeries :=
      X_pow_dvd_sub_of_analyticCoeff_eq_window p hp.out.not_dvd_one
        (Dvd.dvd.mul_right (dvd_mul_left p 2) _) (by nlinarith)
        fun c b hc hcb hbw hpc hpb ↦ by
          have hc0 : 0 < c := by omega
          have hb0 : 0 < b := by omega
          refine Subtype.ext ((hψ' (n + 1) ⟨c, hc0, hpc⟩ ⟨b, hb0, hpb⟩ ?_).symm.trans
            (hψ' n ⟨c, hc0, hpc⟩ ⟨b, hb0, hpb⟩ hbw))
          exact hbw.trans_le (Nat.mul_le_mul_left _ (by omega))
    have hM : 2 * p * (n + 2) - 1 + 1 = 2 * p * (n + 2) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos two_pos hp.out.pos) (Nat.succ_pos _))
    rw [hM] at h1
    exact (pow_dvd_pow X ((Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith))).trans h1
  obtain ⟨g, hg⟩ := exists_X_pow_dvd_sub_of_cauchy (fun n ↦ (ψ' n).toPowerSeries) hstep
  have hcoeff : ∀ n j, j < n →
      PowerSeries.coeff j g = PowerSeries.coeff j (ψ' n).toPowerSeries := fun n j hj ↦
    sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp (hg n) j hj)
  -- the limit is a formal coordinate
  let ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0)) :=
    ⟨g, by rw [← coeff_zero_eq_constantCoeff_apply, hcoeff 1 0 one_pos,
        coeff_zero_eq_constantCoeff_apply, (ψ' 1).constantCoeff_toPowerSeries],
      by rw [hcoeff 2 1 one_lt_two]; exact (ψ' 2).isUnit_coeff_one⟩
  have hψ : ∀ a b : PrimeToPNat p, φ.infCoeff a b 0 =
      ((analyticCoeff ψ.toPowerSeries a b : powFixedSubfield Ω p (N0 * p ^ 0)) : Ω) := by
    intro a b
    have hA : analyticCoeff ψ.toPowerSeries a b =
        analyticCoeff (ψ' ((b : ℕ) + 2)).toPowerSeries a b :=
      analyticCoeff_toPowerSeries_eq_of_X_pow_dvd_sub (hg ((b : ℕ) + 2)) (by omega)
    rw [hA]
    exact hψ' _ a b (by nlinarith)
  refine ⟨ψ, hψ, fun χ hχ ↦ eq_of_analyticCoeff_eq p 1 fun c b hc hcb hpc hpb ↦ ?_⟩
  exact Subtype.ext ((hχ ⟨c, by omega, hpc⟩ ⟨b, by omega, hpb⟩).symm.trans
    (hψ ⟨c, by omega, hpc⟩ ⟨b, by omega, hpb⟩))

/-- For an algebraically closed field `Ω`, `N0 ≠ 0` and an eventually admissible, locally analytic
compatible system `φ`, there is a formal coordinate `ψ` over the level field of level `0` such that
`φ` and the analytic system of `ψ` have the same limit coefficients of index `0`
([Abrashkin 2010, Prop. 3.4][Abrashkin2010]). -/
theorem LocallyAnalytic.exists_infCoeff_eq_analyticSystem {φ : CompatibleSystem Ω p N0}
    (hφ : φ.EventuallyAdmissible) (h : φ.LocallyAnalytic) :
    ∃ ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0)),
      ∀ a b : PrimeToPNat p, φ.infCoeff a b 0 = (analyticSystem ψ).infCoeff a b 0 := by
  obtain ⟨ψ, hψ, -⟩ := h.existsUnique_formalCoordinate hφ
  exact ⟨ψ, fun a b ↦ (hψ a b).trans (infCoeff_analyticSystem_zero ψ a b).symm⟩

end CompatibleSystem

end LocalFieldReconstruction
