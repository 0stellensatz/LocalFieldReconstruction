module

public import Mathlib
public import LocalFieldReconstruction.Ramification.ArtinSchreierBreak
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction

/-!
# Herbrand functions of extensions with few ramification breaks

For a finite Galois extension `L` / `K` of nonarchimedean local fields, this file makes the Herbrand
function `herbrand K L`, its inverse `inverseHerbrand K L` and the upper ramification groups
`upperRamificationGroup K L v` explicit when the lower ramification filtration has at most one step
at a positive index, and records three general facts about the upper filtration.

The lower filtration is a step function, constant between consecutive integers, so the Herbrand
function, the integral of `Nat.card (lowerRamificationGroupReal K L t)` over
`Nat.card (lowerRamificationGroup K L 0)`, is affine on each interval over which the lower
filtration is constant ([Serre 1979, Chap. IV, §3, p.73][Serre1979]). When the lower ramification
group `lowerRamificationGroupReal K L t` is a subgroup `H` for `0 < t` and `t ≤ m`, and trivial for
`(m : ℝ) < t` (`LocalFieldReconstruction.LowerFiltrationTwoStep K L H m`), this gives the Herbrand
function: its value at `u` is `u * Nat.card H / ramificationIndex K L` for `0 ≤ (u : ℝ)` and
`(u : ℝ) ≤ m`, and `m * Nat.card H / ramificationIndex K L + (u - m) / ramificationIndex K L` for
`(m : ℝ) ≤ u`. Its value `m * Nat.card H / ramificationIndex K L` at `m` is the upper break: the
upper ramification groups are `H` from `0` (excluded) up to it, and trivial past it. No source
states these formulas in this form; they follow from the integral formula. The two cases used are a
tamely ramified extension (`H = ⊥` and `m = 0`), whose inverse Herbrand function is
`ramificationIndex K L * w` at `w` for `0 ≤ (w : ℝ)`, and an extension in which every automorphism
`σ ≠ 1` has lower index `m + 1` (`H = ⊤`), the case of the Artin–Schreier extensions, whose inverse
Herbrand function is `m + Module.finrank K L * (y - m)` at `y` for `(m : ℝ) ≤ y`.

The upper filtration is left continuous: every `b` with `-1 < (b : ℝ)` has an `a < b` such that
`upperRamificationGroup K L w` is `upperRamificationGroup K L b` whenever `a < w` and `w ≤ b`. For
an extension whose Galois group is a `p`-group, `p` the residue characteristic, the lower
ramification groups of index `0` and `1` agree, the Herbrand function is the identity up to `1`, and
the upper ramification group of index `v` is that of index `0` for `0 ≤ (v : ℝ)` and `(v : ℝ) ≤ 1`.
Finally, for a finite Galois subextension `E` of `AlgebraicClosure K` whose upper ramification group
of index `w` is trivial, the upper ramification group of `K` of index `w` fixes `E`.

## Main definitions

* `LocalFieldReconstruction.LowerFiltrationTwoStep K L H m`: the lower ramification filtration of
  `L` / `K` is `H` at the positive indices up to `m`, and trivial past `m`.

## Main statements

* `LocalFieldReconstruction.exists_forall_upperRamificationGroup_eq_of_le`: the upper ramification
  filtration is left continuous.
* `LocalFieldReconstruction.LowerFiltrationTwoStep.coe_herbrand_of_le`,
  `LocalFieldReconstruction.LowerFiltrationTwoStep.coe_herbrand_of_ge`,
  `LocalFieldReconstruction.LowerFiltrationTwoStep.coe_inverseHerbrand_of_le`,
  `LocalFieldReconstruction.LowerFiltrationTwoStep.coe_inverseHerbrand_of_ge`,
  `LocalFieldReconstruction.LowerFiltrationTwoStep.upperRamificationGroup_eq_of_pos_of_le` and
  `LocalFieldReconstruction.LowerFiltrationTwoStep.upperRamificationGroup_eq_bot_of_lt`: the
  Herbrand functions and the upper filtration of an extension whose lower filtration has one
  positive step.
* `LocalFieldReconstruction.LowerFiltrationTwoStep.of_isTamelyRamified` and
  `LocalFieldReconstruction.LowerFiltrationTwoStep.of_forall_lowerIndex_eq`: the two cases.
* `LocalFieldReconstruction.coe_herbrand_of_isTamelyRamified`,
  `LocalFieldReconstruction.coe_inverseHerbrand_of_isTamelyRamified` and
  `LocalFieldReconstruction.upperRamificationGroup_eq_bot_of_isTamelyRamified`: the tame case.
* `LocalFieldReconstruction.coe_inverseHerbrand_of_forall_lowerIndex_eq_of_ge` and
  `LocalFieldReconstruction.upperRamificationGroup_eq_bot_of_forall_lowerIndex_eq`: the case of a
  single lower break.
* `LocalFieldReconstruction.lowerRamificationGroup_one_eq_lowerRamificationGroup_zero_of_isPGroup`,
  `LocalFieldReconstruction.herbrand_eq_self_of_isPGroup` and
  `LocalFieldReconstruction.upperRamificationGroup_eq_upperRamificationGroup_zero_of_isPGroup`: the
  case of a `p`-group.
* `LocalFieldReconstruction.localAbsoluteUpperRamificationGroup_le_fixingSubgroup`,
  `localAbsoluteUpperRamificationGroup_le_fixingSubgroup_of_isTamelyRamified` and
  `map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup_inverseHerbrand`: past an upper
  break of a finite Galois subextension `E`, the absolute upper ramification groups of `K` fix `E`.

## Implementation notes

* `LocalFieldReconstruction.LowerFiltrationTwoStep` is a `Prop`-valued structure, so that its
  consequences take one hypothesis and live in its namespace, apart from the single-break lemmas of
  `LocalFieldReconstruction.Ramification.ArtinSchreierBreak`, such as
  `LocalFieldReconstruction.upperRamificationGroup_eq_bot_of_lt`, which live in the namespace
  `LocalFieldReconstruction`.
* The tame case is the case `m = 0`, in which the first field is vacuous and `H` plays no role. In
  the case of a single lower break, `H` is the inertia group, so `Nat.card H` is the ramification
  index and the upper break is `m`.
* The formulas are stated with `ramificationIndex K L` rather than with
  `Nat.card (lowerRamificationGroup K L 0)`, which it equals
  (`TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero`).
* The statements about the absolute Galois group take the local-field structure of `E` as instance
  arguments, compatible with that of `K` (`ValuativeExtension`), as
  `LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction` does: every compatible structure gives
  the same upper ramification groups.

## References

* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction

/-! ## Left continuity of the upper filtration -/

section LeftContinuity

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

/-- The upper ramification filtration is left continuous: for every `b` with `-1 < (b : ℝ)` there is
`a < b` with `upperRamificationGroup K L w = upperRamificationGroup K L b` whenever `a < w` and
`w ≤ b`. One may take for `a` the value of `herbrand K L` at the integer
`⌈(inverseHerbrand K L b : ℝ)⌉ - 1`, as the lower filtration is constant from there (excluded) to
`⌈(inverseHerbrand K L b : ℝ)⌉`. The right-hand twin is
`LocalFieldReconstruction.exists_forall_upperRamificationGroup_eq`. Serre states left continuity for
an infinite Galois extension ([Serre 1979, Chap. IV, §3, Rem. 1, p.75][Serre1979]). -/
theorem exists_forall_upperRamificationGroup_eq_of_le (b : RamificationIndexDomain)
    (hb : -1 < (b : ℝ)) :
    ∃ a : RamificationIndexDomain, a < b ∧ ∀ w : RamificationIndexDomain, a < w → w ≤ b →
      upperRamificationGroup K L w = upperRamificationGroup K L b := by
  set u : ℝ := (inverseHerbrand K L b : ℝ)
  set n : ℤ := ⌈u⌉
  -- `u` exceeds `-1`, the value of `inverseHerbrand K L` at `-1`
  have hu : -1 < u := by
    have h := inverseHerbrand_strictMono K L
      (show (⟨-1, by norm_num⟩ : RamificationIndexDomain) < b from hb)
    rwa [inverseHerbrand_of_coe_le_zero K L (v := ⟨-1, by norm_num⟩) (by norm_num)] at h
  have hn : (-1 : ℤ) < n := Int.lt_ceil.2 (by push_cast; exact hu)
  have hc : (n : ℝ) - 1 ∈ RamificationIndexDomain := by
    have : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
    change -1 ≤ (n : ℝ) - 1
    linarith
  set c : RamificationIndexDomain := ⟨(n : ℝ) - 1, hc⟩
  have hcb : c < inverseHerbrand K L b := by
    change (n : ℝ) - 1 < u
    linarith [Int.ceil_lt_add_one u]
  -- the upper group of index `w` is the lower one at `n` when `inverseHerbrand K L w` lies between
  -- `c` (excluded) and `u`
  have hconst : ∀ w : RamificationIndexDomain, c < inverseHerbrand K L w →
      inverseHerbrand K L w ≤ inverseHerbrand K L b →
      upperRamificationGroup K L w = lowerRamificationGroup K L n := by
    intro w h₁ h₂
    rw [upperRamificationGroup_def]
    exact lowerRamificationGroupReal_eq_of_sub_one_lt_of_le K L h₁
      ((show (inverseHerbrand K L w : ℝ) ≤ u from h₂).trans (Int.le_ceil u))
  refine ⟨herbrand K L c, by simpa using herbrand_strictMono K L hcb, fun w hw₁ hw₂ ↦ ?_⟩
  have h₁ : c < inverseHerbrand K L w := by simpa using inverseHerbrand_strictMono K L hw₁
  rw [hconst w h₁ ((inverseHerbrand_strictMono K L).monotone hw₂), hconst b hcb le_rfl]

/-- `inverseHerbrand K L w` is nonnegative for `0 ≤ (w : ℝ)`. -/
private theorem coe_inverseHerbrand_nonneg {w : RamificationIndexDomain} (hw : 0 ≤ (w : ℝ)) :
    0 ≤ (inverseHerbrand K L w : ℝ) := by
  have h := (inverseHerbrand_strictMono K L).monotone
    (show (⟨0, by norm_num⟩ : RamificationIndexDomain) ≤ w from hw)
  rwa [inverseHerbrand_of_coe_le_zero K L (v := ⟨0, by norm_num⟩) le_rfl] at h

/-- `inverseHerbrand K L w` is positive for `0 < (w : ℝ)`. -/
private theorem coe_inverseHerbrand_pos {w : RamificationIndexDomain} (hw : 0 < (w : ℝ)) :
    0 < (inverseHerbrand K L w : ℝ) := by
  have h := inverseHerbrand_strictMono K L
    (show (⟨0, by norm_num⟩ : RamificationIndexDomain) < w from hw)
  rwa [inverseHerbrand_of_coe_le_zero K L (v := ⟨0, by norm_num⟩) le_rfl] at h

end LeftContinuity

/-! ## Lower filtrations with one positive step -/

section TwoStep

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- The lower ramification filtration of `L` / `K` has at most one step at a positive index, at `m`:
the lower ramification group `lowerRamificationGroupReal K L t` is `H` for `0 < t` and `t ≤ m`, and
trivial for `(m : ℝ) < t`. For `m = 0` the first condition is vacuous and `H` plays no role. -/
structure LowerFiltrationTwoStep (H : Subgroup (L ≃ₐ[K] L)) (m : ℕ) : Prop where
  /-- The lower ramification groups of positive index up to `m` are `H`. -/
  eq_of_pos_of_le : ∀ t : ℝ, 0 < t → t ≤ m → lowerRamificationGroupReal K L t = H
  /-- The lower ramification groups of index greater than `m` are trivial. -/
  eq_bot_of_lt : ∀ t : ℝ, (m : ℝ) < t → lowerRamificationGroupReal K L t = ⊥

namespace LowerFiltrationTwoStep

variable {K L} {m : ℕ}

/-- If every automorphism `σ ≠ 1` of `L` / `K` has lower index `m + 1`, the lower ramification
filtration is the whole Galois group up to `m` and trivial past `m`. -/
theorem of_forall_lowerIndex_eq
    (hσ : ∀ σ : L ≃ₐ[K] L, σ ≠ 1 → TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ = m + 1) :
    LowerFiltrationTwoStep K L ⊤ m where
  eq_of_pos_of_le _ _ ht := lowerRamificationGroupReal_eq_top_of_le hσ ht
  eq_bot_of_lt _ ht := lowerRamificationGroupReal_eq_bot_of_lt hσ ht

variable [IsGalois K L]

/-- A tamely ramified extension has trivial lower ramification groups at every positive index, as
the lower ramification group of index `1` is trivial
(`TauCeti.LocalFieldsRamification.lowerRamificationGroup_one_eq_bot_iff_isTamelyRamified`). -/
theorem of_isTamelyRamified (h : IsTamelyRamified K L) : LowerFiltrationTwoStep K L ⊥ 0 where
  eq_of_pos_of_le t ht₀ ht := absurd (ht₀.trans_le ht) (by simp)
  eq_bot_of_lt t ht := by
    rw [lowerRamificationGroupReal_def]
    refine eq_bot_iff.2 ((lowerRamificationGroup_antitone K L (Int.one_le_ceil_iff.2 ?_)).trans
      ((lowerRamificationGroup_one_eq_bot_iff_isTamelyRamified K L).2 h).le)
    simpa using ht

variable {H : Subgroup (L ≃ₐ[K] L)} (hT : LowerFiltrationTwoStep K L H m)
include hT

/-- For `0 ≤ (u : ℝ)` and `(u : ℝ) ≤ m`, the Herbrand function takes the value
`u * Nat.card H / ramificationIndex K L` at `u`: the integrand of the integral formula is
`Nat.card H / ramificationIndex K L` from `0` (excluded) to `m`. -/
theorem coe_herbrand_of_le {u : RamificationIndexDomain} (hu0 : 0 ≤ (u : ℝ))
    (hum : (u : ℝ) ≤ m) : (herbrand K L u : ℝ) = u * Nat.card H / ramificationIndex K L := by
  rcases hu0.eq_or_lt with hu | hu
  · rw [herbrand_of_coe_le_zero K L hu.ge, ← hu, zero_mul, zero_div]
  have h := coe_herbrand_sub_coe_herbrand_of_forall_eq K L (a := ⟨0, by norm_num⟩) (b := u) hu.le
    fun t ht₀ htu ↦ (hT.eq_of_pos_of_le t ht₀ (htu.trans hum)).trans
      (hT.eq_of_pos_of_le u hu hum).symm
  rw [herbrand_of_coe_le_zero K L (u := ⟨0, by norm_num⟩) le_rfl, hT.eq_of_pos_of_le u hu hum,
    natCard_lowerRamificationGroup_zero] at h
  simp only [sub_zero] at h
  rw [h]
  ring

/-- The upper break: the Herbrand function sends `m` to `m * Nat.card H / ramificationIndex K L`. -/
private theorem coe_herbrand_natCast :
    (herbrand K L ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ : ℝ) =
      m * Nat.card H / ramificationIndex K L :=
  hT.coe_herbrand_of_le (Nat.cast_nonneg m) le_rfl

/-- For `(m : ℝ) ≤ u`, the Herbrand function takes the value
`m * Nat.card H / ramificationIndex K L + (u - m) / ramificationIndex K L` at `u`: the integrand of
the integral formula is `1 / ramificationIndex K L` past `m`. -/
theorem coe_herbrand_of_ge {u : RamificationIndexDomain} (hmu : (m : ℝ) ≤ u) :
    (herbrand K L u : ℝ) =
      m * Nat.card H / ramificationIndex K L + (u - m) / ramificationIndex K L := by
  rcases hmu.eq_or_lt with hu | hu
  · obtain rfl : u = ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ := Subtype.ext hu.symm
    rw [hT.coe_herbrand_natCast]
    simp
  have h := coe_herbrand_sub_coe_herbrand_of_forall_eq K L
    (a := ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩) (b := u) hu.le
    fun t hmt _ ↦ (hT.eq_bot_of_lt t hmt).trans (hT.eq_bot_of_lt u hu).symm
  rw [hT.coe_herbrand_natCast, hT.eq_bot_of_lt u hu, Subgroup.card_bot,
    natCard_lowerRamificationGroup_zero] at h
  rw [← sub_eq_iff_eq_add', h]
  simp only [Nat.cast_one]
  ring

/-- `inverseHerbrand K L w` is at most `m` for `w` at most the upper break. -/
private theorem coe_inverseHerbrand_le {w : RamificationIndexDomain}
    (hwr : (w : ℝ) ≤ m * Nat.card H / ramificationIndex K L) :
    (inverseHerbrand K L w : ℝ) ≤ m := by
  have h : w ≤ herbrand K L ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ :=
    Subtype.coe_le_coe.1 (hwr.trans_eq hT.coe_herbrand_natCast.symm)
  have h' := (inverseHerbrand_strictMono K L).monotone h
  rw [inverseHerbrand_herbrand] at h'
  exact h'

/-- `inverseHerbrand K L w` is at least `m` for `w` at least the upper break. -/
private theorem le_coe_inverseHerbrand {w : RamificationIndexDomain}
    (hrw : m * Nat.card H / ramificationIndex K L ≤ (w : ℝ)) :
    (m : ℝ) ≤ inverseHerbrand K L w := by
  have h : herbrand K L ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ ≤ w :=
    Subtype.coe_le_coe.1 (hT.coe_herbrand_natCast.trans_le hrw)
  have h' := (inverseHerbrand_strictMono K L).monotone h
  rw [inverseHerbrand_herbrand] at h'
  exact h'

/-- `inverseHerbrand K L w` is greater than `m` for `w` greater than the upper break. -/
private theorem lt_coe_inverseHerbrand {w : RamificationIndexDomain}
    (hrw : m * Nat.card H / ramificationIndex K L < (w : ℝ)) :
    (m : ℝ) < inverseHerbrand K L w := by
  have h : herbrand K L ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ < w :=
    Subtype.coe_lt_coe.1 (hT.coe_herbrand_natCast.trans_lt hrw)
  have h' := inverseHerbrand_strictMono K L h
  rw [inverseHerbrand_herbrand] at h'
  exact h'

/-- From `0` up to the upper break `m * Nat.card H / ramificationIndex K L`, the inverse Herbrand
function takes the value `w * ramificationIndex K L / Nat.card H` at `w`. -/
theorem coe_inverseHerbrand_of_le {w : RamificationIndexDomain} (hw0 : 0 ≤ (w : ℝ))
    (hwr : (w : ℝ) ≤ m * Nat.card H / ramificationIndex K L) :
    (inverseHerbrand K L w : ℝ) = w * ramificationIndex K L / Nat.card H := by
  have h := hT.coe_herbrand_of_le (coe_inverseHerbrand_nonneg K L hw0)
    (hT.coe_inverseHerbrand_le hwr)
  rw [herbrand_inverseHerbrand] at h
  have he : (ramificationIndex K L : ℝ) ≠ 0 := by
    exact_mod_cast (ramificationIndex_pos (K := K) (L := L)).ne'
  have hH : (Nat.card H : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [h]
  field_simp

/-- Past the upper break `m * Nat.card H / ramificationIndex K L`, the value at `w` of the inverse
Herbrand function is `m + ramificationIndex K L * (w - m * Nat.card H / ramificationIndex K L)`. -/
theorem coe_inverseHerbrand_of_ge {w : RamificationIndexDomain}
    (hrw : m * Nat.card H / ramificationIndex K L ≤ (w : ℝ)) :
    (inverseHerbrand K L w : ℝ) =
      m + ramificationIndex K L * (w - m * Nat.card H / ramificationIndex K L) := by
  have h := hT.coe_herbrand_of_ge (hT.le_coe_inverseHerbrand hrw)
  rw [herbrand_inverseHerbrand] at h
  have he : (ramificationIndex K L : ℝ) ≠ 0 := by
    exact_mod_cast (ramificationIndex_pos (K := K) (L := L)).ne'
  rw [h]
  field_simp
  ring

/-- The upper ramification groups of positive index up to the upper break
`m * Nat.card H / ramificationIndex K L` are `H`. -/
theorem upperRamificationGroup_eq_of_pos_of_le {w : RamificationIndexDomain} (hw0 : 0 < (w : ℝ))
    (hwr : (w : ℝ) ≤ m * Nat.card H / ramificationIndex K L) :
    upperRamificationGroup K L w = H := by
  rw [upperRamificationGroup_def]
  exact hT.eq_of_pos_of_le _ (coe_inverseHerbrand_pos K L hw0) (hT.coe_inverseHerbrand_le hwr)

/-- The upper ramification groups of index greater than the upper break
`m * Nat.card H / ramificationIndex K L` are trivial. -/
theorem upperRamificationGroup_eq_bot_of_lt {w : RamificationIndexDomain}
    (hrw : m * Nat.card H / ramificationIndex K L < (w : ℝ)) :
    upperRamificationGroup K L w = ⊥ := by
  rw [upperRamificationGroup_def]
  exact hT.eq_bot_of_lt _ (hT.lt_coe_inverseHerbrand hrw)

end LowerFiltrationTwoStep

end TwoStep

/-! ## Tamely ramified extensions and extensions with a single lower break -/

section Cases

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

/-- For `0 ≤ (u : ℝ)`, the Herbrand function of a tamely ramified extension takes the value
`u / ramificationIndex K L` at `u`. -/
theorem coe_herbrand_of_isTamelyRamified (h : IsTamelyRamified K L) {u : RamificationIndexDomain}
    (hu : 0 ≤ (u : ℝ)) : (herbrand K L u : ℝ) = u / ramificationIndex K L := by
  rw [(LowerFiltrationTwoStep.of_isTamelyRamified h).coe_herbrand_of_ge (by simpa using hu)]
  simp

/-- For `0 ≤ (w : ℝ)`, the inverse Herbrand function of a tamely ramified extension takes the value
`ramificationIndex K L * w` at `w`. -/
theorem coe_inverseHerbrand_of_isTamelyRamified (h : IsTamelyRamified K L)
    {w : RamificationIndexDomain} (hw : 0 ≤ (w : ℝ)) :
    (inverseHerbrand K L w : ℝ) = ramificationIndex K L * w := by
  rw [(LowerFiltrationTwoStep.of_isTamelyRamified h).coe_inverseHerbrand_of_ge (by simpa using hw)]
  simp

/-- The upper ramification groups of positive index of a tamely ramified extension are trivial. -/
theorem upperRamificationGroup_eq_bot_of_isTamelyRamified (h : IsTamelyRamified K L)
    {w : RamificationIndexDomain} (hw : 0 < (w : ℝ)) : upperRamificationGroup K L w = ⊥ :=
  (LowerFiltrationTwoStep.of_isTamelyRamified h).upperRamificationGroup_eq_bot_of_lt
    (by simpa using hw)

variable {m : ℕ}

/-- If every automorphism `σ ≠ 1` of `L` / `K` has lower index `m + 1`, the inverse Herbrand
function takes the value `m + Module.finrank K L * (y - m)` at `y` for `(m : ℝ) ≤ y`: the extension
is totally ramified, so its inertia group, the lower ramification group up to `m`, has order
`Module.finrank K L`, and the upper break is `m`. -/
theorem coe_inverseHerbrand_of_forall_lowerIndex_eq_of_ge
    (hσ : ∀ σ : L ≃ₐ[K] L, σ ≠ 1 → TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ = m + 1)
    {y : RamificationIndexDomain} (hy : (m : ℝ) ≤ y) :
    (inverseHerbrand K L y : ℝ) = m + Module.finrank K L * (y - m) := by
  have he : ramificationIndex K L = Module.finrank K L :=
    (isTotallyRamified_iff_ramificationIndex_eq_finrank K L).1
      (isTotallyRamified_of_forall_lowerIndex_eq hσ)
  have hH : Nat.card (⊤ : Subgroup (L ≃ₐ[K] L)) = Module.finrank K L := by
    rw [Subgroup.card_top, IsGalois.card_aut_eq_finrank]
  have hf : (Module.finrank K L : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hr : (m : ℝ) * Nat.card (⊤ : Subgroup (L ≃ₐ[K] L)) / ramificationIndex K L = m := by
    rw [hH, he]
    field_simp
  rw [(LowerFiltrationTwoStep.of_forall_lowerIndex_eq hσ).coe_inverseHerbrand_of_ge
    (hr.trans_le hy), hr, he]

/-- If every automorphism `σ ≠ 1` of `L` / `K` has lower index `m + 1`, the upper ramification
groups of index greater than `m` are trivial. This is
`LocalFieldReconstruction.upperRamificationGroup_eq_bot_of_lt`, under the name of the other
statements of this file. -/
theorem upperRamificationGroup_eq_bot_of_forall_lowerIndex_eq
    (hσ : ∀ σ : L ≃ₐ[K] L, σ ≠ 1 → TauCeti.IsLocalRing.lowerIndex 𝒪[L] σ = m + 1)
    {y : RamificationIndexDomain} (hy : (m : ℝ) < y) : upperRamificationGroup K L y = ⊥ :=
  upperRamificationGroup_eq_bot_of_lt hσ hy

/-! ## Extensions whose Galois group is a `p`-group -/

variable {p : ℕ}

/-- If the Galois group of `L` / `K` is a `p`-group, `p` the residue characteristic, the lower
ramification groups of index `1` and `0` agree: the index of the first in the second, the tame
ramification index, is prime to `p` and divides the order of the inertia group, a power of `p`
([Serre 1979, Chap. IV, §2, Cor. 1 and 3 to Prop. 7, p.67][Serre1979]). -/
theorem lowerRamificationGroup_one_eq_lowerRamificationGroup_zero_of_isPGroup
    (hp : ringChar 𝓀[K] = p) (hG : IsPGroup p (L ≃ₐ[K] L)) :
    lowerRamificationGroup K L 1 = lowerRamificationGroup K L 0 := by
  have hprime : p.Prime := hp ▸ CharP.prime_ringChar 𝓀[K]
  have : Fact p.Prime := ⟨hprime⟩
  -- the ramification index, the order of the inertia group, is a power of `p`
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 (hG.to_subgroup (lowerRamificationGroup K L 0))
  rw [natCard_lowerRamificationGroup_zero] at hk
  -- the tame ramification index divides it and is prime to `p`
  have hdvd : tameRamificationIndex K L ∣ p ^ k :=
    Dvd.intro _ ((tameRamificationIndex_mul_pow_wildRamificationExponent K L).trans hk)
  have hcop : Nat.Coprime (tameRamificationIndex K L) (p ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_comm.1
      (hprime.coprime_iff_not_dvd.2 (hp ▸ not_ringChar_dvd_tameRamificationIndex K L)))
  have h1 : (lowerRamificationGroup K L 1).relIndex (lowerRamificationGroup K L 0) = 1 := by
    rw [relIndex_lowerRamificationGroup_one_zero]
    exact hcop.eq_one_of_dvd hdvd
  exact le_antisymm (lowerRamificationGroup_antitone K L zero_le_one)
    (Subgroup.relIndex_eq_one.1 h1)

/-- If the Galois group of `L` / `K` is a `p`-group, `p` the residue characteristic, the Herbrand
function is the identity up to `1`, as the lower ramification groups of positive index up to `1` are
the inertia group. -/
theorem herbrand_eq_self_of_isPGroup (hp : ringChar 𝓀[K] = p) (hG : IsPGroup p (L ≃ₐ[K] L))
    {u : RamificationIndexDomain} (hu : (u : ℝ) ≤ 1) : herbrand K L u = u :=
  herbrand_eq_self_of_forall_eq K L fun t ht₀ ht ↦ by
    rw [lowerRamificationGroupReal_eq_of_sub_one_lt_of_le K L (i := 1) (by push_cast; linarith)
      (by push_cast; linarith),
      lowerRamificationGroup_one_eq_lowerRamificationGroup_zero_of_isPGroup hp hG]

/-- If the Galois group of `L` / `K` is a `p`-group, `p` the residue characteristic, the upper
ramification group of index `v` is the inertia group, the one of index `0`, for `0 ≤ (v : ℝ)` and
`(v : ℝ) ≤ 1`. -/
theorem upperRamificationGroup_eq_upperRamificationGroup_zero_of_isPGroup (hp : ringChar 𝓀[K] = p)
    (hG : IsPGroup p (L ≃ₐ[K] L)) {v : RamificationIndexDomain} (hv0 : 0 ≤ (v : ℝ))
    (hv1 : (v : ℝ) ≤ 1) :
    upperRamificationGroup K L v = upperRamificationGroup K L ⟨0, by norm_num⟩ := by
  have h1 : upperRamificationGroup K L ⟨1, by norm_num⟩ =
      upperRamificationGroup K L ⟨0, by norm_num⟩ := by
    have h := upperRamificationGroup_herbrand K L ⟨1, by norm_num⟩
    rw [herbrand_eq_self_of_isPGroup hp hG (u := ⟨1, by norm_num⟩) le_rfl] at h
    rw [h, upperRamificationGroup_zero, lowerRamificationGroupReal_def,
      ← lowerRamificationGroup_one_eq_lowerRamificationGroup_zero_of_isPGroup hp hG]
    simp
  refine le_antisymm (upperRamificationGroup_antitone K L
    (show (⟨0, by norm_num⟩ : RamificationIndexDomain) ≤ v from hv0)) ?_
  rw [← h1]
  exact upperRamificationGroup_antitone K L
    (show v ≤ (⟨1, by norm_num⟩ : RamificationIndexDomain) from hv1)

end Cases

/-! ## The absolute upper filtration past a break of a finite subextension -/

section Absolute

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {E : IntermediateField K (AlgebraicClosure K)} [Module.Finite K E] [IsGalois K E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension K E]
  {w : RamificationIndexDomain}

/-- If the upper ramification group of index `w` of a finite Galois subextension `E` of
`AlgebraicClosure K` is trivial, the upper ramification group of `K` of index `w` fixes `E`: its
elements restrict to `E` into the first (`TauCeti.restrictNormal_mem_upperRamificationGroup`). -/
theorem localAbsoluteUpperRamificationGroup_le_fixingSubgroup
    (h : upperRamificationGroup K E w = ⊥) :
    TauCeti.localAbsoluteUpperRamificationGroup K w ≤
      (E.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup K)) := by
  intro σ hσ
  have h1 := restrictNormal_mem_upperRamificationGroup E hσ
  rw [h, Subgroup.mem_bot] at h1
  rw [← IntermediateField.restrictNormalHom_ker E]
  exact h1

/-- The upper ramification groups of `K` of positive index fix every tamely ramified finite Galois
subextension `E` of `AlgebraicClosure K`. -/
theorem localAbsoluteUpperRamificationGroup_le_fixingSubgroup_of_isTamelyRamified
    (hE : IsTamelyRamified K E) (hw : 0 < (w : ℝ)) :
    TauCeti.localAbsoluteUpperRamificationGroup K w ≤
      (E.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup K)) :=
  localAbsoluteUpperRamificationGroup_le_fixingSubgroup
    (upperRamificationGroup_eq_bot_of_isTamelyRamified hE hw)

/-- If the upper ramification group of index `w` of a finite Galois subextension `E` of
`AlgebraicClosure K` is trivial, the upper ramification group of `K` of index `w` is the image of
that of `E` of index `inverseHerbrand K E w`: it lies in the fixing subgroup of `E`
(`LocalFieldReconstruction.localAbsoluteUpperRamificationGroup_le_fixingSubgroup`), so
`LocalFieldReconstruction.map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup` applies
without intersecting. -/
theorem map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup_inverseHerbrand
    (h : upperRamificationGroup K E w = ⊥) :
    (TauCeti.localAbsoluteUpperRamificationGroup E (inverseHerbrand K E w)).map
        (absoluteGaloisGroupIncl E : Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup K) =
      TauCeti.localAbsoluteUpperRamificationGroup K w := by
  rw [map_absoluteGaloisGroupIncl_localAbsoluteUpperRamificationGroup, herbrand_inverseHerbrand]
  exact inf_eq_right.2 (localAbsoluteUpperRamificationGroup_le_fixingSubgroup h)

end Absolute

end LocalFieldReconstruction
