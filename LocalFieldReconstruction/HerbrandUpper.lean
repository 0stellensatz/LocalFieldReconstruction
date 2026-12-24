module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.Basic

/-!
# The Herbrand function is determined by the upper ramification groups

For a finite Galois extension `L` / `K` of nonarchimedean local fields, the value of the inverse
Herbrand function `inverseHerbrand K L` at `v` is the integral from `0` to `v` of the index of the
upper ramification group `upperRamificationGroup K L w` in the one of index `0`, so that the upper
filtration determines the Herbrand function ([Serre 1979, Chap. IV, §3, p.74][Serre1979], where it
is "easy to see"). This file proves the consequence used in the reconstruction of a local field from
its Galois group ([Abrashkin 2010, §7.3][Abrashkin2010]): two finite Galois extensions whose upper
ramification groups of every index `v` with `0 ≤ (v : ℝ)` have the same orders have the same
Herbrand function and the same inverse Herbrand function.

The proof does not form the integral. On an interval from `a` to `b` over which the upper
filtration is constant, the inverse Herbrand function is affine, its slope being the index of the
upper ramification group of index `b` in the one of index `0`: it is the inverse of the Herbrand
function, which is affine on the corresponding interval of the lower numbering
(`TauCeti.LocalFieldsRamification.coe_herbrand_sub_coe_herbrand_of_forall_eq`). The upper filtration
is constant on an interval to the right of every point `a`, since the lower one is constant from
`inverseHerbrand K L a` to the next integer. A real induction from `0`, where both inverse Herbrand
functions vanish, then shows that two of them agree wherever their upper filtrations have the same
orders.

## Main statements

* `LocalFieldReconstruction.coe_inverseHerbrand_sub_coe_inverseHerbrand_of_forall_eq`: the inverse
  Herbrand function is affine on an interval over which the upper filtration is constant, with the
  index of the upper ramification group there in the one of index `0` as its slope.
* `LocalFieldReconstruction.exists_forall_upperRamificationGroup_eq`: the upper filtration is
  constant on an interval to the right of every point.
* `LocalFieldReconstruction.inverseHerbrand_eq_of_natCard_upperRamificationGroup_eq` and
  `LocalFieldReconstruction.herbrand_eq_of_natCard_upperRamificationGroup_eq`: the orders of the
  upper ramification groups of nonnegative index determine the inverse Herbrand function and the
  Herbrand function.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open Filter Set Topology TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction

section Slope

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

/-- The upper ramification group of index `0` is the lower ramification group of index `0`. -/
theorem upperRamificationGroup_zero :
    upperRamificationGroup K L ⟨0, by norm_num⟩ = lowerRamificationGroup K L 0 := by
  rw [upperRamificationGroup_of_coe_le_zero K L le_rfl, lowerRamificationGroupReal_def]
  simp

/-- On an interval from `a` to `b` over which the upper ramification filtration is constant, that
is `upperRamificationGroup K L w = upperRamificationGroup K L b` whenever `a < w` and `w ≤ b`, the
inverse Herbrand function is affine, its slope being the index of `upperRamificationGroup K L b` in
the upper ramification group of index `0`. This is the upper-numbering form of
`TauCeti.LocalFieldsRamification.coe_herbrand_sub_coe_herbrand_of_forall_eq`. -/
theorem coe_inverseHerbrand_sub_coe_inverseHerbrand_of_forall_eq
    {a b : RamificationIndexDomain} (hab : a ≤ b)
    (h : ∀ w : RamificationIndexDomain, a < w → w ≤ b →
      upperRamificationGroup K L w = upperRamificationGroup K L b) :
    (inverseHerbrand K L b : ℝ) - inverseHerbrand K L a =
      ((b : ℝ) - a) * (Nat.card (upperRamificationGroup K L ⟨0, by norm_num⟩) /
        Nat.card (upperRamificationGroup K L b)) := by
  have hψ : inverseHerbrand K L a ≤ inverseHerbrand K L b :=
    (inverseHerbrand_strictMono K L).monotone hab
  -- the lower filtration is constant from `inverseHerbrand K L a` to `inverseHerbrand K L b`
  have hlower : ∀ t : ℝ, (inverseHerbrand K L a : ℝ) < t → t ≤ inverseHerbrand K L b →
      lowerRamificationGroupReal K L t =
        lowerRamificationGroupReal K L (inverseHerbrand K L b) := by
    intro t ht₁ ht₂
    have ht : t ∈ RamificationIndexDomain :=
      (inverseHerbrand K L a).property.trans ht₁.le
    have hlt : inverseHerbrand K L a < ⟨t, ht⟩ := ht₁
    have hle : (⟨t, ht⟩ : RamificationIndexDomain) ≤ inverseHerbrand K L b := ht₂
    have hw₁ : a < herbrand K L ⟨t, ht⟩ := by
      simpa using (herbrand_strictMono K L) hlt
    have hw₂ : herbrand K L ⟨t, ht⟩ ≤ b := by
      simpa using (herbrand_strictMono K L).monotone hle
    have := h _ hw₁ hw₂
    rwa [upperRamificationGroup_herbrand, upperRamificationGroup_def] at this
  have key := coe_herbrand_sub_coe_herbrand_of_forall_eq K L hψ hlower
  rw [herbrand_inverseHerbrand, herbrand_inverseHerbrand, ← upperRamificationGroup_def] at key
  rw [upperRamificationGroup_zero, key]
  have h₀ : (0 : ℝ) < Nat.card (lowerRamificationGroup K L 0) := by
    exact_mod_cast Nat.card_pos
  have hb : (0 : ℝ) < Nat.card (upperRamificationGroup K L b) := by
    exact_mod_cast Nat.card_pos
  field_simp

/-- The upper ramification filtration is constant on an interval to the right of every point:
for every `a` there is `c` with `a < c` and
`upperRamificationGroup K L w = upperRamificationGroup K L c` whenever `a < w` and `w ≤ c`. One may
take for `c` the value of `herbrand K L` at the integer `⌊(inverseHerbrand K L a : ℝ)⌋ + 1`, as the
lower filtration is constant from `inverseHerbrand K L a` to that integer. -/
theorem exists_forall_upperRamificationGroup_eq (a : RamificationIndexDomain) :
    ∃ c : RamificationIndexDomain, a < c ∧ ∀ w : RamificationIndexDomain, a < w → w ≤ c →
      upperRamificationGroup K L w = upperRamificationGroup K L c := by
  set u : ℝ := (inverseHerbrand K L a : ℝ)
  set i : ℤ := ⌊u⌋ + 1
  have hu : -1 ≤ u := (inverseHerbrand K L a).property
  have hi : (i : ℝ) ∈ RamificationIndexDomain := by
    have : (-1 : ℤ) ≤ ⌊u⌋ := Int.le_floor.2 (by simpa using hu)
    have : (-1 : ℝ) ≤ ⌊u⌋ := by exact_mod_cast this
    simp only [i, mem_Ici, Int.cast_add, Int.cast_one]
    linarith
  have hlt : inverseHerbrand K L a < ⟨i, hi⟩ := by
    change u < ((⌊u⌋ + 1 : ℤ) : ℝ)
    push_cast
    exact Int.lt_floor_add_one u
  refine ⟨herbrand K L ⟨i, hi⟩, by simpa using (herbrand_strictMono K L) hlt, ?_⟩
  -- every upper group of index between `a` and `herbrand K L ⟨i, hi⟩` is the lower one at `i`
  have hconst : ∀ w : RamificationIndexDomain, a < w → w ≤ herbrand K L ⟨i, hi⟩ →
      upperRamificationGroup K L w = lowerRamificationGroup K L i := by
    intro w hw₁ hw₂
    have h₁ : u < inverseHerbrand K L w := (inverseHerbrand_strictMono K L) hw₁
    have h₂ : inverseHerbrand K L w ≤ ⟨i, hi⟩ := by
      simpa using (inverseHerbrand_strictMono K L).monotone hw₂
    rw [upperRamificationGroup_def]
    refine lowerRamificationGroupReal_eq_of_sub_one_lt_of_le K L ?_ h₂
    have : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
    simp only [i, Int.cast_add, Int.cast_one]
    linarith
  intro w hw₁ hw₂
  rw [hconst w hw₁ hw₂, hconst _ (by simpa using (herbrand_strictMono K L) hlt) le_rfl]

end Slope

section Uniqueness

variable (K L K' L' : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L] [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [Field L'] [ValuativeRel L'] [TopologicalSpace L']
  [IsNonarchimedeanLocalField L'] [Algebra K' L'] [ValuativeExtension K' L'] [Module.Finite K' L']
  [IsGalois K' L']

/-- Two finite Galois extensions of nonarchimedean local fields whose upper ramification groups of
every index `v` with `0 ≤ (v : ℝ)` have the same orders have the same inverse Herbrand function
([Serre 1979, Chap. IV, §3, p.74][Serre1979]). -/
theorem inverseHerbrand_eq_of_natCard_upperRamificationGroup_eq
    (h : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
      Nat.card (upperRamificationGroup K L v) = Nat.card (upperRamificationGroup K' L' v)) :
    inverseHerbrand K L = inverseHerbrand K' L' := by
  -- `p` retracts the real line onto `[0, ∞)`, inside the domain of the Herbrand functions
  obtain ⟨p, hp, hpx⟩ : ∃ p : ℝ → RamificationIndexDomain, Continuous p ∧
      ∀ x (hx : 0 ≤ x), p x = ⟨x, (by norm_num : (-1 : ℝ) ≤ 0).trans hx⟩ :=
    ⟨fun x ↦ ⟨max x 0, le_max_of_le_right (by norm_num : (-1 : ℝ) ≤ 0)⟩,
      (continuous_id.max continuous_const).subtype_mk _,
      fun x hx ↦ Subtype.ext (max_eq_left hx)⟩
  -- step 1: the set where the two inverse Herbrand functions agree
  set s : Set ℝ := {x | inverseHerbrand K L (p x) = inverseHerbrand K' L' (p x)}
  have hs : IsClosed s :=
    isClosed_eq ((continuous_inverseHerbrand K L).comp hp)
      ((continuous_inverseHerbrand K' L').comp hp)
  have hs₀ : (0 : ℝ) ∈ s := by
    simp only [s, mem_ofPred_eq, hpx 0 le_rfl]
    rw [inverseHerbrand_of_coe_le_zero K L le_rfl, inverseHerbrand_of_coe_le_zero K' L' le_rfl]
  -- step 2: `s` contains an interval to the right of each of its nonnegative points
  have hstep : ∀ x ∈ s, 0 ≤ x → s ∈ 𝓝[>] x := by
    intro x hx hx₀
    simp only [s, mem_ofPred_eq, hpx x hx₀] at hx
    set a : RamificationIndexDomain := ⟨x, (by norm_num : (-1 : ℝ) ≤ 0).trans hx₀⟩
    obtain ⟨c, hac, hc⟩ := exists_forall_upperRamificationGroup_eq K L a
    obtain ⟨c', hac', hc'⟩ := exists_forall_upperRamificationGroup_eq K' L' a
    filter_upwards [Ioc_mem_nhdsGT (lt_min (show x < c from hac) (show x < c' from hac'))]
      with y hy
    have hy₀ : 0 ≤ y := hx₀.trans hy.1.le
    simp only [s, mem_ofPred_eq, hpx y hy₀]
    set b : RamificationIndexDomain := ⟨y, (by norm_num : (-1 : ℝ) ≤ 0).trans hy₀⟩
    have hab : a < b := hy.1
    have hbc : b ≤ c := hy.2.trans (min_le_left _ _)
    have hbc' : b ≤ c' := hy.2.trans (min_le_right _ _)
    have e := coe_inverseHerbrand_sub_coe_inverseHerbrand_of_forall_eq K L hab.le
      fun w hw₁ hw₂ ↦ (hc w hw₁ (hw₂.trans hbc)).trans (hc b hab hbc).symm
    have e' := coe_inverseHerbrand_sub_coe_inverseHerbrand_of_forall_eq K' L' hab.le
      fun w hw₁ hw₂ ↦ (hc' w hw₁ (hw₂.trans hbc')).trans (hc' b hab hbc').symm
    rw [h ⟨0, by norm_num⟩ le_rfl, h b hy₀] at e
    have hxa := congrArg Subtype.val hx
    apply Subtype.ext
    linarith
  -- step 3: real induction from `0`
  funext v
  rcases le_or_gt (v : ℝ) 0 with hv | hv
  · rw [inverseHerbrand_of_coe_le_zero K L hv, inverseHerbrand_of_coe_le_zero K' L' hv]
  have hsub : Icc 0 (v : ℝ) ⊆ s :=
    (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hs₀
      fun x hx ↦ hstep x hx.1 hx.2.1
  have hvs := hsub ⟨hv.le, le_rfl⟩
  simpa only [s, mem_ofPred_eq, hpx _ hv.le] using hvs

/-- Two finite Galois extensions of nonarchimedean local fields whose upper ramification groups of
every index `v` with `0 ≤ (v : ℝ)` have the same orders have the same Herbrand function
([Serre 1979, Chap. IV, §3, p.74][Serre1979]). -/
theorem herbrand_eq_of_natCard_upperRamificationGroup_eq
    (h : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) →
      Nat.card (upperRamificationGroup K L v) = Nat.card (upperRamificationGroup K' L' v)) :
    herbrand K L = herbrand K' L' := by
  have hψ := inverseHerbrand_eq_of_natCard_upperRamificationGroup_eq K L K' L' h
  funext u
  apply (inverseHerbrand_strictMono K' L').injective
  rw [← hψ, inverseHerbrand_herbrand, hψ, inverseHerbrand_herbrand]

end Uniqueness

end LocalFieldReconstruction
