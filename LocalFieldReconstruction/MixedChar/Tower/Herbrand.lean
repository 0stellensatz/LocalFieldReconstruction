module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import LocalFieldReconstruction.Ramification.HerbrandUpper
public import LocalFieldReconstruction.MixedChar.Tower.Layer

/-!
# The Herbrand function of an upper tower

Let `H` be an upper tower of degree `d` of a nonarchimedean local field `K`
(`LocalFieldReconstruction.MixedChar.IsUpperTower K d H`) and `M` a finite Galois extension of `K`
in `AlgebraicClosure K` fixed by `H m`, with a structure of local field extending that of `K`. The
upper ramification group of `M` over `K` at `v` is the image of the upper ramification group of
`K` at `v`, so that its order is the index of `H m` in that group: for `v` in `(k, k + 1]` with
`k < m` the two generate `H k`, and the order is `d ^ (m - k)`; at `0` it is `d ^ m`, and past `m`
it is `1`. These orders depend on `d` and `m` only, and their ratios to the order of the inertia
group do not depend on `m` on `[0, m]`. The inverse Herbrand function is built from these ratios,
so it is the same, on `[0, m]`, for every layer of level at least `m` of every upper tower of
degree `d`; so is the Herbrand function, which lies below the identity. The Herbrand function of
the tower, `LocalFieldReconstruction.MixedChar.IsUpperTower.towerHerbrand`, is their common value.

The comparison of two inverse Herbrand functions on an interval is
`LocalFieldReconstruction.inverseHerbrand_eq_of_natCard_upperRamificationGroup_eq` restricted to
`[0, c]`, with ratios of orders in place of orders, and is proved by the same real induction.

## Main definitions

* `LocalFieldReconstruction.MixedChar.IsUpperTower.towerHerbrand`: the Herbrand function of an
  upper tower, the Herbrand function of its layers of large level.

## Main statements

* `LocalFieldReconstruction.inverseHerbrand_eq_of_natCard_mul_eq`,
  `LocalFieldReconstruction.herbrand_eq_of_natCard_mul_eq`: two finite Galois extensions whose
  upper ramification groups have orders in the same ratios on `[0, c]` have the same Herbrand
  functions on `[-1, c]`.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.natCard_upperRamificationGroup_of_le`,
  `LocalFieldReconstruction.MixedChar.IsUpperTower.natCard_upperRamificationGroup_of_lt`: the
  orders of the upper ramification groups of a layer.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.herbrand_eq_herbrand_of_le`,
  `LocalFieldReconstruction.MixedChar.IsUpperTower.inverseHerbrand_eq_inverseHerbrand_of_le`: the
  layers of levels `m`, `m'` of two upper towers of the same degree have the same Herbrand
  functions on `[-1, min m m']`; in particular the layers of one tower have, from level `m` on.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.herbrand_eq_herbrand`: the layers of the same
  level of two upper towers of the same degree have the same Herbrand function.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.herbrand_eq_towerHerbrand`: the Herbrand function
  of a layer of level `m` is that of the tower on `[-1, m]`.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.towerHerbrand_strictMono`,
  `LocalFieldReconstruction.MixedChar.IsUpperTower.towerHerbrand_of_coe_le_zero`,
  `LocalFieldReconstruction.MixedChar.IsUpperTower.coe_towerHerbrand_pos_iff`,
  `LocalFieldReconstruction.MixedChar.IsUpperTower.towerHerbrand_eq_towerHerbrand`: it is strictly
  increasing, the identity on `[-1, 0]`, positive exactly at positive arguments, and depends only
  on the degree of the tower.

## Implementation notes

* The layers are any intermediate fields `M` with `M.fixingSubgroup = H m` and their structures of
  local fields as instance arguments, as in `Tower/Layer.lean`; no algebra between two layers is
  needed, since layers are compared through the orders of their upper ramification groups, not
  through `TauCeti.LocalFieldsRamification.herbrand_tower`.
* `towerHerbrand hH u` is the Herbrand function of `fixedField (H ⌈(u : ℝ)⌉₊)` at `u`, with Tau
  Ceti's structure of local field (`TauCeti.finiteIntermediateFieldValuativeRel`); the fixed field
  is Galois over `K` for `PerfectField K`, which holds in characteristic `0`.
-/

@[expose] public section

open Filter Set Topology TauCeti TauCeti.LocalFieldsRamification IntermediateField

namespace LocalFieldReconstruction

section Interval

variable (K L K' L' : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L] [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [Field L'] [ValuativeRel L'] [TopologicalSpace L']
  [IsNonarchimedeanLocalField L'] [Algebra K' L'] [ValuativeExtension K' L'] [Module.Finite K' L']
  [IsGalois K' L']

/-- The Herbrand function lies below the identity at nonnegative arguments: it is concave, with
slope `1` on `[-1, 0]`. -/
theorem coe_herbrand_le {u : RamificationIndexDomain} (hu : 0 ≤ (u : ℝ)) :
    (herbrand K L u : ℝ) ≤ u := by
  rcases hu.eq_or_lt with hu | hu
  · rw [herbrand_of_coe_le_zero K L hu.symm.le]
  have h := herbrand_slope_anti_adjacent K L (u := ⟨-1, le_rfl⟩) (v := ⟨0, by norm_num⟩)
    (w := u) (Subtype.mk_lt_mk.2 (by norm_num)) (Subtype.mk_lt_mk.2 hu)
  rw [herbrand_of_coe_le_zero K L (u := ⟨-1, le_rfl⟩) (by norm_num),
    herbrand_of_coe_le_zero K L (u := ⟨0, by norm_num⟩) le_rfl] at h
  simp only [sub_zero, sub_neg_eq_add, zero_add, div_one] at h
  rwa [div_le_one hu] at h

/-- Two finite Galois extensions of nonarchimedean local fields whose upper ramification groups of
every index `v` in `[0, c]` have orders in the same ratio to the order of the inertia group, have
the same inverse Herbrand function on `[-1, c]`. This is
`LocalFieldReconstruction.inverseHerbrand_eq_of_natCard_upperRamificationGroup_eq` on an interval,
with ratios of orders in place of orders. -/
theorem inverseHerbrand_eq_of_natCard_mul_eq {c : ℝ}
    (h : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) → (v : ℝ) ≤ c →
      Nat.card (upperRamificationGroup K' L' ⟨0, by norm_num⟩) *
          Nat.card (upperRamificationGroup K L v) =
        Nat.card (upperRamificationGroup K L ⟨0, by norm_num⟩) *
          Nat.card (upperRamificationGroup K' L' v))
    {v : RamificationIndexDomain} (hv : (v : ℝ) ≤ c) :
    inverseHerbrand K L v = inverseHerbrand K' L' v := by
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
  -- step 2: `s` contains an interval to the right of each of its points in `[0, c)`
  have hstep : ∀ x ∈ s, 0 ≤ x → x < c → s ∈ 𝓝[>] x := by
    intro x hx hx₀ hxc
    simp only [s, mem_ofPred_eq, hpx x hx₀] at hx
    set a : RamificationIndexDomain := ⟨x, (by norm_num : (-1 : ℝ) ≤ 0).trans hx₀⟩
    obtain ⟨c₁, hac, hc⟩ := exists_forall_upperRamificationGroup_eq K L a
    obtain ⟨c₁', hac', hc'⟩ := exists_forall_upperRamificationGroup_eq K' L' a
    filter_upwards [Ioc_mem_nhdsGT (lt_min (lt_min (show x < c₁ from hac)
      (show x < c₁' from hac')) hxc)] with y hy
    have hy₀ : 0 ≤ y := hx₀.trans hy.1.le
    simp only [s, mem_ofPred_eq, hpx y hy₀]
    set b : RamificationIndexDomain := ⟨y, (by norm_num : (-1 : ℝ) ≤ 0).trans hy₀⟩
    have hab : a < b := hy.1
    have hbc : b ≤ c₁ := hy.2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hbc' : b ≤ c₁' := hy.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hyc : y ≤ c := hy.2.trans (min_le_right _ _)
    have e := coe_inverseHerbrand_sub_coe_inverseHerbrand_of_forall_eq K L hab.le
      fun w hw₁ hw₂ ↦ (hc w hw₁ (hw₂.trans hbc)).trans (hc b hab hbc).symm
    have e' := coe_inverseHerbrand_sub_coe_inverseHerbrand_of_forall_eq K' L' hab.le
      fun w hw₁ hw₂ ↦ (hc' w hw₁ (hw₂.trans hbc')).trans (hc' b hab hbc').symm
    have hr : (Nat.card (upperRamificationGroup K L ⟨0, by norm_num⟩) : ℝ) /
          Nat.card (upperRamificationGroup K L b) =
        (Nat.card (upperRamificationGroup K' L' ⟨0, by norm_num⟩) : ℝ) /
          Nat.card (upperRamificationGroup K' L' b) := by
      rw [div_eq_div_iff (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
      exact_mod_cast (h b hy₀ hyc).symm.trans (mul_comm _ _) |>.trans (by ring)
    rw [hr] at e
    have hxa := congrArg Subtype.val hx
    apply Subtype.ext
    linarith
  -- step 3: real induction from `0`
  rcases le_or_gt (v : ℝ) 0 with hv₀ | hv₀
  · rw [inverseHerbrand_of_coe_le_zero K L hv₀, inverseHerbrand_of_coe_le_zero K' L' hv₀]
  have hsub : Icc 0 (v : ℝ) ⊆ s :=
    (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hs₀
      fun x hx ↦ hstep x hx.1 hx.2.1 (hx.2.2.trans_le hv)
  have hvs := hsub ⟨hv₀.le, le_rfl⟩
  simpa only [s, mem_ofPred_eq, hpx _ hv₀.le] using hvs

/-- Two finite Galois extensions of nonarchimedean local fields whose upper ramification groups of
every index `v` in `[0, c]` have orders in the same ratio to the order of the inertia group, have
the same Herbrand function on `[-1, c]`. -/
theorem herbrand_eq_of_natCard_mul_eq {c : ℝ}
    (h : ∀ v : RamificationIndexDomain, 0 ≤ (v : ℝ) → (v : ℝ) ≤ c →
      Nat.card (upperRamificationGroup K' L' ⟨0, by norm_num⟩) *
          Nat.card (upperRamificationGroup K L v) =
        Nat.card (upperRamificationGroup K L ⟨0, by norm_num⟩) *
          Nat.card (upperRamificationGroup K' L' v))
    {u : RamificationIndexDomain} (hu : (u : ℝ) ≤ c) :
    herbrand K L u = herbrand K' L' u := by
  rcases le_or_gt (u : ℝ) 0 with hu₀ | hu₀
  · rw [herbrand_of_coe_le_zero K L hu₀, herbrand_of_coe_le_zero K' L' hu₀]
  apply (inverseHerbrand_strictMono K' L').injective
  rw [inverseHerbrand_herbrand, ← inverseHerbrand_eq_of_natCard_mul_eq K L K' L' h
    ((coe_herbrand_le K L hu₀.le).trans hu), inverseHerbrand_herbrand]

end Interval

/-- The order of the image of a subgroup `A` under a homomorphism `f` is the index in `A` of the
kernel of `f`. -/
theorem natCard_map_eq_relIndex_ker {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (A : Subgroup G) : Nat.card (A.map f) = f.ker.relIndex A := by
  rw [← MonoidHom.domRestrict_range, ← Subgroup.index_ker, MonoidHom.ker_domRestrict,
    Subgroup.relIndex]

namespace MixedChar.IsUpperTower

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {d : ℕ} {H : ℕ → Subgroup (Field.absoluteGaloisGroup K)}

/-- The index of `H m` in `H k` is `d ^ (m - k)`, for `k ≤ m`. -/
theorem relIndex_eq_pow (hH : IsUpperTower K d H) {k m : ℕ} (hkm : k ≤ m) :
    (H m).relIndex (H k) = d ^ (m - k) := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [← Subgroup.relIndex_mul_relIndex _ _ _ (hH.succ_le m) (hH.le_of_le hkm), hH.relIndex m, ih,
      ← pow_succ', show m + 1 - k = m - k + 1 by omega]

/-- For `v` in `[0, m]`, the upper ramification group at `v` and `H m` generate `H (⌈v⌉₊ - 1)`. -/
theorem sup_eq_ceil_sub_one (hH : IsUpperTower K d H) {m : ℕ} {v : RamificationIndexDomain}
    (hv : 0 ≤ (v : ℝ)) (hvm : (v : ℝ) ≤ m) :
    localAbsoluteUpperRamificationGroup K v ⊔ H m = H (⌈(v : ℝ)⌉₊ - 1) := by
  rcases hv.eq_or_lt with hv₀ | hv₀
  · -- at `0`, the upper ramification group contains the one at `1`, which generates `H 0`
    -- with `H m`
    rw [← hv₀, Nat.ceil_zero, Nat.zero_sub, hH.zero, eq_top_iff]
    cases m with
    | zero => rw [hH.zero]; exact le_sup_right
    | succ n =>
      let w : RamificationIndexDomain := ⟨1, by norm_num⟩
      have hw : localAbsoluteUpperRamificationGroup K w ≤
          localAbsoluteUpperRamificationGroup K v :=
        localAbsoluteUpperRamificationGroup_antitone K (show (v : ℝ) ≤ w by simp [w, ← hv₀])
      rw [← hH.zero, ← hH.sup_eq_of_le (Nat.zero_le n) (v := w) (by simp [w]) (by simp [w])]
      exact sup_le_sup_right hw _
  · have hc : 1 ≤ ⌈(v : ℝ)⌉₊ := Nat.ceil_pos.2 hv₀
    have hcm : ⌈(v : ℝ)⌉₊ ≤ m := Nat.ceil_le.2 hvm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h₁ : ((⌈(v : ℝ)⌉₊ - 1 : ℕ) : ℝ) < v := by
      rw [Nat.cast_sub hc, Nat.cast_one, sub_lt_iff_lt_add]
      exact Nat.ceil_lt_add_one hv
    have h₂ : (v : ℝ) ≤ ((⌈(v : ℝ)⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hc, Nat.cast_one, sub_add_cancel]
      exact Nat.le_ceil _
    exact hH.sup_eq_of_le (by omega) h₁ h₂

variable {M : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K M] [IsGalois K M]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeExtension K M]
  {m : ℕ}

/-- The order of the upper ramification group of `M` over `K` at `v`, for `M` fixed by `H m`, is the
index of `H m` in the upper ramification group of `K` at `v`. -/
theorem natCard_upperRamificationGroup (hM : M.fixingSubgroup = H m)
    (v : RamificationIndexDomain) :
    Nat.card (upperRamificationGroup K M v) =
      (H m).relIndex (localAbsoluteUpperRamificationGroup K v) := by
  let φ : Field.absoluteGaloisGroup K →* (M ≃ₐ[K] M) := AlgEquiv.restrictNormalHom M
  have hker : φ.ker = H m := (IntermediateField.restrictNormalHom_ker M).trans hM
  rw [← map_restrictNormalHom_localAbsoluteUpperRamificationGroup M v, ← hker]
  exact natCard_map_eq_relIndex_ker φ _

/-- For `M` fixed by `H m` and `v` in `[0, m]`, the upper ramification group of `M` over `K` at `v`
has order `d ^ (m - (⌈v⌉₊ - 1))`. -/
theorem natCard_upperRamificationGroup_of_le (hH : IsUpperTower K d H)
    (hM : M.fixingSubgroup = H m) {v : RamificationIndexDomain} (hv : 0 ≤ (v : ℝ))
    (hvm : (v : ℝ) ≤ m) :
    Nat.card (upperRamificationGroup K M v) = d ^ (m - (⌈(v : ℝ)⌉₊ - 1)) := by
  have := hH.normal m
  have hcm : ⌈(v : ℝ)⌉₊ ≤ m := Nat.ceil_le.2 hvm
  rw [natCard_upperRamificationGroup hM, ← Subgroup.relIndex_sup_right,
    hH.sup_eq_ceil_sub_one hv hvm, hH.relIndex_eq_pow (by omega)]

/-- For `M` fixed by `H m`, the upper ramification groups of `M` over `K` past `m` are trivial. -/
theorem natCard_upperRamificationGroup_of_lt (hH : IsUpperTower K d H)
    (hM : M.fixingSubgroup = H m) {v : RamificationIndexDomain} (hmv : (m : ℝ) < v) :
    Nat.card (upperRamificationGroup K M v) = 1 := by
  rw [natCard_upperRamificationGroup hM, Subgroup.relIndex_eq_one]
  exact hH.upper_le_of_lt hmv

variable {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] {H' : ℕ → Subgroup (Field.absoluteGaloisGroup K')}
  {M' : IntermediateField K' (AlgebraicClosure K')} [FiniteDimensional K' M'] [IsGalois K' M']
  [ValuativeRel M'] [TopologicalSpace M'] [IsNonarchimedeanLocalField M'] [ValuativeExtension K' M']
  {m' : ℕ}

/-- The ratios of orders of the upper ramification groups of two layers of upper towers of the same
degree agree up to the lower of the two levels. -/
theorem natCard_mul_eq (hH : IsUpperTower K d H) (hH' : IsUpperTower K' d H')
    (hM : M.fixingSubgroup = H m) (hM' : M'.fixingSubgroup = H' m')
    {v : RamificationIndexDomain} (hv : 0 ≤ (v : ℝ)) (hvm : (v : ℝ) ≤ m) (hvm' : (v : ℝ) ≤ m') :
    Nat.card (upperRamificationGroup K' M' ⟨0, by norm_num⟩) *
        Nat.card (upperRamificationGroup K M v) =
      Nat.card (upperRamificationGroup K M ⟨0, by norm_num⟩) *
        Nat.card (upperRamificationGroup K' M' v) := by
  rw [hH.natCard_upperRamificationGroup_of_le hM hv hvm,
    hH'.natCard_upperRamificationGroup_of_le hM' hv hvm',
    hH.natCard_upperRamificationGroup_of_le hM le_rfl (by simp),
    hH'.natCard_upperRamificationGroup_of_le hM' le_rfl (by simp), ← pow_add, ← pow_add]
  have hcm : ⌈(v : ℝ)⌉₊ ≤ m := Nat.ceil_le.2 hvm
  have hcm' : ⌈(v : ℝ)⌉₊ ≤ m' := Nat.ceil_le.2 hvm'
  simp only [Nat.ceil_zero, Nat.zero_sub, Nat.sub_zero]
  congr 1
  omega

/-- Two layers `M`, `M'` of upper towers of the same degree `d`, fixed by `H m` and `H' m'`, have
the same Herbrand function up to the lower of the two levels: the orders of their upper
ramification groups are in the same ratio there. -/
theorem herbrand_eq_herbrand_of_le (hH : IsUpperTower K d H) (hH' : IsUpperTower K' d H')
    (hM : M.fixingSubgroup = H m) (hM' : M'.fixingSubgroup = H' m')
    {u : RamificationIndexDomain} (hu : (u : ℝ) ≤ m) (hu' : (u : ℝ) ≤ m') :
    herbrand K M u = herbrand K' M' u :=
  herbrand_eq_of_natCard_mul_eq K M K' M' (c := min m m')
    (fun _ hv hvc ↦ hH.natCard_mul_eq hH' hM hM' hv (hvc.trans (min_le_left _ _))
      (hvc.trans (min_le_right _ _))) (le_min hu hu')

/-- Two layers `M`, `M'` of upper towers of the same degree `d`, fixed by `H m` and `H' m'`, have
the same inverse Herbrand function up to the lower of the two levels. -/
theorem inverseHerbrand_eq_inverseHerbrand_of_le (hH : IsUpperTower K d H)
    (hH' : IsUpperTower K' d H') (hM : M.fixingSubgroup = H m) (hM' : M'.fixingSubgroup = H' m')
    {v : RamificationIndexDomain} (hv : (v : ℝ) ≤ m) (hv' : (v : ℝ) ≤ m') :
    inverseHerbrand K M v = inverseHerbrand K' M' v :=
  inverseHerbrand_eq_of_natCard_mul_eq K M K' M' (c := min m m')
    (fun _ hv hvc ↦ hH.natCard_mul_eq hH' hM hM' hv (hvc.trans (min_le_left _ _))
      (hvc.trans (min_le_right _ _))) (le_min hv hv')

/-- The layers of level `m` of two upper towers of the same degree `d`, over possibly different
local fields, have the same Herbrand function: the orders of their upper ramification groups are
the same. -/
theorem herbrand_eq_herbrand (hH : IsUpperTower K d H) (hH' : IsUpperTower K' d H')
    (hM : M.fixingSubgroup = H m) (hM' : M'.fixingSubgroup = H' m) :
    herbrand K M = herbrand K' M' := by
  refine herbrand_eq_of_natCard_upperRamificationGroup_eq K M K' M' fun v hv ↦ ?_
  rcases le_or_gt (v : ℝ) m with hvm | hmv
  · rw [hH.natCard_upperRamificationGroup_of_le hM hv hvm,
      hH'.natCard_upperRamificationGroup_of_le hM' hv hvm]
  · rw [hH.natCard_upperRamificationGroup_of_lt hM hmv,
      hH'.natCard_upperRamificationGroup_of_lt hM' hmv]

section Tower

variable [PerfectField K]

/-- The Herbrand function of an upper tower `H`: at `u`, the Herbrand function of the field fixed
by `H m` over `K`, for any `m ≥ u`
(`LocalFieldReconstruction.MixedChar.IsUpperTower.herbrand_eq_towerHerbrand`), here
`m = ⌈u⌉₊`, the field carrying its structure of local field extending that of `K`. It depends
only on the degree of the tower
(`LocalFieldReconstruction.MixedChar.IsUpperTower.towerHerbrand_eq_towerHerbrand`). -/
noncomputable def towerHerbrand (hH : IsUpperTower K d H) (u : RamificationIndexDomain) :
    RamificationIndexDomain :=
  haveI := finiteDimensional_fixedField_of_isOpen (hH.isOpen ⌈(u : ℝ)⌉₊)
  haveI := isGalois_fixedField_of_isOpen (hVn := hH.normal ⌈(u : ℝ)⌉₊) (hH.isOpen ⌈(u : ℝ)⌉₊)
  letI := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (fixedField (H ⌈(u : ℝ)⌉₊))
  letI := finiteIntermediateFieldTopology K (AlgebraicClosure K) (fixedField (H ⌈(u : ℝ)⌉₊))
  haveI := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    (fixedField (H ⌈(u : ℝ)⌉₊))
  haveI := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K)
    (fixedField (H ⌈(u : ℝ)⌉₊))
  herbrand K (fixedField (H ⌈(u : ℝ)⌉₊)) u

/-- The Herbrand function of the layer `M` of an upper tower, fixed by `H m`, is the Herbrand
function of the tower up to `m`. -/
theorem herbrand_eq_towerHerbrand (hH : IsUpperTower K d H) (hM : M.fixingSubgroup = H m)
    {u : RamificationIndexDomain} (hu : (u : ℝ) ≤ m) :
    herbrand K M u = hH.towerHerbrand u := by
  unfold towerHerbrand
  have := finiteDimensional_fixedField_of_isOpen (hH.isOpen ⌈(u : ℝ)⌉₊)
  have := isGalois_fixedField_of_isOpen (hVn := hH.normal ⌈(u : ℝ)⌉₊) (hH.isOpen ⌈(u : ℝ)⌉₊)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (fixedField (H ⌈(u : ℝ)⌉₊))
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (fixedField (H ⌈(u : ℝ)⌉₊))
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    (fixedField (H ⌈(u : ℝ)⌉₊))
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K)
    (fixedField (H ⌈(u : ℝ)⌉₊))
  exact hH.herbrand_eq_herbrand_of_le hH hM
    (fixingSubgroup_fixedField_of_isOpen (hH.isOpen _)) hu (Nat.le_ceil _)

/-- The Herbrand function of an upper tower is the identity on `[-1, 0]`. -/
theorem towerHerbrand_of_coe_le_zero (hH : IsUpperTower K d H) {u : RamificationIndexDomain}
    (hu : (u : ℝ) ≤ 0) : hH.towerHerbrand u = u := by
  have := finiteDimensional_fixedField_of_isOpen (hH.isOpen 0)
  have := isGalois_fixedField_of_isOpen (hVn := hH.normal 0) (hH.isOpen 0)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (fixedField (H 0))
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (fixedField (H 0))
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    (fixedField (H 0))
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K)
    (fixedField (H 0))
  have hHm : (fixedField (H 0)).fixingSubgroup = H 0 :=
    fixingSubgroup_fixedField_of_isOpen (hH.isOpen 0)
  rw [← hH.herbrand_eq_towerHerbrand hHm (by simpa using hu),
    herbrand_of_coe_le_zero _ _ hu]

/-- The Herbrand function of an upper tower is strictly increasing. -/
theorem towerHerbrand_strictMono (hH : IsUpperTower K d H) : StrictMono hH.towerHerbrand := by
  intro u u' huu'
  have hu' : (u' : ℝ) ≤ ⌈(u' : ℝ)⌉₊ := Nat.le_ceil _
  have hu : (u : ℝ) ≤ ⌈(u' : ℝ)⌉₊ := (show (u : ℝ) ≤ u' from huu'.le).trans hu'
  have := finiteDimensional_fixedField_of_isOpen (hH.isOpen ⌈(u' : ℝ)⌉₊)
  have := isGalois_fixedField_of_isOpen (hVn := hH.normal ⌈(u' : ℝ)⌉₊) (hH.isOpen ⌈(u' : ℝ)⌉₊)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (fixedField (H ⌈(u' : ℝ)⌉₊))
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (fixedField (H ⌈(u' : ℝ)⌉₊))
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    (fixedField (H ⌈(u' : ℝ)⌉₊))
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K)
    (fixedField (H ⌈(u' : ℝ)⌉₊))
  have hHm : (fixedField (H ⌈(u' : ℝ)⌉₊)).fixingSubgroup = H ⌈(u' : ℝ)⌉₊ :=
    fixingSubgroup_fixedField_of_isOpen (hH.isOpen ⌈(u' : ℝ)⌉₊)
  rw [← hH.herbrand_eq_towerHerbrand hHm hu, ← hH.herbrand_eq_towerHerbrand hHm hu']
  exact herbrand_strictMono _ _ huu'

/-- The Herbrand function of an upper tower is positive exactly at positive arguments. -/
theorem coe_towerHerbrand_pos_iff (hH : IsUpperTower K d H) {u : RamificationIndexDomain} :
    0 < (hH.towerHerbrand u : ℝ) ↔ 0 < (u : ℝ) := by
  have := finiteDimensional_fixedField_of_isOpen (hH.isOpen ⌈(u : ℝ)⌉₊)
  have := isGalois_fixedField_of_isOpen (hVn := hH.normal ⌈(u : ℝ)⌉₊) (hH.isOpen ⌈(u : ℝ)⌉₊)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (fixedField (H ⌈(u : ℝ)⌉₊))
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (fixedField (H ⌈(u : ℝ)⌉₊))
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    (fixedField (H ⌈(u : ℝ)⌉₊))
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K)
    (fixedField (H ⌈(u : ℝ)⌉₊))
  have hHm : (fixedField (H ⌈(u : ℝ)⌉₊)).fixingSubgroup = H ⌈(u : ℝ)⌉₊ :=
    fixingSubgroup_fixedField_of_isOpen (hH.isOpen ⌈(u : ℝ)⌉₊)
  rw [← hH.herbrand_eq_towerHerbrand hHm (Nat.le_ceil _), coe_herbrand_pos_iff]

/-- The Herbrand function of an upper tower depends only on its degree: two upper towers of the
same degree `d`, over possibly different local fields, have the same Herbrand function. -/
theorem towerHerbrand_eq_towerHerbrand {K' : Type*} [Field K'] [ValuativeRel K']
    [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [PerfectField K']
    {H' : ℕ → Subgroup (Field.absoluteGaloisGroup K')} (hH : IsUpperTower K d H)
    (hH' : IsUpperTower K' d H') : hH.towerHerbrand = hH'.towerHerbrand := by
  funext u
  have hu : (u : ℝ) ≤ ⌈(u : ℝ)⌉₊ := Nat.le_ceil _
  have := finiteDimensional_fixedField_of_isOpen (hH.isOpen ⌈(u : ℝ)⌉₊)
  have := isGalois_fixedField_of_isOpen (hVn := hH.normal ⌈(u : ℝ)⌉₊) (hH.isOpen ⌈(u : ℝ)⌉₊)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (fixedField (H ⌈(u : ℝ)⌉₊))
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (fixedField (H ⌈(u : ℝ)⌉₊))
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    (fixedField (H ⌈(u : ℝ)⌉₊))
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K)
    (fixedField (H ⌈(u : ℝ)⌉₊))
  have hHm : (fixedField (H ⌈(u : ℝ)⌉₊)).fixingSubgroup = H ⌈(u : ℝ)⌉₊ :=
    fixingSubgroup_fixedField_of_isOpen (hH.isOpen ⌈(u : ℝ)⌉₊)
  have := finiteDimensional_fixedField_of_isOpen (hH'.isOpen ⌈(u : ℝ)⌉₊)
  have := isGalois_fixedField_of_isOpen (hVn := hH'.normal ⌈(u : ℝ)⌉₊) (hH'.isOpen ⌈(u : ℝ)⌉₊)
  let := finiteIntermediateFieldValuativeRel K' (AlgebraicClosure K') (fixedField (H' ⌈(u : ℝ)⌉₊))
  let := finiteIntermediateFieldTopology K' (AlgebraicClosure K') (fixedField (H' ⌈(u : ℝ)⌉₊))
  have := finiteIntermediateField_isNonarchimedeanLocalField K' (AlgebraicClosure K')
    (fixedField (H' ⌈(u : ℝ)⌉₊))
  have := finiteIntermediateField_valuativeExtension K' (AlgebraicClosure K')
    (fixedField (H' ⌈(u : ℝ)⌉₊))
  have hH'm : (fixedField (H' ⌈(u : ℝ)⌉₊)).fixingSubgroup = H' ⌈(u : ℝ)⌉₊ :=
    fixingSubgroup_fixedField_of_isOpen (hH'.isOpen ⌈(u : ℝ)⌉₊)
  rw [← hH.herbrand_eq_towerHerbrand hHm hu, ← hH'.herbrand_eq_towerHerbrand hH'm hu]
  exact hH.herbrand_eq_herbrand_of_le hH' hHm hH'm hu hu

end Tower

end MixedChar.IsUpperTower

end LocalFieldReconstruction
