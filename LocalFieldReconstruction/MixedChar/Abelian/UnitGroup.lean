module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.DeepUnits.Basic
public import TauCeti.NumberTheory.LocalField.ExpLog
public import TauCeti.NumberTheory.LocalField.IntegerRing.Quotient
public import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import LocalFieldReconstruction.MixedChar.Abelian.RamifiedQuadratic

/-!
# Isomorphisms of unit groups respecting the unit filtration

Let `K₀`, `K₁` be nonarchimedean local fields with uniformizers. Through the splittings
`Kˣ ≃* Multiplicative ℤ × 𝓀[K]ˣ × U(K,1)` (`TauCeti.unitsEquivProd`, then
`TauCeti.integerUnitsEquivProd`), an isomorphism `κ` of the unit groups of the residue fields and an
isomorphism `θ` of the principal units give an isomorphism `K₀ˣ ≃* K₁ˣ`,
`LocalFieldReconstruction.MixedChar.unitsCongr`. It carries `U(K₀,n)` onto `U(K₁,n)` for every
`n` as soon as `θ` preserves the normalized valuation of `x - 1`.

For the ramified quadratic extensions `ℚ_[p](√(p u₀))` and `ℚ_[p](√(p u₁))` with `3 < p`, the
logarithm identifies the principal units with the maximal ideal (`TauCeti.deepUnitExpLogEquiv`,
since the absolute ramification index `2` is less than `p - 1`), and the coordinate isometry
`LocalFieldReconstruction.MixedChar.RamifiedQuadratic.coordTransfer` identifies the two maximal
ideals. So the principal units, and then the unit groups, of the two fields are isomorphic with
their filtrations, although the fields need not be.

## Main definitions

* `LocalFieldReconstruction.MixedChar.unitsCongr`: the isomorphism `K₀ˣ ≃* K₁ˣ` built from `κ`
  and `θ`.
* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.unitsTransfer`: such an isomorphism
  between the unit groups of `ℚ_[p](√(p u₀))` and `ℚ_[p](√(p u₁))`.

## Main statements

* `LocalFieldReconstruction.MixedChar.map_unitsCongr_unitFiltration`: `unitsCongr` carries the
  unit filtration onto the unit filtration.
* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.map_unitsTransfer_unitFiltration`: so does
  `unitsTransfer`.
-/

@[expose] public section
noncomputable section

open ValuativeRel IsLocalRing TauCeti
open scoped WithZero

namespace LocalFieldReconstruction.MixedChar

/-! ### The coordinates of `Kˣ` -/

section Coordinates

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π : 𝒪[K]}

/-- The coordinates `Kˣ ≃* Multiplicative ℤ × 𝓀[K]ˣ × U(K,1)` attached to a uniformizer `π`:
the normalized valuation, the reduction of the unit part, and the principal unit part. -/
def unitsCoord (hπ : Irreducible π) : Kˣ ≃* Multiplicative ℤ × 𝓀[K]ˣ × unitFiltration K 1 :=
  (unitsEquivProd hπ).trans ((MulEquiv.refl _).prodCongr integerUnitsEquivProd)

/-- The first coordinate is the normalized valuation. -/
theorem fst_unitsCoord (hπ : Irreducible π) (x : Kˣ) :
    (unitsCoord hπ x).1 = normalizedValuation K x :=
  fst_unitsEquivProd hπ x

theorem unitsCoord_symm_apply (hπ : Irreducible π) (a : Multiplicative ℤ) (b : 𝓀[K]ˣ)
    (y : unitFiltration K 1) :
    (unitsCoord hπ).symm (a, b, y) =
      (unitsEquivProd hπ).symm (a, integerUnitsEquivProd.symm (b, y)) :=
  (rfl)

/-- The element of coordinates `(1, 1, y)` is `y`. -/
theorem unitsCoord_symm_one_one (hπ : Irreducible π) (y : unitFiltration K 1) :
    (unitsCoord hπ).symm (1, 1, y) = y := by
  rw [unitsCoord_symm_apply, integerUnitsEquivProd_symm_apply, integerUnitsProdHom_apply, map_one,
    one_mul, unitsEquivProd_symm_apply, unitsProdHom_apply, toAdd_one, zpow_zero, one_mul]
  exact unitsMap_subtype_unitFiltrationToIntegerUnits 1 y

/-- A principal unit `x` has coordinates `(1, 1, x)`. -/
theorem unitsCoord_of_mem (hπ : Irreducible π) {x : Kˣ} (hx : x ∈ unitFiltration K 1) :
    unitsCoord hπ x = (1, 1, ⟨x, hx⟩) :=
  (MulEquiv.eq_symm_apply _).1 (unitsCoord_symm_one_one hπ ⟨x, hx⟩).symm

/-- For `n ≠ 0`, a unit `x` lies in `U(K,n)` exactly when `x - 1` is zero or has normalized
valuation at least `n`. -/
theorem mem_unitFiltration_iff_normalizedValuationWithZero {n : ℕ} (hn : n ≠ 0) (x : Kˣ) :
    x ∈ unitFiltration K n ↔
      normalizedValuationWithZero K ((x : K) - 1) = 0 ∨
        WithZero.exp (n : ℤ) ≤ normalizedValuationWithZero K ((x : K) - 1) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [mem_unitFiltration_iff_valuation_sub_one_le hn hπ, valuation_le_pow_iff hπ,
    normalizedValuationWithZero_eq_zero_iff]

end Coordinates

/-! ### Isomorphisms of unit groups -/

section UnitsCongr

variable {K₀ K₁ : Type*}
  [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
  [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]
  {π₀ : 𝒪[K₀]} {π₁ : 𝒪[K₁]}

/-- The isomorphism `K₀ˣ ≃* K₁ˣ` that keeps the normalized valuation and acts on the other two
coordinates of `LocalFieldReconstruction.MixedChar.unitsCoord` by `κ` and `θ`. -/
def unitsCongr (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible π₁) (κ : 𝓀[K₀]ˣ ≃* 𝓀[K₁]ˣ)
    (θ : unitFiltration K₀ 1 ≃* unitFiltration K₁ 1) : K₀ˣ ≃* K₁ˣ :=
  ((unitsCoord hπ₀).trans ((MulEquiv.refl _).prodCongr (κ.prodCongr θ))).trans
    (unitsCoord hπ₁).symm

theorem unitsCoord_unitsCongr (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible π₁)
    (κ : 𝓀[K₀]ˣ ≃* 𝓀[K₁]ˣ) (θ : unitFiltration K₀ 1 ≃* unitFiltration K₁ 1) (x : K₀ˣ) :
    unitsCoord hπ₁ (unitsCongr hπ₀ hπ₁ κ θ x) =
      ((unitsCoord hπ₀ x).1, κ (unitsCoord hπ₀ x).2.1, θ (unitsCoord hπ₀ x).2.2) := by
  rw [unitsCongr, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

/-- The inverse of `unitsCongr hπ₀ hπ₁ κ θ` is `unitsCongr hπ₁ hπ₀ κ.symm θ.symm`. -/
theorem unitsCongr_symm (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible π₁)
    (κ : 𝓀[K₀]ˣ ≃* 𝓀[K₁]ˣ) (θ : unitFiltration K₀ 1 ≃* unitFiltration K₁ 1) :
    (unitsCongr hπ₀ hπ₁ κ θ).symm = unitsCongr hπ₁ hπ₀ κ.symm θ.symm := by
  refine MulEquiv.ext fun x ↦ ?_
  rw [MulEquiv.symm_apply_eq]
  apply (unitsCoord hπ₁).injective
  rw [unitsCoord_unitsCongr, unitsCoord_unitsCongr]
  simp

/-- `unitsCongr` preserves the normalized valuation. -/
theorem normalizedValuation_unitsCongr (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible π₁)
    (κ : 𝓀[K₀]ˣ ≃* 𝓀[K₁]ˣ) (θ : unitFiltration K₀ 1 ≃* unitFiltration K₁ 1) (x : K₀ˣ) :
    normalizedValuation K₁ (unitsCongr hπ₀ hπ₁ κ θ x) = normalizedValuation K₀ x := by
  rw [← fst_unitsCoord hπ₁, unitsCoord_unitsCongr, fst_unitsCoord]

/-- On a principal unit, `unitsCongr hπ₀ hπ₁ κ θ` is `θ`. -/
theorem unitsCongr_of_mem (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible π₁)
    (κ : 𝓀[K₀]ˣ ≃* 𝓀[K₁]ˣ) (θ : unitFiltration K₀ 1 ≃* unitFiltration K₁ 1) {x : K₀ˣ}
    (hx : x ∈ unitFiltration K₀ 1) :
    unitsCongr hπ₀ hπ₁ κ θ x = θ ⟨x, hx⟩ := by
  apply (unitsCoord hπ₁).injective
  rw [unitsCoord_unitsCongr, unitsCoord_of_mem hπ₀ hx, unitsCoord_of_mem hπ₁ (θ ⟨x, hx⟩).prop]
  simp

/-- If `θ` preserves the normalized valuation of `y - 1`, then `unitsCongr hπ₀ hπ₁ κ θ` carries
`U(K₀,n)` into `U(K₁,n)`. -/
theorem unitsCongr_mem_unitFiltration (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible π₁)
    (κ : 𝓀[K₀]ˣ ≃* 𝓀[K₁]ˣ) (θ : unitFiltration K₀ 1 ≃* unitFiltration K₁ 1)
    (hθ : ∀ y : unitFiltration K₀ 1, normalizedValuationWithZero K₁ (((θ y : K₁ˣ) : K₁) - 1) =
      normalizedValuationWithZero K₀ (((y : K₀ˣ) : K₀) - 1))
    (n : ℕ) {x : K₀ˣ} (hx : x ∈ unitFiltration K₀ n) :
    unitsCongr hπ₀ hπ₁ κ θ x ∈ unitFiltration K₁ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [← ker_normalizedValuation, MonoidHom.mem_ker, normalizedValuation_unitsCongr,
      ← MonoidHom.mem_ker, ker_normalizedValuation]
    exact hx
  have hx1 : x ∈ unitFiltration K₀ 1 := unitFiltration_antitone hn hx
  rw [unitsCongr_of_mem hπ₀ hπ₁ κ θ hx1, mem_unitFiltration_iff_normalizedValuationWithZero
    hn.ne', hθ]
  exact (mem_unitFiltration_iff_normalizedValuationWithZero hn.ne' x).1 hx

/-- If `θ` preserves the normalized valuation of `y - 1`, then `unitsCongr hπ₀ hπ₁ κ θ` carries
`U(K₀,n)` onto `U(K₁,n)`. -/
theorem map_unitsCongr_unitFiltration (hπ₀ : Irreducible π₀) (hπ₁ : Irreducible π₁)
    (κ : 𝓀[K₀]ˣ ≃* 𝓀[K₁]ˣ) (θ : unitFiltration K₀ 1 ≃* unitFiltration K₁ 1)
    (hθ : ∀ y : unitFiltration K₀ 1, normalizedValuationWithZero K₁ (((θ y : K₁ˣ) : K₁) - 1) =
      normalizedValuationWithZero K₀ (((y : K₀ˣ) : K₀) - 1))
    (n : ℕ) :
    (unitFiltration K₀ n).map (unitsCongr hπ₀ hπ₁ κ θ : K₀ˣ →* K₁ˣ) = unitFiltration K₁ n := by
  have hθs : ∀ y : unitFiltration K₁ 1,
      normalizedValuationWithZero K₀ (((θ.symm y : K₀ˣ) : K₀) - 1) =
        normalizedValuationWithZero K₁ (((y : K₁ˣ) : K₁) - 1) := fun y ↦ by
    rw [← hθ, MulEquiv.apply_symm_apply]
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun x hx ↦
    unitsCongr_mem_unitFiltration hπ₀ hπ₁ κ θ hθ n hx) fun y hy ↦ ?_
  refine ⟨(unitsCongr hπ₀ hπ₁ κ θ).symm y, ?_, MulEquiv.apply_symm_apply _ y⟩
  rw [unitsCongr_symm]
  exact unitsCongr_mem_unitFiltration hπ₁ hπ₀ κ.symm θ.symm hθs n hy

end UnitsCongr

/-! ### The unit groups of two ramified quadratic extensions -/

namespace RamifiedQuadratic

variable {p : ℕ} [Fact p.Prime] (u₀ u₁ : 𝒪[ℚ_[p]]ˣ)

/-- The normalized valuation of an element of `RamifiedQuadratic p u` is at least `n` or the
element is zero exactly when its valuation is at most that of `√(p u) ^ n`. -/
theorem valuation_le_sqrt_pow_iff (u : 𝒪[ℚ_[p]]ˣ) (n : ℕ) (x : RamifiedQuadratic p u) :
    valuation _ x ≤ valuation _ (sqrt p u) ^ n ↔
      x = 0 ∨ WithZero.exp (n : ℤ) ≤ normalizedValuationWithZero _ x :=
  valuation_le_pow_iff (irreducible_integerSqrt p u) n x

/-- `coordTransfer` preserves the bound `valuation x ≤ valuation (√(p u) ^ n)`. -/
theorem valuation_coordTransfer_le_iff (n : ℕ) (x : RamifiedQuadratic p u₀) :
    valuation _ (coordTransfer u₀ u₁ x) ≤ valuation _ (sqrt p u₁) ^ n ↔
      valuation _ x ≤ valuation _ (sqrt p u₀) ^ n := by
  rw [valuation_le_sqrt_pow_iff, valuation_le_sqrt_pow_iff,
    normalizedValuationWithZero_coordTransfer, (coordTransfer u₀ u₁).map_eq_zero_iff]

theorem coordTransfer_mem_integer {x : RamifiedQuadratic p u₀}
    (hx : x ∈ 𝒪[RamifiedQuadratic p u₀]) :
    coordTransfer u₀ u₁ x ∈ 𝒪[RamifiedQuadratic p u₁] := by
  have h := (valuation_coordTransfer_le_iff u₀ u₁ 0 x).2
    (by rwa [pow_zero, ← Valuation.mem_integer_iff])
  rwa [pow_zero, ← Valuation.mem_integer_iff] at h

theorem coordTransfer_mem_maximalIdeal_pow (n : ℕ) (x : 𝒪[RamifiedQuadratic p u₀])
    (hx : x ∈ 𝓂[RamifiedQuadratic p u₀] ^ n) :
    (⟨coordTransfer u₀ u₁ x, coordTransfer_mem_integer u₀ u₁ x.prop⟩ :
      𝒪[RamifiedQuadratic p u₁]) ∈ 𝓂[RamifiedQuadratic p u₁] ^ n := by
  rw [mem_maximalIdeal_pow_iff_valuation_le (irreducible_integerSqrt p u₁)]
  rw [mem_maximalIdeal_pow_iff_valuation_le (irreducible_integerSqrt p u₀)] at hx
  exact (valuation_coordTransfer_le_iff u₀ u₁ n x).2 hx

theorem coordTransfer_coordTransfer (x : RamifiedQuadratic p u₀) :
    coordTransfer u₁ u₀ (coordTransfer u₀ u₁ x) = x := by
  simp only [coordTransfer, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

/-- `coordTransfer` as an isomorphism of the `n`-th powers of the maximal ideals. -/
def maximalIdealPowTransfer (n : ℕ) :
    (𝓂[RamifiedQuadratic p u₀] ^ n : Ideal 𝒪[RamifiedQuadratic p u₀]) ≃+
      (𝓂[RamifiedQuadratic p u₁] ^ n : Ideal 𝒪[RamifiedQuadratic p u₁]) where
  toFun x := ⟨_, coordTransfer_mem_maximalIdeal_pow u₀ u₁ n x x.prop⟩
  invFun y := ⟨_, coordTransfer_mem_maximalIdeal_pow u₁ u₀ n y y.prop⟩
  left_inv x := by
    ext
    exact coordTransfer_coordTransfer u₀ u₁ _
  right_inv y := by
    ext
    exact coordTransfer_coordTransfer u₁ u₀ _
  map_add' x y := by
    ext
    exact map_add (coordTransfer u₀ u₁) _ _

@[simp]
theorem coe_maximalIdealPowTransfer (n : ℕ)
    (x : (𝓂[RamifiedQuadratic p u₀] ^ n : Ideal 𝒪[RamifiedQuadratic p u₀])) :
    (((maximalIdealPowTransfer u₀ u₁ n x : 𝒪[RamifiedQuadratic p u₁]) :
      RamifiedQuadratic p u₁)) =
      coordTransfer u₀ u₁ ((x : 𝒪[RamifiedQuadratic p u₀]) : RamifiedQuadratic p u₀) :=
  (rfl)

variable {u₀ u₁} in
/-- For `3 < p`, the absolute ramification index `2` of `RamifiedQuadratic p u` is below
`p - 1`, the range of the deep-unit logarithm on the principal units. -/
theorem absoluteRamificationIndex_lt (hp : 3 < p) (u : 𝒪[ℚ_[p]]ˣ) :
    absoluteRamificationIndex (RamifiedQuadratic p u) p < (p - 1) * 1 := by
  rw [absoluteRamificationIndex_eq_two]
  omega

/-- For `3 < p`, the isomorphism of principal units `exp ∘ coordTransfer ∘ log`. -/
def principalUnitsTransfer (hp : 3 < p) :
    unitFiltration (RamifiedQuadratic p u₀) 1 ≃* unitFiltration (RamifiedQuadratic p u₁) 1 :=
  ((deepUnitExpLogEquiv _ (absoluteRamificationIndex_lt hp u₀)).toMulEquiv.trans
    (maximalIdealPowTransfer u₀ u₁ 1).toMultiplicative).trans
      (deepUnitExpLogEquiv _ (absoluteRamificationIndex_lt hp u₁)).toMulEquiv.symm

/-- `principalUnitsTransfer` preserves the normalized valuation of `y - 1`. -/
theorem normalizedValuationWithZero_principalUnitsTransfer_sub_one (hp : 3 < p)
    (y : unitFiltration (RamifiedQuadratic p u₀) 1) :
    normalizedValuationWithZero _
        (((principalUnitsTransfer u₀ u₁ hp y : (RamifiedQuadratic p u₁)ˣ) :
          RamifiedQuadratic p u₁) - 1) =
      normalizedValuationWithZero _
        (((y : (RamifiedQuadratic p u₀)ˣ) : RamifiedQuadratic p u₀) - 1) := by
  set h₀ := absoluteRamificationIndex_lt hp u₀
  set h₁ := absoluteRamificationIndex_lt hp u₁
  set z := (deepUnitExpLogEquiv _ h₀ y).toAdd
  have hy := coe_deepUnitExpLogEquiv_symm_apply h₀ (.ofAdd z)
  have hθ := coe_deepUnitExpLogEquiv_symm_apply h₁ (.ofAdd (maximalIdealPowTransfer u₀ u₁ 1 z))
  rw [show (deepUnitExpLogEquiv _ h₀).symm (.ofAdd z) = y by simp [z]] at hy
  rw [toAdd_ofAdd] at hy hθ
  have e₁ := valuation_exp_sub_one h₁ (maximalIdealPowTransfer u₀ u₁ 1 z)
  have e₀ := valuation_exp_sub_one h₀ z
  change normalizedValuationWithZero _ ((((deepUnitExpLogEquiv _ h₁).symm
    (.ofAdd (maximalIdealPowTransfer u₀ u₁ 1 z)) : (RamifiedQuadratic p u₁)ˣ) :
      RamifiedQuadratic p u₁) - 1) = _
  rw [hθ, hy, normalizedValuationWithZero_eq_of_valuation_eq e₁,
    normalizedValuationWithZero_eq_of_valuation_eq e₀, coe_maximalIdealPowTransfer,
    normalizedValuationWithZero_coordTransfer]

/-- An isomorphism of the unit groups of the residue fields, both of `p` elements. -/
def residueUnitsEquiv : 𝓀[RamifiedQuadratic p u₀]ˣ ≃* 𝓀[RamifiedQuadratic p u₁]ˣ :=
  letI := Fintype.ofFinite 𝓀[RamifiedQuadratic p u₀]
  letI := Fintype.ofFinite 𝓀[RamifiedQuadratic p u₁]
  Units.mapEquiv (FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_residueField,
      natCard_residueField])).toMulEquiv

/-- For `3 < p`, an isomorphism of the unit groups of `ℚ_[p](√(p u₀))` and `ℚ_[p](√(p u₁))` that
carries `U(K₀,n)` onto `U(K₁,n)` for every `n`
(`LocalFieldReconstruction.MixedChar.RamifiedQuadratic.map_unitsTransfer_unitFiltration`). -/
def unitsTransfer (hp : 3 < p) : (RamifiedQuadratic p u₀)ˣ ≃* (RamifiedQuadratic p u₁)ˣ :=
  unitsCongr (irreducible_integerSqrt p u₀) (irreducible_integerSqrt p u₁)
    (residueUnitsEquiv u₀ u₁) (principalUnitsTransfer u₀ u₁ hp)

/-- `unitsTransfer` carries `U(K₀,n)` onto `U(K₁,n)` for every `n`. -/
theorem map_unitsTransfer_unitFiltration (hp : 3 < p) (n : ℕ) :
    (unitFiltration (RamifiedQuadratic p u₀) n).map
        (unitsTransfer u₀ u₁ hp : (RamifiedQuadratic p u₀)ˣ →* (RamifiedQuadratic p u₁)ˣ) =
      unitFiltration (RamifiedQuadratic p u₁) n :=
  map_unitsCongr_unitFiltration _ _ _ _
    (normalizedValuationWithZero_principalUnitsTransfer_sub_one u₀ u₁ hp) n

end RamifiedQuadratic

end LocalFieldReconstruction.MixedChar
