module

public import Mathlib
public import TauCeti.FieldTheory.Kummer.Extension
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.Eisenstein.PowerBasis
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The ramified quadratic extensions `ℚ_[p](√(p u))`

For a prime `p` and a unit `u` of the integer ring of `ℚ_[p]`, the polynomial `X ^ 2 - p u` is
Eisenstein, and adjoining a root `√(p u)` to `ℚ_[p]` gives a totally ramified quadratic extension
`LocalFieldReconstruction.MixedChar.RamifiedQuadratic p u`, with uniformizer `√(p u)`, ramification
index `2` and residue field of `p` elements.

Every element of `RamifiedQuadratic p u` is `a + b √(p u)` for unique `a`, `b` in `ℚ_[p]`, and its
normalized valuation is read off `a` and `b` alone, with no reference to `u`: the two terms have
normalized valuations of different parities, so the valuation of the sum is the smaller one. So
the `ℚ_[p]`-linear isomorphism `a + b √(p u₀) ↦ a + b √(p u₁)` between two of these fields, for
two units `u₀`, `u₁`, preserves the normalized valuation, although the two fields need not be
isomorphic.

## Main definitions

* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic p u`: the local field `ℚ_[p](√(p u))`.
* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.sqrt`: its root `√(p u)`.
* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.coordEquiv`: the `ℚ_[p]`-linear
  isomorphism `(a, b) ↦ a + b √(p u)` from `ℚ_[p] × ℚ_[p]`.
* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.coordTransfer`: the `ℚ_[p]`-linear
  isomorphism `a + b √(p u₀) ↦ a + b √(p u₁)`.

## Main statements

* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.ramificationIndex_eq_two` and
  `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.natCard_residueField`: the extension is
  totally ramified of degree `2`, with residue field of `p` elements.
* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.normalizedValuationWithZero_coordEquiv`:
  the normalized valuation of `a + b √(p u)` depends on `a` and `b` alone.
* `LocalFieldReconstruction.MixedChar.RamifiedQuadratic.normalizedValuationWithZero_coordTransfer`:
  `coordTransfer` preserves the normalized valuation.
-/

@[expose] public section
noncomputable section

open Polynomial ValuativeRel IsLocalRing TauCeti
open scoped IntermediateField WithZero

namespace LocalFieldReconstruction.MixedChar

/-! ### Valuations of sums in a local field -/

section Valuation

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The normalized valuation of a nonzero `x` is its normalized valuation as a unit. -/
theorem normalizedValuationWithZero_eq_coe {x : K} (hx : x ≠ 0) :
    normalizedValuationWithZero K x = (normalizedValuation K (Units.mk0 x hx) : ℤᵐ⁰) := by
  rw [← normalizedValuationWithZero_coe, Units.val_mk0]

/-- The normalized valuation is a function of `valuation K`. -/
theorem normalizedValuationWithZero_eq_of_valuation_eq {x y : K}
    (h : valuation K x = valuation K y) :
    normalizedValuationWithZero K x = normalizedValuationWithZero K y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero, eq_comm, Valuation.zero_iff] at h
    rw [h]
  have hy : y ≠ 0 := fun hy ↦ hx ((Valuation.zero_iff _).1 (h.trans (by rw [hy, map_zero])))
  have h' := (toAdd_normalizedValuation_eq_iff_valuation_eq (Units.mk0 x hx)
    (Units.mk0 y hy)).2 (by simpa using h)
  rw [normalizedValuationWithZero_eq_coe hx, normalizedValuationWithZero_eq_coe hy,
    Multiplicative.toAdd.injective h']

/-- For nonzero `x`, `y`, a smaller normalized valuation is a larger value of `valuation K`. -/
theorem normalizedValuationWithZero_le_iff {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedValuationWithZero K x ≤ normalizedValuationWithZero K y ↔
      valuation K y ≤ valuation K x := by
  have h := toAdd_normalizedValuation_le_iff_valuation_le (Units.mk0 x hx) (Units.mk0 y hy)
  simp only [Units.val_mk0] at h
  rw [normalizedValuationWithZero_eq_coe hx, normalizedValuationWithZero_eq_coe hy,
    WithZero.coe_le_coe, ← h]
  exact Multiplicative.toAdd_le.symm

/-- The normalized valuation of a sum of two nonzero elements of different normalized valuations
is the smaller of the two. -/
theorem normalizedValuationWithZero_add_of_ne {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : normalizedValuationWithZero K x ≠ normalizedValuationWithZero K y) :
    normalizedValuationWithZero K (x + y) =
      min (normalizedValuationWithZero K x) (normalizedValuationWithZero K y) := by
  rcases lt_trichotomy (valuation K x) (valuation K y) with h | h | h
  · rw [normalizedValuationWithZero_eq_of_valuation_eq (Valuation.map_add_eq_of_lt_right _ h),
      min_eq_right ((normalizedValuationWithZero_le_iff hy hx).2 h.le)]
  · exact absurd (normalizedValuationWithZero_eq_of_valuation_eq h) hxy
  · rw [normalizedValuationWithZero_eq_of_valuation_eq (Valuation.map_add_eq_of_lt_left _ h),
      min_eq_left ((normalizedValuationWithZero_le_iff hx hy).2 h.le)]

/-- For a uniformizer `π`, `valuation K x ≤ valuation K π ^ n` exactly when `x = 0` or the
normalized valuation of `x` is at least `n`. -/
theorem valuation_le_pow_iff {π : 𝒪[K]} (hπ : Irreducible π) (n : ℕ) (x : K) :
    valuation K x ≤ valuation K (π : K) ^ n ↔
      x = 0 ∨ WithZero.exp (n : ℤ) ≤ normalizedValuationWithZero K x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have h := le_toAdd_normalizedValuation_iff_valuation_le_zpow
    (normalizedValuation_irreducible hπ) n (Units.mk0 x hx)
  simp only [Units.val_mk0, zpow_natCast] at h
  rw [← h, or_iff_right hx, normalizedValuationWithZero_eq_coe hx]
  simp only [WithZero.exp, WithZero.coe_le_coe]
  rfl

end Valuation

/-! ### The field -/

variable (p : ℕ) [Fact p.Prime] (u : 𝒪[ℚ_[p]]ˣ)

/-- The local field `ℚ_[p](√(p u))`, obtained by adjoining to `ℚ_[p]` a root of `X ^ 2 - p u`,
for a unit `u` of the integer ring of `ℚ_[p]`. -/
def RamifiedQuadratic : Type :=
  AdjoinRoot (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) : ℚ_[p][X])

namespace RamifiedQuadratic

/-- `p u` is a uniformizer of the integer ring of `ℚ_[p]`. -/
theorem irreducible_natCast_mul : Irreducible ((p : 𝒪[ℚ_[p]]) * u) :=
  (irreducible_mul_isUnit u.isUnit).2 (Padic.irreducible_natCast_self p)

instance : Fact (Irreducible (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) : ℚ_[p][X])) :=
  ⟨X_pow_sub_C_irreducible_of_irreducible (irreducible_natCast_mul p u) two_ne_zero⟩

instance : Field (RamifiedQuadratic p u) :=
  inferInstanceAs (Field (AdjoinRoot (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) : ℚ_[p][X])))

instance : Algebra ℚ_[p] (RamifiedQuadratic p u) :=
  inferInstanceAs
    (Algebra ℚ_[p] (AdjoinRoot (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) : ℚ_[p][X])))

theorem ne_zero_polynomial :
    (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) : ℚ_[p][X]) ≠ 0 :=
  (Fact.out : Irreducible (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) : ℚ_[p][X])).ne_zero

/-- The power basis `1, √(p u)` of `RamifiedQuadratic p u` over `ℚ_[p]`. -/
def powerBasis : PowerBasis ℚ_[p] (RamifiedQuadratic p u) :=
  AdjoinRoot.powerBasis (ne_zero_polynomial p u)

instance : FiniteDimensional ℚ_[p] (RamifiedQuadratic p u) := (powerBasis p u).finite

instance : CharZero (RamifiedQuadratic p u) :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] (RamifiedQuadratic p u)).injective

instance : ValuativeRel (RamifiedQuadratic p u) :=
  algebraicExtensionValuativeRel ℚ_[p] (RamifiedQuadratic p u)

instance : TopologicalSpace (RamifiedQuadratic p u) :=
  algebraicExtensionNormedFieldTopology ℚ_[p] (RamifiedQuadratic p u)

instance : ValuativeExtension ℚ_[p] (RamifiedQuadratic p u) :=
  algebraicExtension_valuativeExtension ℚ_[p] (RamifiedQuadratic p u)

instance : IsNonarchimedeanLocalField (RamifiedQuadratic p u) :=
  finiteExtension_isNonarchimedeanLocalField ℚ_[p] (RamifiedQuadratic p u)

/-- `RamifiedQuadratic p u` has characteristic zero. -/
theorem ringChar_eq_zero : ringChar (RamifiedQuadratic p u) = 0 :=
  ringChar.eq_zero

/-- The degree of `RamifiedQuadratic p u` over `ℚ_[p]` is two. -/
theorem finrank_eq_two : Module.finrank ℚ_[p] (RamifiedQuadratic p u) = 2 := by
  rw [(powerBasis p u).finrank, powerBasis, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

/-- The root `√(p u)` generating `RamifiedQuadratic p u`, the class of `X`. -/
def sqrt : RamifiedQuadratic p u :=
  AdjoinRoot.root (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) : ℚ_[p][X])

/-- The defining equation of `√(p u)`. -/
theorem sqrt_sq :
    sqrt p u ^ 2 = algebraMap ℚ_[p] (RamifiedQuadratic p u) (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) :=
  AdjoinRoot.root_X_pow_sub_C_pow 2 _

/-- `√(p u)` generates `RamifiedQuadratic p u` over `ℚ_[p]`. -/
theorem adjoin_sqrt_eq_top : ℚ_[p]⟮sqrt p u⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top _

theorem isIntegral_sqrt : IsIntegral 𝒪[ℚ_[p]] (sqrt p u) :=
  ⟨X ^ 2 - C ((p : 𝒪[ℚ_[p]]) * u), by monicity!, by
    simp [sqrt_sq, ← IsScalarTower.algebraMap_apply]⟩

/-- `√(p u)`, as an element of the ring of integers. -/
def integerSqrt : 𝒪[RamifiedQuadratic p u] :=
  ⟨sqrt p u, (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation ℚ_[p])) _).1 (isIntegral_sqrt p u)⟩

@[simp]
theorem coe_integerSqrt : (integerSqrt p u : RamifiedQuadratic p u) = sqrt p u := (rfl)

/-- `√(p u)` is a root of `X ^ 2 - p u` over the integer ring of `ℚ_[p]`. -/
theorem isRoot_integerSqrt :
    ((X ^ 2 - C ((p : 𝒪[ℚ_[p]]) * u) : 𝒪[ℚ_[p]][X]).map
      (algebraMap 𝒪[ℚ_[p]] 𝒪[RamifiedQuadratic p u])).IsRoot (integerSqrt p u) := by
  apply Subtype.ext
  simp only [map_mul, map_natCast, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_mul, Polynomial.map_natCast, map_C, eval_sub, eval_pow, eval_X, eval_mul,
    eval_natCast, eval_C, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, coe_integerSqrt,
    MulMemClass.coe_mul, SubringClass.coe_natCast, Valuation.HasExtension.val_algebraMap,
    ZeroMemClass.coe_zero, sqrt_sq]
  exact sub_self _

/-- `X ^ 2 - p u` is Eisenstein over the integer ring of `ℚ_[p]`. -/
theorem isEisensteinAt :
    (X ^ 2 - C ((p : 𝒪[ℚ_[p]]) * u) : 𝒪[ℚ_[p]][X]).IsEisensteinAt 𝓂[ℚ_[p]] :=
  isEisensteinAt_X_pow_sub_C_of_irreducible (irreducible_natCast_mul p u) (by decide)

/-- `√(p u)` is a uniformizer of `RamifiedQuadratic p u`. -/
theorem irreducible_integerSqrt : Irreducible (integerSqrt p u) :=
  irreducible_of_eisenstein_adjoin_eq_top _ (isEisensteinAt p u) _ (isRoot_integerSqrt p u)
    (adjoin_sqrt_eq_top p u)

/-- The ramification index of `RamifiedQuadratic p u` over `ℚ_[p]` is two. -/
@[simp]
theorem ramificationIndex_eq_two : ramificationIndex ℚ_[p] (RamifiedQuadratic p u) = 2 :=
  (ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top
    _ (isEisensteinAt p u) _ (isRoot_integerSqrt p u) (adjoin_sqrt_eq_top p u)).trans
    (natDegree_X_pow_sub_C _)

/-- The residue degree of `RamifiedQuadratic p u` over `ℚ_[p]` is one. -/
@[simp]
theorem inertiaDegree_eq_one : inertiaDegree ℚ_[p] (RamifiedQuadratic p u) = 1 :=
  inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top _ (isEisensteinAt p u) _
    (isRoot_integerSqrt p u) (adjoin_sqrt_eq_top p u)

/-- The residue field of `RamifiedQuadratic p u` has `p` elements. -/
theorem natCard_residueField : Nat.card 𝓀[RamifiedQuadratic p u] = p := by
  rw [TauCeti.natCard_residueField (K := ℚ_[p]), inertiaDegree_eq_one,
    Padic.natCard_residueField, pow_one]

/-- The absolute ramification index of `RamifiedQuadratic p u` is two. -/
theorem absoluteRamificationIndex_eq_two :
    absoluteRamificationIndex (RamifiedQuadratic p u) p = 2 := by
  rw [absoluteRamificationIndex_tower ℚ_[p] p (RamifiedQuadratic p u), ramificationIndex_eq_two,
    absoluteRamificationIndex_padic, mul_one]

/-! ### Coordinates and the normalized valuation -/

/-- The normalized valuation of `√(p u)` is one. -/
theorem normalizedValuationWithZero_sqrt :
    normalizedValuationWithZero (RamifiedQuadratic p u) (sqrt p u) = WithZero.exp 1 := by
  have h := congrArg (fun z : Multiplicative ℤ ↦ (z : ℤᵐ⁰))
    (normalizedValuation_irreducible (irreducible_integerSqrt p u))
  simp only [← normalizedValuationWithZero_coe, Units.val_mk0, coe_integerSqrt] at h
  exact h

/-- `√(p u)` is nonzero. -/
theorem sqrt_ne_zero : sqrt p u ≠ 0 :=
  fun h ↦ (irreducible_integerSqrt p u).ne_zero (Subtype.ext h)

/-- The normalized valuation of an element of `ℚ_[p]` doubles in `RamifiedQuadratic p u`. -/
theorem normalizedValuationWithZero_algebraMap (a : ℚ_[p]) :
    normalizedValuationWithZero (RamifiedQuadratic p u) (algebraMap ℚ_[p] _ a) =
      normalizedValuationWithZero ℚ_[p] a ^ 2 := by
  rw [TauCeti.normalizedValuationWithZero_algebraMap, ramificationIndex_eq_two]

/-- The `ℚ_[p]`-linear map `(a, b) ↦ a + b √(p u)`. -/
def coordHom : ℚ_[p] × ℚ_[p] →ₗ[ℚ_[p]] RamifiedQuadratic p u :=
  (Algebra.linearMap ℚ_[p] (RamifiedQuadratic p u)).coprod
    (LinearMap.toSpanSingleton ℚ_[p] (RamifiedQuadratic p u) (sqrt p u))

@[simp]
theorem coordHom_apply (x : ℚ_[p] × ℚ_[p]) :
    coordHom p u x = algebraMap ℚ_[p] _ x.1 + algebraMap ℚ_[p] _ x.2 * sqrt p u := by
  simp [coordHom, Algebra.smul_def]

/-- `p u` is not a square in `ℚ_[p]`. -/
theorem not_isSquare : ¬ IsSquare (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) := by
  rintro ⟨r, hr⟩
  have hirr := (Fact.out : Irreducible (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) :
    ℚ_[p][X]))
  have hroot : (X ^ 2 - C (algebraMap 𝒪[ℚ_[p]] ℚ_[p] (p * u)) : ℚ_[p][X]).IsRoot r := by
    simp [hr, sq]
  have := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
  rw [degree_X_pow_sub_C (by norm_num)] at this
  norm_num at this

theorem coordHom_injective : Function.Injective (coordHom p u) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, b⟩ h
  rw [coordHom_apply] at h
  by_cases hb : b = 0
  · subst hb
    simpa using h
  · refine absurd ⟨-a / b, ?_⟩ (not_isSquare p u)
    apply (algebraMap ℚ_[p] (RamifiedQuadratic p u)).injective
    have hs : sqrt p u = algebraMap ℚ_[p] _ (-a / b) := by
      have hb' : algebraMap ℚ_[p] (RamifiedQuadratic p u) b ≠ 0 := by simpa using hb
      rw [map_div₀, map_neg]
      field_simp
      linear_combination h
    rw [← sqrt_sq, hs, map_mul, sq]

/-- The `ℚ_[p]`-linear isomorphism `(a, b) ↦ a + b √(p u)` from `ℚ_[p] × ℚ_[p]` onto
`RamifiedQuadratic p u`. -/
def coordEquiv : (ℚ_[p] × ℚ_[p]) ≃ₗ[ℚ_[p]] RamifiedQuadratic p u :=
  LinearEquiv.ofBijective (coordHom p u)
    ⟨coordHom_injective p u, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_eq_two, Module.finrank_prod, Module.finrank_self])).1
        (coordHom_injective p u)⟩

@[simp]
theorem coordEquiv_apply (x : ℚ_[p] × ℚ_[p]) : coordEquiv p u x = coordHom p u x := (rfl)

open scoped Classical in
variable {p} in
/-- The normalized valuation of `a + b √(p u)` for `x = (a, b)`, which does not depend on `u`:
`2 v(a)` if `b = 0`, `2 v(b) + 1` if `a = 0`, and the smaller of the two otherwise. -/
def coordValuation (x : ℚ_[p] × ℚ_[p]) : ℤᵐ⁰ :=
  if x.1 = 0 then normalizedValuationWithZero ℚ_[p] x.2 ^ 2 * WithZero.exp 1
  else if x.2 = 0 then normalizedValuationWithZero ℚ_[p] x.1 ^ 2
  else min (normalizedValuationWithZero ℚ_[p] x.1 ^ 2)
    (normalizedValuationWithZero ℚ_[p] x.2 ^ 2 * WithZero.exp 1)

/-- The normalized valuation of `a + b √(p u)` is `coordValuation (a, b)`. -/
theorem normalizedValuationWithZero_coordEquiv (x : ℚ_[p] × ℚ_[p]) :
    normalizedValuationWithZero (RamifiedQuadratic p u) (coordEquiv p u x) = coordValuation x := by
  obtain ⟨a, b⟩ := x
  have hb : normalizedValuationWithZero (RamifiedQuadratic p u)
      (algebraMap ℚ_[p] _ b * sqrt p u) =
        normalizedValuationWithZero ℚ_[p] b ^ 2 * WithZero.exp 1 := by
    rw [map_mul, normalizedValuationWithZero_algebraMap, normalizedValuationWithZero_sqrt]
  rw [coordEquiv_apply, coordHom_apply, coordValuation]
  by_cases ha : a = 0
  · simp [ha, hb]
  by_cases hb0 : b = 0
  · simp [hb0, ha]
  simp only [ha, hb0, ite_false]
  rw [normalizedValuationWithZero_add_of_ne (by simpa using ha)
    (mul_ne_zero (by simpa using hb0) (sqrt_ne_zero p u)),
    normalizedValuationWithZero_algebraMap, hb]
  -- the two normalized valuations have different parities
  intro h
  rw [normalizedValuationWithZero_algebraMap, hb, normalizedValuationWithZero_eq_coe ha,
    normalizedValuationWithZero_eq_coe hb0] at h
  have := congrArg WithZero.log h
  simp at this
  omega

end RamifiedQuadratic

/-! ### Two of these fields -/

namespace RamifiedQuadratic

variable {p} (u₀ u₁ : 𝒪[ℚ_[p]]ˣ)

/-- The `ℚ_[p]`-linear isomorphism `a + b √(p u₀) ↦ a + b √(p u₁)`. -/
def coordTransfer : RamifiedQuadratic p u₀ ≃ₗ[ℚ_[p]] RamifiedQuadratic p u₁ :=
  (coordEquiv p u₀).symm.trans (coordEquiv p u₁)

/-- `coordTransfer` preserves the normalized valuation. -/
theorem normalizedValuationWithZero_coordTransfer (x : RamifiedQuadratic p u₀) :
    normalizedValuationWithZero (RamifiedQuadratic p u₁) (coordTransfer u₀ u₁ x) =
      normalizedValuationWithZero (RamifiedQuadratic p u₀) x := by
  obtain ⟨y, rfl⟩ := (coordEquiv p u₀).surjective x
  rw [coordTransfer, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    normalizedValuationWithZero_coordEquiv, normalizedValuationWithZero_coordEquiv]

end RamifiedQuadratic

end LocalFieldReconstruction.MixedChar
