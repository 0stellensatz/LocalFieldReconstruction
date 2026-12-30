module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient
public import TauCeti.NumberTheory.LocalField.Norm.Approximation
public import LocalFieldReconstruction.MixedChar.Tower.Compositum

/-!
# A layer of the composita of an upper tower

Let `H` be an upper tower of degree `d` of a nonarchimedean local field `K`
(`LocalFieldReconstruction.MixedChar.IsUpperTower K d H`), `U` a subgroup of
`Field.absoluteGaloisGroup K` containing the upper ramification groups past `b`
(`LocalFieldReconstruction.MixedChar.exists_localAbsoluteUpperRamificationGroup_le` provides one
for `U` open), and `n ≥ b`. This file studies the layer `M'` over `M` of the composita, where `M`
and `M'` are finite Galois extensions of `K` in `AlgebraicClosure K` with fixing subgroups
`U ⊓ H n` and `U ⊓ H (n + 1)` (the fixed fields of these subgroups, for `U` open and normal, by
`LocalFieldReconstruction.MixedChar.fixingSubgroup_fixedField_of_isOpen`), each with a structure
of local field compatible with that of `K`, and with an algebra structure of `M'` over `M`
compatible with their inclusions in `AlgebraicClosure K`.

The upper ramification groups of `M` over `K` past `n` are trivial, and the image in `M' ≃ₐ[K] M'`
of the upper ramification group of `K` at `n + 1` is the whole group of `M'` over `M`. By Herbrand's
subgroup law (`TauCeti.LocalFieldsRamification.comap_restrictScalarsHom_upperRamificationGroup`),
the upper ramification group of `M'` over `M` at `psiNat K M (n + 1)` is then everything, where
`psiNat K M` is the inverse Herbrand function of `M` over `K` at natural numbers; and
`psiNat K M (n + 1) = psiNat K M n + ramificationIndex K M`, since past `n` the upper filtration of
`M` over `K` is trivial. Three estimates follow, which are what the norm ring of the tower uses:

* (E1) every automorphism of `M'` over `M` moves an integer `y` of `M'` by an element whose
  `d`-th power has valuation smaller than that of a uniformizer `π` of `K`: it lies in the lower
  ramification group of index `e`, and `π` has valuation `e * d` in `M'`;
* (E2) every integer of `M` is a norm from `M'` modulo `π`
  (`TauCeti.exists_norm_sub_mem_maximalIdeal_pow_of_upperRamificationGroup_eq_top`);
* (E3) `M'` has degree `d` over `M` and is totally ramified over it.

## Main statements

* `LocalFieldReconstruction.MixedChar.IsUpperTower.upperRamificationGroup_eq_bot_of_lt`: the upper
  ramification groups of `M` over `K` past `n` are trivial.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.psiNat_succ_eq_add_ramificationIndex`:
  `psiNat K M (n + 1) = psiNat K M n + ramificationIndex K M`.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.lowerRamificationGroup_ramificationIndex_eq_top`:
  the lower ramification group of `M'` over `M` of index `ramificationIndex K M` is everything.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.valuation_sub_pow_lt`: (E1).
* `LocalFieldReconstruction.MixedChar.IsUpperTower.exists_norm_sub_mem_maximalIdeal_pow`,
  `LocalFieldReconstruction.MixedChar.IsUpperTower.exists_valuation_norm_sub_le`: (E2).
* `LocalFieldReconstruction.MixedChar.IsUpperTower.finrank_layer`,
  `LocalFieldReconstruction.MixedChar.IsUpperTower.ramificationIndex_layer`: (E3).

## Implementation notes

* The fields `M` and `M'` are any intermediate fields with the given fixing subgroups, with their
  structures of local fields as instance arguments; by the uniqueness of the extended valuation
  (`TauCeti.algebraicExtensionValuativeRel_eq`) any compatible structure is Tau Ceti's
  (`TauCeti.finiteIntermediateFieldValuativeRel`). The algebra `M'` over `M` is an instance
  argument too, pinned down by `IsScalarTower M M' (AlgebraicClosure K)`; the algebra of
  `IntermediateField.inclusion` satisfies it by `rfl`.
* The degree of the layer is computed from indices of fixing subgroups
  (`IntermediateField.finrank_eq_fixingSubgroup_index`), which needs `AlgebraicClosure K` Galois
  over `K`; (E1) and (E3) therefore assume `PerfectField K`, which holds in characteristic `0`.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open TauCeti TauCeti.LocalFieldsRamification IntermediateField ValuativeRel

section FixedField

variable {K : Type*} [Field K] [PerfectField K] {V : Subgroup (Field.absoluteGaloisGroup K)}

/-- An open subgroup of the absolute Galois group of a perfect field is the fixing subgroup of its
fixed field. -/
theorem fixingSubgroup_fixedField_of_isOpen
    (hV : IsOpen (V : Set (Field.absoluteGaloisGroup K))) :
    (fixedField V).fixingSubgroup = V :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen hV⟩

/-- The fixed field of an open subgroup of the absolute Galois group of a perfect field is finite
over it. -/
theorem finiteDimensional_fixedField_of_isOpen
    (hV : IsOpen (V : Set (Field.absoluteGaloisGroup K))) :
    FiniteDimensional K (fixedField V) :=
  (InfiniteGalois.isOpen_iff_finite _).1 ((fixingSubgroup_fixedField_of_isOpen hV).symm ▸ hV)

/-- The fixed field of an open normal subgroup of the absolute Galois group of a perfect field is
Galois over it. -/
theorem isGalois_fixedField_of_isOpen (hV : IsOpen (V : Set (Field.absoluteGaloisGroup K)))
    [hVn : V.Normal] : IsGalois K (fixedField V) :=
  (InfiniteGalois.normal_iff_isGalois _).1 ((fixingSubgroup_fixedField_of_isOpen hV).symm ▸ hVn)

end FixedField

namespace IsUpperTower

/-- The fixed fields of the chain `U ⊓ H n` increase. -/
theorem fixedField_inf_le_succ {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {d : ℕ} {H : ℕ → Subgroup (Field.absoluteGaloisGroup K)}
    (hH : IsUpperTower K d H) (U : Subgroup (Field.absoluteGaloisGroup K)) (n : ℕ) :
    fixedField (U ⊓ H n) ≤ fixedField (U ⊓ H (n + 1)) :=
  IntermediateField.fixedField_le (inf_le_inf_left U (hH.succ_le n))

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {d : ℕ} {H : ℕ → Subgroup (Field.absoluteGaloisGroup K)}
  {U : Subgroup (Field.absoluteGaloisGroup K)} {b n : ℕ}
  {M M' : IntermediateField K (AlgebraicClosure K)}
  [FiniteDimensional K M] [IsGalois K M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [ValuativeExtension K M]
  [FiniteDimensional K M'] [IsGalois K M'] [ValuativeRel M'] [TopologicalSpace M']
  [IsNonarchimedeanLocalField M'] [ValuativeExtension K M']

/-- The upper ramification groups of `M` over `K` past `n` are trivial, when `M` is fixed by
`U ⊓ H n`: they are the images of those of `K`, which lie in `U ⊓ H n`. -/
theorem upperRamificationGroup_eq_bot_of_lt (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) {w : RamificationIndexDomain}
    (hw : (n : ℝ) < w) : upperRamificationGroup K M w = ⊥ := by
  rw [← map_restrictNormalHom_localAbsoluteUpperRamificationGroup M w, eq_bot_iff]
  rintro _ ⟨g, hg, rfl⟩
  have hgM : g ∈ M.fixingSubgroup := hM ▸ hH.upper_le_inf hb hn hw hg
  rw [← IntermediateField.restrictNormalHom_ker M] at hgM
  exact Subgroup.mem_bot.2 (MonoidHom.mem_ker.1 hgM)

/-- The inverse Herbrand function of `M` over `K` has slope `ramificationIndex K M` on `[n, n + 1]`,
when `M` is fixed by `U ⊓ H n`: past `psiNat K M n` the lower ramification groups are upper ones
past `n`, trivial, and the order of the inertia group is the ramification index. -/
theorem psiNat_succ_eq_add_ramificationIndex (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) :
    psiNat K M (n + 1) = psiNat K M n + ramificationIndex K M := by
  set m := psiNat K M n
  -- the Herbrand function of `M` over `K` sends `m` to `n`, so the lower ramification groups past
  -- `m` are upper ones past `n`, trivial
  have h₁ : inverseHerbrand K M ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ =
      ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ :=
    Subtype.ext (coe_psiNat K M n).symm
  have h₂ : herbrand K M ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ =
      ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ := by
    rw [← h₁, herbrand_inverseHerbrand]
  have h₃ : (n : ℝ) <
      herbrand K M ⟨((m + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (m + 1)⟩ := by
    have := herbrand_strictMono K M (show (⟨m, Nat.cast_mem_ramificationIndexDomain m⟩ :
      RamificationIndexDomain) < ⟨((m + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (m + 1)⟩
      from Subtype.mk_lt_mk.2 (by push_cast; linarith))
    rw [h₂] at this
    exact this
  have hbot : lowerRamificationGroup K M ((m + 1 : ℕ) : ℤ) = ⊥ := by
    have := hH.upperRamificationGroup_eq_bot_of_lt hb hn hM h₃
    rw [upperRamificationGroup_herbrand] at this
    rw [← lowerRamificationGroupReal_intCast, ← this]
    congr 1
  -- `#G_1 + ⋯ + #G_(m + k) = n #G_0 + k`
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 (m + k), Nat.card (lowerRamificationGroup K M i) =
      n * Nat.card (lowerRamificationGroup K M 0) + k := by
    intro k
    induction k with
    | zero => exact (psiNat_eq_iff K M).1 rfl
    | succ k ih =>
      have hk : lowerRamificationGroup K M ((m + k + 1 : ℕ) : ℤ) = ⊥ := le_bot_iff.1 <|
        (lowerRamificationGroup_antitone K M (by push_cast; omega)).trans hbot.le
      rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih, hk, Subgroup.card_bot]
      ring
  refine (psiNat_eq_iff K M).2 ((hsum _).trans ?_)
  rw [natCard_lowerRamificationGroup_zero]
  ring

variable [Algebra M M'] [IsScalarTower K M M'] [IsScalarTower M M' (AlgebraicClosure K)]

omit [FiniteDimensional K M] [IsGalois K M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [ValuativeExtension K M] in
/-- Every automorphism of `M'` over `M` lies, as an automorphism over `K`, in the upper ramification
group of `M'` over `K` at `n + 1`: a lift to the absolute Galois group fixes `M`, so lies in
`U ⊓ H n`, which the upper ramification group of `K` at `n + 1` and `U ⊓ H (n + 1)` generate. -/
theorem restrictScalars_mem_upperRamificationGroup (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1))
    (τ : M' ≃ₐ[M] M') :
    τ.restrictScalars K ∈ upperRamificationGroup K M'
      ⟨((n + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (n + 1)⟩ := by
  -- lift `τ` to `σ` in the absolute Galois group; `σ` fixes `M`
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M')
    (AlgebraicClosure K) (τ.restrictScalars K)
  have hσM : σ ∈ M.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have h := AlgEquiv.restrictNormal_commutes σ M' (algebraMap M M' ⟨x, hx⟩)
    have hσ' : σ.restrictNormal M' = τ.restrictScalars K := hσ
    rw [hσ', AlgEquiv.restrictScalars_apply, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply] at h
    exact h.symm
  -- `σ` is an element of the upper ramification group at `n + 1` times one fixing `M'`
  have hσM' : (σ : Field.absoluteGaloisGroup K) ∈ localAbsoluteUpperRamificationGroup K
      ⟨((n + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain _⟩ ⊔ (U ⊓ H (n + 1)) := by
    rw [hH.sup_inf_eq hb hn (by push_cast; linarith) (by push_cast; exact le_rfl), ← hM]
    exact hσM
  obtain ⟨g, hg, h, hh, rfl⟩ := (Subgroup.mem_sup_of_normal_left
    (G := Field.absoluteGaloisGroup K)
    (hs := localAbsoluteUpperRamificationGroup_normal K _)).1 hσM'
  -- restricted to `M'`, `h` is trivial
  let φ : Field.absoluteGaloisGroup K →* (M' ≃ₐ[K] M') := AlgEquiv.restrictNormalHom M'
  have hker : φ.ker = U ⊓ H (n + 1) := (IntermediateField.restrictNormalHom_ker M').trans hM'
  have hh1 : φ h = 1 := MonoidHom.mem_ker.1 (hker ▸ hh)
  have hgh : φ (g * h) = τ.restrictScalars K := hσ
  rw [← map_restrictNormalHom_localAbsoluteUpperRamificationGroup M']
  refine ⟨g, hg, ?_⟩
  change φ g = _
  rw [← hgh, map_mul, hh1, mul_one]

/-- The upper ramification group of `M'` over `M` at the value at `n + 1` of the inverse Herbrand
function `inverseHerbrand K M` of `M` over `K` is everything, by Herbrand's subgroup law
(`TauCeti.LocalFieldsRamification.comap_restrictScalarsHom_upperRamificationGroup`). -/
theorem upperRamificationGroup_inverseHerbrand_eq_top [ValuativeExtension M M']
    [Module.Finite M M'] [IsGalois M M'] (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1)) :
    upperRamificationGroup M M'
      (inverseHerbrand K M ⟨((n + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (n + 1)⟩) =
      ⊤ := by
  rw [← comap_restrictScalarsHom_upperRamificationGroup K M M', eq_top_iff]
  intro τ _
  exact hH.restrictScalars_mem_upperRamificationGroup hb hn hM hM' τ

/-- The lower ramification group of `M'` over `M` of index `ramificationIndex K M` is everything:
the upper one at `psiNat K M (n + 1)`, which is `psiNat K M n + ramificationIndex K M`, is. -/
theorem lowerRamificationGroup_ramificationIndex_eq_top [ValuativeExtension M M']
    [Module.Finite M M'] (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1)) :
    lowerRamificationGroup M M' (ramificationIndex K M) = ⊤ := by
  have := IsGalois.tower_top_of_isGalois K M M'
  have hu : (inverseHerbrand K M
      ⟨((n + 1 : ℕ) : ℝ), Nat.cast_mem_ramificationIndexDomain (n + 1)⟩ : ℝ) =
      ((psiNat K M n + ramificationIndex K M : ℕ) : ℝ) := by
    rw [← hH.psiNat_succ_eq_add_ramificationIndex hb hn hM, coe_psiNat]
  have htop := lowerRamificationGroup_ceil_eq_top_of_upperRamificationGroup_eq_top M M'
    (by rw [hu]; positivity) (hH.upperRamificationGroup_inverseHerbrand_eq_top hb hn hM hM')
  rw [hu, Nat.ceil_natCast] at htop
  refine eq_top_iff.2 (htop.symm.le.trans (lowerRamificationGroup_antitone M M' ?_))
  push_cast
  omega

omit [IsGalois K M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [ValuativeExtension K M] [FiniteDimensional K M'] [IsGalois K M'] [ValuativeRel M']
  [TopologicalSpace M'] [IsNonarchimedeanLocalField M'] [ValuativeExtension K M']
  [IsScalarTower M M' (AlgebraicClosure K)] in
/-- (E3) `M'` has degree `d` over `M`: the index of `U ⊓ H (n + 1)` in `U ⊓ H n`. -/
theorem finrank_layer [PerfectField K] (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1)) :
    Module.finrank M M' = d := by
  have h₁ := IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure K) M
  have h₂ := IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure K) M'
  rw [hM] at h₁
  rw [hM'] at h₂
  have h₃ := Module.finrank_mul_finrank K M M'
  have h₄ := Subgroup.relIndex_mul_index (inf_le_inf_left U (hH.succ_le n))
  rw [hH.relIndex_inf hb hn] at h₄
  have h₅ : Module.finrank K M * Module.finrank M M' = Module.finrank K M * d := by
    rw [h₃, h₂, h₁, mul_comm]
    exact h₄.symm
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h₅

/-- (E3) `M'` is totally ramified of degree `d` over `M`: its inertia group over `M` is
everything. -/
theorem ramificationIndex_layer [PerfectField K] (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1)) :
    ramificationIndex M M' = d := by
  have : ValuativeExtension M M' := ValuativeExtension.of_isScalarTower (K := K)
  have : Module.Finite M M' := Module.Finite.of_restrictScalars_finite K M M'
  have := IsGalois.tower_top_of_isGalois K M M'
  have h₀ : lowerRamificationGroup M M' 0 = ⊤ := eq_top_iff.2
    ((hH.lowerRamificationGroup_ramificationIndex_eq_top hb hn hM hM').symm.le.trans
      (lowerRamificationGroup_antitone M M' (by positivity)))
  exact ((isTotallyRamified_iff_ramificationIndex_eq_finrank M M').1
    ((lowerRamificationGroup_zero_eq_top_iff M M').1 h₀)).trans
    (hH.finrank_layer hb hn hM hM')

/-- (E1) An automorphism `τ` of `M'` over `M` moves an integer `y` of `M'` by less than
`π ^ (1 / d)` for a uniformizer `π` of `K`: `(τ y - y) ^ d` has smaller valuation than `π`. Indeed
`τ y - y` has additive valuation at least `e + 1` in `M'`, with `e = ramificationIndex K M`
(`LocalFieldReconstruction.MixedChar.IsUpperTower.lowerRamificationGroup_ramificationIndex_eq_top`),
and `π` has additive valuation `e * d`. -/
theorem valuation_sub_pow_lt [PerfectField K] (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1))
    {π : 𝒪[K]} (hπ : Irreducible π) (τ : M' ≃ₐ[M] M') {y : M'} (hy : valuation M' y ≤ 1) :
    valuation M' ((τ y - y) ^ d) < valuation M' (algebraMap K M' π) := by
  have : ValuativeExtension M M' := ValuativeExtension.of_isScalarTower (K := K)
  have : Module.Finite M M' := Module.Finite.of_restrictScalars_finite K M M'
  set e := ramificationIndex K M
  have hτ : τ ∈ lowerRamificationGroup M M' e :=
    (hH.lowerRamificationGroup_ramificationIndex_eq_top hb hn hM hM').symm ▸ Subgroup.mem_top τ
  rw [mem_lowerRamificationGroup_iff_le_lowerIndex, TauCeti.IsLocalRing.le_lowerIndex_iff] at hτ
  let y' : 𝒪[M'] := ⟨y, hy⟩
  let x : 𝒪[M'] := (τ • y' - y') ^ d
  let π' : 𝒪[M'] := algebraMap 𝒪[K] 𝒪[M'] π
  have hx : algebraMap 𝒪[M'] M' x = (τ y - y) ^ d := rfl
  have hπ' : algebraMap 𝒪[M'] M' π' = algebraMap K M' π := rfl
  have hd : 0 < d := hH.finrank_layer hb hn hM hM' ▸ Module.finrank_pos
  have hvπ : IsDiscreteValuationRing.addVal 𝒪[M'] π' = (e * d : ℕ) := by
    rw [addVal_algebraMap, IsDiscreteValuationRing.addVal_uniformizer hπ,
      ramificationIndex_tower (K := K) (L := M) M', hH.ramificationIndex_layer hb hn hM hM',
      nsmul_one]
  have hvx : (((e + 1) * d : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[M'] x := by
    have h₁ : ((e + 1 : ℕ) : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[M'] (τ • y' - y') := by
      have h := hτ y'
      rwa [show ((e : ℤ) + 1).toNat = e + 1 by omega] at h
    rw [IsDiscreteValuationRing.addVal_pow, mul_comm, Nat.cast_mul, ← nsmul_eq_mul]
    exact nsmul_le_nsmul_right h₁ d
  rw [← hx, ← hπ', ← not_le]
  intro hle
  have hle' := IsDiscreteValuationRing.addVal_le_iff_dvd.2
    ((Valuation.integer.integers (valuation M')).dvd_iff_le.2 hle)
  rw [hvπ] at hle'
  have := hvx.trans hle'
  norm_cast at this
  nlinarith

/-- (E2) Every integer of `M` is congruent to the norm of an integer of `M'` modulo the
`ramificationIndex K M`-th power of the maximal ideal, that is modulo a uniformizer of `K`
(`TauCeti.exists_norm_sub_mem_maximalIdeal_pow_of_upperRamificationGroup_eq_top`). -/
theorem exists_norm_sub_mem_maximalIdeal_pow [ValuativeExtension M M'] (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1))
    (z : 𝒪[M]) : ∃ y : 𝒪[M'], Algebra.norm 𝒪[M] y - z ∈ 𝓂[M] ^ ramificationIndex K M := by
  have : Module.Finite M M' := Module.Finite.of_restrictScalars_finite K M M'
  have := IsGalois.tower_top_of_isGalois K M M'
  obtain ⟨y, hy⟩ := exists_norm_sub_mem_maximalIdeal_pow_of_upperRamificationGroup_eq_top
    (hH.upperRamificationGroup_inverseHerbrand_eq_top hb hn hM hM') z
  refine ⟨y, Ideal.pow_le_pow_right ?_ hy⟩
  rw [← coe_psiNat, Nat.ceil_natCast, hH.psiNat_succ_eq_add_ramificationIndex hb hn hM]
  omega

/-- (E2) Every integer `z` of `M` is the norm of an integer `y` of `M'` modulo a uniformizer `π` of
`K`: `Algebra.norm M y - z` has valuation at most that of `π`. -/
theorem exists_valuation_norm_sub_le (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ H n) (hM' : M'.fixingSubgroup = U ⊓ H (n + 1))
    {π : 𝒪[K]} (hπ : Irreducible π) {z : M} (hz : valuation M z ≤ 1) :
    ∃ y : M', valuation M' y ≤ 1 ∧
      valuation M (Algebra.norm M y - z) ≤ valuation M (algebraMap K M π) := by
  have : ValuativeExtension M M' := ValuativeExtension.of_isScalarTower (K := K)
  obtain ⟨y, hy⟩ := hH.exists_norm_sub_mem_maximalIdeal_pow hb hn hM hM' ⟨z, hz⟩
  refine ⟨y, y.property, ?_⟩
  rw [← map_maximalIdeal_eq_maximalIdeal_pow K M,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton] at hy
  have h := (Valuation.integer.integers (valuation M)).dvd_iff_le.1 hy
  have e₁ : algebraMap 𝒪[M] M (Algebra.norm 𝒪[M] y - ⟨z, hz⟩) = Algebra.norm M (y : M') - z :=
    (RingHom.map_sub _ _ _).trans (congrArg (· - z) (coe_norm_integerRing y))
  have e₂ : algebraMap 𝒪[M] M (algebraMap 𝒪[K] 𝒪[M] π) = algebraMap K M π := rfl
  rwa [e₁, e₂] at h

end IsUpperTower

end LocalFieldReconstruction.MixedChar
