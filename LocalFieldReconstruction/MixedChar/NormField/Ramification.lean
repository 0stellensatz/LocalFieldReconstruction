module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient
public import LocalFieldReconstruction.Ramification.LowerIndex
public import LocalFieldReconstruction.MixedChar.Tower.Herbrand
public import LocalFieldReconstruction.MixedChar.NormField.Galois

/-!
# Ramification of the fields of norms at finite level

For `U` open and normal in the absolute Galois group of `K`, the field of norms `D.normExt U` of
`U` is a finite Galois extension of the field of norms `D.normField ⊤` of the tower, with group a
quotient of the group `⨅ n, D.H n` of the tower (`NormFieldData.galoisHom`). This file compares
its ramification with that of the layers `D.field U m` over `D.field ⊤ m`, and through them with
the ramification of `K`: at every large enough level `m`, `σ` acts through the upper
ramification group at `u` exactly when it lies in the upper ramification group of `K` at the
Herbrand function of the tower at `u`, up to `U ⊓ D.H m`.

## Main definitions

* `LocalFieldReconstruction.MixedChar.restrictNormalOfLE`: the restriction to a normal extension
  `M` of the elements of a subgroup of the absolute Galois group fixing `L`, as automorphisms of
  `M` over `L`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.instValuativeRelNormExt`: the valuative
  relation on `D.normExt U` given by the norm of the tilt field, an extension of that of
  `D.normField ⊤` (`NormFieldData.valuativeExtension_normExt`).

## Main statements

* `LocalFieldReconstruction.MixedChar.NormFieldData.isNonarchimedeanLocalField_normExt`: for `U`
  open and normal, `D.normExt U` is a nonarchimedean local field.
* `LocalFieldReconstruction.MixedChar.NormFieldData.lowerIndex_restrictNormal_eq`: at a large
  level `m`, an element of the group of the tower has the same lower index on `D.normExt U` and
  on `D.field U m`.
* `NormFieldData.exists_forall_galoisHom_mem_upperRamificationGroup_iff`: the comparison of the
  upper ramification groups.

## Implementation notes

The lower index is compared through norms (`LocalFieldReconstruction.natCast_le_lowerIndex_iff`):
`τ` has lower index at least `n` when it moves every integer by at most the norm of a
uniformizer to the power `n`. The largest displacement `‖τ x - x‖` of an integer, not the
infimum (which is `0`, at `x = 0`), is what is compared on both sides; above the precision
`D.ρ ^ D.d ^ m` of the projection `D.pr m`, a displacement in `D.normExt U` is the
`D.d ^ m`-th power of one in `D.field U m` and conversely
(`LocalFieldReconstruction.forall_le_pow_iff_forall_le`). The norms of the uniformizers compare in
the same way, as the largest values below `1` (`LocalFieldReconstruction.eq_pow_of_isGreatest`),
so the ramification indices of the layers are not needed.

The structure of local field on `D.normExt U` is the one given by the norm of the tilt field.
The action of the Galois group of `D.normExt U` over `D.normField ⊤` on its integers is supplied
by an explicit instance, as instance search for it times out.

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.Perfectoid TauCeti.LocalFieldsRamification IntermediateField
  PreTilt

namespace LocalFieldReconstruction

section Norm

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : F →*₀ ℝ}
  (hN : ∀ x y : F, valuation F x ≤ valuation F y ↔ N x ≤ N y)
include hN

/-- For a function `N` comparing values as the valuation does, an integer `z` of a local field has
valuation at least `n` exactly when `N z ≤ N ϖ ^ n`, for `ϖ` a uniformizer. -/
theorem natCast_le_addVal_iff {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (z : 𝒪[F]) (n : ℕ) :
    (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[F] z ↔ N z ≤ N ϖ ^ n := by
  have hn : (n : ℕ∞) = IsDiscreteValuationRing.addVal 𝒪[F] (ϖ ^ n) := by
    rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ,
      nsmul_one]
  rw [hn, IsDiscreteValuationRing.addVal_le_iff_dvd,
    (Valuation.integer.integers (valuation F)).dvd_iff_le, hN, ← map_pow]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A uniformizer has `N`-value less than `1`. -/
theorem lt_one_of_irreducible {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) : N ϖ < 1 := by
  have h := (Valuation.integer.integers (valuation F)).valuation_irreducible_lt_one hϖ
  rw [← map_one (valuation F), lt_iff_not_ge, hN, ← lt_iff_not_ge, map_one] at h
  exact h

/-- An integer of `N`-value less than `1` has `N`-value at most that of a uniformizer. -/
theorem le_of_lt_one {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {z : 𝒪[F]} (hz : N z < 1) :
    N z ≤ N ϖ := by
  have hv : valuation F z < 1 := by
    rw [← map_one (valuation F), lt_iff_not_ge, hN, ← lt_iff_not_ge, map_one]
    exact hz
  have hzm : z ∈ 𝓂[F] := (valuation F).mem_maximalIdeal_iff.mpr hv
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton] at hzm
  exact (hN _ _).1 ((Valuation.integer.integers (valuation F)).dvd_iff_le.1 hzm)

variable {F₀ : Type*} [Field F₀] [ValuativeRel F₀] [TopologicalSpace F₀]
  [IsNonarchimedeanLocalField F₀] [Algebra F₀ F] [ValuativeExtension F₀ F] [Module.Finite F₀ F]

/-- The lower index of `τ` is at least `n` exactly when `τ` moves every integer `x` by
`N (τ x - x) ≤ N ϖ ^ n`. -/
theorem natCast_le_lowerIndex_iff {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (τ : F ≃ₐ[F₀] F) (n : ℕ) :
    (n : ℕ∞) ≤ IsLocalRing.lowerIndex 𝒪[F] τ ↔ ∀ x : 𝒪[F], N (τ x - x) ≤ N ϖ ^ n := by
  rw [IsLocalRing.le_lowerIndex_iff]
  refine forall_congr' fun x ↦ ?_
  rw [natCast_le_addVal_iff hN hϖ, AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing]

end Norm

section Comparison

variable {X Y : Type*} {a : X → ℝ} {b : Y → ℝ} {ρ : ℝ} {k : ℕ}

/-- Comparison of two families of values `a`, `b` related by `a x = b y ^ k` above the precisions
`ρ ^ k` and `ρ`: as soon as some `a x` exceeds `ρ ^ k`, every `a x` is at most `s ^ k` exactly
when every `b y` is at most `s`. -/
theorem forall_le_pow_iff_forall_le (hk : k ≠ 0) (hρ : 0 ≤ ρ) (hb : ∀ y, 0 ≤ b y)
    (h₁ : ∀ x, ρ ^ k < a x → ∃ y, b y ^ k = a x) (h₂ : ∀ y, ρ < b y → ∃ x, a x = b y ^ k)
    (h₃ : ∃ x, ρ ^ k < a x) {s : ℝ} (hs : 0 ≤ s) :
    (∀ x, a x ≤ s ^ k) ↔ ∀ y, b y ≤ s := by
  obtain ⟨x₀, hx₀⟩ := h₃
  obtain ⟨y₀, hy₀⟩ := h₁ x₀ hx₀
  have hρy₀ : ρ < b y₀ := lt_of_pow_lt_pow_left₀ k (hb y₀) (hy₀ ▸ hx₀)
  constructor
  · intro h y
    by_cases hy : ρ < b y
    · obtain ⟨x, hx⟩ := h₂ y hy
      exact (pow_le_pow_iff_left₀ (hb y) hs hk).1 (hx ▸ h x)
    · exact (not_lt.1 hy).trans (lt_of_pow_lt_pow_left₀ k hs (hx₀.trans_le (h x₀))).le
  · intro h x
    by_cases hx : ρ ^ k < a x
    · obtain ⟨y, hy⟩ := h₁ x hx
      rw [← hy]
      exact pow_le_pow_left₀ (hb y) (h y) k
    · exact (not_lt.1 hx).trans (pow_le_pow_left₀ hρ (hρy₀.trans_le (h y₀)).le k)

/-- Comparison of the largest values below `1` of two families of values `a`, `b` related by
`a x = b y ^ k` above the precisions `ρ ^ k` and `ρ`, when the largest value of `a` below `1`
exceeds `ρ ^ k`. -/
theorem eq_pow_of_isGreatest (hk : k ≠ 0) (hb : ∀ y, 0 ≤ b y)
    (h₁ : ∀ x, ρ ^ k < a x → ∃ y, b y ^ k = a x) (h₂ : ∀ y, ρ < b y → ∃ x, a x = b y ^ k)
    {x₀ : X} (ha : ∀ x, a x < 1 → a x ≤ a x₀) (ha₀ : a x₀ < 1) {y₀ : Y}
    (hb' : ∀ y, b y < 1 → b y ≤ b y₀) (hb₀ : b y₀ < 1) (hρ : ρ ^ k < a x₀) :
    a x₀ = b y₀ ^ k := by
  obtain ⟨y, hy⟩ := h₁ x₀ hρ
  have hy1 : b y < 1 := by
    by_contra h
    exact (one_le_pow₀ (not_lt.1 h) : (1 : ℝ) ≤ b y ^ k).not_gt (hy ▸ ha₀)
  have hle : a x₀ ≤ b y₀ ^ k := hy ▸ pow_le_pow_left₀ (hb y) (hb' y hy1) k
  obtain ⟨x, hx⟩ := h₂ y₀ (lt_of_pow_lt_pow_left₀ k (hb y₀) (hρ.trans_le hle))
  exact le_antisymm hle (hx ▸ ha x (hx ▸ pow_lt_one₀ (hb y₀) hb₀ hk))

end Comparison

namespace MixedChar

section Restriction

variable {K : Type*} [Field K] {L M : IntermediateField K (AlgebraicClosure K)} [Normal K M]
  [Algebra L M] [IsScalarTower L M (AlgebraicClosure K)]
  {G : Subgroup (Field.absoluteGaloisGroup K)}

/-- The restriction to `M` of the elements of a subgroup `G` of the absolute Galois group fixing
`L`, as automorphisms of `M` over `L`. -/
noncomputable def restrictNormalOfLE (hG : G ≤ L.fixingSubgroup) : G →* (M ≃ₐ[L] M) where
  toFun σ := AlgEquiv.ofCommutes
    (AlgEquiv.restrictNormal (σ : Field.absoluteGaloisGroup K) M).toRingEquiv fun c ↦
      (algebraMap M (AlgebraicClosure K)).injective <| by
        refine (AlgEquiv.restrictNormal_commutes (σ : Field.absoluteGaloisGroup K) M
          (algebraMap L M c)).trans ?_
        rw [← IsScalarTower.algebraMap_apply, IntermediateField.algebraMap_apply]
        exact (mem_fixingSubgroup_iff _ _).1 (hG σ.property) c c.property
  map_one' := AlgEquiv.ext fun x ↦ DFunLike.congr_fun
    (map_one (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M)) x
  map_mul' σ τ := AlgEquiv.ext fun x ↦ DFunLike.congr_fun
    (map_mul (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) M)
      (σ : Field.absoluteGaloisGroup K) τ) x

/-- `LocalFieldReconstruction.MixedChar.restrictNormalOfLE hG σ` acts on `M` as `σ` does. -/
theorem restrictNormalOfLE_apply (hG : G ≤ L.fixingSubgroup) (σ : G) (x : M) :
    restrictNormalOfLE (M := M) hG σ x =
      AlgEquiv.restrictNormal (σ : Field.absoluteGaloisGroup K) M x :=
  rfl

/-- Over `K`, `LocalFieldReconstruction.MixedChar.restrictNormalOfLE hG σ` is the restriction of
`σ` to `M`. -/
theorem restrictScalars_restrictNormalOfLE [IsScalarTower K L M] (hG : G ≤ L.fixingSubgroup)
    (σ : G) :
    (restrictNormalOfLE (M := M) hG σ).restrictScalars K =
      AlgEquiv.restrictNormal (σ : Field.absoluteGaloisGroup K) M :=
  AlgEquiv.ext fun _ ↦ rfl

end Restriction

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p) {U : Subgroup (Field.absoluteGaloisGroup K)}

/-- The valuative relation on the field of norms of `U`, as an extension of that of `⊤`, comparing
norms. -/
noncomputable instance instValuativeRelNormExt : ValuativeRel (D.normExt U) :=
  .ofValuation NormedField.valuation

/-- The norm valuation is compatible with the valuative relation it defines. -/
instance instCompatibleNormExt : (NormedField.valuation (K := D.normExt U)).Compatible :=
  .ofValuation _

/-- The topology of `D.normExt U` is the valuative topology. -/
instance isValuativeTopology_normExt : IsValuativeTopology (D.normExt U) :=
  IsValuativeTopology.of_mem_nhds_zero_iff_vle NormedField.valuation
    fun {s} ↦ NormedField.toValued.is_topological_valuation s

/-- On `D.normExt U`, the valuation compares norms. -/
theorem valuation_normExt_le_iff (x y : D.normExt U) :
    valuation (D.normExt U) x ≤ valuation (D.normExt U) y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← Valuation.vle_iff_le, (NormedField.valuation (K := D.normExt U)).vle_iff_le,
    NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm,
    coe_nnNorm]

/-- The field of norms of `U` is a valuative extension of that of `⊤`. -/
instance valuativeExtension_normExt : ValuativeExtension (D.normField ⊤) (D.normExt U) :=
  ⟨fun {a b} ↦ by
    rw [Valuation.vle_iff_le (valuation _), Valuation.vle_iff_le (valuation _),
      valuation_le_valuation_iff, valuation_normExt_le_iff]
    rfl⟩

/-- The closed unit ball of `D.normExt U` is compact, for `U` open and normal: its image in the
tilt field is that of the closed unit ball of `D.normField U`. -/
theorem isCompact_closedBall_normExt (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    [U.Normal] : IsCompact (Metric.closedBall (0 : D.normExt U) 1) := by
  have h := D.isCompact_closedBall hU
  rw [Subtype.isCompact_iff] at h ⊢
  convert h using 1
  ext z
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ ⟨⟨w, w.property⟩, hw, hwz⟩,
    fun ⟨w, hw, hwz⟩ ↦ ⟨⟨w, w.property⟩, hw, hwz⟩⟩

/-- For `U` open and normal, the field of norms of `U`, as an extension of that of `⊤`, is a
nonarchimedean local field. -/
theorem isNonarchimedeanLocalField_normExt
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] :
    IsNonarchimedeanLocalField (D.normExt U) := by
  have : LocallyCompactSpace (D.normExt U) :=
    (D.isCompact_closedBall_normExt hU).locallyCompactSpace_of_mem_nhds_of_addGroup
      (Metric.closedBall_mem_nhds 0 one_pos)
  have : ValuativeRel.IsNontrivial (D.normExt U) := by
    obtain ⟨z, hz0, hz1⟩ := D.exists_norm_pos_lt_one hU
    refine (ValuativeRel.isNontrivial_iff_isNontrivial NormedField.valuation).2
      ⟨⟨⟨z, z.property⟩, fun h ↦ hz0.ne' ?_, fun h ↦ hz1.ne ?_⟩⟩
    · simpa using congrArg NNReal.toReal h
    · simpa using congrArg NNReal.toReal h
  exact { }

/-- The action of the Galois group of the field of norms of `U` over that of `⊤` on its integers,
supplied directly: instance search for it times out. -/
noncomputable instance instMulSemiringActionIntegerNormExt
    [IsNonarchimedeanLocalField (D.normField ⊤)] [IsNonarchimedeanLocalField (D.normExt U)]
    [FiniteDimensional (D.normField ⊤) (D.normExt U)] :
    MulSemiringAction (D.normExt U ≃ₐ[D.normField ⊤] D.normExt U) 𝒪[D.normExt U] :=
  IsInvariantSubring.toMulSemiringAction _ _

/-- If `D.pr m z` is the class of `w`, then `‖w‖ ^ D.d ^ m` is the norm of the untilt of `z`, as
soon as `‖w‖` exceeds `D.ρ` or the norm of the untilt exceeds `D.ρ ^ D.d ^ m`: the root
`D.root m z` is within `D.ρ` of `w`. -/
theorem norm_pow_eq_of_pr_eq {m : ℕ} {z : PreTilt 𝓞_ℂ_[p] p} {w : 𝓞_ℂ_[p]}
    (h : D.pr m z = Ideal.Quotient.mk D.ideal w)
    (hw : D.ρ < ‖(w : ℂ_[p])‖ ∨ D.ρ ^ D.d ^ m < ‖(z.untilt : ℂ_[p])‖) :
    ‖(w : ℂ_[p])‖ ^ D.d ^ m = ‖(z.untilt : ℂ_[p])‖ := by
  rw [pr_eq_mk_root, Ideal.Quotient.eq, mem_ideal] at h
  push_cast at h
  rw [← D.norm_root_pow m z]
  congr 1
  rcases hw with hw | hw
  · exact (norm_eq_of_norm_sub_le_of_lt h hw).symm
  · rw [← D.norm_root_pow m z] at hw
    exact norm_eq_of_norm_sub_le_of_lt (by rwa [norm_sub_rev])
      (lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) hw)

/-- The reduction of the integers of a normal extension `M` of `K` commutes with the Galois
action. -/
theorem reduction_restrictNormal_smul {M : IntermediateField K (AlgebraicClosure K)} [Normal K M]
    [FiniteDimensional K M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [ValuativeExtension K M] (σ : Field.absoluteGaloisGroup K) (y : 𝒪[M]) :
    D.reduction M (AlgEquiv.restrictNormal σ M • y) =
      D.quotientGalois (padicGaloisEquiv K p σ) (D.reduction M y) := by
  rw [reduction_apply, reduction_apply, quotientGalois_mk]
  congr 1
  refine Subtype.ext ?_
  rw [PadicComplexInt.smul_eq_galoisEquiv, PadicComplexInt.galoisEquiv_apply_coe,
    ← padicComplexEmbedding_galoisAut, ContinuousMulEquiv.symm_apply_apply]
  dsimp only
  rw [AlgEquiv.coe_smul_integerRing]
  exact congrArg _ (AlgEquiv.restrictNormal_commutes σ M (y : M))

/-- Past the threshold `b`, at a level `m` where the precision `D.ρ ^ D.d ^ m` is below the norm
of a uniformizer of the field of norms of `U` and below the displacement of some integer by
`D.galoisHom U σ` (or `D.galoisHom U σ = 1`), an element `σ` of the group of the tower has the
same lower index on the field of norms of `U` over that of `⊤` and on `D.field U m` over `K`
([Wintenberger 1983, Prop. 3.3.2][Wintenberger1983]). -/
theorem lowerIndex_restrictNormal_eq (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    [U.Normal] {b : ℕ}
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {m : ℕ} (hbm : b ≤ m)
    [Normal K (D.field U m)] [FiniteDimensional K (D.field U m)] [ValuativeRel (D.field U m)]
    [TopologicalSpace (D.field U m)] [IsNonarchimedeanLocalField (D.field U m)]
    [ValuativeExtension K (D.field U m)]
    [IsNonarchimedeanLocalField (D.normField ⊤)] [IsNonarchimedeanLocalField (D.normExt U)]
    [FiniteDimensional (D.normField ⊤) (D.normExt U)]
    {ϖ' : 𝒪[D.normExt U]} (hϖ' : Irreducible ϖ')
    (hρϖ : D.ρ ^ D.d ^ m < ‖((ϖ' : D.normExt U) : tiltField p ℂ_[p])‖)
    (σ : ↥(⨅ n, D.H n))
    (hσ : D.galoisHom U σ = 1 ∨ ∃ x : 𝒪[D.normExt U], D.ρ ^ D.d ^ m <
      ‖((D.galoisHom U σ (x : D.normExt U) : D.normExt U) : tiltField p ℂ_[p]) - x‖) :
    IsLocalRing.lowerIndex 𝒪[D.field U m]
        (AlgEquiv.restrictNormal (σ : Field.absoluteGaloisGroup K) (D.field U m)) =
      IsLocalRing.lowerIndex 𝒪[D.normExt U] (D.galoisHom U σ) := by
  set g := padicGaloisEquiv K p (σ : Field.absoluteGaloisGroup K)
  set τ := D.galoisHom U σ
  set τM := AlgEquiv.restrictNormal (σ : Field.absoluteGaloisGroup K) (D.field U m)
  set k := D.d ^ m
  have hk : k ≠ 0 := pow_ne_zero _ D.d_pos.ne'
  -- the norms on both sides
  let NM : D.field U m →*₀ ℝ :=
    { toFun := fun z ↦ ‖padicComplexEmbedding K p (z : AlgebraicClosure K)‖
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  have hNM : ∀ x y : D.field U m,
      valuation (D.field U m) x ≤ valuation (D.field U m) y ↔ NM x ≤ NM y :=
    valuation_le_valuation_iff_norm_le (p := p) (D.field U m).val
  let NE : D.normExt U →*₀ ℝ := normHom
  have hNE : ∀ x y : D.normExt U,
      valuation (D.normExt U) x ≤ valuation (D.normExt U) y ↔ NE x ≤ NE y :=
    D.valuation_normExt_le_iff
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[D.field U m]
  -- the integers of the field of norms come from the norm ring, and conversely
  have hNE1 (x : 𝒪[D.normExt U]) : ‖((x : D.normExt U) : tiltField p ℂ_[p])‖ ≤ 1 := by
    have h := (hNE x 1).1 (by rw [map_one]; exact x.property)
    simpa [NE] using h
  have hlift (x : 𝒪[D.normExt U]) :
      ∃ z ∈ D.normRing U, toTilt p z = ((x : D.normExt U) : tiltField p ℂ_[p]) :=
    D.exists_mem_normRing_of_norm_le_one hU hb (x : D.normExt U).property (hNE1 x)
  have hint {z : PreTilt 𝓞_ℂ_[p] p} (hz : z ∈ D.normRing U) :
      valuation (D.normExt U) ⟨toTilt p z, D.toTilt_mem_normField hz⟩ ≤ 1 := by
    rw [← map_one (valuation (D.normExt U)), hNE]
    simpa [NE] using norm_toTilt_le_one z
  have hred {z : PreTilt 𝓞_ℂ_[p] p} (hz : z ∈ D.normRing U) :
      ∃ y : 𝒪[D.field U m], D.reduction (D.field U m) y = D.pr m z := by
    have h := D.pr_mem_of_mem_normRing hU hb hbm hz
    rw [← D.range_reduction] at h
    exact h
  have hlift' (y : 𝒪[D.field U m]) :
      ∃ z ∈ D.normRing U, D.pr m z = D.reduction (D.field U m) y :=
    D.exists_mem_normRing_pr_eq hU hb hbm (by rw [← D.range_reduction]; exact ⟨y, rfl⟩)
  -- the displacements on both sides are related through the projection `D.pr m`
  have hA (x : 𝒪[D.normExt U]) {z : PreTilt 𝓞_ℂ_[p] p}
      (hzx : toTilt p z = ((x : D.normExt U) : tiltField p ℂ_[p])) :
      NE (τ x - x) = ‖((g • z - z).untilt : ℂ_[p])‖ := by
    rw [show NE (τ x - x) = ‖((τ x - x : D.normExt U) : tiltField p ℂ_[p])‖ from rfl,
      AddSubgroupClass.coe_sub, coe_galoisHom_apply, ← hzx, tiltGalois_toTilt,
      ← RingHom.map_sub, norm_toTilt]
  have hB (y : 𝒪[D.field U m]) {z : PreTilt 𝓞_ℂ_[p] p}
      (hzy : D.pr m z = D.reduction (D.field U m) y) :
      D.pr m (g • z - z) = Ideal.Quotient.mk D.ideal ⟨_, PadicComplexInt.mem_iff_norm_le_one.2
        ((valuation_le_one_iff_norm_le_one (p := p) (D.field U m).val _).1
          (τM • y - y).property)⟩ := by
    rw [RingHom.map_sub, pr_smul, hzy, ← reduction_restrictNormal_smul, ← RingHom.map_sub,
      reduction_apply]
    rfl
  have hkey (x : 𝒪[D.normExt U]) (y : 𝒪[D.field U m]) {z : PreTilt 𝓞_ℂ_[p] p}
      (hzx : toTilt p z = ((x : D.normExt U) : tiltField p ℂ_[p]))
      (hzy : D.pr m z = D.reduction (D.field U m) y)
      (h : D.ρ < NM (τM y - y) ∨ D.ρ ^ k < NE (τ x - x)) :
      NM (τM y - y) ^ k = NE (τ x - x) := by
    rw [hA x hzx]
    have hc : NM (τM y - y) = ‖padicComplexEmbedding K p
        (((τM • y - y : 𝒪[D.field U m]) : D.field U m) : AlgebraicClosure K)‖ := by
      rw [AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing]
      rfl
    rw [hc, hA x hzx] at h
    rw [hc]
    exact D.norm_pow_eq_of_pr_eq (hB y hzy) h
  have hkey' (x : 𝒪[D.normExt U]) (y : 𝒪[D.field U m]) {z : PreTilt 𝓞_ℂ_[p] p}
      (hzx : toTilt p z = ((x : D.normExt U) : tiltField p ℂ_[p]))
      (hzy : D.pr m z = D.reduction (D.field U m) y)
      (h : D.ρ < NM y ∨ D.ρ ^ k < NE x) : NM y ^ k = NE x := by
    have hx : NE x = ‖(z.untilt : ℂ_[p])‖ := by
      rw [← norm_toTilt, hzx]
      rfl
    rw [hx] at h ⊢
    rw [reduction_apply] at hzy
    exact D.norm_pow_eq_of_pr_eq hzy h
  -- the two families of values are related above the precision
  have h₁ {a : 𝒪[D.normExt U] → ℝ} {b : 𝒪[D.field U m] → ℝ}
      (hab : ∀ (x : 𝒪[D.normExt U]) (y : 𝒪[D.field U m]) {z : PreTilt 𝓞_ℂ_[p] p},
        toTilt p z = ((x : D.normExt U) : tiltField p ℂ_[p]) →
        D.pr m z = D.reduction (D.field U m) y → D.ρ < b y ∨ D.ρ ^ k < a x → b y ^ k = a x)
      (x : 𝒪[D.normExt U]) (hx : D.ρ ^ k < a x) : ∃ y, b y ^ k = a x := by
    obtain ⟨z, hz, hzx⟩ := hlift x
    obtain ⟨y, hy⟩ := hred hz
    exact ⟨y, hab x y hzx hy.symm (Or.inr hx)⟩
  have h₂ {a : 𝒪[D.normExt U] → ℝ} {b : 𝒪[D.field U m] → ℝ}
      (hab : ∀ (x : 𝒪[D.normExt U]) (y : 𝒪[D.field U m]) {z : PreTilt 𝓞_ℂ_[p] p},
        toTilt p z = ((x : D.normExt U) : tiltField p ℂ_[p]) →
        D.pr m z = D.reduction (D.field U m) y → D.ρ < b y ∨ D.ρ ^ k < a x → b y ^ k = a x)
      (y : 𝒪[D.field U m]) (hy : D.ρ < b y) : ∃ x, a x = b y ^ k := by
    obtain ⟨z, hz, hzy⟩ := hlift' y
    exact ⟨⟨⟨toTilt p z, D.toTilt_mem_normField hz⟩, hint hz⟩,
      (hab ⟨⟨toTilt p z, D.toTilt_mem_normField hz⟩, hint hz⟩ y rfl hzy (Or.inl hy)).symm⟩
  have hNM0 (y : D.field U m) : 0 ≤ NM y :=
    (norm_nonneg _ : 0 ≤ ‖padicComplexEmbedding K p (y : AlgebraicClosure K)‖)
  -- the uniformizers: `‖ϖ'‖ = NM ϖ ^ k`
  have hc : NE ϖ' = NM ϖ ^ k :=
    eq_pow_of_isGreatest (a := fun x : 𝒪[D.normExt U] ↦ NE x)
      (b := fun y : 𝒪[D.field U m] ↦ NM y) hk (fun y ↦ hNM0 y)
      (h₁ hkey') (h₂ hkey') (fun _ hx ↦ le_of_lt_one hNE hϖ' hx)
      (lt_one_of_irreducible hNE hϖ') (fun _ hy ↦ le_of_lt_one hNM hϖ hy)
      (lt_one_of_irreducible hNM hϖ) hρϖ
  -- the lower indices
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
  rw [natCast_le_lowerIndex_iff hNM hϖ, natCast_le_lowerIndex_iff hNE hϖ', hc, ← pow_mul,
    mul_comm, pow_mul]
  rcases hσ with hσ | ⟨x₀, hx₀⟩
  · -- `σ` lies in `U`, and acts trivially on both sides
    have hσU : (σ : Field.absoluteGaloisGroup K) ∈ U := by
      have h := MonoidHom.mem_ker.2 hσ
      rw [D.ker_galoisHom hU] at h
      exact Subgroup.mem_subgroupOf.1 h
    have hτM (y : D.field U m) : τM y = y := by
      refine Subtype.ext ?_
      have h := AlgEquiv.restrictNormal_commutes (σ : Field.absoluteGaloisGroup K) (D.field U m) y
      rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply] at h
      rw [h]
      exact (mem_fixedField_iff _ _).1 y.property (σ : Field.absoluteGaloisGroup K)
        ⟨hσU, Subgroup.mem_iInf.1 σ.property m⟩
    simp only [hσ, hτM, AlgEquiv.one_apply, sub_self, map_zero]
    exact iff_of_true (fun _ ↦ pow_nonneg (hNM0 _) n)
      (fun _ ↦ pow_nonneg (pow_nonneg (hNM0 _) n) k)
  · have h₃ : D.ρ ^ k < NE (τ x₀ - x₀) := by
      rw [show NE (τ x₀ - x₀) = ‖((τ x₀ - x₀ : D.normExt U) : tiltField p ℂ_[p])‖ from rfl,
        AddSubgroupClass.coe_sub]
      exact hx₀
    exact (forall_le_pow_iff_forall_le (a := fun x : 𝒪[D.normExt U] ↦ NE (τ x - x))
      (b := fun y : 𝒪[D.field U m] ↦ NM (τM y - y)) hk D.ρ_nonneg (fun y ↦ hNM0 _)
      (h₁ hkey) (h₂ hkey) ⟨x₀, h₃⟩ (pow_nonneg (hNM0 _) n)).symm

/-- The precision `D.ρ ^ D.d ^ m` is eventually below any positive number. -/
theorem eventually_ρ_pow_lt {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ m in Filter.atTop, D.ρ ^ D.d ^ m < δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ D.ρ_lt_one
  exact Filter.eventually_atTop.2 ⟨N, fun m hm ↦ (pow_le_pow_of_le_one D.ρ_nonneg D.ρ_lt_one.le
    (hm.trans (Nat.lt_pow_self D.one_lt_d).le)).trans_lt hN⟩

/-- Eventually, every nontrivial automorphism of the field of norms of `U` over that of `⊤` moves
some integer by more than the precision `D.ρ ^ D.d ^ m`. -/
theorem eventually_forall_eq_one_or_exists_lt_norm_sub
    [IsNonarchimedeanLocalField (D.normField ⊤)] [IsNonarchimedeanLocalField (D.normExt U)]
    [FiniteDimensional (D.normField ⊤) (D.normExt U)] :
    ∀ᶠ m in Filter.atTop, ∀ τ : D.normExt U ≃ₐ[D.normField ⊤] D.normExt U,
      τ = 1 ∨ ∃ x : 𝒪[D.normExt U], D.ρ ^ D.d ^ m <
        ‖((τ (x : D.normExt U) : D.normExt U) : tiltField p ℂ_[p]) - x‖ := by
  have : Finite (D.normExt U ≃ₐ[D.normField ⊤] D.normExt U) := Finite.algEquiv
  refine Filter.eventually_all.2 fun τ ↦ ?_
  by_cases hτ : τ = 1
  · exact Filter.Eventually.of_forall fun _ ↦ Or.inl hτ
  -- an integer moved by `τ`
  obtain ⟨x, hx⟩ : ∃ x : 𝒪[D.normExt U], τ (x : D.normExt U) ≠ x := by
    obtain ⟨z, hz⟩ : ∃ z, τ z ≠ z := by
      by_contra h
      push Not at h
      exact hτ (AlgEquiv.ext h)
    have hint (w : D.normExt U) (hw : ‖w‖ ≤ 1) : valuation (D.normExt U) w ≤ 1 := by
      rw [← map_one (valuation (D.normExt U)), valuation_normExt_le_iff, norm_one]
      exact hw
    rcases le_or_gt ‖z‖ 1 with h1 | h1
    · exact ⟨⟨z, hint z h1⟩, hz⟩
    · refine ⟨⟨z⁻¹, hint _ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h1.le)⟩, ?_⟩
      intro h
      exact hz (inv_injective (by simpa [map_inv₀] using h))
  have hpos : 0 < ‖((τ (x : D.normExt U) : D.normExt U) : tiltField p ℂ_[p]) - x‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h ↦ hx (Subtype.ext h)
  exact (D.eventually_ρ_pow_lt hpos).mono fun _ h ↦ Or.inr ⟨x, h⟩

/-- At a level `m` past the thresholds of
`LocalFieldReconstruction.MixedChar.NormFieldData.lowerIndex_restrictNormal_eq`, past `u` and past
the stabilisation of `U ⊔ D.H m`, an element `σ` of the group of the tower acts on the field of
norms of `U` through the upper ramification group at `u` if and only if `σ` lies in the upper
ramification group of `K` at the Herbrand function of the tower at `u`, up to `U ⊓ D.H m`. -/
theorem galoisHom_mem_upperRamificationGroup_iff_of_le [PerfectField K]
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    [IsNonarchimedeanLocalField (D.normField ⊤)] [IsNonarchimedeanLocalField (D.normExt U)]
    [FiniteDimensional (D.normField ⊤) (D.normExt U)] [IsGalois (D.normField ⊤) (D.normExt U)]
    {b : ℕ} (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    {m : ℕ} (hbm : b ≤ m) (hUm : U ⊔ D.H m = U ⊔ ⨅ n, D.H n)
    {u : RamificationIndexDomain} (hum : (u : ℝ) ≤ m)
    {ϖ' : 𝒪[D.normExt U]} (hϖ' : Irreducible ϖ')
    (hρϖ : D.ρ ^ D.d ^ m < ‖((ϖ' : D.normExt U) : tiltField p ℂ_[p])‖)
    (hτ : ∀ τ : D.normExt U ≃ₐ[D.normField ⊤] D.normExt U, τ = 1 ∨ ∃ x : 𝒪[D.normExt U],
      D.ρ ^ D.d ^ m < ‖((τ (x : D.normExt U) : D.normExt U) : tiltField p ℂ_[p]) - x‖)
    (σ : ↥(⨅ n, D.H n)) :
    D.galoisHom U σ ∈ upperRamificationGroup (D.normField ⊤) (D.normExt U) u ↔
      (σ : Field.absoluteGaloisGroup K) ∈
        localAbsoluteUpperRamificationGroup K (D.isUpperTower.towerHerbrand u) ⊔ (U ⊓ D.H m) := by
  have hH := D.isUpperTower
  -- the layers `D.field U m` over `D.field ⊤ m` as local fields
  have hO := hH.isOpen_inf hU m
  have hO' := D.isOpen_top_inf m
  have : FiniteDimensional K (D.field U m) := finiteDimensional_fixedField_of_isOpen hO
  have : FiniteDimensional K (D.field ⊤ m) := finiteDimensional_fixedField_of_isOpen hO'
  have : IsGalois K (D.field U m) :=
    isGalois_fixedField_of_isOpen (hVn := hH.normal_inf (U := U) m) hO
  have : IsGalois K (D.field ⊤ m) :=
    isGalois_fixedField_of_isOpen (hVn := hH.normal_inf (U := ⊤) m) hO'
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (D.field U m)
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (D.field U m)
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) (D.field U m)
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) (D.field U m)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (D.field ⊤ m)
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (D.field ⊤ m)
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) (D.field ⊤ m)
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) (D.field ⊤ m)
  have hLM : D.field ⊤ m ≤ D.field U m := fixedField_le (inf_le_inf_right _ le_top)
  let : Algebra (D.field ⊤ m) (D.field U m) :=
    (IntermediateField.inclusion hLM).toRingHom.toAlgebra
  have : IsScalarTower K (D.field ⊤ m) (D.field U m) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (D.field ⊤ m) (D.field U m) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension (D.field ⊤ m) (D.field U m) :=
    ValuativeExtension.of_isScalarTower (K := K)
  have : Module.Finite (D.field ⊤ m) (D.field U m) :=
    Module.Finite.of_restrictScalars_finite K _ _
  have : IsGalois (D.field ⊤ m) (D.field U m) := IsGalois.tower_top_of_isGalois K _ _
  have hM : (D.field U m).fixingSubgroup = U ⊓ D.H m := fixingSubgroup_fixedField_of_isOpen hO
  have hL : (D.field ⊤ m).fixingSubgroup = D.H m :=
    (fixingSubgroup_fixedField_of_isOpen hO').trans (top_inf_eq _)
  -- the restriction `ρ` from the group of the tower to `Gal(D.field U m / D.field ⊤ m)`
  have hG : (⨅ n, D.H n) ≤ (D.field ⊤ m).fixingSubgroup := hL ▸ iInf_le _ m
  set ρ := restrictNormalOfLE (M := D.field U m) hG
  have hρK (σ : ↥(⨅ n, D.H n)) : (ρ σ).restrictScalars K =
      AlgEquiv.restrictNormalHom (D.field U m) (σ : Field.absoluteGaloisGroup K) :=
    restrictScalars_restrictNormalOfLE hG σ
  have hker : ρ.ker = U.subgroupOf (⨅ n, D.H n) := by
    ext σ
    have h1 : (1 : D.field U m ≃ₐ[D.field ⊤ m] D.field U m).restrictScalars K = 1 := rfl
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← (AlgEquiv.restrictScalars_injective K).eq_iff,
      hρK, h1]
    exact (MonoidHom.mem_ker.symm.trans
      (SetLike.ext_iff.1 ((restrictNormalHom_ker (D.field U m)).trans hM) _)).trans
        (and_iff_left (Subgroup.mem_iInf.1 σ.property m))
  have hρ : Function.Surjective ρ := by
    intro τ
    obtain ⟨g, hg⟩ : ∃ g : Field.absoluteGaloisGroup K,
        AlgEquiv.restrictNormalHom (D.field U m) g = τ.restrictScalars K :=
      AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := D.field U m)
        (E := AlgebraicClosure K) (τ.restrictScalars K)
    -- `g` fixes `D.field ⊤ m`, so lies in `D.H m ≤ U ⊔ ⨅ n, D.H n`
    have hgH : g ∈ D.H m := by
      rw [← hL]
      refine (mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_
      have h := congrArg (fun f : D.field U m ≃ₐ[K] D.field U m ↦
        (f (IntermediateField.inclusion hLM ⟨x, hx⟩) : AlgebraicClosure K)) hg
      simp only [AlgEquiv.restrictScalars_apply] at h
      exact (AlgEquiv.restrictNormalHom_apply (D.field U m) g _).symm.trans
        (h.trans (congrArg Subtype.val (τ.commutes ⟨x, hx⟩)))
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_left.1
      (hUm ▸ Subgroup.mem_sup_right hgH : g ∈ U ⊔ ⨅ n, D.H n)
    refine ⟨⟨z, hz⟩, AlgEquiv.restrictScalars_injective K ?_⟩
    have hyM : y ∈ (AlgEquiv.restrictNormalHom (D.field U m)).ker := by
      rw [restrictNormalHom_ker, hM]
      refine ⟨hy, ?_⟩
      have h := mul_mem hgH (inv_mem (Subgroup.mem_iInf.1 hz m))
      rwa [← hyz, mul_inv_cancel_right] at h
    let r : Field.absoluteGaloisGroup K →* (D.field U m ≃ₐ[K] D.field U m) :=
      AlgEquiv.restrictNormalHom (D.field U m)
    have h := map_mul r y z
    have hy1 : r y = 1 := MonoidHom.mem_ker.1 hyM
    rw [hy1, one_mul] at h
    rw [hρK, ← hg, ← hyz]
    exact h.symm
  -- the isomorphism `e` of `Gal(D.field U m / D.field ⊤ m)` with the Galois group of the fields
  -- of norms, preserving the lower index
  let e : (D.field U m ≃ₐ[D.field ⊤ m] D.field U m) ≃*
      (D.normExt U ≃ₐ[D.normField ⊤] D.normExt U) :=
    (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq (hker.trans (D.ker_galoisHom hU).symm)).trans
        (QuotientGroup.quotientKerEquivOfSurjective _ (D.galoisHom_surjective hU)))
  have he₀ (σ : ↥(⨅ n, D.H n)) : e (ρ σ) = D.galoisHom U σ := by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).symm (ρ σ) =
        (σ : ↥(⨅ n, D.H n) ⧸ ρ.ker) := (MulEquiv.symm_apply_eq _).2 rfl
    simp only [e, MulEquiv.trans_apply]
    rw [h1, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  have he (τ) : IsLocalRing.lowerIndex 𝒪[D.normExt U] (e τ) =
      IsLocalRing.lowerIndex 𝒪[D.field U m] τ := by
    obtain ⟨σ, rfl⟩ := hρ τ
    rw [he₀, ← lowerIndex_restrictScalars (K := K) (ρ σ), hρK]
    exact (D.lowerIndex_restrictNormal_eq hU hb hbm hϖ' hρϖ σ (hτ _)).symm
  -- transport along `e`, then the Herbrand function of `D.field ⊤ m` over `K`
  rw [← map_upperRamificationGroup_of_lowerIndex e he, ← he₀]
  refine (Subgroup.mem_map_iff_mem (f := e.toMonoidHom) (by exact e.injective)).trans ?_
  have hv := comap_restrictScalarsHom_upperRamificationGroup K (D.field ⊤ m) (D.field U m)
    (herbrand K (D.field ⊤ m) u)
  rw [inverseHerbrand_herbrand] at hv
  have hc := Subgroup.comap_map_eq (AlgEquiv.restrictNormalHom (D.field U m))
    (localAbsoluteUpperRamificationGroup K (D.isUpperTower.towerHerbrand u))
  rw [restrictNormalHom_ker, hM] at hc
  rw [← hv, Subgroup.mem_comap, AlgEquiv.restrictScalarsHom_apply, hρK,
    ← map_restrictNormalHom_localAbsoluteUpperRamificationGroup (D.field U m),
    hH.herbrand_eq_towerHerbrand hL hum]
  exact Subgroup.mem_comap.symm.trans (SetLike.ext_iff.1 hc _)

/-- **Ramification of the fields of norms at finite level.** For `U` open and normal, at every large
enough level `m`, an element `σ` of the group `⨅ n, D.H n` of the tower acts on the field of norms
of `U` through the upper ramification group at `u` (over the field of norms of `⊤`) if and only if
`σ` lies in the upper ramification group of `K` at `D.isUpperTower.towerHerbrand u`, the value at
`u` of the Herbrand function of the tower, up to `U ⊓ D.H m` (a finite-level form of
[Wintenberger 1983, Cor. 3.3.6][Wintenberger1983]). -/
theorem exists_forall_galoisHom_mem_upperRamificationGroup_iff [PerfectField K]
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    [IsNonarchimedeanLocalField (D.normField ⊤)] [IsNonarchimedeanLocalField (D.normExt U)]
    [FiniteDimensional (D.normField ⊤) (D.normExt U)] [IsGalois (D.normField ⊤) (D.normExt U)]
    (u : RamificationIndexDomain) :
    ∃ m₀, ∀ m ≥ m₀, ∀ σ : ↥(⨅ n, D.H n),
      D.galoisHom U σ ∈ upperRamificationGroup (D.normField ⊤) (D.normExt U) u ↔
        (σ : Field.absoluteGaloisGroup K) ∈
          localAbsoluteUpperRamificationGroup K (D.isUpperTower.towerHerbrand u) ⊔
            (U ⊓ D.H m) := by
  obtain ⟨b, hb⟩ := exists_localAbsoluteUpperRamificationGroup_le K hU
  obtain ⟨m₁, hm₁⟩ := exists_sup_eq_sup_iInf hU D.isUpperTower.antitone fun n ↦
    Subgroup.isClosed_of_isOpen _ (D.isUpperTower.isOpen n)
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[D.normExt U]
  have hpos : 0 < ‖((ϖ' : D.normExt U) : tiltField p ℂ_[p])‖ :=
    norm_pos_iff.2 fun h ↦ hϖ'.ne_zero (Subtype.ext (Subtype.ext h))
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.1
    ((D.eventually_ρ_pow_lt hpos).and
      (D.eventually_forall_eq_one_or_exists_lt_norm_sub (U := U)))
  refine ⟨max (max b m₁) (max m₂ ⌈(u : ℝ)⌉₊), fun m hm σ ↦ ?_⟩
  obtain ⟨⟨hbm, hm₁m⟩, hm₂m, hum⟩ : (b ≤ m ∧ m₁ ≤ m) ∧ m₂ ≤ m ∧ ⌈(u : ℝ)⌉₊ ≤ m := by
    simpa only [ge_iff_le, max_le_iff] using hm
  exact D.galoisHom_mem_upperRamificationGroup_iff_of_le hU hb hbm (hm₁ m hm₁m)
    ((Nat.le_ceil _).trans (Nat.cast_le.2 hum)) hϖ' (hm₂ m hm₂m).1 (hm₂ m hm₂m).2 σ

end NormFieldData

end MixedChar

end LocalFieldReconstruction
