module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import LocalFieldReconstruction.MixedChar.NormField.Basic

/-!
# The norm ring of an upper tower inside the tilt

Let `D : LocalFieldReconstruction.MixedChar.NormFieldData K p` be an upper tower `D.H` of `K` of
degree `D.d = p ^ D.f` with a uniformizer of `K`, and `U` a subgroup of the absolute Galois group
of `K`; for `U` open and normal, the fixing subgroup of a finite Galois extension `F` of `K`, the
field `D.field U n`, fixed by `U ⊓ D.H n`, is the compositum of `F` with the `n`-th field of the
tower. The integers of `D.field U n`, embedded in `𝓞_ℂ_[p]`, and reduced modulo `D.ideal`, form
the subring `D.residueImage (D.field U n)` of `𝓞_ℂ_[p] ⧸ D.ideal`. The norm ring `D.normRing U`
of Wintenberger is the subring of the tilt `PreTilt 𝓞_ℂ_[p] p` of the elements `x` whose
projections `D.pr n x` lie in `D.residueImage (D.field U n)` for all large `n`.

Past a threshold `b` beyond which the upper ramification groups of `K` lie in `U`
(`LocalFieldReconstruction.MixedChar.exists_localAbsoluteUpperRamificationGroup_le`), two
congruences hold on the layer from `D.field U n` to `D.field U (n + 1)`, for `b ≤ n`. The norm
of an integer `y` of the upper field is congruent to its `D.d`-th power modulo `D.ideal`, since each
conjugate of `y` is (estimate (E1),
`LocalFieldReconstruction.MixedChar.IsUpperTower.norm_padicComplexEmbedding_sub_pow_lt`); and
every integer of the lower field is a norm modulo `D.ideal` (estimate (E2),
`LocalFieldReconstruction.MixedChar.IsUpperTower.exists_norm_padicComplexEmbedding_norm_sub_le`).
So `D.d`-th powers map `D.residueImage (D.field U (n + 1))` onto `D.residueImage (D.field U n)`.
The first congruence makes membership downward closed above `b`, so that an element of the norm
ring has all its projections of index at least `b` in place; the second, with the inverse limit
description of the tilt (`LocalFieldReconstruction.MixedChar.NormFieldData.exists_pr_eq`), lifts
every element of `D.residueImage (D.field U n)` to the norm ring.

## Main definitions

* `LocalFieldReconstruction.MixedChar.integerImage K p M`: the integers of an intermediate field
  `M` of `AlgebraicClosure K`, embedded in `𝓞_ℂ_[p]`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.residueImage`: their reduction modulo
  `D.ideal`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.field`: the field fixed by `U ⊓ D.H n`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.normRing`: the norm ring of `U`.

## Main statements

* `LocalFieldReconstruction.MixedChar.NormFieldData.pow_mem_residueImage_and_exists_pow_eq`: the
  `D.d`-th power maps the reduced integers of `D.field U (n + 1)` onto those of `D.field U n`, for
  `b ≤ n`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.mem_normRing_iff`: for `b ≤ n`, `x` lies in
  the norm ring if and only if `D.pr m x ∈ D.residueImage (D.field U m)` for all `m ≥ n`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.exists_mem_normRing_pr_eq`: for `b ≤ n`,
  every element of `D.residueImage (D.field U n)` is `D.pr n x` for some `x` in the norm ring.
* `LocalFieldReconstruction.MixedChar.NormFieldData.normRing_anti`: the norm ring decreases as `U`
  grows.

## Implementation notes

* The norm ring is defined by eventual membership (`Filter.atTop`), not by membership from a
  chosen threshold on: the definition then needs no threshold, no hypothesis on `U`, and is a
  subring with no work. Membership from every index past a threshold is a theorem
  (`NormFieldData.mem_normRing_iff`), and antitonicity in `U` holds with no hypothesis.
* The layer estimates are stated for intermediate fields carrying local-field structures as
  instance arguments (`NormFieldData.exists_mk_eq_pow_of_norm`, `NormFieldData.exists_norm_sub_le`);
  `NormFieldData.pow_mem_residueImage_and_exists_pow_eq` supplies Tau Ceti's structures
  (`TauCeti.finiteIntermediateFieldValuativeRel`) for the fields `D.field U n`, once for both
  congruences.

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification IntermediateField

namespace LocalFieldReconstruction.MixedChar

section IntegerImage

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [FinitePadicExtension K p]

/-- The integers of an intermediate field `M` of `AlgebraicClosure K`, as a subring of
`𝓞_ℂ_[p]`: the elements `padicComplexEmbedding K p y` for `y ∈ M`, which then has norm at most
`1`. -/
noncomputable def integerImage (M : IntermediateField K (AlgebraicClosure K)) : Subring 𝓞_ℂ_[p] :=
  (M.toSubalgebra.toSubring.map (padicComplexEmbedding K p).toRingHom).comap
    (𝓞_ℂ_[p]).subtype

variable {K p}

theorem mem_integerImage {M : IntermediateField K (AlgebraicClosure K)} {a : 𝓞_ℂ_[p]} :
    a ∈ integerImage K p M ↔ ∃ y ∈ M, padicComplexEmbedding K p y = a := by
  simp [integerImage]

/-- `LocalFieldReconstruction.MixedChar.integerImage K p` is monotone. -/
theorem integerImage_mono {M M' : IntermediateField K (AlgebraicClosure K)} (h : M ≤ M') :
    integerImage K p M ≤ integerImage K p M' := fun _ ha ↦ by
  obtain ⟨y, hy, hya⟩ := mem_integerImage.1 ha
  exact mem_integerImage.2 ⟨y, h hy, hya⟩

end IntegerImage

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

/-- The reduction modulo `D.ideal` of the integers of `M`. -/
noncomputable def residueImage (M : IntermediateField K (AlgebraicClosure K)) :
    Subring (𝓞_ℂ_[p] ⧸ D.ideal) :=
  (integerImage K p M).map (Ideal.Quotient.mk D.ideal)

theorem mem_residueImage {M : IntermediateField K (AlgebraicClosure K)}
    {w : 𝓞_ℂ_[p] ⧸ D.ideal} :
    w ∈ D.residueImage M ↔ ∃ a ∈ integerImage K p M, Ideal.Quotient.mk D.ideal a = w :=
  Subring.mem_map

theorem residueImage_mono {M M' : IntermediateField K (AlgebraicClosure K)} (h : M ≤ M') :
    D.residueImage M ≤ D.residueImage M' := fun _ hw ↦ by
  obtain ⟨a, ha, rfl⟩ := D.mem_residueImage.1 hw
  exact D.mem_residueImage.2 ⟨a, integerImage_mono h ha, rfl⟩

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The field fixed by `U ⊓ D.H n`: for `U` the fixing subgroup of a finite Galois extension `F`,
the compositum of `F` with the `n`-th field of the tower. -/
noncomputable def field (U : Subgroup (Field.absoluteGaloisGroup K)) (n : ℕ) :
    IntermediateField K (AlgebraicClosure K) :=
  fixedField (U ⊓ D.H n)

/-- The norm ring of `U`: the elements `x` of the tilt with `D.pr n x` in the reduced integers of
`D.field U n` for all large `n` ([Wintenberger 1983, §2.2][Wintenberger1983]). -/
noncomputable def normRing (U : Subgroup (Field.absoluteGaloisGroup K)) :
    Subring (PreTilt 𝓞_ℂ_[p] p) where
  carrier := {x | ∀ᶠ n in Filter.atTop, D.pr n x ∈ D.residueImage (D.field U n)}
  zero_mem' := Filter.Eventually.of_forall fun _ ↦ by simp
  one_mem' := Filter.Eventually.of_forall fun _ ↦ by simp
  add_mem' hx hy := (hx.and hy).mono fun _ h ↦ by simpa using add_mem h.1 h.2
  mul_mem' hx hy := (hx.and hy).mono fun _ h ↦ by simpa using mul_mem h.1 h.2
  neg_mem' hx := hx.mono fun _ h ↦ by simpa using neg_mem h

theorem mem_normRing_iff_eventually {U : Subgroup (Field.absoluteGaloisGroup K)}
    {x : PreTilt 𝓞_ℂ_[p] p} :
    x ∈ D.normRing U ↔ ∀ᶠ n in Filter.atTop, D.pr n x ∈ D.residueImage (D.field U n) :=
  Iff.rfl

/-- The norm ring decreases as `U` grows: the fields `D.field U n` do. -/
theorem normRing_anti {U U' : Subgroup (Field.absoluteGaloisGroup K)} (h : U ≤ U') :
    D.normRing U' ≤ D.normRing U := fun _ hx ↦
  hx.mono fun _ hn ↦ D.residueImage_mono (fixedField_le (inf_le_inf_right _ h)) hn

section Layer

variable {U : Subgroup (Field.absoluteGaloisGroup K)} {b n : ℕ}
  {M M' : IntermediateField K (AlgebraicClosure K)}
  [FiniteDimensional K M] [IsGalois K M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [ValuativeExtension K M]
  [FiniteDimensional K M'] [IsGalois K M'] [ValuativeRel M'] [TopologicalSpace M']
  [IsNonarchimedeanLocalField M'] [ValuativeExtension K M']
  [Algebra M M'] [IsScalarTower K M M'] [IsScalarTower M M' (AlgebraicClosure K)]

/-- The norm congruence on a layer: for an integer `y` of `M'`, the norm of `y` to `M` is congruent
to `y ^ D.d` modulo `D.ideal`, as each of its `D.d` conjugates is congruent to `y` (estimate
(E1)). -/
theorem exists_mk_eq_pow_of_norm
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ D.H n)
    (hM' : M'.fixingSubgroup = U ⊓ D.H (n + 1)) (y : M')
    (hy : ‖padicComplexEmbedding K p y‖ ≤ 1) :
    ∃ a : 𝓞_ℂ_[p],
      (a : ℂ_[p]) = padicComplexEmbedding K p ((Algebra.norm M y : M) : AlgebraicClosure K) ∧
      Ideal.Quotient.mk D.ideal a =
        Ideal.Quotient.mk D.ideal ⟨_, PadicComplexInt.mem_iff_norm_le_one.2 hy⟩ ^ D.d := by
  have hH := D.isUpperTower
  have : CharZero K := FinitePadicExtension.charZero K p
  have : FiniteDimensional M M' := Module.Finite.of_restrictScalars_finite K M M'
  have : IsGalois M M' := IsGalois.tower_top_of_isGalois K M M'
  have hd : Fintype.card (M' ≃ₐ[M] M') = D.d := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hH.finrank_layer hb hn hM hM']
  have hclose : ∀ τ : M' ≃ₐ[M] M', ‖padicComplexEmbedding K p ((τ y : M') : AlgebraicClosure K) -
      padicComplexEmbedding K p y‖ < D.ρ := by
    intro τ
    have h := hH.norm_padicComplexEmbedding_sub_pow_lt hb hn hM hM' D.irreducible τ hy
    rw [map_sub] at h
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) D.ρ_nonneg D.d_pos.ne', D.ρ_pow_d]
    exact h
  have hint : ∀ τ : M' ≃ₐ[M] M',
      ‖padicComplexEmbedding K p ((τ y : M') : AlgebraicClosure K)‖ ≤ 1 := by
    intro τ
    rw [← sub_add_cancel (padicComplexEmbedding K p ((τ y : M') : AlgebraicClosure K))
      (padicComplexEmbedding K p y)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((hclose τ).le.trans D.ρ_lt_one.le) hy)
  let c : (M' ≃ₐ[M] M') → 𝓞_ℂ_[p] := fun τ ↦
    ⟨_, PadicComplexInt.mem_iff_norm_le_one.2 (hint τ)⟩
  refine ⟨∏ τ, c τ, ?_, ?_⟩
  · rw [coe_algebraNorm_eq_prod, map_prod]
    push_cast
    rfl
  · rw [map_prod, ← hd, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun τ _ ↦ (Ideal.Quotient.eq).2 ?_
    rw [mem_ideal]
    push_cast
    exact (hclose τ).le

/-- Every integer of `M` is congruent modulo `D.ideal` to the norm of an integer of `M'` (estimate
(E2)). -/
theorem exists_norm_sub_le
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    (hn : b ≤ n) (hM : M.fixingSubgroup = U ⊓ D.H n)
    (hM' : M'.fixingSubgroup = U ⊓ D.H (n + 1)) {z : M}
    (hz : ‖padicComplexEmbedding K p z‖ ≤ 1) :
    ∃ y : M', ‖padicComplexEmbedding K p y‖ ≤ 1 ∧
      ‖padicComplexEmbedding K p ((Algebra.norm M y : M) : AlgebraicClosure K) -
        padicComplexEmbedding K p z‖ ≤ D.ρ := by
  obtain ⟨y, hy, h⟩ :=
    D.isUpperTower.exists_norm_padicComplexEmbedding_norm_sub_le hb hn hM hM' D.irreducible hz
  rw [map_sub] at h
  exact ⟨y, hy, h.trans D.r_le_ρ⟩

end Layer

section Threshold

variable {U : Subgroup (Field.absoluteGaloisGroup K)} {b : ℕ}

/-- For `b ≤ n`, the `D.d`-th power maps the reduced integers of `D.field U (n + 1)` onto those of
`D.field U n`. -/
theorem pow_mem_residueImage_and_exists_pow_eq
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {n : ℕ} (hn : b ≤ n) :
    (∀ w ∈ D.residueImage (D.field U (n + 1)), w ^ D.d ∈ D.residueImage (D.field U n)) ∧
      ∀ w ∈ D.residueImage (D.field U n),
        ∃ w' ∈ D.residueImage (D.field U (n + 1)), w' ^ D.d = w := by
  have hH := D.isUpperTower
  have : CharZero K := FinitePadicExtension.charZero K p
  have hO := hH.isOpen_inf hU n
  have hO' := hH.isOpen_inf hU (n + 1)
  have hN : (U ⊓ D.H n).Normal := hH.normal_inf n
  have hN' : (U ⊓ D.H (n + 1)).Normal := hH.normal_inf (n + 1)
  have : FiniteDimensional K (D.field U n) := finiteDimensional_fixedField_of_isOpen hO
  have : IsGalois K (D.field U n) := isGalois_fixedField_of_isOpen (hVn := hN) hO
  have : FiniteDimensional K (D.field U (n + 1)) := finiteDimensional_fixedField_of_isOpen hO'
  have : IsGalois K (D.field U (n + 1)) := isGalois_fixedField_of_isOpen (hVn := hN') hO'
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (D.field U n)
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (D.field U n)
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) (D.field U n)
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) (D.field U n)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (D.field U (n + 1))
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (D.field U (n + 1))
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    (D.field U (n + 1))
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) (D.field U (n + 1))
  let : Algebra (D.field U n) (D.field U (n + 1)) :=
    (IntermediateField.inclusion (hH.fixedField_inf_le_succ U n)).toRingHom.toAlgebra
  have : IsScalarTower K (D.field U n) (D.field U (n + 1)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (D.field U n) (D.field U (n + 1)) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hM : (D.field U n).fixingSubgroup = U ⊓ D.H n := fixingSubgroup_fixedField_of_isOpen hO
  have hM' : (D.field U (n + 1)).fixingSubgroup = U ⊓ D.H (n + 1) :=
    fixingSubgroup_fixedField_of_isOpen hO'
  constructor
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := D.mem_residueImage.1 hw
    obtain ⟨y, hy, hya⟩ := mem_integerImage.1 ha
    have hy1 : ‖padicComplexEmbedding K p y‖ ≤ 1 :=
      hya ▸ PadicComplexInt.mem_iff_norm_le_one.1 a.property
    obtain ⟨c, hc, hca⟩ := D.exists_mk_eq_pow_of_norm hb hn hM hM' ⟨y, hy⟩ hy1
    refine D.mem_residueImage.2
      ⟨c, mem_integerImage.2 ⟨_, (Algebra.norm _ _ : D.field U n).property, hc.symm⟩, ?_⟩
    rw [hca]
    congr 2
    exact Subtype.ext hya
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := D.mem_residueImage.1 hw
    obtain ⟨z, hz, hza⟩ := mem_integerImage.1 ha
    have hz1 : ‖padicComplexEmbedding K p z‖ ≤ 1 :=
      hza ▸ PadicComplexInt.mem_iff_norm_le_one.1 a.property
    obtain ⟨y, hy, hyz⟩ := D.exists_norm_sub_le hb hn hM hM' (z := ⟨z, hz⟩) hz1
    obtain ⟨c, hc, hca⟩ := D.exists_mk_eq_pow_of_norm hb hn hM hM' y hy
    refine ⟨Ideal.Quotient.mk D.ideal ⟨_, PadicComplexInt.mem_iff_norm_le_one.2 hy⟩,
      D.mem_residueImage.2 ⟨_, mem_integerImage.2 ⟨y, y.property, rfl⟩, rfl⟩, ?_⟩
    rw [← hca, Ideal.Quotient.eq, mem_ideal]
    push_cast
    rw [hc, ← hza]
    exact hyz

/-- Membership of the projections is downward closed above `b`. -/
theorem pr_mem_of_pr_succ_mem
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {n : ℕ} (hn : b ≤ n)
    {x : PreTilt 𝓞_ℂ_[p] p} (hx : D.pr (n + 1) x ∈ D.residueImage (D.field U (n + 1))) :
    D.pr n x ∈ D.residueImage (D.field U n) := by
  rw [← D.pr_succ_pow]
  exact (D.pow_mem_residueImage_and_exists_pow_eq hU hb hn).1 _ hx

/-- Membership of the projections is downward closed above `b`, over several steps. -/
theorem pr_mem_of_le
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {n m : ℕ} (hn : b ≤ n)
    (hnm : n ≤ m) {x : PreTilt 𝓞_ℂ_[p] p} (hx : D.pr m x ∈ D.residueImage (D.field U m)) :
    D.pr n x ∈ D.residueImage (D.field U n) := by
  revert hx
  induction m, hnm using Nat.le_induction with
  | base => exact id
  | succ m hnm ih => exact fun hx ↦ ih (D.pr_mem_of_pr_succ_mem hU hb (hn.trans hnm) hx)

/-- An element of the norm ring has its projections of index at least `b` in place. -/
theorem pr_mem_of_mem_normRing
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {n : ℕ} (hn : b ≤ n)
    {x : PreTilt 𝓞_ℂ_[p] p} (hx : x ∈ D.normRing U) :
    D.pr n x ∈ D.residueImage (D.field U n) := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hx
  exact D.pr_mem_of_le hU hb hn (le_max_left n m) (hm _ (le_max_right n m))

/-- For `b ≤ n`, `x` lies in the norm ring exactly when its projections of index at least `n` are
in place. -/
theorem mem_normRing_iff
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {n : ℕ} (hn : b ≤ n)
    {x : PreTilt 𝓞_ℂ_[p] p} :
    x ∈ D.normRing U ↔ ∀ m, n ≤ m → D.pr m x ∈ D.residueImage (D.field U m) :=
  ⟨fun hx _ hm ↦ D.pr_mem_of_mem_normRing hU hb (hn.trans hm) hx,
    fun h ↦ Filter.eventually_atTop.2 ⟨n, h⟩⟩

/-- For `b ≤ n`, every reduced integer of `D.field U n` is the `n`-th projection of an element of
the norm ring: lift it step by step through the surjective `D.d`-th powers, then to the tilt. -/
theorem exists_mem_normRing_pr_eq
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {n : ℕ} (hn : b ≤ n)
    {z : 𝓞_ℂ_[p] ⧸ D.ideal} (hz : z ∈ D.residueImage (D.field U n)) :
    ∃ x ∈ D.normRing U, D.pr n x = z := by
  classical
  have hstep := fun m (hm : b ≤ m) ↦ (D.pow_mem_residueImage_and_exists_pow_eq hU hb hm).2
  let g : ℕ → 𝓞_ℂ_[p] ⧸ D.ideal → 𝓞_ℂ_[p] ⧸ D.ideal := fun m w ↦
    if h : ∃ w' ∈ D.residueImage (D.field U (m + 1)), w' ^ D.d = w then h.choose else 0
  let s : ℕ → 𝓞_ℂ_[p] ⧸ D.ideal := fun k ↦ Nat.rec z (fun k w ↦ g (n + k) w) k
  have hs (k : ℕ) : s (k + 1) = g (n + k) (s k) := rfl
  have hmem : ∀ k, s k ∈ D.residueImage (D.field U (n + k)) := by
    intro k
    induction k with
    | zero => exact hz
    | succ k ih =>
      have h := hstep (n + k) (by omega) (s k) ih
      rw [hs]
      simp only [g, h, ↓reduceDIte]
      exact h.choose_spec.1
  have hsucc : ∀ k, s (k + 1) ^ D.d = s k := by
    intro k
    have h := hstep (n + k) (by omega) (s k) (hmem k)
    rw [hs]
    simp only [g, h, ↓reduceDIte]
    exact h.choose_spec.2
  obtain ⟨x, hx⟩ := D.exists_pr_eq (fun m ↦ s (m - n)) n fun m hm ↦ by
    rw [show m + 1 - n = m - n + 1 by omega]
    exact hsucc _
  refine ⟨x, (D.mem_normRing_iff hU hb hn).2 fun m hm ↦ ?_, by
    have h := hx n le_rfl
    rwa [Nat.sub_self] at h⟩
  rw [hx m hm]
  have h := hmem (m - n)
  rwa [Nat.add_sub_cancel' hm] at h

end Threshold

end NormFieldData

end LocalFieldReconstruction.MixedChar
