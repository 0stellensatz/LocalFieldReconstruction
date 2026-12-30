module

public import Mathlib
public import LocalFieldReconstruction.MixedChar.NormField.Action

/-!
# Faithfulness of the Galois action on the norm ring

Let `D : LocalFieldReconstruction.MixedChar.NormFieldData K p` be an upper tower of `K` of degree
`D.d = p ^ D.f` with a uniformizer `D.π` of `K`, and `U` an open normal subgroup of the absolute
Galois group of `K`, with norm ring `D.normRing U` inside the tilt `PreTilt 𝓞_ℂ_[p] p`. Write
`D.completionField U` for the closure in `ℂ_[p]` of the union of the fields `D.field U n`, embedded
by `LocalFieldReconstruction.padicComplexEmbedding K p`: the completion of the union of the
composita of the tower with the fixed field of `U`.

The untilt of the `D.d ^ n`-th root of an element of the norm ring lies in `D.completionField U`:
it is the limit of the `D.d ^ m`-th powers of integers of `D.field U (n + m)` congruent modulo
`D.ideal` to the untilts of the `D.d ^ (n + m)`-th roots. Conversely, every element of norm at most
`1` of `D.completionField U` is congruent modulo `D.ideal`, the elements of norm at most `D.ρ`, to
the untilt of such a root. Past the threshold of `U`, the field `D.field U (n + 1)` contains an
element `c` with `D.ρ ≤ ‖c‖ < 1`, a uniformizer, as it is totally ramified of degree `D.d` over
`D.field U n`. These give the faithfulness of the Galois action on the norm ring
([Wintenberger 1983, Lem. 3.1.3.1][Wintenberger1983]): an element `σ` of `D.H 1` acting trivially on
`D.normRing U` fixes a uniformizer `c` of `D.field ⊤ 1`, and every element `y` of norm at most `1`
of `D.completionField U` is `z + c * w`, with `z` fixed by `σ` and `w` again of norm at most `1`;
so `σ` moves `y` by at most `‖c‖ ^ k` for every `k`, fixes `D.completionField U`, hence every
field `D.field U n`, and lies in `U`.

## Main definitions

* `LocalFieldReconstruction.MixedChar.NormFieldData.completionField`: the closure in `ℂ_[p]` of the
  union of the fields `D.field U n`.

## Main statements

* `LocalFieldReconstruction.MixedChar.NormFieldData.untilt_iterate_mem_completionField`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.untilt_mem_completionField`: the untilts of the
  `D.d ^ n`-th roots of the elements of the norm ring lie in `D.completionField U`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.exists_mem_normRing_norm_sub_le`: they are
  dense modulo `D.ideal` in the unit ball of `D.completionField U`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.mem_inf_of_forall_smul_eq`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.mem_of_forall_smul_eq`: an element of `D.H 1`
  acting trivially on the norm ring of `U` lies in `U ⊓ D.H n` for every `n`, so in `U`.

## Implementation notes

* The norm ring is not closed under `D.d`-th roots: it is the ring of integers of a local field of
  characteristic `p`, not a perfect ring, and the root of `x` has its projection of index `n` in
  the reduced integers of `D.field U (n + 1)` only
  (`LocalFieldReconstruction.MixedChar.NormFieldData.pr_iterate_frobeniusEquiv_symm`). For the same
  reason the untilts of the elements of the norm ring are not dense modulo `D.ideal` in the unit
  ball of `D.completionField U`. The approximation therefore uses the untilts of the
  `D.d ^ n`-th roots of the elements of the norm ring, all of them fixed by `σ` when the norm ring
  is.
* `D.completionField U` is a `Subfield`, the topological closure
  (`Subfield.topologicalClosure`) of the supremum of the images of the fields `D.field U n`, so
  that the division `(y - z) / c` stays in it.
* Only the ramification index of `D.field ⊤ 1` over `K` is used, through the total ramification
  of the layers (`LocalFieldReconstruction.MixedChar.IsUpperTower.ramificationIndex_layer`); no
  conversion between lower and upper numberings is needed.

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification IntermediateField PreTilt

namespace LocalFieldReconstruction.MixedChar

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

/-- Taking `D.d ^ k`-th roots shifts the projections: `D.pr n` of the `D.d ^ k`-th root of `x` is
`D.pr (n + k) x`. -/
theorem pr_iterate_frobeniusEquiv_symm (n k : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) :
    D.pr n ((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[D.f * k] x) = D.pr (n + k) x := by
  rw [pr_apply, pr_apply, ← Function.iterate_add_apply, ← mul_add]

/-- The completion of the union of the fields `D.field U n`, embedded in `ℂ_[p]`: the closure of
the union of their images under `padicComplexEmbedding K p`. -/
noncomputable def completionField (U : Subgroup (Field.absoluteGaloisGroup K)) : Subfield ℂ_[p] :=
  (⨆ n, (D.field U n).toSubfield.map (padicComplexEmbedding K p).toRingHom).topologicalClosure

omit [Fact p.Prime] [FinitePadicExtension K p] in
theorem field_mono (U : Subgroup (Field.absoluteGaloisGroup K)) : Monotone (D.field U) :=
  monotone_nat_of_le_succ fun n ↦ D.isUpperTower.fixedField_inf_le_succ U n

theorem padicComplexEmbedding_mem_completionField {U : Subgroup (Field.absoluteGaloisGroup K)}
    {n : ℕ} {y : AlgebraicClosure K} (hy : y ∈ D.field U n) :
    padicComplexEmbedding K p y ∈ D.completionField U :=
  Subfield.le_topologicalClosure _ <| (le_iSup (fun n ↦ (D.field U n).toSubfield.map
    (padicComplexEmbedding K p).toRingHom) n) (Subfield.mem_map.2 ⟨y, hy, rfl⟩)

/-- A point of `D.completionField U` is approximated within any `ε > 0` by the image of an element
of some `D.field U n`. -/
theorem exists_dist_lt_of_mem_completionField {U : Subgroup (Field.absoluteGaloisGroup K)}
    {y : ℂ_[p]} (hy : y ∈ D.completionField U) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ z ∈ D.field U n, dist y (padicComplexEmbedding K p z) < ε := by
  rw [← SetLike.mem_coe, completionField, Subfield.coe_topologicalClosure,
    Metric.mem_closure_iff] at hy
  obtain ⟨w, hw, hyw⟩ := hy ε hε
  have hdir : Directed (· ≤ ·) fun n ↦ (D.field U n).toSubfield.map
      (padicComplexEmbedding K p).toRingHom :=
    Monotone.directed_le fun _ _ h ↦ (Subfield.gc_map_comap _).monotone_l fun _ hx ↦
      D.field_mono U h hx
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hdir).1 hw
  obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 hn
  exact ⟨n, z, hz, hyw⟩

private theorem norm_sub_le_max' {x y : ℂ_[p]} : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max _ _

/-- In `𝓞_ℂ_[p]`, a multiple of `a` has norm at most `‖a‖`. -/
private theorem norm_le_of_dvd {a b : 𝓞_ℂ_[p]} (h : a ∣ b) :
    ‖(b : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ := by
  obtain ⟨t, rfl⟩ := h
  rw [Subring.coe_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicComplexInt.mem_iff_norm_le_one.1 t.property)

/-- The untilt of the `D.d ^ n`-th root of an element `x` of the norm ring lies in
`D.completionField U`. For `J` large it is the `D.d ^ J`-th power of the untilt of the
`D.d ^ (J + n)`-th root of `x`, congruent modulo `D.ideal` to an integer `a` of
`D.field U (J + n)`; so it is the limit of the powers `a ^ D.d ^ J`, which lie in
`D.field U (J + n)`. -/
theorem untilt_iterate_mem_completionField {U : Subgroup (Field.absoluteGaloisGroup K)}
    {x : PreTilt 𝓞_ℂ_[p] p} (hx : x ∈ D.normRing U) (n : ℕ) :
    ((((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[D.f * n] x).untilt : 𝓞_ℂ_[p]) : ℂ_[p]) ∈
      D.completionField U := by
  have hp := (Fact.out : p.Prime)
  set φ := frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p
  obtain ⟨k, hk⟩ := D.exists_mk_pow_eq
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hx
  rw [← SetLike.mem_coe, completionField, Subfield.coe_topologicalClosure,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.one_lt) : (p : ℝ)⁻¹ < 1)
  set J := m₀ + k + j with hJ
  have hfJ : J ≤ D.f * J := Nat.le_mul_of_pos_left J D.f_pos
  -- step 1: the projection of index `J + n` is the class of an integer `a` of `D.field U (J + n)`
  obtain ⟨a, ha, hax⟩ := D.mem_residueImage.1 (hm₀ (J + n) (by omega))
  obtain ⟨z, hz, hza⟩ := mem_integerImage.1 ha
  set u := (φ.symm^[D.f * J] (φ.symm^[D.f * n] x)).untilt with hu_def
  have hu : Ideal.Quotient.mk D.ideal u = Ideal.Quotient.mk D.ideal a := by
    rw [hax, pr_apply, mul_add, Function.iterate_add_apply]
  -- step 2: `u ^ D.d ^ J` and `a ^ D.d ^ J` are congruent modulo `p ^ (D.f * J - k + 1)`
  have hdvd : (p : 𝓞_ℂ_[p]) ∣ u ^ p ^ k - a ^ p ^ k := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    exact hk u a (Ideal.Quotient.eq.1 hu) k le_rfl
  have hdvd' := dvd_sub_pow_of_dvd_sub hdvd (D.f * J - k)
  rw [← pow_mul, ← pow_mul, ← pow_add, show k + (D.f * J - k) = D.f * J by omega, hu_def,
    untilt_iterate_frobeniusEquiv_symm_pow] at hdvd'
  -- step 3: the norm estimate
  refine ⟨padicComplexEmbedding K p (z ^ p ^ (D.f * J)), ?_, ?_⟩
  · exact (le_iSup (fun n ↦ (D.field U n).toSubfield.map (padicComplexEmbedding K p).toRingHom)
      (J + n)) (Subfield.mem_map.2 ⟨_, pow_mem hz _, rfl⟩)
  · rw [dist_eq_norm, map_pow, hza]
    have h := norm_le_of_dvd hdvd'
    push_cast at h
    rw [norm_pow, PadicComplex.norm_p] at h
    refine h.trans_lt (lt_of_le_of_lt ?_ hj)
    exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀
      (Nat.one_lt_cast.2 hp.one_lt)).le (by omega)

/-- The untilt of an element of the norm ring lies in `D.completionField U`. -/
theorem untilt_mem_completionField {U : Subgroup (Field.absoluteGaloisGroup K)}
    {x : PreTilt 𝓞_ℂ_[p] p} (hx : x ∈ D.normRing U) :
    ((x.untilt : 𝓞_ℂ_[p]) : ℂ_[p]) ∈ D.completionField U := by
  simpa using D.untilt_iterate_mem_completionField hx 0

/-- Every element `y` of norm at most `1` of `D.completionField U` is congruent modulo `D.ideal`
to the untilt of a `D.d ^ n`-th root of an element of the norm ring: approximate `y` by an integer
`a` of `D.field U n`, with `n` past the threshold, and lift the class of `a` to the norm ring
(`LocalFieldReconstruction.MixedChar.NormFieldData.exists_mem_normRing_pr_eq`). -/
theorem exists_mem_normRing_norm_sub_le {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] {y : ℂ_[p]}
    (hy : y ∈ D.completionField U) (hy1 : ‖y‖ ≤ 1) :
    ∃ x ∈ D.normRing U, ∃ n, ‖y - ((((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[D.f * n]
      x).untilt : 𝓞_ℂ_[p]) : ℂ_[p])‖ ≤ D.ρ := by
  obtain ⟨b, hb⟩ := exists_localAbsoluteUpperRamificationGroup_le K hU
  obtain ⟨m, z, hz, hyz⟩ := D.exists_dist_lt_of_mem_completionField hy D.ρ_pos
  rw [dist_eq_norm] at hyz
  have hz1 : ‖padicComplexEmbedding K p z‖ ≤ 1 := by
    rw [← sub_sub_cancel y (padicComplexEmbedding K p z)]
    exact norm_sub_le_max'.trans (max_le hy1 (hyz.le.trans D.ρ_lt_one.le))
  let a : 𝓞_ℂ_[p] := ⟨_, PadicComplexInt.mem_iff_norm_le_one.2 hz1⟩
  have ha : a ∈ integerImage K p (D.field U (max m b)) :=
    mem_integerImage.2 ⟨z, D.field_mono U (le_max_left m b) hz, rfl⟩
  obtain ⟨x, hx, hxa⟩ := D.exists_mem_normRing_pr_eq hU hb (le_max_right m b)
    (D.mem_residueImage.2 ⟨a, ha, rfl⟩)
  refine ⟨x, hx, max m b, ?_⟩
  rw [pr_apply, Ideal.Quotient.eq, mem_ideal] at hxa
  push_cast at hxa
  rw [← sub_add_sub_cancel y (padicComplexEmbedding K p z)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hyz.le ?_)
  rw [norm_sub_rev]
  exact hxa

/-- Past the threshold `b`, the field `D.field U (n + 1)` has an element `c` with
`D.ρ ≤ ‖c‖ < 1` in `ℂ_[p]`: a uniformizer. Its ramification index over `K` is at least `D.d`, as
it is totally ramified of degree `D.d` over `D.field U n`
(`LocalFieldReconstruction.MixedChar.IsUpperTower.ramificationIndex_layer`), so that the
`D.d`-th power of a uniformizer divides `D.π`. -/
theorem exists_mem_field_ρ_le_norm_lt_one {U : Subgroup (Field.absoluteGaloisGroup K)} {b : ℕ}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {n : ℕ} (hn : b ≤ n) :
    ∃ c ∈ D.field U (n + 1), D.ρ ≤ ‖padicComplexEmbedding K p c‖ ∧
      ‖padicComplexEmbedding K p c‖ < 1 := by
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
  have : ValuativeExtension (D.field U n) (D.field U (n + 1)) :=
    ValuativeExtension.of_isScalarTower (K := K)
  have hM : (D.field U n).fixingSubgroup = U ⊓ D.H n := fixingSubgroup_fixedField_of_isOpen hO
  have hM' : (D.field U (n + 1)).fixingSubgroup = U ⊓ D.H (n + 1) :=
    fixingSubgroup_fixedField_of_isOpen hO'
  -- step 1: the ramification index of `D.field U (n + 1)` over `K` is at least `D.d`
  have he : D.d ≤ ramificationIndex K (D.field U (n + 1)) := by
    rw [ramificationIndex_tower (K := K) (L := D.field U n) (D.field U (n + 1)),
      hH.ramificationIndex_layer hb hn hM hM']
    exact Nat.le_mul_of_pos_left _ ramificationIndex_pos
  -- step 2: the `D.d`-th power of a uniformizer `ϖ` divides `D.π`
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[D.field U (n + 1)]
  have hdvd : ϖ ^ D.d ∣ algebraMap 𝒪[K] 𝒪[D.field U (n + 1)] D.π := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, addVal_algebraMap,
      IsDiscreteValuationRing.addVal_uniformizer D.irreducible]
    simpa using he
  have hint := Valuation.integer.integers (valuation (D.field U (n + 1)))
  -- step 3: in `ℂ_[p]`, `D.r ≤ ‖ϖ‖ ^ D.d` and `‖ϖ‖ < 1`
  have hle := (valuation_le_valuation_iff_norm_le (p := p) (D.field U (n + 1)).val _ _).1
    (hint.dvd_iff_le.1 hdvd)
  have hlt := (valuation_lt_valuation_iff_norm_lt (p := p) (D.field U (n + 1)).val _ 1).1
    (hint.valuation_irreducible_lt_one hϖ)
  rw [map_one, map_one, norm_one] at hlt
  have e : (D.field U (n + 1)).val (algebraMap 𝒪[D.field U (n + 1)] (D.field U (n + 1))
      (algebraMap 𝒪[K] 𝒪[D.field U (n + 1)] D.π)) = algebraMap K (AlgebraicClosure K) D.π :=
    (D.field U (n + 1)).val.commutes (D.π : K)
  rw [e, map_pow, map_pow, map_pow, norm_pow, ← r, ← D.ρ_pow_d] at hle
  exact ⟨_, (algebraMap 𝒪[D.field U (n + 1)] (D.field U (n + 1)) ϖ).property,
    (pow_le_pow_iff_left₀ D.ρ_nonneg (norm_nonneg _) D.d_pos.ne').1 hle, hlt⟩

/-- An element `τ` of the Galois group fixing the norm ring fixes the untilts of the `D.d ^ n`-th
roots of its elements. -/
theorem smul_untilt_iterate_eq {U : Subgroup (Field.absoluteGaloisGroup K)}
    {τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p} (h : ∀ x ∈ D.normRing U, τ • x = x)
    {x : PreTilt 𝓞_ℂ_[p] p} (hx : x ∈ D.normRing U) (n : ℕ) :
    τ • ((((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[D.f * n] x).untilt : 𝓞_ℂ_[p]) :
      ℂ_[p]) = (((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[D.f * n] x).untilt : 𝓞_ℂ_[p]) := by
  rw [← PadicComplexInt.galoisEquiv_apply_coe, ← PadicComplexInt.smul_eq_galoisEquiv,
    ← untilt_smul, ← MulSemiringAction.iterate_frobeniusEquiv_symm_smul, h x hx]

/-- An element `τ` of the Galois group fixing the norm ring of `U` fixes `D.completionField U`,
as soon as it fixes an element `c` of `D.completionField U` with `D.ρ ≤ ‖c‖ < 1`. An element `y`
of norm at most `1` is `z + c * w` with `z` the untilt of a root of an element of the norm ring,
fixed by `τ`, and `w` of norm at most `1`
(`LocalFieldReconstruction.MixedChar.NormFieldData.exists_mem_normRing_norm_sub_le`); so
`τ • y - y = c * (τ • w - w)`, and `‖τ • y - y‖ ≤ ‖c‖ ^ k` for all `k`. -/
theorem smul_eq_of_forall_smul_eq {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    {τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p} (h : ∀ x ∈ D.normRing U, τ • x = x)
    {c : ℂ_[p]} (hc : c ∈ D.completionField U) (hρc : D.ρ ≤ ‖c‖) (hc1 : ‖c‖ < 1)
    (hτc : τ • c = c) {y : ℂ_[p]} (hy : y ∈ D.completionField U) : τ • y = y := by
  have hc0 : 0 < ‖c‖ := D.ρ_pos.trans_le hρc
  have hcne : c ≠ 0 := norm_pos_iff.1 hc0
  -- step 1: on the unit ball, `τ` moves every element by at most `‖c‖ ^ k`
  have key : ∀ k : ℕ, ∀ y ∈ D.completionField U, ‖y‖ ≤ 1 → ‖τ • y - y‖ ≤ ‖c‖ ^ k := by
    intro k
    induction k with
    | zero =>
      intro y _ hy1
      rw [pow_zero]
      exact norm_sub_le_max'.trans (max_le (by rwa [IsIsometricSMul.norm_smul]) hy1)
    | succ k ih =>
      intro y hy hy1
      obtain ⟨x, hx, n, hxy⟩ := D.exists_mem_normRing_norm_sub_le hU hy hy1
      set z : ℂ_[p] := ((((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[D.f * n] x).untilt :
        𝓞_ℂ_[p]) : ℂ_[p])
      have hw : (y - z) / c ∈ D.completionField U :=
        div_mem (sub_mem hy (D.untilt_iterate_mem_completionField hx n)) hc
      have hw1 : ‖(y - z) / c‖ ≤ 1 := by
        rw [norm_div, div_le_one hc0]
        exact hxy.trans hρc
      have hyzw : y = z + c * ((y - z) / c) := by
        rw [mul_div_cancel₀ _ hcne, add_sub_cancel]
      have hτ : τ • y - y = c * (τ • ((y - z) / c) - (y - z) / c) := by
        conv_lhs => rw [hyzw]
        rw [PadicComplex.algEquiv_smul_add, PadicComplex.algEquiv_smul_mul,
          D.smul_untilt_iterate_eq h hx n, hτc]
        ring
      rw [hτ, norm_mul, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih _ hw hw1) hc0.le
  -- step 2: hence `τ` fixes the unit ball
  have hball : ∀ y ∈ D.completionField U, ‖y‖ ≤ 1 → τ • y = y := by
    intro y hy hy1
    by_contra hne
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 hne)) hc1
    exact absurd hk (not_lt.2 (key k y hy hy1))
  -- step 3: and the whole field, through inverses
  rcases le_or_gt ‖y‖ 1 with hy1 | hy1
  · exact hball y hy hy1
  · have hinv := hball y⁻¹ (inv_mem hy) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy1.le)
    rw [PadicComplex.algEquiv_smul_inv] at hinv
    exact inv_injective hinv

/-- An element `σ` of `D.H 1` acting trivially on the norm ring of an open normal subgroup `U`
lies in `U ⊓ D.H n` for every `n`. A uniformizer `c` of the first field of the tower is fixed
by `σ` and has `D.ρ ≤ ‖c‖ < 1`, so `σ` fixes `D.completionField U`
(`LocalFieldReconstruction.MixedChar.NormFieldData.smul_eq_of_forall_smul_eq`), hence each field
`D.field U n`. -/
theorem mem_inf_of_forall_smul_eq {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    {σ : Field.absoluteGaloisGroup K} (hσ : σ ∈ D.H 1)
    (h : ∀ x ∈ D.normRing U, padicGaloisEquiv K p σ • x = x) (n : ℕ) : σ ∈ U ⊓ D.H n := by
  have : CharZero K := FinitePadicExtension.charZero K p
  have hτσ : (padicGaloisEquiv K p).symm (padicGaloisEquiv K p σ) = σ :=
    (padicGaloisEquiv K p).symm_apply_apply σ
  -- step 1: a uniformizer `c` of the first field of the tower, fixed by `σ`
  obtain ⟨c, hc, hρc, hc1⟩ := D.exists_mem_field_ρ_le_norm_lt_one (U := ⊤) (b := 0)
    (by simp) (fun _ _ ↦ le_top) (n := 0) le_rfl
  have hcσ : galoisAut σ c = c := (mem_fixedField_iff _ _).1 hc σ ⟨Subgroup.mem_top σ, hσ⟩
  have hcU : c ∈ D.field U 1 := fixedField_le (inf_le_inf_right _ le_top) hc
  have hτc : padicGaloisEquiv K p σ • padicComplexEmbedding K p c =
      padicComplexEmbedding K p c := by
    rw [← padicComplexEmbedding_galoisAut, hτσ, hcσ]
  -- step 2: `σ` fixes `D.field U n`
  have hfix : ∀ y ∈ D.field U n, galoisAut σ y = y := by
    intro y hy
    have h' := D.smul_eq_of_forall_smul_eq hU h (D.padicComplexEmbedding_mem_completionField hcU)
      hρc hc1 hτc (D.padicComplexEmbedding_mem_completionField hy)
    rw [← padicComplexEmbedding_galoisAut, hτσ] at h'
    exact (padicComplexEmbedding K p).injective h'
  rw [← fixingSubgroup_fixedField_of_isOpen (D.isUpperTower.isOpen_inf hU n)]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 hfix

/-- The Galois action on the norm ring is faithful modulo `U`: an element of `D.H 1` acting
trivially on the norm ring of an open normal subgroup `U` lies in `U`
([Wintenberger 1983, Lem. 3.1.3.1][Wintenberger1983]). -/
theorem mem_of_forall_smul_eq {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    {σ : Field.absoluteGaloisGroup K} (hσ : σ ∈ D.H 1)
    (h : ∀ x ∈ D.normRing U, padicGaloisEquiv K p σ • x = x) : σ ∈ U :=
  (D.mem_inf_of_forall_smul_eq hU hσ h 0).1

end NormFieldData

end LocalFieldReconstruction.MixedChar
