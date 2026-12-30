module

public import Mathlib
public import LocalFieldReconstruction.MixedChar.NormField.Faithful
public import LocalFieldReconstruction.MixedChar.NormField.TiltAction

/-!
# Galois theory of the fields of norms at finite level

Let `D : LocalFieldReconstruction.MixedChar.NormFieldData K p` be an upper tower of `K`, with
subgroups `D.H n` of index `D.d ^ n`, and `U` an open normal subgroup of the absolute Galois group
of `K`. The field of norms `D.normField U` of `U` contains that of `⊤`, the field of norms of the
tower itself, and `LocalFieldReconstruction.MixedChar.NormFieldData.normExt` is the extension
`D.normField U` over `D.normField ⊤`, an `IntermediateField` of the tilt field. This file proves
the Galois theory of these extensions ([Wintenberger 1983, Thm. 3.1.2][Wintenberger1983]): the
extension has degree the index of `U` in `⨅ n, D.H n`, the group of the tower, it is Galois, and
`⨅ n, D.H n`, acting through the tilt, maps onto its Galois group with kernel `U ⊓ ⨅ n, D.H n`.

The degree is computed by counting. The indices `U.relIndex (D.H m)`, the degrees of
`D.field U m` over `D.field ⊤ m`, stabilise at `U.relIndex (⨅ n, D.H n)` by compactness. For an
extension `F'` of `F` of degree `k` and `t` an integer of `F`, the integers of `F'` modulo `t`
number those of `F` to the power `k`. For `m` large, the reduced integers of `D.field U m` are
those of `D.field U m` modulo an element of `D.field ⊤ 1` of norm `D.ρ`, and also, through the
`m`-th projection, the integers of `D.field U m` modulo an element of norm `D.ρ ^ D.d ^ m` of the
norm ring of `⊤`. Counting them both ways gives the degree. The kernel of the action is that of
the action on the norm ring, by the faithfulness proved in
`LocalFieldReconstruction.MixedChar.NormFieldData.mem_of_forall_smul_eq`, so the image has as
many elements as the degree, which bounds the order of the automorphism group: the extension is
Galois and the action is onto.

## Main definitions

* `LocalFieldReconstruction.MixedChar.NormFieldData.normExt`: the field of norms of `U` as an
  `IntermediateField` over the field of norms of `⊤`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.galoisHom`: the action of `⨅ n, D.H n` on it.

## Main statements

* `LocalFieldReconstruction.MixedChar.exists_sup_eq_sup_iInf`: in a compact group, the subgroups
  `U ⊔ H m` stabilise at `U ⊔ ⨅ n, H n` for `U` open normal and `H` decreasing and closed.
* `LocalFieldReconstruction.MixedChar.natCard_quotient_span_algebraMap`: the integers of an
  extension of local fields of degree `k` modulo an integer `t` of the base number those of the
  base modulo `t` to the power `k`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.finrank_normExt`: the degree of the field of
  norms of `U` over that of `⊤` is `U.relIndex (⨅ n, D.H n)`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.ker_galoisHom`: the kernel of the action is
  `U ⊓ ⨅ n, D.H n`.
* `LocalFieldReconstruction.MixedChar.NormFieldData.isGalois_normExt`,
  `LocalFieldReconstruction.MixedChar.NormFieldData.galoisHom_surjective`: the extension is Galois
  and the action maps onto its Galois group.

## Implementation notes

* The degree is computed by counting residues rather than by comparing ramification indices and
  residue degrees of the finite levels with those of the fields of norms, and comes out as an
  equality, not only a bound.
* Instance search for `Module (D.normField ⊤) (D.normExt U)` through the intermediate field times
  out; the scoped instances `LocalFieldReconstruction.MixedChar.NormFieldData.instModuleNormExt` and
  `LocalFieldReconstruction.MixedChar.NormFieldData.instSMulNormExt` supply it directly.
* The structures of nonarchimedean local field on the finite levels `D.field U m` are installed
  inside proofs, from `TauCeti.finiteIntermediateFieldValuativeRel` and its companions, by a
  file-local tactic macro `local_field_structures`.

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.Perfectoid TauCeti.LocalFieldsRamification IntermediateField
  PreTilt

namespace LocalFieldReconstruction.MixedChar

section Index

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- In a compact group, for `U` open and normal and `H` a decreasing sequence of closed subgroups,
the subgroups `U ⊔ H m` stabilise at `U ⊔ ⨅ n, H n`: they contain `U`, which has finite index, so
they stabilise, and an element of the limit `U ⊔ H m₀` is `u * h` with `h` in the intersection of
the decreasing nonempty closed sets `{h ∈ H m | s * h⁻¹ ∈ U}`. -/
theorem exists_sup_eq_sup_iInf {U : Subgroup G} [U.Normal] (hU : IsOpen (U : Set G))
    {H : ℕ → Subgroup G} (hH : Antitone H) (hHc : ∀ n, IsClosed (H n : Set G)) :
    ∃ m₀, ∀ m, m₀ ≤ m → U ⊔ H m = U ⊔ ⨅ n, H n := by
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  -- the subgroups `U ⊔ H m` stabilise
  have hne (m : ℕ) : U.relIndex (U ⊔ H m) ≠ 0 := fun h0 ↦ Subgroup.index_ne_zero
    (zero_dvd_iff.1 (h0 ▸ Subgroup.relIndex_dvd_index_of_le le_sup_left))
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ m, U.relIndex (U ⊔ H m₀) ≤ U.relIndex (U ⊔ H m) := by
    classical
    let k := Nat.find (⟨_, 0, rfl⟩ : ∃ k, ∃ m, U.relIndex (U ⊔ H m) = k)
    obtain ⟨m₀, hm₀⟩ := Nat.find_spec (⟨_, 0, rfl⟩ : ∃ k, ∃ m, U.relIndex (U ⊔ H m) = k)
    exact ⟨m₀, fun m ↦ hm₀ ▸ Nat.find_min' _ ⟨m, rfl⟩⟩
  have hstab (m : ℕ) (hm : m₀ ≤ m) : U ⊔ H m₀ ≤ U ⊔ H m := by
    have hle : U ⊔ H m ≤ U ⊔ H m₀ := sup_le_sup_left (hH hm) U
    have h := Subgroup.relIndex_mul_relIndex U (U ⊔ H m) (U ⊔ H m₀) le_sup_left hle
    have h1 : (U ⊔ H m).relIndex (U ⊔ H m₀) = 1 := by
      have h2 := hm₀ m
      rcases Nat.lt_or_ge ((U ⊔ H m).relIndex (U ⊔ H m₀)) 2 with h3 | h3
      · interval_cases h4 : (U ⊔ H m).relIndex (U ⊔ H m₀)
        · rw [mul_zero] at h
          exact absurd h.symm (hne m₀)
        · rfl
      · have := Nat.mul_le_mul_left (U.relIndex (U ⊔ H m)) h3
        have := Nat.pos_of_ne_zero (hne m)
        omega
    exact Subgroup.relIndex_eq_one.1 h1
  refine ⟨m₀, fun m hm ↦ le_antisymm ?_ (sup_le_sup_left (iInf_le H m) U)⟩
  refine (sup_le_sup_left (hH hm) U).trans fun s hs ↦ ?_
  -- the closed sets `C n = {h ∈ H n | s * h⁻¹ ∈ U}` are nonempty and decreasing
  let C : ℕ → Set G := fun n ↦ (H n : Set G) ∩ (fun h ↦ s * h⁻¹) ⁻¹' (U : Set G)
  have hC : (⋂ n, C n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C ?_ ?_ ?_ ?_
    · exact Antitone.directed_ge fun a b hab ↦ Set.inter_subset_inter_left _ (hH hab)
    · intro n
      have hs' : s ∈ U ⊔ H (max n m₀) := hstab _ (le_max_right n m₀) hs
      rw [← SetLike.mem_coe, Subgroup.normal_mul] at hs'
      obtain ⟨u, hu, h, hh, rfl⟩ := hs'
      exact ⟨h, hH (le_max_left n m₀) hh, by simpa using hu⟩
    · exact fun n ↦ ((hHc n).inter ((Subgroup.isClosed_of_isOpen U hU).preimage
        (continuous_const.mul continuous_inv))).isCompact
    · exact fun n ↦ (hHc n).inter ((Subgroup.isClosed_of_isOpen U hU).preimage
        (continuous_const.mul continuous_inv))
  obtain ⟨h, hh⟩ := hC
  rw [Set.mem_iInter] at hh
  have hU' : s * h⁻¹ ∈ U := (hh 0).2
  have hL : h ∈ ⨅ n, H n := Subgroup.mem_iInf.2 fun n ↦ (hh n).1
  simpa using Subgroup.mul_mem_sup hU' hL

end Index

section Quotient

variable {F F' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] [Algebra F F'] [ValuativeExtension F F']

/-- For an extension of local fields `F'` over `F` and `t` in the integers of `F`, the quotient of
the integers of `F'` by `t` has `Nat.card (𝒪[F] ⧸ Ideal.span {t}) ^ Module.finrank F F'`
elements: the integers of `F'` form a free module of rank `Module.finrank F F'` over those of
`F`. -/
theorem natCard_quotient_span_algebraMap (t : 𝒪[F]) :
    Nat.card (𝒪[F'] ⧸ Ideal.span {algebraMap 𝒪[F] 𝒪[F'] t}) =
      Nat.card (𝒪[F] ⧸ Ideal.span {t}) ^ Module.finrank F F' := by
  set I : Ideal 𝒪[F] := Ideal.span {t}
  have hI : Ideal.span {algebraMap 𝒪[F] 𝒪[F'] t} = I.map (algebraMap 𝒪[F] 𝒪[F']) := by
    rw [Ideal.map_span, Set.image_singleton]
  let b := Module.finBasis 𝒪[F] 𝒪[F']
  let e : (𝒪[F'] ⧸ Ideal.span {algebraMap 𝒪[F] 𝒪[F'] t}) ≃
      (Fin (Module.finrank 𝒪[F] 𝒪[F']) → 𝒪[F] ⧸ I) :=
    (Submodule.Quotient.restrictScalarsEquiv 𝒪[F] _).toEquiv.symm.trans <|
      (Submodule.quotEquivOfEq _ (I • ⊤ : Submodule 𝒪[F] 𝒪[F'])
        (by rw [hI, Ideal.smul_top_eq_map])).toEquiv.trans <|
        (TensorProduct.quotTensorEquivQuotSMul 𝒪[F'] I).toEquiv.symm.trans
          (Algebra.TensorProduct.basis (𝒪[F] ⧸ I) b).equivFun.toEquiv
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    finrank_integerRing]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] in
/-- In the integers of an extension of local fields, `algebraMap t ∣ algebraMap a` if and only if
`t ∣ a`. -/
theorem algebraMap_dvd_algebraMap_iff {t a : 𝒪[F]} :
    algebraMap 𝒪[F] 𝒪[F'] t ∣ algebraMap 𝒪[F] 𝒪[F'] a ↔ t ∣ a := by
  rw [(Valuation.integer.integers (valuation F')).dvd_iff_le,
    (Valuation.integer.integers (valuation F)).dvd_iff_le, ← Valuation.vle_iff_le,
    ← Valuation.vle_iff_le]
  exact ValuativeExtension.vle_iff_vle (A := F) (B := F')

/-- A ring homomorphism out of the integers of `F'` whose kernel is generated by an element `t` of
the integers of `F` has `Nat.card r ^ Module.finrank F F'` values, where `r` is the number of its
values on the integers of `F`. -/
theorem natCard_range_eq_pow {R : Type*} [CommRing R] (φ : 𝒪[F'] →+* R) (t : 𝒪[F])
    (hker : ∀ y, φ y = 0 ↔ algebraMap 𝒪[F] 𝒪[F'] t ∣ y) :
    Nat.card φ.range =
      Nat.card (φ.comp (algebraMap 𝒪[F] 𝒪[F'])).range ^ Module.finrank F F' := by
  have h₁ : RingHom.ker φ = Ideal.span {algebraMap 𝒪[F] 𝒪[F'] t} := by
    ext y
    rw [RingHom.mem_ker, hker, Ideal.mem_span_singleton]
  have h₂ : RingHom.ker (φ.comp (algebraMap 𝒪[F] 𝒪[F'])) = Ideal.span {t} := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, hker, Ideal.mem_span_singleton,
      algebraMap_dvd_algebraMap_iff]
  rw [← Nat.card_congr (RingHom.quotientKerEquivRange φ).toEquiv,
    ← Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv, h₁, h₂,
    natCard_quotient_span_algebraMap]

end Quotient

/-- Installs Tau Ceti's local-field structures on a finite intermediate field `M` of
`AlgebraicClosure K`. -/
local macro "local_field_structures " K:term:max M:term:max : tactic => `(tactic| (
  let := finiteIntermediateFieldValuativeRel $K (AlgebraicClosure $K) $M
  let := finiteIntermediateFieldTopology $K (AlgebraicClosure $K) $M
  have := finiteIntermediateField_isNonarchimedeanLocalField $K (AlgebraicClosure $K) $M
  have := finiteIntermediateField_valuativeExtension $K (AlgebraicClosure $K) $M))

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The subgroup `D.H n` has index `D.d ^ n`. -/
theorem index_H (n : ℕ) : (D.H n).index = D.d ^ n := by
  induction n with
  | zero => rw [D.isUpperTower.zero, Subgroup.index_top, pow_zero]
  | succ n ih =>
    rw [← Subgroup.relIndex_mul_index (D.isUpperTower.succ_le n), D.isUpperTower.relIndex, ih,
      pow_succ, mul_comm]

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- For `U` open and normal, the indices `U.relIndex (D.H m)`, the degrees of `D.field U m` over
`D.field ⊤ m`, are eventually equal to the index of `U` in `⨅ n, D.H n`. -/
theorem exists_relIndex_eq {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] :
    ∃ m₀, ∀ m, m₀ ≤ m → U.relIndex (D.H m) = U.relIndex (⨅ n, D.H n) := by
  obtain ⟨m₀, hm₀⟩ := exists_sup_eq_sup_iInf hU D.isUpperTower.antitone fun n ↦
    Subgroup.isClosed_of_isOpen _ (D.isUpperTower.isOpen n)
  exact ⟨m₀, fun m hm ↦ by rw [← Subgroup.relIndex_sup_left, hm₀ m hm,
    Subgroup.relIndex_sup_left]⟩

omit [Fact p.Prime] [FinitePadicExtension K p] in
/-- The subgroups `⊤ ⊓ D.H n` are open. -/
theorem isOpen_top_inf (n : ℕ) :
    IsOpen (((⊤ : Subgroup (Field.absoluteGaloisGroup K)) ⊓ D.H n :
      Subgroup (Field.absoluteGaloisGroup K)) : Set (Field.absoluteGaloisGroup K)) :=
  D.isUpperTower.isOpen_inf (by simp) n

/-- The elements of norm less than `1` of `D.field ⊤ n` have norm at most `D.r ^ (1 / D.d ^ n)`:
a uniformizer `ϖ` of `D.field ⊤ n` divides them, and `ϖ ^ e` is divisible by `D.π`, where the
ramification index `e` of `D.field ⊤ n` over `K` is at most its degree `D.d ^ n`. -/
theorem norm_pow_le_r (n : ℕ) {z : AlgebraicClosure K} (hz : z ∈ D.field ⊤ n)
    (hz1 : ‖padicComplexEmbedding K p z‖ < 1) :
    ‖padicComplexEmbedding K p z‖ ^ D.d ^ n ≤ D.r := by
  have : CharZero K := FinitePadicExtension.charZero K p
  have hO := D.isOpen_top_inf n
  have : FiniteDimensional K (D.field ⊤ n) := finiteDimensional_fixedField_of_isOpen hO
  local_field_structures K (D.field ⊤ n)
  have hint := Valuation.integer.integers (valuation (D.field ⊤ n))
  have hle := valuation_le_valuation_iff_norm_le (p := p) (D.field ⊤ n).val
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[D.field ⊤ n]
  -- `ϖ` divides `z`
  have hzv : valuation (D.field ⊤ n) ⟨z, hz⟩ < 1 := by
    rw [← map_one (valuation (D.field ⊤ n)),
      valuation_lt_valuation_iff_norm_lt (p := p) (D.field ⊤ n).val]
    simpa using hz1
  have hzm : (⟨⟨z, hz⟩, hzv.le⟩ : 𝒪[D.field ⊤ n]) ∈ 𝓂[D.field ⊤ n] :=
    (valuation (D.field ⊤ n)).mem_maximalIdeal_iff.mpr hzv
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton] at hzm
  have h₁ := (hle _ _).1 (hint.dvd_iff_le.1 hzm)
  -- the ramification index is at most `D.d ^ n`
  have he : ramificationIndex K (D.field ⊤ n) ≤ D.d ^ n := by
    have hf := ramificationIndex_mul_inertiaDegree K (D.field ⊤ n)
    have hf' := inertiaDegree_pos (K := K) (L := D.field ⊤ n)
    have hn : Module.finrank K (D.field ⊤ n) = D.d ^ n := by
      have hM : (D.field ⊤ n).fixingSubgroup = ⊤ ⊓ D.H n := fixingSubgroup_fixedField_of_isOpen hO
      rw [finrank_eq_fixingSubgroup_index, hM, top_inf_eq]
      exact D.index_H n
    rw [← hn, ← hf]
    exact Nat.le_mul_of_pos_right _ hf'
  -- `D.π` divides `ϖ ^ e`
  have hdvd : algebraMap 𝒪[K] 𝒪[D.field ⊤ n] D.π ∣ ϖ ^ ramificationIndex K (D.field ⊤ n) := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, addVal_algebraMap,
      IsDiscreteValuationRing.addVal_uniformizer D.irreducible]
  have h₂ := (hle _ _).1 (hint.dvd_iff_le.1 hdvd)
  have e : (D.field ⊤ n).val (algebraMap 𝒪[D.field ⊤ n] (D.field ⊤ n)
      (algebraMap 𝒪[K] 𝒪[D.field ⊤ n] D.π)) = algebraMap K (AlgebraicClosure K) D.π :=
    (D.field ⊤ n).val.commutes (D.π : K)
  have hϖ1 : ‖padicComplexEmbedding K p
      ((D.field ⊤ n).val (algebraMap 𝒪[D.field ⊤ n] (D.field ⊤ n) ϖ))‖ ≤ 1 :=
    (valuation_le_one_iff_norm_le_one (p := p) (D.field ⊤ n).val _).1 ϖ.property
  rw [e, map_pow, map_pow, map_pow, norm_pow, ← r] at h₂
  generalize (D.field ⊤ n).val (algebraMap 𝒪[D.field ⊤ n] (D.field ⊤ n) ϖ) = w at h₁ h₂ hϖ1
  calc ‖padicComplexEmbedding K p z‖ ^ D.d ^ n ≤ ‖padicComplexEmbedding K p w‖ ^ D.d ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) h₁ _
    _ ≤ ‖padicComplexEmbedding K p w‖ ^ ramificationIndex K (D.field ⊤ n) :=
        pow_le_pow_of_le_one (norm_nonneg _) hϖ1 he
    _ ≤ D.r := h₂

/-- The field `D.field ⊤ 1` has an element of norm `D.ρ`, a uniformizer. -/
theorem exists_mem_field_one_norm_eq_ρ :
    ∃ c ∈ D.field ⊤ 1, ‖padicComplexEmbedding K p c‖ = D.ρ := by
  obtain ⟨c, hc, hρc, hc1⟩ :=
    D.exists_mem_field_ρ_le_norm_lt_one (by simp) (fun _ _ ↦ le_top) (n := 0) le_rfl
  refine ⟨c, hc, le_antisymm ?_ hρc⟩
  have h := D.norm_pow_le_r 1 hc hc1
  rw [pow_one, ← D.ρ_pow_d] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) D.ρ_nonneg D.d_pos.ne').1 h

/-- The norm ring of `⊤` has an element whose untilt has norm `D.r`: lift a uniformizer of
`D.field ⊤ 2`, of norm `D.r ^ (1 / D.d ^ 2)`, larger than `D.ρ`. -/
theorem exists_mem_normRing_top_norm_untilt_eq_r :
    ∃ x ∈ D.normRing ⊤, ‖(x.untilt : ℂ_[p])‖ = D.r := by
  obtain ⟨c, hc, hcρ⟩ := D.exists_mem_field_one_norm_eq_ρ
  obtain ⟨y, hy, hy1, hcy⟩ := D.exists_norm_le_norm_pow (by simp) (fun _ _ ↦ le_top) (n := 1)
    (Nat.zero_le 1) hc (hcρ.trans_lt D.ρ_lt_one)
  rw [hcρ] at hcy
  have hyr : ‖padicComplexEmbedding K p y‖ ^ D.d ^ 2 = D.r := by
    refine le_antisymm (D.norm_pow_le_r 2 hy hy1) ?_
    rw [← D.ρ_pow_d, pow_two, pow_mul]
    exact pow_le_pow_left₀ D.ρ_nonneg hcy _
  have hρy : D.ρ < ‖padicComplexEmbedding K p y‖ := by
    rw [← pow_lt_pow_iff_left₀ D.ρ_nonneg (norm_nonneg _) D.d_pos.ne']
    exact (pow_lt_self_of_lt_one₀ D.ρ_pos D.ρ_lt_one D.one_lt_d).trans_le hcy
  let a : 𝓞_ℂ_[p] := ⟨_, PadicComplexInt.mem_iff_norm_le_one.2 hy1.le⟩
  obtain ⟨x, hx, hxa⟩ := D.exists_mem_normRing_pr_eq (by simp) (fun _ _ ↦ le_top) (n := 2)
    (Nat.zero_le 2) (D.mem_residueImage.2 ⟨a, mem_integerImage.2 ⟨y, hy, rfl⟩, rfl⟩)
  rw [pr_eq_mk_root, Ideal.Quotient.eq, mem_ideal] at hxa
  push_cast at hxa
  refine ⟨x, hx, ?_⟩
  rw [← D.norm_root_pow 2 x, norm_eq_of_norm_sub_le_of_lt hxa hρy, hyr]

/-- For `1 ≤ m`, the norm ring of `⊤` has an element whose untilt has norm `D.ρ ^ D.d ^ m`. -/
theorem exists_mem_normRing_top_norm_untilt_eq {m : ℕ} (hm : 1 ≤ m) :
    ∃ x ∈ D.normRing ⊤, ‖(x.untilt : ℂ_[p])‖ = D.ρ ^ D.d ^ m := by
  obtain ⟨x, hx, hxr⟩ := D.exists_mem_normRing_top_norm_untilt_eq_r
  refine ⟨x ^ D.d ^ (m - 1), pow_mem hx _, ?_⟩
  rw [map_pow, SubmonoidClass.coe_pow, norm_pow, hxr, ← D.ρ_pow_d, ← pow_mul, ← pow_succ',
    Nat.sub_add_cancel hm]

section Reduction

variable (M : IntermediateField K (AlgebraicClosure K)) [ValuativeRel M] [ValuativeExtension K M]

/-- The reduction modulo `D.ideal` of the integers of an extension `M` of `K`, embedded in
`𝓞_ℂ_[p]`: its range is `D.residueImage M`. -/
noncomputable def reduction : 𝒪[M] →+* 𝓞_ℂ_[p] ⧸ D.ideal :=
  (Ideal.Quotient.mk D.ideal).comp
    (((padicComplexEmbedding K p).toRingHom.comp (M.val.toRingHom.comp (𝒪[M]).subtype)).codRestrict
      𝓞_ℂ_[p] fun y ↦ PadicComplexInt.mem_iff_norm_le_one.2
        ((valuation_le_one_iff_norm_le_one (p := p) M.val (y : M)).1 y.property))

theorem reduction_apply (y : 𝒪[M]) :
    D.reduction M y = Ideal.Quotient.mk D.ideal ⟨padicComplexEmbedding K p ((y : M) : _),
      PadicComplexInt.mem_iff_norm_le_one.2
        ((valuation_le_one_iff_norm_le_one (p := p) M.val (y : M)).1 y.property)⟩ :=
  rfl

/-- The range of `D.reduction M` is `D.residueImage M`. -/
theorem range_reduction : (D.reduction M).range = D.residueImage M := by
  ext w
  rw [RingHom.mem_range, D.mem_residueImage]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, mem_integerImage.2 ⟨_, ((y : M)).property, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨y, hy, hya⟩ := mem_integerImage.1 ha
    have hy1 : valuation M (⟨y, hy⟩ : M) ≤ 1 := (valuation_le_one_iff_norm_le_one (p := p) M.val
      (⟨y, hy⟩ : M)).2 (hya ▸ PadicComplexInt.mem_iff_norm_le_one.1 a.property)
    exact ⟨⟨⟨y, hy⟩, hy1⟩, congrArg (Ideal.Quotient.mk D.ideal) (Subtype.ext hya)⟩

/-- An integer of `M` reduces to zero if and only if its image in `ℂ_[p]` has norm at most
`D.ρ`. -/
theorem reduction_eq_zero_iff (y : 𝒪[M]) :
    D.reduction M y = 0 ↔ ‖padicComplexEmbedding K p ((y : M) : AlgebraicClosure K)‖ ≤ D.ρ := by
  rw [reduction_apply, Ideal.Quotient.eq_zero_iff_mem, mem_ideal]

end Reduction

/-- For `1 ≤ m`, the reduced integers of `D.field U m` number those of `D.field ⊤ m` to the power
`U.relIndex (D.H m)`, the degree of `D.field U m` over `D.field ⊤ m`: the kernel of the reduction
is generated by an element of `D.field ⊤ 1` of norm `D.ρ`. -/
theorem natCard_residueImage_field {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (D.residueImage (D.field U m)) =
      Nat.card (D.residueImage (D.field ⊤ m)) ^ U.relIndex (D.H m) := by
  have hH := D.isUpperTower
  have : CharZero K := FinitePadicExtension.charZero K p
  have hO := hH.isOpen_inf hU m
  have hO' := D.isOpen_top_inf m
  have : FiniteDimensional K (D.field U m) := finiteDimensional_fixedField_of_isOpen hO
  have : FiniteDimensional K (D.field ⊤ m) := finiteDimensional_fixedField_of_isOpen hO'
  local_field_structures K (D.field U m)
  local_field_structures K (D.field ⊤ m)
  have hLM : D.field ⊤ m ≤ D.field U m := fixedField_le (inf_le_inf_right _ le_top)
  let : Algebra (D.field ⊤ m) (D.field U m) :=
    (IntermediateField.inclusion hLM).toRingHom.toAlgebra
  have : IsScalarTower K (D.field ⊤ m) (D.field U m) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (D.field ⊤ m) (D.field U m) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension (D.field ⊤ m) (D.field U m) :=
    ValuativeExtension.of_isScalarTower (K := K)
  -- the degree of `D.field U m` over `D.field ⊤ m`
  have hdeg : Module.finrank (D.field ⊤ m) (D.field U m) = U.relIndex (D.H m) := by
    have hM : (D.field U m).fixingSubgroup = U ⊓ D.H m := fixingSubgroup_fixedField_of_isOpen hO
    have hL : (D.field ⊤ m).fixingSubgroup = ⊤ ⊓ D.H m := fixingSubgroup_fixedField_of_isOpen hO'
    have h₁ : Module.finrank K (D.field U m) = (U ⊓ D.H m).index := by
      rw [finrank_eq_fixingSubgroup_index, hM]
      rfl
    have h₂ : Module.finrank K (D.field ⊤ m) = (D.H m).index := by
      rw [finrank_eq_fixingSubgroup_index, hL, top_inf_eq]
      rfl
    have h := Module.finrank_mul_finrank K (D.field ⊤ m) (D.field U m)
    rw [h₁, h₂, ← Subgroup.relIndex_mul_index (inf_le_right : U ⊓ D.H m ≤ D.H m),
      Subgroup.inf_relIndex_right, mul_comm] at h
    have hpos : 0 < (D.H m).index := by rw [D.index_H]; exact pow_pos D.d_pos m
    exact Nat.eq_of_mul_eq_mul_right hpos h
  -- an integer `t` of `D.field ⊤ m` of norm `D.ρ`
  obtain ⟨c, hc, hcρ⟩ := D.exists_mem_field_one_norm_eq_ρ
  have hc' : c ∈ D.field ⊤ m := D.field_mono ⊤ hm hc
  have hct : valuation (D.field ⊤ m) ⟨c, hc'⟩ ≤ 1 :=
    (valuation_le_one_iff_norm_le_one (p := p) (D.field ⊤ m).val _).2 (hcρ.trans_le D.ρ_lt_one.le)
  let t : 𝒪[D.field ⊤ m] := ⟨⟨c, hc'⟩, hct⟩
  have key := natCard_range_eq_pow (D.reduction (D.field U m)) t fun y ↦ by
    rw [reduction_eq_zero_iff, (Valuation.integer.integers (valuation (D.field U m))).dvd_iff_le,
      valuation_le_valuation_iff_norm_le (p := p) (D.field U m).val]
    exact Iff.of_eq (congrArg (_ ≤ ·) hcρ.symm)
  have hcomp : (D.reduction (D.field U m)).comp (algebraMap 𝒪[D.field ⊤ m] 𝒪[D.field U m]) =
      D.reduction (D.field ⊤ m) := RingHom.ext fun _ ↦ rfl
  rw [hcomp, range_reduction, range_reduction, hdeg] at key
  exact key

section NormField

variable {U : Subgroup (Field.absoluteGaloisGroup K)}

/-- The field of norms decreases as `U` grows. -/
theorem normField_anti {U' : Subgroup (Field.absoluteGaloisGroup K)} (h : U ≤ U') :
    D.normField U' ≤ D.normField U :=
  Subfield.closure_mono (Set.image_mono (D.normRing_anti h))

variable (U) in
/-- The field of norms of `U` as an extension of the field of norms of `⊤`, that of the tower
itself. -/
noncomputable def normExt : IntermediateField (D.normField ⊤) (tiltField p ℂ_[p]) :=
  (D.normField U).toIntermediateField fun x ↦ D.normField_anti le_top x.property

/-- The module structure of the algebra `D.normExt U`, supplied directly: instance search for it
through the intermediate field times out. -/
noncomputable scoped instance instModuleNormExt : Module (D.normField ⊤) (D.normExt U) :=
  Algebra.toModule

/-- The scalar multiplication of the algebra `D.normExt U`, supplied directly. -/
noncomputable scoped instance instSMulNormExt : SMul (D.normField ⊤) (D.normExt U) :=
  Algebra.toSMul

theorem mem_normExt {z : tiltField p ℂ_[p]} : z ∈ D.normExt U ↔ z ∈ D.normField U :=
  Iff.rfl

/-- On the field of norms, the valuation compares norms. -/
theorem valuation_le_valuation_iff (x y : D.normField U) :
    valuation (D.normField U) x ≤ valuation (D.normField U) y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← Valuation.vle_iff_le, (NormedField.valuation (K := D.normField U)).vle_iff_le,
    NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm,
    coe_nnNorm]

theorem norm_le_one_of_mem_integer (z : 𝒪[D.normField U]) :
    ‖((z : D.normField U) : tiltField p ℂ_[p])‖ ≤ 1 := by
  have h := (D.valuation_le_valuation_iff (z : D.normField U) 1).1
    (by rw [map_one]; exact z.property)
  simpa using h

variable (U) in
/-- The integers of the field of norms of `U`, as elements of the tilt of `𝓞_ℂ_[p]`. -/
noncomputable def integerToPreTilt : 𝒪[D.normField U] →+* PreTilt 𝓞_ℂ_[p] p :=
  (tiltIntegerEquiv p).symm.toRingHom.comp
    (((D.normField U).subtype.comp (𝒪[D.normField U]).subtype).codRestrict _
      fun z ↦ tiltField.mem_integer_iff.2 (D.norm_le_one_of_mem_integer z))

theorem toTilt_integerToPreTilt (z : 𝒪[D.normField U]) :
    toTilt p (D.integerToPreTilt U z) = ((z : D.normField U) : tiltField p ℂ_[p]) := by
  rw [toTilt_apply, integerToPreTilt, RingHom.comp_apply]
  simp

/-- For `b ≤ m`, the `m`-th projections of the integers of the field of norms of `U` are the
reduced integers of `D.field U m`. -/
theorem range_pr_comp_integerToPreTilt
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] {b : ℕ}
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {m : ℕ} (hbm : b ≤ m) :
    ((D.pr m).comp (D.integerToPreTilt U)).range = D.residueImage (D.field U m) := by
  ext w
  rw [RingHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, hx, hxz⟩ := D.exists_mem_normRing_of_norm_le_one hU hb (z : D.normField U).property
      (D.norm_le_one_of_mem_integer z)
    have hx' : D.integerToPreTilt U z = x :=
      toTilt_injective ((D.toTilt_integerToPreTilt z).trans hxz.symm)
    rw [RingHom.comp_apply, hx']
    exact D.pr_mem_of_mem_normRing hU hb hbm hx
  · intro hw
    obtain ⟨x, hx, rfl⟩ := D.exists_mem_normRing_pr_eq hU hb hbm hw
    have hz : valuation (D.normField U) ⟨toTilt p x, D.toTilt_mem_normField hx⟩ ≤ 1 := by
      rw [← map_one (valuation (D.normField U)), valuation_le_valuation_iff]
      simpa using norm_toTilt_le_one x
    refine ⟨⟨⟨toTilt p x, D.toTilt_mem_normField hx⟩, hz⟩, ?_⟩
    rw [RingHom.comp_apply]
    congr 1
    exact toTilt_injective (D.toTilt_integerToPreTilt _)

/-- For `1 ≤ m` and `b ≤ m`, the reduced integers of `D.field U m` number those of `D.field ⊤ m`
to the power the degree of the field of norms of `U` over that of `⊤`: the `m`-th projection
identifies them with the integers of the fields of norms modulo an element of norm
`D.ρ ^ D.d ^ m` of the field of norms of `⊤`. -/
theorem natCard_residueImage_field_eq_pow_finrank
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] {b : ℕ}
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {m : ℕ} (hm : 1 ≤ m) (hbm : b ≤ m) :
    Nat.card (D.residueImage (D.field U m)) =
      Nat.card (D.residueImage (D.field ⊤ m)) ^ Module.finrank (D.normField ⊤) (D.normExt U) := by
  have := D.isNonarchimedeanLocalField hU
  have := D.isNonarchimedeanLocalField (U := ⊤) (by simp)
  let : Algebra (D.normField ⊤) (D.normField U) :=
    (Subfield.inclusion (D.normField_anti le_top)).toAlgebra
  have : ValuativeExtension (D.normField ⊤) (D.normField U) := ⟨fun {a b} ↦ by
    rw [Valuation.vle_iff_le (valuation _), Valuation.vle_iff_le (valuation _),
      valuation_le_valuation_iff, valuation_le_valuation_iff]
    rfl⟩
  -- the degree is that of `D.normField U` over `D.normField ⊤`
  have hdeg : Module.finrank (D.normField ⊤) (D.normExt U) =
      Module.finrank (D.normField ⊤) (D.normField U) := by
    let f : D.normExt U ≃+* D.normField U :=
      { toFun := fun z ↦ ⟨z, z.property⟩
        invFun := fun z ↦ ⟨z, z.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let e : D.normExt U ≃ₐ[D.normField ⊤] D.normField U := AlgEquiv.ofCommutes f
      fun _ ↦ rfl
    exact e.toLinearEquiv.finrank_eq
  -- an integer `t` of `D.normField ⊤` of norm `D.ρ ^ D.d ^ m`
  obtain ⟨x₀, hx₀, hx₀n⟩ := D.exists_mem_normRing_top_norm_untilt_eq hm
  have ht : valuation (D.normField ⊤) ⟨toTilt p x₀, D.toTilt_mem_normField hx₀⟩ ≤ 1 := by
    rw [← map_one (valuation (D.normField ⊤)), valuation_le_valuation_iff]
    simpa using norm_toTilt_le_one x₀
  let t : 𝒪[D.normField ⊤] := ⟨⟨toTilt p x₀, D.toTilt_mem_normField hx₀⟩, ht⟩
  have key := natCard_range_eq_pow ((D.pr m).comp (D.integerToPreTilt U)) t fun y ↦ by
    rw [RingHom.comp_apply, pr_eq_zero_iff, ← norm_toTilt, toTilt_integerToPreTilt,
      (Valuation.integer.integers (valuation (D.normField U))).dvd_iff_le,
      valuation_le_valuation_iff, ← hx₀n, ← norm_toTilt]
    rfl
  have hcomp : ((D.pr m).comp (D.integerToPreTilt U)).comp
      (algebraMap 𝒪[D.normField ⊤] 𝒪[D.normField U]) = (D.pr m).comp (D.integerToPreTilt ⊤) :=
    RingHom.ext fun z ↦ congrArg (D.pr m) (toTilt_injective
      ((D.toTilt_integerToPreTilt _).trans (D.toTilt_integerToPreTilt z).symm))
  rw [hcomp, D.range_pr_comp_integerToPreTilt hU hb hbm,
    D.range_pr_comp_integerToPreTilt (by simp) (fun _ _ ↦ le_top) (Nat.zero_le m)] at key
  rw [hdeg, key]

/-- For `U` open and normal, the field of norms of `U` has degree over that of `⊤` the index of
`U` in `⨅ n, D.H n`, the group of the tower ([Wintenberger 1983, Thm. 3.1.2][Wintenberger1983]).
For `m` large, the reduced integers of `D.field U m` number those of `D.field ⊤ m` to the power
both of that degree and of `U.relIndex (D.H m)`, the degree of `D.field U m` over
`D.field ⊤ m`, which is the index of `U` in `⨅ n, D.H n` for `m` large. -/
theorem finrank_normExt (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] :
    Module.finrank (D.normField ⊤) (D.normExt U) = U.relIndex (⨅ n, D.H n) := by
  obtain ⟨b, hb⟩ := exists_localAbsoluteUpperRamificationGroup_le K hU
  obtain ⟨m₀, hm₀⟩ := D.exists_relIndex_eq hU
  set m := max (max b 1) m₀
  have hbm : b ≤ m := (le_max_left b 1).trans (le_max_left _ m₀)
  have h1m : 1 ≤ m := (le_max_right b 1).trans (le_max_left _ m₀)
  have h₁ := D.natCard_residueImage_field_eq_pow_finrank hU hb h1m hbm
  rw [D.natCard_residueImage_field hU h1m, hm₀ m (le_max_right _ m₀)] at h₁
  -- the reduced integers of `D.field ⊤ m` are at least two
  have hne : D.ideal ≠ ⊤ := fun h ↦ by
    have h1 := (D.mem_ideal (a := 1)).1 (h ▸ Submodule.mem_top)
    rw [OneMemClass.coe_one, norm_one] at h1
    exact (not_le.2 D.ρ_lt_one) h1
  have : Nontrivial (𝓞_ℂ_[p] ⧸ D.ideal) := Ideal.Quotient.nontrivial_iff.2 hne
  have : Finite (D.residueImage (D.field ⊤ m)) :=
    (D.finite_residueImage_field (by simp) m).to_subtype
  have h2 : 2 ≤ Nat.card (D.residueImage (D.field ⊤ m)) := Finite.one_lt_card
  exact (Nat.pow_right_injective h2 h₁).symm

end NormField

section GaloisAction

variable {U : Subgroup (Field.absoluteGaloisGroup K)}

/-- The automorphism of the field of norms of `U` over that of `⊤` induced by `τ`, for `τ`
fixing the field of norms of `⊤` pointwise. -/
noncomputable def normExtAut [U.Normal] (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (hτ : ∀ z ∈ D.normField ⊤, tiltGalois K p τ z = z) :
    D.normExt U ≃ₐ[D.normField ⊤] D.normExt U :=
  AlgEquiv.ofCommutes
    { toFun := fun z ↦ ⟨tiltGalois K p τ (z : tiltField p ℂ_[p]),
        D.tiltGalois_mem_normField τ z.property⟩
      invFun := fun z ↦ ⟨tiltGalois K p τ⁻¹ (z : tiltField p ℂ_[p]),
        D.tiltGalois_mem_normField τ⁻¹ z.property⟩
      left_inv := fun z ↦ Subtype.ext <| by
        simp only
        rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, RingAut.one_apply]
      right_inv := fun z ↦ Subtype.ext <| by
        simp only
        rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
      map_mul' := fun x y ↦ Subtype.ext (map_mul (tiltGalois K p τ) (x : tiltField p ℂ_[p]) y)
      map_add' := fun x y ↦ Subtype.ext (map_add (tiltGalois K p τ) (x : tiltField p ℂ_[p]) y) }
    fun z ↦ Subtype.ext (hτ z z.property)

theorem coe_normExtAut_apply [U.Normal] (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p)
    (hτ : ∀ z ∈ D.normField ⊤, tiltGalois K p τ z = z) (z : D.normExt U) :
    ((D.normExtAut τ hτ z : D.normExt U) : tiltField p ℂ_[p]) =
      tiltGalois K p τ (z : tiltField p ℂ_[p]) :=
  rfl

/-- An element of `⨅ n, D.H n` fixes the field of norms of `⊤` pointwise. -/
theorem tiltGalois_eq_self_of_mem_iInf {σ : Field.absoluteGaloisGroup K}
    (hσ : σ ∈ ⨅ n, D.H n) {z : tiltField p ℂ_[p]} (hz : z ∈ D.normField ⊤) :
    tiltGalois K p (padicGaloisEquiv K p σ) z = z :=
  D.tiltGalois_eq_self (Subgroup.mem_top σ) (Subgroup.mem_iInf.1 hσ) hz

variable (U) in
/-- The action of the group `⨅ n, D.H n` of the tower on the field of norms of `U`, by
automorphisms over the field of norms of `⊤`. -/
noncomputable def galoisHom [U.Normal] :
    ↥(⨅ n, D.H n) →* (D.normExt U ≃ₐ[D.normField ⊤] D.normExt U) where
  toFun σ :=
    D.normExtAut (padicGaloisEquiv K p σ) fun _ ↦ D.tiltGalois_eq_self_of_mem_iInf σ.property
  map_one' := AlgEquiv.ext fun z ↦ Subtype.ext <| by
    rw [coe_normExtAut_apply, OneMemClass.coe_one, map_one, map_one, RingAut.one_apply,
      AlgEquiv.one_apply]
  map_mul' σ σ' := AlgEquiv.ext fun z ↦ Subtype.ext <| by
    rw [coe_normExtAut_apply, AlgEquiv.mul_apply, coe_normExtAut_apply, coe_normExtAut_apply,
      Subgroup.coe_mul, map_mul, map_mul, RingAut.mul_apply]

theorem coe_galoisHom_apply [U.Normal] (σ : ↥(⨅ n, D.H n)) (z : D.normExt U) :
    ((D.galoisHom U σ z : D.normExt U) : tiltField p ℂ_[p]) =
      tiltGalois K p (padicGaloisEquiv K p σ) (z : tiltField p ℂ_[p]) :=
  rfl

/-- The kernel of the action of `⨅ n, D.H n` on the field of norms of `U` is `U ⊓ ⨅ n, D.H n`:
an element of `U` fixes it (`NormFieldData.tiltGalois_eq_self`), and an element acting trivially
on it acts trivially on the norm ring of `U`, so lies in `U` by the faithfulness of the action
(`LocalFieldReconstruction.MixedChar.NormFieldData.mem_of_forall_smul_eq`). -/
theorem ker_galoisHom (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] :
    (D.galoisHom U).ker = U.subgroupOf (⨅ n, D.H n) := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    have hσ := Subgroup.mem_iInf.1 σ.property
    refine D.mem_of_forall_smul_eq hU (hσ 1) fun x hx ↦ toTilt_injective ?_
    have h' := congrArg (fun f ↦ ((f ⟨toTilt p x, D.toTilt_mem_normField hx⟩ : D.normExt U) :
      tiltField p ℂ_[p])) h
    simp only [coe_galoisHom_apply, AlgEquiv.one_apply] at h'
    rwa [tiltGalois_toTilt] at h'
  · intro h
    exact AlgEquiv.ext fun z ↦ Subtype.ext <| by
      rw [coe_galoisHom_apply, AlgEquiv.one_apply]
      exact D.tiltGalois_eq_self h (Subgroup.mem_iInf.1 σ.property) z.property

/-- For `U` open and normal, the field of norms of `U` is finite-dimensional over that of `⊤`. -/
theorem finiteDimensional_normExt (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    [U.Normal] : FiniteDimensional (D.normField ⊤) (D.normExt U) := by
  have hpos : 0 < U.relIndex (⨅ n, D.H n) := by
    have : Finite (Field.absoluteGaloisGroup K ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
    have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Nat.pos_of_ne_zero fun h0 ↦ Subgroup.index_ne_zero
      (zero_dvd_iff.1 (h0 ▸ Subgroup.relIndex_dvd_index_of_normal U _))
  have : Module.Free (D.normField ⊤) (D.normExt U) := Module.Free.of_divisionRing _ _
  exact Module.finite_of_finrank_pos (D.finrank_normExt hU ▸ hpos)

/-- For `U` open and normal, the field of norms of `U` is a Galois extension of the field of
norms of `⊤`, that of the tower, and the group `⨅ n, D.H n` of the tower maps onto its Galois
group, with kernel `U ⊓ ⨅ n, D.H n` (`NormFieldData.ker_galoisHom`)
([Wintenberger 1983, Thm. 3.1.2][Wintenberger1983]). The action is faithful on the quotient by
`U ⊓ ⨅ n, D.H n`, whose order `U.relIndex (⨅ n, D.H n)` is the degree of the extension
(`NormFieldData.finrank_normExt`) and bounds the order of its automorphism group. -/
theorem isGalois_normExt_and_surjective_galoisHom
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] :
    IsGalois (D.normField ⊤) (D.normExt U) ∧ Function.Surjective (D.galoisHom U) := by
  have hfin := D.finrank_normExt hU
  have : Module.Free (D.normField ⊤) (D.normExt U) := Module.Free.of_divisionRing _ _
  have := D.finiteDimensional_normExt hU
  -- the image of the action has `U.relIndex (⨅ n, D.H n)` elements
  have hrange : Nat.card (D.galoisHom U).range = U.relIndex (⨅ n, D.H n) := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange (D.galoisHom U)).toEquiv,
      D.ker_galoisHom hU, Subgroup.relIndex, Subgroup.index]
  have hle : Nat.card (D.normExt U ≃ₐ[D.normField ⊤] D.normExt U) ≤
      Module.finrank (D.normField ⊤) (D.normExt U) := by
    rw [Nat.card_congr (algEquivEquivAlgHom _ _).toEquiv]
    exact card_algHom_le_finrank _ _ _
  have hcard : Nat.card (D.galoisHom U).range =
      Nat.card (D.normExt U ≃ₐ[D.normField ⊤] D.normExt U) :=
    le_antisymm (Subgroup.card_le_card_group _) (hle.trans (hfin.trans hrange.symm).le)
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ (le_antisymm hle ?_), fun f ↦ ?_⟩
  · rw [← hcard, hrange, hfin]
  · exact MonoidHom.range_eq_top.1 (Subgroup.eq_top_of_card_eq _ hcard) f

/-- For `U` open and normal, the field of norms of `U` is a Galois extension of that of `⊤`
([Wintenberger 1983, Thm. 3.1.2][Wintenberger1983]). -/
theorem isGalois_normExt (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] :
    IsGalois (D.normField ⊤) (D.normExt U) :=
  (D.isGalois_normExt_and_surjective_galoisHom hU).1

/-- For `U` open and normal, every automorphism of the field of norms of `U` over that of `⊤`
comes from an element of `⨅ n, D.H n` ([Wintenberger 1983, Thm. 3.1.2][Wintenberger1983]). -/
theorem galoisHom_surjective (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal] :
    Function.Surjective (D.galoisHom U) :=
  (D.isGalois_normExt_and_surjective_galoisHom hU).2

end GaloisAction

end NormFieldData

end LocalFieldReconstruction.MixedChar
