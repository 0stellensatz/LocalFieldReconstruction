module

public import Mathlib
public import LocalFieldReconstruction.LocalField.FieldIsomorphism
public import LocalFieldReconstruction.EqualChar.Reduction.MaximalPExtensionTransport
public import LocalFieldReconstruction.MixedChar.ClassFieldTower

/-!
# Rigidity of the base field in characteristic zero

Let `T` be a local field of characteristic `0` whose residue field has characteristic `p`, let `ε`
be a ring automorphism of `T` and `ν` a ring automorphism of `AlgebraicClosure T` extending it. If
`ν` commutes on the maximal `p`-extension `LocalFieldReconstruction.maximalPExtension T p` with
every element of an open subgroup `H` of `Field.absoluteGaloisGroup T`, then `ε` is the identity.

The proof runs through the class-field tower of `T`
(`LocalFieldReconstruction.MixedChar.classFieldTower`). The units whose Artin symbol comes from `H`
form an open subgroup of `Tˣ`, so contain `unitFiltration T (m + 1)` for some `m`. For `y` there,
with Artin symbol represented by `σ ∈ H`, the conjugate of `σ` by `ν` represents the Artin symbol
of `ε y` (`TauCeti.ClassFieldTheory.artinMap_congr`) and agrees with `σ` on the maximal
`p`-extension. So the Artin symbol of the principal unit `y⁻¹ * ε y` is represented by an element
of the pro-`p` kernel, which lies in every group of the class-field tower; hence `y⁻¹ * ε y` lies
in every `unitFiltration T (n + 1)` and is `1`. An automorphism fixing all of
`unitFiltration T (m + 1)` is the identity, because `1 + π ^ (m + 1) * a` lies there for every
integer `a`.

## Main statements

* `LocalFieldReconstruction.MixedChar.eq_refl_of_forall_mem_unitFiltration`: a ring automorphism
  of `T` fixing a step of the unit filtration is the identity.
* `LocalFieldReconstruction.MixedChar.eq_refl_of_forall_commute_maximalPExtension`: the rigidity
  statement above.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open TauCeti TauCeti.ClassFieldTheory ValuativeRel

section Units

variable {T : Type*} [Field T] [ValuativeRel T] [TopologicalSpace T]
  [IsNonarchimedeanLocalField T]

/-- A unit is principal exactly when its difference with `1` has valuation less than `1`. -/
theorem mem_unitFiltration_one_iff_valuation_sub_one_lt_one {x : Tˣ} :
    x ∈ unitFiltration T 1 ↔ valuation T ((x : T) - 1) < 1 := by
  rw [unitFiltration_one, ValuationSubring.mem_principalUnitGroup_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring (valuation T)).lt_one_iff_lt_one]

/-- A ring automorphism of `T` maps principal units to principal units. -/
theorem unitsMap_mem_unitFiltration_one (ε : T ≃+* T) {x : Tˣ} (hx : x ∈ unitFiltration T 1) :
    Units.map ε.toMonoidHom x ∈ unitFiltration T 1 := by
  rw [mem_unitFiltration_one_iff_valuation_sub_one_lt_one] at hx ⊢
  have h := vle_map_iff ε 1 ((x : T) - 1)
  rw [(valuation T).vle_iff_le, (valuation T).vle_iff_le] at h
  simp only [map_one, map_sub] at h
  rw [← not_le] at hx ⊢
  exact fun h' ↦ hx (h.1 h')

/-- A ring automorphism `ε` of `T` fixing every unit of `unitFiltration T (m + 1)` is the
identity: it fixes `1 + c * a` for `c` the `(m + 1)`-st power of a uniformizer and `a` integral,
hence `c * a` and `c`, hence every integral element, and so every element. -/
theorem eq_refl_of_forall_mem_unitFiltration (ε : T ≃+* T) (m : ℕ)
    (h : ∀ y ∈ unitFiltration T (m + 1), Units.map ε.toMonoidHom y = y) :
    ε = RingEquiv.refl T := by
  have hπ := irreducible_uniformizer T
  set c : T := ((uniformizer T : 𝒪[T]) : T) ^ (m + 1)
  have hc1 : valuation T c < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le (Valuation.integer.v_irreducible_lt_one (v := valuation T) hπ)
      (Nat.succ_ne_zero m)
  -- `ε` fixes `c * a` for every integral `a`
  have hca : ∀ a : T, valuation T a ≤ 1 → ε (c * a) = c * a := by
    intro a ha
    have hle : valuation T (c * a) ≤ valuation T c := by
      rw [map_mul]
      exact mul_le_of_le_one_right' ha
    have hne : 1 + c * a ≠ 0 := by
      intro h0
      have : valuation T (c * a) = 1 := by
        rw [show c * a = -1 from eq_neg_of_add_eq_zero_right h0, (valuation T).map_neg,
          map_one]
      exact (hle.trans_lt hc1).ne this
    have hmem : Units.mk0 (1 + c * a) hne ∈ unitFiltration T (m + 1) := by
      rw [mem_unitFiltration_succ_valuation m _ _ hπ, Units.val_mk0, add_sub_cancel_left]
      exact hle
    have := congrArg Units.val (h _ hmem)
    change ε (1 + c * a) = 1 + c * a at this
    rw [map_add, map_one] at this
    exact add_left_cancel this
  have hc : ε c = c := by simpa using hca 1 (by simp)
  have hc0 : c ≠ 0 := pow_ne_zero _ fun h0 ↦ hπ.ne_zero (Subtype.ext h0)
  -- hence every integral element, and every element
  have hint : ∀ x : T, valuation T x ≤ 1 → ε x = x := by
    intro x hx
    have := hca x hx
    rw [map_mul, hc] at this
    exact mul_left_cancel₀ hc0 this
  refine RingEquiv.ext fun x ↦ ?_
  rcases le_total (valuation T x) 1 with hx | hx
  · exact hint x hx
  · have hinv : valuation T x⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ hx
    have := hint _ hinv
    rw [map_inv₀, inv_inj] at this
    exact this

end Units

/-- **Rigidity in characteristic `0`.** A ring automorphism `ν` of the algebraic closure of a
local field `T` of characteristic `0`, restricting to `ε` on `T`, and commuting on the maximal
`p`-extension of `T` with every element of an open subgroup `H` of `Field.absoluteGaloisGroup T`,
is the identity on `T`. -/
theorem eq_refl_of_forall_commute_maximalPExtension (T : Type) [Field T] [ValuativeRel T]
    [TopologicalSpace T] [IsNonarchimedeanLocalField T] [CharZero T] (p : ℕ)
    (hp : ringChar 𝓀[T] = p) (ε : T ≃+* T) (ν : AlgebraicClosure T ≃+* AlgebraicClosure T)
    (hν : ∀ a : T, ν (algebraMap T _ a) = algebraMap T _ (ε a))
    (H : Subgroup (Field.absoluteGaloisGroup T))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup T)))
    (hcomm : ∀ σ ∈ H, ∀ x ∈ maximalPExtension T p, ν (galoisAut σ x) = galoisAut σ (ν x)) :
    ε = RingEquiv.refl T := by
  set q := QuotientGroup.mk' (commutator (Field.absoluteGaloisGroup T)).topologicalClosure
  -- step 2: the units whose Artin symbol comes from `H` form an open subgroup, which contains a
  -- step of the unit filtration
  have hW : IsOpen (((H.map q).comap (artinMap T) : Subgroup Tˣ) : Set Tˣ) :=
    (continuous_artinMap T).isOpen_preimage _ (QuotientGroup.isOpenMap_coe _ hH)
  obtain ⟨m, -, hm⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.1 (hW.mem_nhds (one_mem _))
  refine eq_refl_of_forall_mem_unitFiltration ε m fun y hy ↦ ?_
  have hy1 : y ∈ unitFiltration T 1 := unitFiltration_antitone (by omega) hy
  obtain ⟨σ, hσH, hσ⟩ := hm (unitFiltration_antitone (Nat.le_succ m) hy)
  -- step 3: the conjugate of `σ` by `ν` represents the Artin symbol of `ε y`, and agrees with `σ`
  -- on the maximal `p`-extension
  have hconj := artinMap_congr ε (continuous_ringEquiv ε) ν hν y σ (conjugate hν σ)
    (fun w ↦ by
      change ν (galoisAut σ w) = galoisAut (conjugate hν σ) (ν w)
      rw [galoisAut_conjugate_apply, RingEquiv.symm_apply_apply]) hσ
  have hagree : ∀ x ∈ maximalPExtension T p, galoisAut σ x = galoisAut (conjugate hν σ) x := by
    intro x hx
    have hx' : ν.symm x ∈ maximalPExtension T p :=
      (apply_mem_maximalPExtension_iff hν).1 (by rwa [RingEquiv.apply_symm_apply])
    rw [galoisAut_conjugate_apply, hcomm σ hσH _ hx', RingEquiv.apply_symm_apply]
  have hτ : σ⁻¹ * conjugate hν σ ∈ proPKernel T p :=
    QuotientGroup.eq.1 (mk_eq_mk_iff_forall_maximalPExtension.2 hagree)
  -- step 4: `ε y / y` is a principal unit whose Artin symbol lies in the pro-`p` kernel, so in
  -- every group of the class-field tower; it is therefore `1`
  set z := y⁻¹ * Units.map ε.toMonoidHom y
  have hz : ((σ⁻¹ * conjugate hν σ : Field.absoluteGaloisGroup T) :
      Field.absoluteGaloisGroupAbelianization T) = artinMap T z := by
    change q (σ⁻¹ * conjugate hν σ) = _
    rw [map_mul, map_inv, map_mul, map_inv]
    exact congrArg₂ (fun a b ↦ a⁻¹ * b) hσ hconj
  have hz1 : z ∈ unitFiltration T 1 :=
    mul_mem (inv_mem hy1) (unitsMap_mem_unitFiltration_one ε hy1)
  have hzbot : z ∈ ⨅ i, unitFiltration T i := by
    refine Subgroup.mem_iInf.2 fun i ↦ ?_
    cases i with
    | zero => exact unitFiltration_antitone (Nat.zero_le 1) hz1
    | succ i =>
      exact mem_unitFiltration_of_artinMap_mem i hz1 _ hz
        (proPKernel_le_classFieldTower T hp i hτ)
  rw [iInf_unitFiltration, Subgroup.mem_bot] at hzbot
  exact (inv_mul_eq_one.1 hzbot).symm

end LocalFieldReconstruction.MixedChar
