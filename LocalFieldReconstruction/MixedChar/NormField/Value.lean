module

public import Mathlib
public import LocalFieldReconstruction.MixedChar.NormField.Ring

/-!
# Values, division and finiteness in the norm ring of an upper tower

Let `D : LocalFieldReconstruction.MixedChar.NormFieldData K p` be an upper tower of `K` of degree
`D.d` with a uniformizer `D.π` of `K`, `U` an open normal subgroup of the absolute Galois group of
`K`, and `b` a threshold past which the upper ramification groups of `K` lie in `U`. This file
proves the three properties of the norm ring `D.normRing U` from which its fraction field in the
tilt field of `ℂ_[p]` is shown to be a local field:

* the projections `D.pr n` take finitely many values on it: the reduced integers
  `D.residueImage (D.field U n)` form a finite set, as the reduction modulo `D.ideal` kills
  `D.π`, and the integers of a local field modulo a nonzero ideal form a finite ring;
* it is closed under exact division in the tilt: if `v ≠ 0` and `v * y` lie in it, so does `y`;
* it contains an element whose untilt has norm strictly between `0` and `1`, a lift of a
  uniformizer of `D.field U (b + 2)`, which is totally ramified of degree `D.d ^ 2` over
  `D.field U b` and so has norm larger than `D.ρ`.

Elements of the tilt are read through `D.root n x`, the untilt of the `D.d ^ n`-th root of `x`:
its class modulo `D.ideal` is `D.pr n x`, and its norm tends to `1` as `n` grows when `x ≠ 0`.

## Main definitions

* `LocalFieldReconstruction.MixedChar.NormFieldData.root`: the untilt of the `D.d ^ n`-th root.

## Main statements

* `LocalFieldReconstruction.MixedChar.NormFieldData.finite_residueImage_field`: the reduced
  integers of `D.field U n` form a finite set.
* `LocalFieldReconstruction.MixedChar.NormFieldData.mem_normRing_of_mul_mem`: the norm ring is
  closed under exact division.
* `LocalFieldReconstruction.MixedChar.NormFieldData.exists_mem_normRing_norm_untilt_lt_one`: the
  norm ring has an element whose untilt has norm strictly between `0` and `1`.

## Implementation notes

* The values of the norm ring are not computed: the field of norms is shown to be locally compact
  directly, from the finiteness above, and the discreteness of its norm is then a consequence.
* In the division, the precision `D.ρ` is lost at one level and recovered one level down: the
  root of `y` is only within `D.ρ` divided by the norm of the root of `v`, a number slightly less
  than `1`, of an integer of the field of the tower; but `D.d`-th powers are additive modulo `p`,
  which lies in `D.ideal`, so that the projection of `y` one level down is the reduction of the
  `D.d`-th power of that integer, and lies in the reduced integers by the norm congruence
  (`LocalFieldReconstruction.MixedChar.NormFieldData.pow_mem_residueImage_and_exists_pow_eq`).

## References

* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), 59–89.
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification IntermediateField PreTilt

namespace LocalFieldReconstruction.MixedChar

/-- In an ultrametric normed group, `a` has the norm of `b` when `‖a - b‖ ≤ c < ‖b‖`. -/
theorem norm_eq_of_norm_sub_le_of_lt {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {a b : E} {c : ℝ} (h : ‖a - b‖ ≤ c) (hc : c < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h₁ : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (a - b) b
  have h₂ : ‖b‖ ≤ max ‖b - a‖ ‖a‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (b - a) a
  rw [norm_sub_rev] at h₂
  refine le_antisymm (h₁.trans (max_le (h.trans hc.le) le_rfl)) ?_
  rcases le_max_iff.1 h₂ with h₃ | h₃
  · exact absurd (h₃.trans h) (not_le.2 hc)
  · exact h₃

namespace NormFieldData

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  (D : NormFieldData K p)

omit [FinitePadicExtension K p] in
/-- The untilt of the `D.d ^ n`-th root of `x`: its class modulo `D.ideal` is `D.pr n x`. -/
noncomputable def root (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) : 𝓞_ℂ_[p] :=
  untilt (((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[D.f * n]) x)

/-- `D.pr n x` is the class of `D.root n x` modulo `D.ideal`. -/
theorem pr_eq_mk_root (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) :
    D.pr n x = Ideal.Quotient.mk D.ideal (D.root n x) :=
  D.pr_apply n x

omit [FinitePadicExtension K p] in
/-- `D.root n x` is a `D.d ^ n`-th root of the untilt of `x`. -/
theorem root_pow (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) : D.root n x ^ D.d ^ n = x.untilt := by
  rw [root, D.d_eq, ← pow_mul, untilt_iterate_frobeniusEquiv_symm_pow]

omit [FinitePadicExtension K p] in
/-- The norm of `D.root n x` is the `D.d ^ n`-th root of the norm of the untilt of `x`. -/
theorem norm_root_pow (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) :
    ‖(D.root n x : ℂ_[p])‖ ^ D.d ^ n = ‖(x.untilt : ℂ_[p])‖ := by
  rw [← norm_pow, ← SubmonoidClass.coe_pow, root_pow]

omit [FinitePadicExtension K p] in
theorem root_mul (n : ℕ) (x y : PreTilt 𝓞_ℂ_[p] p) :
    D.root n (x * y) = D.root n x * D.root n y := by
  rw [root, iterate_map_mul, map_mul]
  rfl

omit [FinitePadicExtension K p] in
/-- The roots are compatible: `D.root (n + 1) x ^ D.d = D.root n x`. -/
theorem root_succ_pow (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) : D.root (n + 1) x ^ D.d = D.root n x := by
  rw [root, root, D.d_eq, mul_add, mul_one, add_comm, Function.iterate_add_apply,
    untilt_iterate_frobeniusEquiv_symm_pow]

omit [FinitePadicExtension K p] in
theorem norm_root_le_one (n : ℕ) (x : PreTilt 𝓞_ℂ_[p] p) : ‖(D.root n x : ℂ_[p])‖ ≤ 1 :=
  PadicComplexInt.mem_iff_norm_le_one.1 (D.root n x).property

/-- `D.pr n x` lies in the reduced integers of `M` when the root `D.root n x` is within `D.ρ` of an
integer of `M`. -/
theorem pr_mem_residueImage_iff {M : IntermediateField K (AlgebraicClosure K)} (n : ℕ)
    (x : PreTilt 𝓞_ℂ_[p] p) :
    D.pr n x ∈ D.residueImage M ↔
      ∃ a ∈ integerImage K p M, ‖(D.root n x : ℂ_[p]) - a‖ ≤ D.ρ := by
  rw [pr_eq_mk_root, mem_residueImage]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ ?_
  rw [eq_comm, Ideal.Quotient.eq, mem_ideal]
  push_cast
  rfl

/-- Two elements of the tilt have the same `n`-th projection exactly when the untilt of their
difference has norm at most `D.ρ ^ D.d ^ n`. -/
theorem pr_eq_pr_iff (n : ℕ) (x y : PreTilt 𝓞_ℂ_[p] p) :
    D.pr n x = D.pr n y ↔ ‖((x - y).untilt : ℂ_[p])‖ ≤ D.ρ ^ D.d ^ n := by
  rw [← sub_eq_zero, ← map_sub, pr_eq_zero_iff]

omit [FinitePadicExtension K p] in
/-- The roots of a nonzero element of the tilt have norms tending to `1`: past some index they
exceed any given `τ < 1`. -/
theorem exists_lt_norm_root {x : PreTilt 𝓞_ℂ_[p] p} (hx : x ≠ 0) {τ : ℝ} (hτ : τ < 1) :
    ∃ N, ∀ m, N ≤ m → τ < ‖(D.root m x : ℂ_[p])‖ := by
  have hpos : 0 < ‖(x.untilt : ℂ_[p])‖ := by
    refine norm_pos_iff.2 fun h ↦ hx ?_
    rw [← untilt_eq_zero_iff]
    exact Subtype.ext h
  rcases lt_or_ge τ 0 with hτ0 | hτ0
  · exact ⟨0, fun m _ ↦ hτ0.trans_le (norm_nonneg _)⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos hτ
  refine ⟨N, fun m hm ↦ ?_⟩
  by_contra h
  rw [not_lt] at h
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) h (D.d ^ m)
  rw [norm_root_pow] at h₁
  have h₂ : τ ^ D.d ^ m ≤ τ ^ N :=
    pow_le_pow_of_le_one hτ0 hτ.le (hm.trans (Nat.lt_pow_self D.one_lt_d).le)
  linarith

/-- The reduced integers of a finite extension `M` of `K` form a finite set: the reduction of
`𝒪[M]` modulo `D.ideal` kills the uniformizer `D.π`, and `𝒪[M]` modulo `D.π` is finite. -/
theorem finite_residueImage {M : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K M]
    [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [ValuativeExtension K M] :
    (D.residueImage M : Set (𝓞_ℂ_[p] ⧸ D.ideal)).Finite := by
  have hint (y : 𝒪[M]) : ‖padicComplexEmbedding K p ((y : M) : AlgebraicClosure K)‖ ≤ 1 :=
    (valuation_le_one_iff_norm_le_one (p := p) M.val (y : M)).1 y.property
  let φ : 𝒪[M] →+* 𝓞_ℂ_[p] ⧸ D.ideal := (Ideal.Quotient.mk D.ideal).comp
    (((padicComplexEmbedding K p).toRingHom.comp (M.val.toRingHom.comp (𝒪[M]).subtype)).codRestrict
      𝓞_ℂ_[p] fun y ↦ PadicComplexInt.mem_iff_norm_le_one.2 (hint y))
  let I : Ideal 𝒪[M] := Ideal.span {algebraMap 𝒪[K] 𝒪[M] D.π}
  have hI : I ≤ RingHom.ker φ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ((D.mem_ideal).2 (le_of_eq_of_le ?_ D.r_le_ρ))
    exact congrArg norm (congrArg (padicComplexEmbedding K p) (M.val.commutes (D.π : K)))
  have hI0 : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have h' := congrArg (fun z : 𝒪[M] ↦ ((z : M) : AlgebraicClosure K)) h
    simp only [ZeroMemClass.coe_zero] at h'
    exact D.irreducible.ne_zero (Subtype.ext ((map_eq_zero_iff _
      ((algebraMap K (AlgebraicClosure K)).injective)).1
      ((M.val.commutes (D.π : K)).symm.trans h')))
  have : Finite (𝒪[M] ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI0
  refine (Set.finite_range (Ideal.Quotient.lift I φ hI)).subset fun w hw ↦ ?_
  obtain ⟨a, ha, rfl⟩ := D.mem_residueImage.1 hw
  obtain ⟨y, hy, hya⟩ := mem_integerImage.1 ha
  have hy1 : valuation M (⟨y, hy⟩ : M) ≤ 1 := (valuation_le_one_iff_norm_le_one (p := p) M.val
    (⟨y, hy⟩ : M)).2 (hya ▸ PadicComplexInt.mem_iff_norm_le_one.1 a.property)
  exact ⟨Ideal.Quotient.mk I ⟨⟨y, hy⟩, hy1⟩, congrArg (Ideal.Quotient.mk D.ideal)
    (Subtype.ext hya)⟩

/-- The reduced integers of the field `D.field U n` form a finite set, for `U` open. -/
theorem finite_residueImage_field {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) (n : ℕ) :
    (D.residueImage (D.field U n) : Set (𝓞_ℂ_[p] ⧸ D.ideal)).Finite := by
  have : CharZero K := FinitePadicExtension.charZero K p
  have : FiniteDimensional K (D.field U n) :=
    finiteDimensional_fixedField_of_isOpen (D.isUpperTower.isOpen_inf hU n)
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) (D.field U n)
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) (D.field U n)
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) (D.field U n)
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) (D.field U n)
  exact D.finite_residueImage

section Threshold

variable {U : Subgroup (Field.absoluteGaloisGroup K)} {b : ℕ}

/-- The norm ring is closed under exact division: if `v ≠ 0` and `v * y` lie in it, so does `y`.
At a large level, the roots of `v` and of `v * y` are within `D.ρ` of integers of the field of
the tower at that level, and the root of `v` has norm close to `1`. The quotient of these integers
is then an integer of that field so close to the root of `y` that their `D.d`-th powers agree
modulo `D.ideal`, as `D.d`-th powers are additive modulo `p`; one level down, the projection of
`y` is the reduction of the `D.d`-th power of an integer, which lies in the reduced integers by the
norm congruence. -/
theorem mem_normRing_of_mul_mem
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    {v y : PreTilt 𝓞_ℂ_[p] p} (hv : v ∈ D.normRing U) (hv0 : v ≠ 0)
    (hvy : v * y ∈ D.normRing U) : y ∈ D.normRing U := by
  obtain ⟨N, hN⟩ := D.exists_lt_norm_root hv0 D.ρ_lt_one
  refine Filter.eventually_atTop.2 ⟨max b N, fun m hm ↦ ?_⟩
  have hbm : b ≤ m := (le_max_left b N).trans hm
  have hNm : N ≤ m := (le_max_right b N).trans hm
  obtain ⟨w, hw, hvw⟩ := (D.pr_mem_residueImage_iff (m + 1) v).1
    (D.pr_mem_of_mem_normRing hU hb (by omega) hv)
  obtain ⟨a, ha, hvya⟩ := (D.pr_mem_residueImage_iff (m + 1) (v * y)).1
    (D.pr_mem_of_mem_normRing hU hb (by omega) hvy)
  rw [root_mul, Subring.coe_mul] at hvya
  -- the norm `t` of the root of `v` at level `m + 1`
  have htd : ‖(D.root (m + 1) v : ℂ_[p])‖ ^ D.d = ‖(D.root m v : ℂ_[p])‖ := by
    rw [← norm_pow, ← SubmonoidClass.coe_pow, root_succ_pow]
  have hρt : D.ρ < ‖(D.root (m + 1) v : ℂ_[p])‖ :=
    (hN m hNm).trans_le (htd ▸ pow_le_of_le_one (norm_nonneg _) (D.norm_root_le_one _ _)
      D.d_pos.ne')
  have hw' : ‖(w : ℂ_[p])‖ = ‖(D.root (m + 1) v : ℂ_[p])‖ :=
    norm_eq_of_norm_sub_le_of_lt (by rwa [norm_sub_rev]) hρt
  have ht0 : 0 < ‖(D.root (m + 1) v : ℂ_[p])‖ := D.ρ_pos.trans hρt
  have hw0 : (w : ℂ_[p]) ≠ 0 := norm_pos_iff.1 (hw' ▸ ht0)
  obtain ⟨α, hα, hαa⟩ := mem_integerImage.1 ha
  obtain ⟨β, hβ, hβw⟩ := mem_integerImage.1 hw
  -- the quotient `c = a / w` approximates the root of `y`
  have hδ : ‖(D.root (m + 1) y : ℂ_[p]) - a / w‖ * ‖(D.root (m + 1) v : ℂ_[p])‖ ≤ D.ρ := by
    have e : ((D.root (m + 1) y : ℂ_[p]) - a / w) * w =
        (D.root (m + 1) y : ℂ_[p]) * (w - D.root (m + 1) v) +
          ((D.root (m + 1) v : ℂ_[p]) * D.root (m + 1) y - a) := by
      rw [sub_mul, div_mul_cancel₀ _ hw0]
      ring
    rw [← hw', ← norm_mul, e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hvya)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (D.norm_root_le_one _ _)).trans
      (by rwa [norm_sub_rev])
  set δ := ‖(D.root (m + 1) y : ℂ_[p]) - a / w‖
  have hδd : δ ^ D.d ≤ D.ρ := by
    have hd1 : D.ρ ^ (D.d - 1) ≤ ‖(D.root (m + 1) v : ℂ_[p])‖ ^ D.d := by
      rw [htd]
      exact (pow_le_of_le_one D.ρ_nonneg D.ρ_lt_one.le (by have := D.one_lt_d; omega)).trans
        (hN m hNm).le
    have hρd : 0 < D.ρ ^ (D.d - 1) := pow_pos D.ρ_pos _
    refine le_of_mul_le_mul_left ?_ hρd
    calc D.ρ ^ (D.d - 1) * δ ^ D.d
        ≤ ‖(D.root (m + 1) v : ℂ_[p])‖ ^ D.d * δ ^ D.d :=
          mul_le_mul_of_nonneg_right hd1 (by positivity)
      _ = (δ * ‖(D.root (m + 1) v : ℂ_[p])‖) ^ D.d := by ring
      _ ≤ D.ρ ^ D.d := pow_le_pow_left₀ (by positivity) hδ _
      _ = D.ρ ^ (D.d - 1) * D.ρ := by rw [← pow_succ, Nat.sub_add_cancel D.d_pos]
  have hδ1 : δ ≤ 1 := by
    by_contra h
    exact (one_lt_pow₀ (not_le.1 h) D.d_pos.ne').not_ge (hδd.trans D.ρ_lt_one.le)
  have hc1 : ‖(a : ℂ_[p]) / w‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max ((D.root (m + 1) y : ℂ_[p]))
      (-((D.root (m + 1) y : ℂ_[p]) - a / w))
    rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at h
    exact h.trans (max_le (D.norm_root_le_one _ _) hδ1)
  let c : 𝓞_ℂ_[p] := ⟨a / w, PadicComplexInt.mem_iff_norm_le_one.2 hc1⟩
  have hc : c ∈ integerImage K p (D.field U (m + 1)) :=
    mem_integerImage.2 ⟨α / β, div_mem hα hβ, by rw [map_div₀, hαa, hβw]⟩
  have hmem := (D.pow_mem_residueImage_and_exists_pow_eq hU hb hbm).1 _
    (D.mem_residueImage.2 ⟨c, hc, rfl⟩)
  -- the `D.d`-th powers of the root of `y` and of `c` agree modulo `D.ideal`
  have hfrob := congrArg (Ideal.Quotient.factor D.span_le_ideal)
    (sub_pow_char_pow (p := p) (n := D.f)
      (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) (D.root (m + 1) y))
      (Ideal.Quotient.mk (Ideal.span {(p : 𝓞_ℂ_[p])}) c))
  rw [RingHom.map_pow, RingHom.map_sub, RingHom.map_sub, RingHom.map_pow, RingHom.map_pow,
    Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, ← D.d_eq] at hfrob
  have hzero : (Ideal.Quotient.mk D.ideal (D.root (m + 1) y) -
      Ideal.Quotient.mk D.ideal c) ^ D.d = 0 := by
    rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_ideal]
    push_cast
    rw [norm_pow]
    exact hδd
  rw [hfrob, sub_eq_zero] at hzero
  rw [← D.pr_succ_pow, pr_eq_mk_root, hzero]
  exact hmem

/-- For `b ≤ n`, every element `z` of `D.field U n` of norm less than `1` has norm at most
`‖padicComplexEmbedding K p y‖ ^ D.d` for some `y` of `D.field U (n + 1)` of norm less than `1`:
take `y` a uniformizer of `D.field U (n + 1)`, which is totally ramified of degree `D.d` over
`D.field U n`, so that `y ^ D.d` divides a uniformizer of `D.field U n`, which divides `z`. -/
theorem exists_norm_le_norm_pow
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) {n : ℕ} (hn : b ≤ n)
    {z : AlgebraicClosure K} (hz : z ∈ D.field U n) (hz1 : ‖padicComplexEmbedding K p z‖ < 1) :
    ∃ y ∈ D.field U (n + 1), ‖padicComplexEmbedding K p y‖ < 1 ∧
      ‖padicComplexEmbedding K p z‖ ≤ ‖padicComplexEmbedding K p y‖ ^ D.d := by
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
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[D.field U n]
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[D.field U (n + 1)]
  refine ⟨((ϖ' : D.field U (n + 1)) : AlgebraicClosure K), (ϖ' : D.field U (n + 1)).property,
    ?_, ?_⟩
  · have h := (valuation (D.field U (n + 1))).mem_maximalIdeal_iff.mp
      ((IsLocalRing.mem_maximalIdeal _).2 hϖ'.not_isUnit)
    rw [← map_one (valuation (D.field U (n + 1))),
      valuation_lt_valuation_iff_norm_lt (p := p) (D.field U (n + 1)).val] at h
    simpa using h
  · -- `z` is divisible by `ϖ`
    have hzv : valuation (D.field U n) ⟨z, hz⟩ < 1 := by
      rw [← map_one (valuation (D.field U n)),
        valuation_lt_valuation_iff_norm_lt (p := p) (D.field U n).val]
      simpa using hz1
    have hzm : (⟨⟨z, hz⟩, hzv.le⟩ : 𝒪[D.field U n]) ∈ 𝓂[D.field U n] :=
      (valuation (D.field U n)).mem_maximalIdeal_iff.mpr hzv
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.mem_span_singleton] at hzm
    have h₁ := (valuation_le_valuation_iff_norm_le (p := p) (D.field U n).val _ _).1
      ((Valuation.integer.integers (valuation (D.field U n))).dvd_iff_le.1 hzm)
    -- `ϖ` is divisible by `ϖ' ^ D.d`
    have hval : IsDiscreteValuationRing.addVal 𝒪[D.field U (n + 1)] (ϖ' ^ D.d) ≤
        IsDiscreteValuationRing.addVal 𝒪[D.field U (n + 1)]
          (algebraMap 𝒪[D.field U n] 𝒪[D.field U (n + 1)] ϖ) := by
      rw [IsDiscreteValuationRing.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ',
        addVal_algebraMap, IsDiscreteValuationRing.addVal_uniformizer hϖ,
        hH.ramificationIndex_layer hb hn hM hM']
    have h₂ := (valuation_le_valuation_iff_norm_le (p := p) (D.field U (n + 1)).val _ _).1
      ((Valuation.integer.integers (valuation (D.field U (n + 1)))).dvd_iff_le.1
        (IsDiscreteValuationRing.addVal_le_iff_dvd.1 hval))
    refine h₁.trans (le_of_eq_of_le ?_ (h₂.trans_eq ?_))
    · rfl
    · rw [map_pow, map_pow, map_pow, norm_pow]
      rfl

/-- The norm ring contains an element whose untilt has norm strictly between `0` and `1`: lift
the reduction of a uniformizer of `D.field U (b + 2)`, whose norm is larger than `D.ρ`, as
`D.field U (b + 2)` is totally ramified of degree `D.d ^ 2` over `D.field U b`, which contains
`D.π`. -/
theorem exists_mem_normRing_norm_untilt_lt_one
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) [U.Normal]
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U) :
    ∃ x ∈ D.normRing U, 0 < ‖(x.untilt : ℂ_[p])‖ ∧ ‖(x.untilt : ℂ_[p])‖ < 1 := by
  have hπ : algebraMap K (AlgebraicClosure K) (D.π : K) ∈ D.field U b :=
    IntermediateField.algebraMap_mem _ _
  obtain ⟨y₁, hy₁, hy₁1, h₁⟩ := D.exists_norm_le_norm_pow hU hb le_rfl hπ D.r_lt_one
  obtain ⟨y₂, hy₂, hy₂1, h₂⟩ := D.exists_norm_le_norm_pow hU hb (Nat.le_succ b) hy₁ hy₁1
  have hρ₁ : D.ρ ≤ ‖padicComplexEmbedding K p y₁‖ := by
    rw [← pow_le_pow_iff_left₀ D.ρ_nonneg (norm_nonneg _) D.d_pos.ne', D.ρ_pow_d]
    exact h₁
  have hρ₂ : D.ρ < ‖padicComplexEmbedding K p y₂‖ := by
    rw [← pow_lt_pow_iff_left₀ D.ρ_nonneg (norm_nonneg _) D.d_pos.ne']
    exact (pow_lt_self_of_lt_one₀ D.ρ_pos D.ρ_lt_one D.one_lt_d).trans_le (hρ₁.trans h₂)
  let a : 𝓞_ℂ_[p] := ⟨_, PadicComplexInt.mem_iff_norm_le_one.2 hy₂1.le⟩
  obtain ⟨x, hx, hxa⟩ := D.exists_mem_normRing_pr_eq hU hb (n := b + 1 + 1) (by omega)
    (D.mem_residueImage.2 ⟨a, mem_integerImage.2 ⟨y₂, hy₂, rfl⟩, rfl⟩)
  rw [pr_eq_mk_root, Ideal.Quotient.eq, mem_ideal] at hxa
  push_cast at hxa
  have hroot := norm_eq_of_norm_sub_le_of_lt hxa hρ₂
  refine ⟨x, hx, ?_, ?_⟩ <;> rw [← D.norm_root_pow (b + 1 + 1) x, hroot]
  · exact pow_pos (D.ρ_pos.trans hρ₂) _
  · exact pow_lt_one₀ (norm_nonneg _) hy₂1 (pow_ne_zero _ D.d_pos.ne')

end Threshold

end NormFieldData

end LocalFieldReconstruction.MixedChar
