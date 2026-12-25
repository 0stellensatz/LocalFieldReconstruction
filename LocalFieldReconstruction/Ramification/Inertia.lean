module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import TauCeti.NumberTheory.LocalField.Tame.Quotient
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition

/-!
# Inertia is determined by the upper ramification groups of positive index

An isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` of the absolute
Galois groups of two nonarchimedean local fields that maps the upper ramification group
`TauCeti.localAbsoluteUpperRamificationGroup K₀ v` onto
`TauCeti.localAbsoluteUpperRamificationGroup K₁ v` for every `v` with `0 < (v : ℝ)` maps the inertia
subgroup `TauCeti.inertiaSubgroup K₀` onto `TauCeti.inertiaSubgroup K₁`, and so respects the
filtration at every index `v` with `0 ≤ (v : ℝ)`.

The argument is group-theoretic. Wild inertia is the closure of the union of the upper ramification
groups of positive index
(`TauCeti.topologicalClosure_biSup_pos_localAbsoluteUpperRamificationGroup`), so `α` maps wild
inertia onto wild inertia. Inertia is then read off from wild inertia and the group structure alone:
`σ` lies in inertia exactly when, for some `m` with `2 ≤ m` and some `g`, the conjugate
`g * σ * g⁻¹` agrees with `σ ^ m` modulo wild inertia. An element of inertia satisfies this with `g`
an arithmetic Frobenius lift and `m` the order `Nat.card 𝓀[K]` of the residue field, since
conjugation by a Frobenius lift raises every element of tame inertia to that power
([Neukirch–Schmidt–Wingberg 2008, Thm. 7.5.3][NeukirchEtAl2008]), tame inertia being identified, at
each finite level, with a group of roots of unity in the residue field
([Serre 1979, Chap. IV, §2, Prop. 7, Cor. 1][Serre1979]). Conversely, the image of such a `σ` in the
unramified quotient `zHat` of the tame quotient equals its `m`th power, that quotient being
commutative, so its `(m - 1)`th power is trivial; as the profinite integers are torsion-free, the
image is trivial, and `σ` lies in inertia.

## Main statements

* `LocalFieldReconstruction.zHat.eq_zero_of_nsmul_eq_zero`: the profinite integers are torsion-free.
* `LocalFieldReconstruction.mem_inertiaSubgroup_iff_exists_mul_mul_inv_mul_inv_pow_mem`: inertia
  read off from wild inertia and the group structure.
* `LocalFieldReconstruction.map_wildInertiaSubgroup_of_forall_pos`: `α` maps wild inertia onto wild
  inertia.
* `LocalFieldReconstruction.map_inertiaSubgroup_of_forall_pos`: `α` maps inertia onto inertia.
* `LocalFieldReconstruction.map_localAbsoluteUpperRamificationGroup_of_forall_pos`: `α` respects the
  filtration at every index `v` with `0 ≤ (v : ℝ)`.

## References

* [NeukirchEtAl2008] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der Mathematischen Wissenschaften **323**, Springer, Berlin (2008).
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics **67**, Springer, New York (1979).
-/

@[expose] public section

open ValuativeRel TauCeti TauCeti.LocalFieldsRamification

namespace LocalFieldReconstruction

/-! ## The profinite integers are torsion-free -/

universe u in
/-- The profinite integers are torsion-free: an element `a` of `Additive zHat` with `n • a = 0` for
some `n ≠ 0` is `0`, since `Additive zHat` is the product of the rings of `ℓ`-adic integers, domains
of characteristic zero (`TauCeti.zHat.ringEquivPiPadicInt`). -/
theorem zHat.eq_zero_of_nsmul_eq_zero {a : Additive zHat.{u}} {n : ℕ} (hn : n ≠ 0)
    (h : n • a = 0) : a = 0 := by
  have := Function.Injective.hasUniqueDiv zHat.ringEquivPiPadicInt.{u}.toAddMonoidHom
    zHat.ringEquivPiPadicInt.injective
  exact nsmul_right_injective hn (h.trans (smul_zero n).symm)

/-! ## Inertia, read off from wild inertia -/

section Characterization

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- An element `σ` of the absolute Galois group lies in inertia exactly when its image in the
unramified quotient `zHat` of the tame quotient is trivial. -/
theorem mem_inertiaSubgroup_iff_tameQuotientToZHat_eq_one {σ : Field.absoluteGaloisGroup K} :
    σ ∈ inertiaSubgroup K ↔ tameQuotientToZHat K (toTameQuotient K σ) = 1 := by
  rw [← toTameQuotient_mem_tameInertia_iff, ← range_tameInertiaHom, ← ker_tameQuotientToZHat,
    MonoidHom.mem_ker]
  rfl

/-- An element `σ` of the absolute Galois group lies in inertia exactly when, for some `m` with
`2 ≤ m` and some `g`, the conjugate `g * σ * g⁻¹` agrees with `σ ^ m` modulo wild inertia. For `σ`
in inertia, `g` is an arithmetic Frobenius lift and `m` the order `Nat.card 𝓀[K]` of the residue
field ([Neukirch–Schmidt–Wingberg 2008, Thm. 7.5.3][NeukirchEtAl2008]). -/
theorem mem_inertiaSubgroup_iff_exists_mul_mul_inv_mul_inv_pow_mem
    {σ : Field.absoluteGaloisGroup K} :
    σ ∈ inertiaSubgroup K ↔
      ∃ m : ℕ, 2 ≤ m ∧ ∃ g : Field.absoluteGaloisGroup K,
        g * σ * g⁻¹ * (σ ^ m)⁻¹ ∈ wildInertiaSubgroup K := by
  refine ⟨fun hσ ↦ ?_, fun ⟨m, hm, g, hg⟩ ↦ ?_⟩
  · -- Conjugation by a Frobenius lift raises tame inertia to the power `Nat.card 𝓀[K]`.
    obtain ⟨φ, hφ⟩ := exists_isArithFrobeniusLift K
    refine ⟨Nat.card 𝓀[K], Finite.one_lt_card, φ, ?_⟩
    rw [← toTameQuotient_eq_one_iff]
    simp only [map_mul, map_inv, map_pow]
    rw [hφ.toTameQuotient_mul_toTameQuotient_mul_inv hσ, mul_inv_cancel]
  · -- The image of `σ` in the commutative quotient `zHat` is its own `m`th power, so it is killed
    -- by `m - 1`, and `zHat` is torsion-free.
    rw [mem_inertiaSubgroup_iff_tameQuotientToZHat_eq_one]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [← toTameQuotient_eq_one_iff] at hg
    have h := congrArg (fun x ↦ Additive.ofMul (tameQuotientToZHat K x)) hg
    simp only [map_mul, map_inv, map_pow, map_one, ofMul_mul, ofMul_inv, ofMul_pow,
      ofMul_one] at h
    set a := Additive.ofMul (tameQuotientToZHat K (toTameQuotient K σ))
    have ha : (k + 1) • a = 0 := by
      rw [nsmul_eq_mul] at h ⊢
      push_cast at h ⊢
      linear_combination -h
    exact Additive.ofMul.injective (zHat.eq_zero_of_nsmul_eq_zero k.succ_ne_zero ha)

end Characterization

/-! ## Transport along an isomorphism of absolute Galois groups -/

section Transport

/-- A continuous isomorphism of topological groups maps the closure of a subgroup onto the closure
of its image. -/
theorem topologicalClosure_map_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (α : G ≃ₜ* H)
    (S : Subgroup G) :
    (S.map (α : G →* H)).topologicalClosure = S.topologicalClosure.map (α : G →* H) := by
  apply SetLike.coe_injective
  simp only [Subgroup.topologicalClosure_coe, Subgroup.coe_map, MonoidHom.coe_ofClass]
  exact (α.toHomeomorph.image_closure S).symm

variable {K₀ K₁ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁]

/-- An isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` mapping the
upper ramification groups of positive index of `K₀` onto those of `K₁` maps wild inertia onto wild
inertia, the closure of their union. -/
theorem map_wildInertiaSubgroup_of_forall_pos
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    (TauCeti.wildInertiaSubgroup K₀).map
        (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
      TauCeti.wildInertiaSubgroup K₁ := by
  rw [← topologicalClosure_biSup_pos_localAbsoluteUpperRamificationGroup K₀,
    ← topologicalClosure_biSup_pos_localAbsoluteUpperRamificationGroup K₁,
    ← topologicalClosure_map_continuousMulEquiv, Subgroup.map_iSup]
  congr 1
  refine iSup_congr fun v ↦ ?_
  rw [Subgroup.map_iSup]
  exact iSup_congr fun hv ↦ hα v hv

/-- A homomorphism of absolute Galois groups mapping wild inertia into wild inertia maps inertia
into inertia, by
`LocalFieldReconstruction.mem_inertiaSubgroup_iff_exists_mul_mul_inv_mul_inv_pow_mem`. -/
theorem map_inertiaSubgroup_le_of_map_wildInertiaSubgroup_le
    (f : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁)
    (hf : (wildInertiaSubgroup K₀).map f ≤ wildInertiaSubgroup K₁) :
    (inertiaSubgroup K₀).map f ≤ inertiaSubgroup K₁ := by
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨m, hm, g, hg⟩ := mem_inertiaSubgroup_iff_exists_mul_mul_inv_mul_inv_pow_mem.mp hσ
  refine mem_inertiaSubgroup_iff_exists_mul_mul_inv_mul_inv_pow_mem.mpr ⟨m, hm, f g, ?_⟩
  simpa only [map_mul, map_inv, map_pow] using hf (Subgroup.mem_map_of_mem f hg)

/-- An isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` mapping the
upper ramification groups of positive index of `K₀` onto those of `K₁` maps the inertia subgroup of
`K₀` onto that of `K₁`. -/
theorem map_inertiaSubgroup_of_forall_pos
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v) :
    (TauCeti.inertiaSubgroup K₀).map
        (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
      TauCeti.inertiaSubgroup K₁ := by
  have hw := map_wildInertiaSubgroup_of_forall_pos α hα
  refine le_antisymm (map_inertiaSubgroup_le_of_map_wildInertiaSubgroup_le _ hw.le)
    fun τ hτ ↦ ?_
  have hw' : (wildInertiaSubgroup K₁).map
      (α.symm : Field.absoluteGaloisGroup K₁ →* Field.absoluteGaloisGroup K₀) ≤
        wildInertiaSubgroup K₀ := by
    rw [← hw]
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    simpa using hσ
  refine ⟨_, map_inertiaSubgroup_le_of_map_wildInertiaSubgroup_le _ hw'
    (Subgroup.mem_map_of_mem _ hτ), ?_⟩
  simp

/-- An isomorphism `α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁` mapping the
upper ramification groups of positive index of `K₀` onto those of `K₁` maps the upper ramification
group of `K₀` of every index `v` with `0 ≤ (v : ℝ)` onto that of `K₁`: at `0`, the two inertia
subgroups. -/
theorem map_localAbsoluteUpperRamificationGroup_of_forall_pos
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (hα : ∀ v : TauCeti.LocalFieldsRamification.RamificationIndexDomain, 0 < (v : ℝ) →
      (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
          (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
        TauCeti.localAbsoluteUpperRamificationGroup K₁ v)
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) (hv : 0 ≤ (v : ℝ)) :
    (TauCeti.localAbsoluteUpperRamificationGroup K₀ v).map
        (α : Field.absoluteGaloisGroup K₀ →* Field.absoluteGaloisGroup K₁) =
      TauCeti.localAbsoluteUpperRamificationGroup K₁ v := by
  rcases hv.lt_or_eq with hv | hv
  · exact hα v hv
  · obtain rfl : v = ⟨0, by norm_num⟩ := Subtype.ext hv.symm
    rw [localAbsoluteUpperRamificationGroup_zero, localAbsoluteUpperRamificationGroup_zero]
    exact map_inertiaSubgroup_of_forall_pos α hα

end Transport

end LocalFieldReconstruction
