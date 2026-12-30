module

public import Mathlib
public import LocalFieldReconstruction.MixedChar.NormField.TiltAction

/-!
# Extending an isomorphism of dense subfields of a perfect complete field

Let `C` be a complete normed field of characteristic `p`, perfect, such as the tilt field
`TauCeti.Perfectoid.tiltField p ℂ_[p]`, and let `θ : S₀ ≃+* S₁` be an isomorphism of subfields of
`C` that preserves the closed unit ball, in the sense that `‖(θ x : C)‖ ≤ 1 ↔ ‖(x : C)‖ ≤ 1`,
where `S₀` contains an element `ϖ` with `ϖ ≠ 0` and `‖ϖ‖ < 1`. Then `θ` extends to the
perfect closures `perfectClosure S₀ C ≃+* perfectClosure S₁ C`, and, when these are dense in `C`,
to a continuous automorphism of `C` preserving the closed unit ball. Two continuous automorphisms
of `C` that `θ` intertwines on `S₀` are intertwined by the extension on all of `C`. For
`C = TauCeti.Perfectoid.tiltField p ℂ_[p]`, the extension restricts to an automorphism of the tilt
`PreTilt 𝓞_ℂ_[p] p`, and the intertwining transfers to the Galois action on the tilt.

## Main definitions

* `LocalFieldReconstruction.MixedChar.perfectClosureEquiv`: the extension of `θ` to the perfect
  closures, as `IsPerfectClosure.equiv`.
* `LocalFieldReconstruction.MixedChar.extendTilt`: the extension of `θ` to `C`.
* `LocalFieldReconstruction.MixedChar.preTiltEquivOfNorm`: the restriction to the tilt
  `PreTilt 𝓞_ℂ_[p] p` of an automorphism of the tilt field preserving the closed unit ball.
* `LocalFieldReconstruction.MixedChar.extendPreTilt`: the restriction of `extendTilt` to the tilt.

## Main statements

* `LocalFieldReconstruction.MixedChar.extendTilt_coe_subfield`: `extendTilt` extends `θ`.
* `LocalFieldReconstruction.MixedChar.continuous_extendTilt`: it is continuous, and so is its
  inverse.
* `LocalFieldReconstruction.MixedChar.norm_extendTilt_le_one_iff`: it preserves the closed unit
  ball.
* `LocalFieldReconstruction.MixedChar.extendTilt_apply_comm`: it transfers an intertwining of two
  continuous automorphisms from `S₀` to `C`.
* `LocalFieldReconstruction.MixedChar.toTilt_extendPreTilt`: `extendPreTilt` is the restriction of
  `extendTilt` through `LocalFieldReconstruction.MixedChar.toTilt p`.
* `LocalFieldReconstruction.MixedChar.extendPreTilt_smul`: it intertwines the Galois actions of
  `τ` and `τ'` on the tilt when `θ` intertwines `LocalFieldReconstruction.MixedChar.tiltGalois`
  of `τ` and of `τ'` on `S₀`.

## Implementation notes

The perfect closure of a subfield `S` of `C` is Mathlib's relative perfect closure
`perfectClosure S C`, an intermediate field over `S`, whose elements are the `z` with
`z ^ p ^ n ∈ S` for some `n` (`mem_perfectClosure_iff_pow_mem`). The extension to `C` is
`IsDenseInducing.extendRingHom`, its inverse the extension of `θ.symm`. Uniform continuity
needs no exponent: by `‖x‖ ≤ ‖ϖ‖ ^ n ↔ ‖θ x‖ ≤ ‖θ ϖ‖ ^ n`, which `hθ` gives on `x / ϖ ^ n`,
a ring homomorphism preserving the closed unit ball is uniformly continuous as soon as its source
has an element of norm in `(0, 1)`; the same element, through `θ`, serves `S₁`, so `S₁` needs no
such hypothesis of its own.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

section PRadical

variable {K L M : Type*} [CommRing K] [CommRing L] [CommRing M] (p : ℕ)

/-- The relative perfect closure `perfectClosure F E` is `p`-radical over `F`. -/
theorem isPRadical_algebraMap_perfectClosure (F E : Type*) [Field F] [Field E] [Algebra F E]
    [ExpChar F p] : IsPRadical (algebraMap F (perfectClosure F E)) p where
  pow_mem' x := by
    obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 x.property
    exact ⟨n, y, Subtype.ext hy⟩
  ker_le' x hx := by
    rw [RingHom.mem_ker, map_eq_zero_iff _ (algebraMap F _).injective] at hx
    rw [hx]
    exact Ideal.zero_mem _

/-- Precomposing a `p`-radical ring homomorphism with a ring isomorphism keeps it `p`-radical. -/
theorem isPRadical_comp_ringEquiv (e : K ≃+* L) (i : L →+* M) [IsPRadical i p] :
    IsPRadical (i.comp e.toRingHom) p where
  pow_mem' x := by
    obtain ⟨n, y, hy⟩ := IsPRadical.pow_mem i p x
    exact ⟨n, e.symm y, by simp [hy]⟩
  ker_le' x hx := by
    obtain ⟨n, hn⟩ := mem_pNilradical.1 (IsPRadical.ker_le i p hx)
    exact mem_pNilradical.2 ⟨n, e.injective (by simpa using hn)⟩

end PRadical

section Uniform

variable {A B : Type*} [NormedField A] [NormedField B] (f : A →+* B)
  (hf : ∀ x, ‖f x‖ ≤ 1 ↔ ‖x‖ ≤ 1)
include hf

/-- A ring homomorphism of normed fields preserving the closed unit ball maps a nonzero element of
norm `< 1` to an element of norm `< 1`. -/
theorem norm_map_lt_one_of_norm_le_one_iff {x : A} (hx₀ : x ≠ 0) (hx₁ : ‖x‖ < 1) :
    ‖f x‖ < 1 := by
  refine lt_of_le_of_ne ((hf x).2 hx₁.le) fun h ↦ ?_
  have : ‖x⁻¹‖ ≤ 1 := (hf _).1 (by rw [map_inv₀, norm_inv, h, inv_one])
  rw [norm_inv] at this
  exact (not_le.2 hx₁) ((inv_le_one₀ (norm_pos_iff.2 hx₀)).1 this)

/-- A ring homomorphism of normed fields preserving the closed unit ball is uniformly continuous,
as soon as its source has a nonzero element of norm `< 1`. -/
theorem uniformContinuous_of_norm_le_one_iff {ϖ : A} (h₀ : ϖ ≠ 0) (h₁ : ‖ϖ‖ < 1) :
    UniformContinuous f := by
  have hfϖ := norm_map_lt_one_of_norm_le_one_iff f hf h₀ h₁
  have hϖ : 0 < ‖ϖ‖ := norm_pos_iff.2 h₀
  have hfϖ₀ : 0 < ‖f ϖ‖ := norm_pos_iff.2 ((map_ne_zero f).2 h₀)
  refine uniformContinuous_of_continuousAt_zero f ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hfϖ
  refine ⟨‖ϖ‖ ^ n, pow_pos hϖ n, fun {x} hx ↦ ?_⟩
  rw [dist_zero_right] at hx
  rw [map_zero, dist_zero_right]
  have hx' : ‖x / ϖ ^ n‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (pow_pos hϖ n)]
    exact hx.le
  have := (hf _).2 hx'
  rw [map_div₀, map_pow, norm_div, norm_pow, div_le_one (pow_pos hfϖ₀ n)] at this
  exact this.trans_lt hn

end Uniform

section Dense

variable {C : Type*} [NormedField C] [IsUltrametricDist C]

/-- In an ultrametric normed field, a continuous map sending the elements of norm at most `1` of a
dense set into the closed unit ball sends the whole closed unit ball into it. -/
theorem norm_le_one_of_dense {D : Set C} (hD : Dense D) {g : C → C} (hg : Continuous g)
    (h : ∀ w ∈ D, ‖w‖ ≤ 1 → ‖g w‖ ≤ 1) {z : C} (hz : ‖z‖ ≤ 1) : ‖g z‖ ≤ 1 := by
  have hz' : z ∈ closure (Metric.closedBall (0 : C) 1 ∩ D) :=
    hD.open_subset_closure_inter (IsUltrametricDist.isOpen_closedBall _ one_ne_zero)
      (mem_closedBall_zero_iff.2 hz)
  have := map_mem_closure hg hz' (t := Metric.closedBall 0 1) fun w hw ↦
    mem_closedBall_zero_iff.2 (h w hw.2 (mem_closedBall_zero_iff.1 hw.1))
  rw [Metric.isClosed_closedBall.closure_eq] at this
  exact mem_closedBall_zero_iff.1 this

end Dense

section Extend

variable {C : Type*} [NormedField C] {p : ℕ} [Fact p.Prime] [CharP C p] [PerfectRing C p]
  {S₀ S₁ : Subfield C}

variable (p) in
/-- The extension of an isomorphism `θ : S₀ ≃+* S₁` of subfields of the perfect field `C` to their
perfect closures in `C`. -/
noncomputable def perfectClosureEquiv (θ : S₀ ≃+* S₁) :
    perfectClosure S₀ C ≃+* perfectClosure S₁ C :=
  haveI := isPRadical_algebraMap_perfectClosure p S₀ C
  haveI := isPRadical_algebraMap_perfectClosure p S₁ C
  haveI := isPRadical_comp_ringEquiv p θ (algebraMap S₁ (perfectClosure S₁ C))
  IsPerfectClosure.equiv (algebraMap S₀ (perfectClosure S₀ C))
    ((algebraMap S₁ (perfectClosure S₁ C)).comp θ.toRingHom) p

/-- `perfectClosureEquiv p θ` extends `θ`. -/
theorem perfectClosureEquiv_algebraMap (θ : S₀ ≃+* S₁) (x : S₀) :
    perfectClosureEquiv p θ (algebraMap S₀ (perfectClosure S₀ C) x) =
      algebraMap S₁ (perfectClosure S₁ C) (θ x) :=
  haveI := isPRadical_algebraMap_perfectClosure p S₀ C
  haveI := isPRadical_algebraMap_perfectClosure p S₁ C
  haveI := isPRadical_comp_ringEquiv p θ (algebraMap S₁ (perfectClosure S₁ C))
  IsPerfectClosure.equiv_comp_apply _ _ p x

/-- `perfectClosureEquiv p θ z` is the `p ^ n`-th root of `θ y` when `y` is `z ^ p ^ n`. -/
theorem coe_perfectClosureEquiv_pow (θ : S₀ ≃+* S₁) (z : perfectClosure S₀ C) {n : ℕ} {y : S₀}
    (hy : (y : C) = z ^ p ^ n) : (perfectClosureEquiv p θ z : C) ^ p ^ n = θ y := by
  have h : z ^ p ^ n = algebraMap S₀ (perfectClosure S₀ C) y := Subtype.ext hy.symm
  rw [← SubmonoidClass.coe_pow, ← map_pow, h, perfectClosureEquiv_algebraMap]
  rfl

/-- If `θ` preserves the closed unit ball, so does `perfectClosureEquiv p θ`. -/
theorem norm_perfectClosureEquiv_le_one_iff (θ : S₀ ≃+* S₁)
    (hθ : ∀ x : S₀, ‖(θ x : C)‖ ≤ 1 ↔ ‖(x : C)‖ ≤ 1) (z : perfectClosure S₀ C) :
    ‖(perfectClosureEquiv p θ z : C)‖ ≤ 1 ↔ ‖(z : C)‖ ≤ 1 := by
  obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 z.property
  have hn : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) hn, ← norm_pow,
    coe_perfectClosureEquiv_pow θ z hy, hθ, ← pow_le_one_iff_of_nonneg (norm_nonneg (z : C)) hn,
    ← norm_pow, ← hy]
  rfl

/-- If `θ` preserves the closed unit ball and `S₀` has a nonzero element of norm `< 1`, then
`perfectClosureEquiv p θ` is uniformly continuous. -/
theorem uniformContinuous_perfectClosureEquiv (θ : S₀ ≃+* S₁)
    (hθ : ∀ x : S₀, ‖(θ x : C)‖ ≤ 1 ↔ ‖(x : C)‖ ≤ 1) (hϖ : ∃ ϖ ∈ S₀, ϖ ≠ 0 ∧ ‖ϖ‖ < 1) :
    UniformContinuous
      ((algebraMap (perfectClosure S₁ C) C).comp (perfectClosureEquiv p θ).toRingHom) := by
  obtain ⟨ϖ, hϖS, hϖ₀, hϖ₁⟩ := hϖ
  refine uniformContinuous_of_norm_le_one_iff _ (norm_perfectClosureEquiv_le_one_iff θ hθ)
    (ϖ := algebraMap S₀ (perfectClosure S₀ C) ⟨ϖ, hϖS⟩) ?_ hϖ₁
  exact fun h ↦ hϖ₀ (congrArg Subtype.val h)

/-- If `θ` preserves the closed unit ball, so does `θ.symm`. -/
theorem norm_symm_le_one_iff (θ : S₀ ≃+* S₁)
    (hθ : ∀ x : S₀, ‖(θ x : C)‖ ≤ 1 ↔ ‖(x : C)‖ ≤ 1) (y : S₁) :
    ‖(θ.symm y : C)‖ ≤ 1 ↔ ‖(y : C)‖ ≤ 1 := by
  rw [← hθ, RingEquiv.apply_symm_apply]

/-- If `θ` preserves the closed unit ball and `S₀` has a nonzero element of norm `< 1`, so does
`S₁`. -/
theorem exists_mem_ne_zero_norm_lt_one_of_ringEquiv (θ : S₀ ≃+* S₁)
    (hθ : ∀ x : S₀, ‖(θ x : C)‖ ≤ 1 ↔ ‖(x : C)‖ ≤ 1) (hϖ : ∃ ϖ ∈ S₀, ϖ ≠ 0 ∧ ‖ϖ‖ < 1) :
    ∃ ϖ ∈ S₁, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 := by
  obtain ⟨ϖ, hϖS, hϖ₀, hϖ₁⟩ := hϖ
  have h₀ : (⟨ϖ, hϖS⟩ : S₀) ≠ 0 := fun h ↦ hϖ₀ (congrArg Subtype.val h)
  refine ⟨θ ⟨ϖ, hϖS⟩, (θ ⟨ϖ, hϖS⟩).property, fun h ↦ h₀ ?_,
    norm_map_lt_one_of_norm_le_one_iff (S₁.subtype.comp θ.toRingHom) hθ h₀ hϖ₁⟩
  exact (map_eq_zero_iff θ θ.injective).1 (Subtype.ext h)

/-- `perfectClosureEquiv p θ.symm` inverts `perfectClosureEquiv p θ`. -/
theorem perfectClosureEquiv_symm_apply_apply (θ : S₀ ≃+* S₁) (z : perfectClosure S₀ C) :
    perfectClosureEquiv p θ.symm (perfectClosureEquiv p θ z) = z := by
  obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 z.property
  apply Subtype.ext
  apply (iterateFrobeniusEquiv C p n).injective
  simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  rw [coe_perfectClosureEquiv_pow θ.symm _ (coe_perfectClosureEquiv_pow θ z hy).symm,
    RingEquiv.symm_apply_apply]
  exact hy

/-- The inverse of `perfectClosureEquiv p θ` is `perfectClosureEquiv p θ.symm`. -/
theorem perfectClosureEquiv_symm (θ : S₀ ≃+* S₁) :
    (perfectClosureEquiv p θ).symm = perfectClosureEquiv p θ.symm := by
  refine RingEquiv.ext fun w ↦ ?_
  rw [RingEquiv.symm_apply_eq]
  exact (perfectClosureEquiv_symm_apply_apply θ.symm w).symm

variable [CompleteSpace C]

variable (p) in
/-- The continuous extension to `C` of `perfectClosureEquiv p θ`, for `perfectClosure S₀ C`
dense in `C`, as a ring homomorphism. -/
noncomputable def extendTiltHom (θ : S₀ ≃+* S₁)
    (hθ : ∀ x : S₀, ‖(θ x : C)‖ ≤ 1 ↔ ‖(x : C)‖ ≤ 1) (hϖ : ∃ ϖ ∈ S₀, ϖ ≠ 0 ∧ ‖ϖ‖ < 1)
    (hd₀ : Dense (perfectClosure S₀ C : Set C)) : C →+* C :=
  IsDenseInducing.extendRingHom (i := algebraMap (perfectClosure S₀ C) C)
    (isUniformInducing_val _) hd₀.denseRange_subtypeVal
    (uniformContinuous_perfectClosureEquiv θ hθ hϖ)

section

variable (θ : S₀ ≃+* S₁) (hθ : ∀ x : S₀, ‖(θ x : C)‖ ≤ 1 ↔ ‖(x : C)‖ ≤ 1)
  (hϖ : ∃ ϖ ∈ S₀, ϖ ≠ 0 ∧ ‖ϖ‖ < 1) (hd₀ : Dense (perfectClosure S₀ C : Set C))
  (hd₁ : Dense (perfectClosure S₁ C : Set C))

/-- `extendTiltHom p θ hθ hϖ hd₀` extends `perfectClosureEquiv p θ`. -/
theorem extendTiltHom_coe (z : perfectClosure S₀ C) :
    extendTiltHom p θ hθ hϖ hd₀ z = perfectClosureEquiv p θ z :=
  IsDenseInducing.extendRingHom_eq _ _ _ z

/-- `extendTiltHom p θ hθ hϖ hd₀` is continuous. -/
theorem continuous_extendTiltHom : Continuous (extendTiltHom p θ hθ hϖ hd₀) :=
  IsDenseInducing.continuous_extendRingHom _ _ _

/-- The extension of `θ.symm` inverts the extension of `θ`. -/
theorem extendTiltHom_symm_comp :
    (extendTiltHom p θ.symm (norm_symm_le_one_iff θ hθ)
      (exists_mem_ne_zero_norm_lt_one_of_ringEquiv θ hθ hϖ) hd₁).comp
      (extendTiltHom p θ hθ hϖ hd₀) = RingHom.id C := by
  have hc := (continuous_extendTiltHom θ.symm (norm_symm_le_one_iff θ hθ)
    (exists_mem_ne_zero_norm_lt_one_of_ringEquiv θ hθ hϖ) hd₁).comp
      (continuous_extendTiltHom θ hθ hϖ hd₀)
  rw [← RingHom.coe_comp] at hc
  refine RingHom.ext fun z ↦ hd₀.denseRange_subtypeVal.induction_on z
    (isClosed_eq hc continuous_id) fun w ↦ ?_
  rw [RingHom.comp_apply, extendTiltHom_coe, extendTiltHom_coe,
    perfectClosureEquiv_symm_apply_apply, RingHom.id_apply]

variable (p) in
/-- The extension of an isomorphism `θ : S₀ ≃+* S₁` of subfields of `C` preserving the closed unit
ball to an automorphism of `C`, for perfect closures of `S₀` and `S₁` dense in `C` and `S₀`
containing a nonzero element of norm `< 1`. -/
noncomputable def extendTilt : C ≃+* C :=
  RingEquiv.ofRingHom (extendTiltHom p θ hθ hϖ hd₀)
    (extendTiltHom p θ.symm (norm_symm_le_one_iff θ hθ)
      (exists_mem_ne_zero_norm_lt_one_of_ringEquiv θ hθ hϖ) hd₁)
    (extendTiltHom_symm_comp θ.symm (norm_symm_le_one_iff θ hθ)
      (exists_mem_ne_zero_norm_lt_one_of_ringEquiv θ hθ hϖ) hd₁ hd₀)
    (extendTiltHom_symm_comp θ hθ hϖ hd₀ hd₁)

/-- `extendTilt p θ hθ hϖ hd₀ hd₁` extends `perfectClosureEquiv p θ`. -/
theorem extendTilt_coe (z : perfectClosure S₀ C) :
    extendTilt p θ hθ hϖ hd₀ hd₁ z = perfectClosureEquiv p θ z :=
  extendTiltHom_coe θ hθ hϖ hd₀ z

/-- `extendTilt p θ hθ hϖ hd₀ hd₁` extends `θ`. -/
theorem extendTilt_coe_subfield (x : S₀) : extendTilt p θ hθ hϖ hd₀ hd₁ x = θ x := by
  rw [show (x : C) = (algebraMap S₀ (perfectClosure S₀ C) x : C) from rfl, extendTilt_coe,
    perfectClosureEquiv_algebraMap]
  rfl

/-- The inverse of `extendTilt p θ hθ hϖ hd₀ hd₁` extends the inverse of
`perfectClosureEquiv p θ`. -/
theorem extendTilt_symm_coe (w : perfectClosure S₁ C) :
    (extendTilt p θ hθ hϖ hd₀ hd₁).symm w = (perfectClosureEquiv p θ).symm w := by
  rw [perfectClosureEquiv_symm]
  exact extendTiltHom_coe θ.symm (norm_symm_le_one_iff θ hθ)
    (exists_mem_ne_zero_norm_lt_one_of_ringEquiv θ hθ hϖ) hd₁ w

/-- `extendTilt p θ hθ hϖ hd₀ hd₁` is continuous. -/
theorem continuous_extendTilt : Continuous (extendTilt p θ hθ hϖ hd₀ hd₁) :=
  continuous_extendTiltHom θ hθ hϖ hd₀

/-- The inverse of `extendTilt p θ hθ hϖ hd₀ hd₁` is continuous. -/
theorem continuous_extendTilt_symm : Continuous (extendTilt p θ hθ hϖ hd₀ hd₁).symm :=
  continuous_extendTiltHom θ.symm (norm_symm_le_one_iff θ hθ)
    (exists_mem_ne_zero_norm_lt_one_of_ringEquiv θ hθ hϖ) hd₁

/-- `extendTilt p θ hθ hϖ hd₀ hd₁` preserves the closed unit ball. -/
theorem norm_extendTilt_le_one_iff [IsUltrametricDist C] (z : C) :
    ‖extendTilt p θ hθ hϖ hd₀ hd₁ z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, norm_le_one_of_dense hd₀ (continuous_extendTilt θ hθ hϖ hd₀ hd₁)
    fun w hw hw₁ ↦ ?_⟩
  · have := norm_le_one_of_dense hd₁ (continuous_extendTilt_symm θ hθ hϖ hd₀ hd₁)
      (fun w hw hw₁ ↦ ?_) h
    · rwa [RingEquiv.symm_apply_apply] at this
    · rw [show w = ((⟨w, hw⟩ : perfectClosure S₁ C) : C) from rfl, extendTilt_symm_coe,
        ← norm_perfectClosureEquiv_le_one_iff θ hθ, RingEquiv.apply_symm_apply]
      exact hw₁
  · rw [show w = ((⟨w, hw⟩ : perfectClosure S₀ C) : C) from rfl, extendTilt_coe,
      norm_perfectClosureEquiv_le_one_iff θ hθ]
    exact hw₁

/-- If `θ` intertwines the continuous automorphisms `τ₀` and `τ₁` of `C` on `S₀`, that is,
`θ (τ₀ x) = τ₁ (θ x)` for `x` in `S₀`, then `extendTilt p θ hθ hϖ hd₀ hd₁` intertwines them on
all of `C`. -/
theorem extendTilt_apply_comm {τ₀ τ₁ : C ≃+* C} (hτ₀ : Continuous τ₀) (hτ₁ : Continuous τ₁)
    (hS : ∀ x ∈ S₀, τ₀ x ∈ S₀) (hθτ : ∀ x : S₀, (θ ⟨τ₀ x, hS x x.property⟩ : C) = τ₁ (θ x))
    (z : C) : extendTilt p θ hθ hϖ hd₀ hd₁ (τ₀ z) = τ₁ (extendTilt p θ hθ hϖ hd₀ hd₁ z) := by
  refine hd₀.denseRange_subtypeVal.induction_on z
    (isClosed_eq ((continuous_extendTilt θ hθ hϖ hd₀ hd₁).comp hτ₀)
      (hτ₁.comp (continuous_extendTilt θ hθ hϖ hd₀ hd₁))) fun a ↦ ?_
  obtain ⟨n, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 a.property
  have hy' : ((⟨τ₀ y, hS y y.property⟩ : S₀) : C) = τ₀ a ^ p ^ n := by
    rw [← map_pow, ← hy]
    rfl
  have ha : τ₀ a ∈ perfectClosure S₀ C :=
    (mem_perfectClosure_iff_pow_mem p).2 ⟨n, ⟨τ₀ y, hS y y.property⟩, hy'⟩
  rw [show τ₀ a = ((⟨τ₀ a, ha⟩ : perfectClosure S₀ C) : C) from rfl, extendTilt_coe,
    extendTilt_coe]
  apply (iterateFrobeniusEquiv C p n).injective
  simp only [iterateFrobeniusEquiv_apply, iterateFrobenius_def]
  rw [coe_perfectClosureEquiv_pow θ _ hy', ← map_pow, coe_perfectClosureEquiv_pow θ a hy, hθτ]

end

end Extend

section PreTilt

open TauCeti TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime]

variable {F : Type*} [FunLike F (tiltField p ℂ_[p]) (tiltField p ℂ_[p])]
  [RingHomClass F (tiltField p ℂ_[p]) (tiltField p ℂ_[p])]

/-- The restriction to the tilt `PreTilt 𝓞_ℂ_[p] p`, embedded by `toTilt p` as the closed unit
ball, of an endomorphism of the tilt field mapping the closed unit ball into itself. -/
noncomputable def preTiltHomOfNorm (e : F) (he : ∀ z, ‖z‖ ≤ 1 → ‖e z‖ ≤ 1) :
    PreTilt 𝓞_ℂ_[p] p →+* PreTilt 𝓞_ℂ_[p] p :=
  (tiltIntegerEquiv p).symm.toRingHom.comp (((e : _ →+* _).comp (toTilt p)).codRestrict _
    fun x ↦ tiltField.mem_integer_iff.2 (he _ (norm_toTilt_le_one x)))

/-- `preTiltHomOfNorm e he` is the restriction of `e` through `toTilt p`. -/
theorem toTilt_preTiltHomOfNorm (e : F) (he : ∀ z, ‖z‖ ≤ 1 → ‖e z‖ ≤ 1)
    (x : PreTilt 𝓞_ℂ_[p] p) : toTilt p (preTiltHomOfNorm e he x) = e (toTilt p x) := by
  simp [toTilt_apply, preTiltHomOfNorm]

/-- The restriction to the tilt `PreTilt 𝓞_ℂ_[p] p`, embedded by `toTilt p` as the closed unit
ball, of an automorphism of the tilt field preserving the closed unit ball. -/
noncomputable def preTiltEquivOfNorm (e : tiltField p ℂ_[p] ≃+* tiltField p ℂ_[p])
    (he : ∀ z, ‖e z‖ ≤ 1 ↔ ‖z‖ ≤ 1) : PreTilt 𝓞_ℂ_[p] p ≃+* PreTilt 𝓞_ℂ_[p] p :=
  RingEquiv.ofRingHom (preTiltHomOfNorm e fun z ↦ (he z).2)
    (preTiltHomOfNorm e.symm fun z hz ↦ (he _).1 (by rwa [RingEquiv.apply_symm_apply]))
    (RingHom.ext fun x ↦ toTilt_injective <| by
      rw [RingHom.comp_apply, toTilt_preTiltHomOfNorm, toTilt_preTiltHomOfNorm,
        RingEquiv.apply_symm_apply, RingHom.id_apply])
    (RingHom.ext fun x ↦ toTilt_injective <| by
      rw [RingHom.comp_apply, toTilt_preTiltHomOfNorm, toTilt_preTiltHomOfNorm,
        RingEquiv.symm_apply_apply, RingHom.id_apply])

/-- `preTiltEquivOfNorm e he` is the restriction of `e` through `toTilt p`. -/
theorem toTilt_preTiltEquivOfNorm (e : tiltField p ℂ_[p] ≃+* tiltField p ℂ_[p])
    (he : ∀ z, ‖e z‖ ≤ 1 ↔ ‖z‖ ≤ 1) (x : PreTilt 𝓞_ℂ_[p] p) :
    toTilt p (preTiltEquivOfNorm e he x) = e (toTilt p x) :=
  toTilt_preTiltHomOfNorm e (fun z ↦ (he z).2) x

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [FinitePadicExtension K p]
  {K' : Type*} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [FinitePadicExtension K' p]

/-- If `e` intertwines the actions `tiltGalois K p τ` and `tiltGalois K' p τ'` on the tilt field,
its restriction to the tilt intertwines the actions of `τ` and `τ'` on the tilt. -/
theorem preTiltEquivOfNorm_smul (e : tiltField p ℂ_[p] ≃+* tiltField p ℂ_[p])
    (he : ∀ z, ‖e z‖ ≤ 1 ↔ ‖z‖ ≤ 1) {τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p}
    {τ' : PadicAlgCl p ≃ₐ[padicImage K' p] PadicAlgCl p}
    (h : ∀ z, e (tiltGalois K p τ z) = tiltGalois K' p τ' (e z)) (x : PreTilt 𝓞_ℂ_[p] p) :
    preTiltEquivOfNorm e he (τ • x) = τ' • preTiltEquivOfNorm e he x :=
  toTilt_injective <| by
    rw [toTilt_preTiltEquivOfNorm, ← tiltGalois_toTilt, h, ← toTilt_preTiltEquivOfNorm,
      tiltGalois_toTilt]

/-- The Galois action on the tilt field is continuous. -/
theorem continuous_tiltGalois (τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p) :
    Continuous (tiltGalois K p τ) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_tiltGalois τ)).continuous

section ExtendPreTilt

variable {S₀ S₁ : Subfield (tiltField p ℂ_[p])} (θ : S₀ ≃+* S₁)
  (hθ : ∀ x : S₀, ‖(θ x : tiltField p ℂ_[p])‖ ≤ 1 ↔ ‖(x : tiltField p ℂ_[p])‖ ≤ 1)
  (hϖ : ∃ ϖ ∈ S₀, ϖ ≠ 0 ∧ ‖ϖ‖ < 1)
  (hd₀ : Dense (perfectClosure S₀ (tiltField p ℂ_[p]) : Set (tiltField p ℂ_[p])))
  (hd₁ : Dense (perfectClosure S₁ (tiltField p ℂ_[p]) : Set (tiltField p ℂ_[p])))

variable (p) in
/-- The restriction of `extendTilt p θ hθ hϖ hd₀ hd₁` to the tilt `PreTilt 𝓞_ℂ_[p] p`. -/
noncomputable def extendPreTilt : PreTilt 𝓞_ℂ_[p] p ≃+* PreTilt 𝓞_ℂ_[p] p :=
  preTiltEquivOfNorm (extendTilt p θ hθ hϖ hd₀ hd₁) (norm_extendTilt_le_one_iff θ hθ hϖ hd₀ hd₁)

/-- `extendPreTilt p θ hθ hϖ hd₀ hd₁` is the restriction of `extendTilt p θ hθ hϖ hd₀ hd₁`
through `toTilt p`. -/
theorem toTilt_extendPreTilt (x : PreTilt 𝓞_ℂ_[p] p) :
    toTilt p (extendPreTilt p θ hθ hϖ hd₀ hd₁ x) = extendTilt p θ hθ hϖ hd₀ hd₁ (toTilt p x) :=
  toTilt_preTiltEquivOfNorm _ _ x

/-- If `θ` intertwines `tiltGalois K p τ` and `tiltGalois K' p τ'` on `S₀`, then
`extendPreTilt p θ hθ hϖ hd₀ hd₁` intertwines the actions of `τ` and `τ'` on the tilt. -/
theorem extendPreTilt_smul {τ : PadicAlgCl p ≃ₐ[padicImage K p] PadicAlgCl p}
    {τ' : PadicAlgCl p ≃ₐ[padicImage K' p] PadicAlgCl p}
    (hS : ∀ x ∈ S₀, tiltGalois K p τ x ∈ S₀)
    (hθτ : ∀ x : S₀,
      (θ ⟨tiltGalois K p τ x, hS x x.property⟩ : tiltField p ℂ_[p]) = tiltGalois K' p τ' (θ x))
    (x : PreTilt 𝓞_ℂ_[p] p) :
    extendPreTilt p θ hθ hϖ hd₀ hd₁ (τ • x) = τ' • extendPreTilt p θ hθ hϖ hd₀ hd₁ x :=
  preTiltEquivOfNorm_smul _ _ (extendTilt_apply_comm θ hθ hϖ hd₀ hd₁
    (continuous_tiltGalois τ) (continuous_tiltGalois τ') hS hθτ) x

end ExtendPreTilt

end PreTilt

end LocalFieldReconstruction.MixedChar
