module

public import Mathlib
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action
public import TauCeti.RingTheory.Perfect.Action
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.RootSystem
public import LocalFieldReconstruction.MixedChar.Untilt.Logarithm
public import LocalFieldReconstruction.MixedChar.Untilt.Coefficient

/-!
# Equivariant automorphisms of the tilt preserve primitive root systems up to Frobenius

Let `K₀` be an extension of `ℚ_[p]` inside `PadicAlgCl p`, `K₁` a finite one, and `α` an
isomorphism from `Gal(PadicAlgCl p / K₀)` to `Gal(PadicAlgCl p / K₁)` preserving the cyclotomic
character. Let `J` be a ring automorphism of the tilt `PreTilt 𝓞_ℂ_[p] p` with
`J (σ • x) = α σ • J x`, and `ε` a primitive root system. Then `(J ε).untilt` is a `p`-power
root of unity (`exists_untilt_pow_eq_one`), and some `p`-power root of a `p`-power of `J ε` is a
primitive root system again (`exists_isPrimitiveRootSystem_frobenius`).

The proof is Tate's. For `σ` with cyclotomic character `c`, `σ • ε` agrees with `ε ^ a` modulo
`P ^ p ^ k` for `P.untilt = p`, where `a` is the truncation of `c` modulo `p ^ k`
(`pow_dvd_smul_sub_pow`). Applying `J`, which is continuous (`exists_pow_dvd_map_of_pow_dvd`), and
untilting, `α σ • z` is the limit of the powers `z ^ a` for `z = (J ε).untilt`, so `log z` is a
Galois-invariant vector of the twist of `ℂ_[p]` by the inverse cyclotomic character of
`Gal(PadicAlgCl p / K₁)` (`log_eq_mul_log_of_approx`). Tate's theorem
(`PadicComplex.eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq`) gives `log z = 0`, so `z`
is a `p`-power root of unity (`exists_pow_eq_one_of_log_eq_zero`).
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open PreTilt NormedSpace

variable {p : ℕ} [hp : Fact p.Prime]

local notation "φ" => frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p

section Action

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- Up to `P ^ p ^ k`, `σ • ε` is the power of `ε` by the truncation modulo `p ^ k` of the
cyclotomic character of `σ`. -/
theorem pow_dvd_smul_sub_pow {P : PreTilt 𝓞_ℂ_[p] p} (hP : P.untilt = p)
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (k : ℕ) :
    P ^ p ^ k ∣ σ • ε - ε ^
      ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val.toZModPow k).val := by
  set a := ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val.toZModPow k).val
  rw [← coeff_eq_zero_iff_dvd hP, map_sub, sub_eq_zero, coeff_eq_mk_untilt_iterate,
    coeff_eq_mk_untilt_iterate]
  congr 1
  have hz : ((φ).symm^[k] ε).untilt ^ p ^ k = 1 := by
    rw [untilt_iterate_frobeniusEquiv_symm_pow, hε.untilt_eq_one]
  have ha : (φ).symm^[k] (ε ^ a) = ((φ).symm^[k] ε) ^ a :=
    (MonoidHom.map_iterate_frobeniusEquiv_symm p (powMonoidHom a) k ε).symm
  rw [MulSemiringAction.iterate_frobeniusEquiv_symm_smul, untilt_smul,
    TauCeti.PadicComplexInt.smul_eq_galoisEquiv,
    TauCeti.PadicComplexInt.galoisEquiv_apply_eq_pow_of_pow_eq_one σ hz, ha, map_pow]

end Action

/-- A nontrivial element `v` of the tilt with `v♯ = 1` has a `p`-power root that is a primitive
root system. -/
theorem exists_isPrimitiveRootSystem_iterate {v : PreTilt 𝓞_ℂ_[p] p} (hv1 : v.untilt = 1)
    (hv : v ≠ 1) : ∃ N, ((φ).symm^[N] v).IsPrimitiveRootSystem := by
  classical
  have hex : ∃ n, ((φ).symm^[n + 1] v).untilt ≠ 1 := by
    by_contra! h
    refine hv (ext_untilt_iterate fun n ↦ ?_)
    rw [Function.iterate_fixed (map_one _) n, map_one]
    cases n with
    | zero => simpa using hv1
    | succ n => exact h n
  refine ⟨Nat.find hex, ⟨?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      simpa using hv1
    · obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have := Nat.find_min hex (show M < Nat.find hex by omega)
      rw [hM]
      simpa using this
  · rw [← Function.iterate_succ_apply' (f := ⇑(φ).symm)]
    exact Nat.find_spec hex

variable {K₀ : Type*} [Field K₀] [Algebra ℚ_[p] K₀] [Algebra K₀ (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K₀ (PadicAlgCl p)]
  {K₁ : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K₁]

/-- The image of a primitive root system under an equivariant ring automorphism `J` of the tilt
untilts to a `p`-power root of unity. -/
theorem exists_untilt_pow_eq_one
    (α : (PadicAlgCl p ≃ₐ[K₀] PadicAlgCl p) ≃* (PadicAlgCl p ≃ₐ[K₁] PadicAlgCl p))
    (hχ : ∀ σ, cyclotomicCharacter (PadicAlgCl p) p (α σ).toRingEquiv =
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)
    (J : PreTilt 𝓞_ℂ_[p] p ≃+* PreTilt 𝓞_ℂ_[p] p) (hJ : ∀ σ x, J (σ • x) = α σ • J x)
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    ∃ k, (J ε).untilt ^ p ^ k = 1 := by
  obtain ⟨P, hP⟩ := exists_untilt_eq_natCast (p := p)
  set z : ℂ_[p] := (((J ε).untilt : 𝓞_ℂ_[p]) : ℂ_[p]) with hz_def
  have hε1 : ¬IsUnit (ε - 1) := fun h ↦ by
    have h' := h.map (coeff 0)
    rw [map_sub, map_one, ← mk_untilt_eq_coeff_zero, hε.untilt_eq_one, map_one, sub_self] at h'
    exact not_isUnit_zero h'
  have hu1 : ¬IsUnit (J ε - 1) := fun h ↦ hε1 (by simpa using h.map J.symm)
  have hz : ‖z - 1‖ < 1 := norm_untilt_sub_one_lt_one hu1
  -- the logarithm of `z` lies in the Tate twist `ℂ_[p](1)`
  have hlog (τ : PadicAlgCl p ≃ₐ[K₁] PadicAlgCl p) : τ • log z =
      algebraMap ℚ_[p] ℂ_[p] (cyclotomicCharacter (PadicAlgCl p) p τ.toRingEquiv : ℤ_[p]) *
        log z := by
    obtain ⟨σ, rfl⟩ := α.surjective τ
    rw [algEquiv_smul_log, hχ σ]
    refine log_eq_mul_log_of_approx hz _ fun j ↦ ?_
    obtain ⟨N, hN⟩ := exists_pow_dvd_map_of_pow_dvd hP J (p ^ (0 + j))
    refine ⟨max j N, le_max_left _ _, ?_⟩
    set a := ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val.toZModPow (max j N)).val
    have h1 := hN _ ((pow_dvd_pow P ((le_max_right j N).trans
      (Nat.lt_pow_self hp.out.one_lt).le)).trans (pow_dvd_smul_sub_pow hP hε σ (max j N)))
    rw [map_sub, hJ, map_pow] at h1
    obtain ⟨c, hc⟩ := natCast_pow_dvd_untilt_sub hP 0 j h1
    simp only [Function.iterate_zero, id, untilt_smul, map_pow] at hc
    have hc' : α σ • z - z ^ a = ((p : 𝓞_ℂ_[p]) ^ (j + 1) * c : 𝓞_ℂ_[p]) := by
      rw [← hc, hz_def, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
        TauCeti.PadicComplexInt.smul_eq_galoisEquiv, TauCeti.PadicComplexInt.galoisEquiv_apply_coe]
    rw [hc']
    push_cast
    rw [norm_mul, norm_pow, PadicComplex.norm_p]
    calc (p : ℝ)⁻¹ ^ (j + 1) * ‖(c : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ ^ (j + 1) * 1 :=
          mul_le_mul_of_nonneg_left (PadicComplexInt.mem_iff_norm_le_one.mp c.property)
            (by positivity)
      _ ≤ (p : ℝ)⁻¹ ^ j := by
          rw [mul_one]
          exact pow_le_pow_of_le_one (by positivity)
            (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)) (by omega)
  have h0 : log z = 0 := by
    refine PadicComplex.eq_zero_of_forall_cyclotomicCharacter_zpow_mul_smul_eq (K := K₁)
      (i := -1) (by norm_num) fun τ ↦ ?_
    rw [hlog τ, ← mul_assoc, ← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, zpow_neg_one,
      inv_mul_cancel, Units.val_one, PadicInt.coe_one, map_one, one_mul]
  obtain ⟨k, hk⟩ := exists_pow_eq_one_of_log_eq_zero hz h0
  exact ⟨k, Subtype.ext (by simpa [hz_def] using hk)⟩

/-- After composing with a power of Frobenius, an equivariant ring automorphism `J` of the tilt
sends a primitive root system to a primitive root system. -/
theorem exists_isPrimitiveRootSystem_frobenius
    (α : (PadicAlgCl p ≃ₐ[K₀] PadicAlgCl p) ≃* (PadicAlgCl p ≃ₐ[K₁] PadicAlgCl p))
    (hχ : ∀ σ, cyclotomicCharacter (PadicAlgCl p) p (α σ).toRingEquiv =
      cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)
    (J : PreTilt 𝓞_ℂ_[p] p ≃+* PreTilt 𝓞_ℂ_[p] p) (hJ : ∀ σ x, J (σ • x) = α σ • J x)
    {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem) :
    ∃ M N, ((φ).symm^[N] ((φ)^[M] (J ε))).IsPrimitiveRootSystem := by
  obtain ⟨M, hM⟩ := exists_untilt_pow_eq_one α hχ J hJ hε
  have hv1 : ((φ)^[M] (J ε)).untilt = 1 := by
    rw [coe_frobeniusEquiv, iterate_frobenius, map_pow, hM]
  have hv : (φ)^[M] (J ε) ≠ 1 := by
    intro h
    refine hε.ne_one (J.injective ((φ).injective.iterate M ?_))
    rw [h, map_one, Function.iterate_fixed (map_one φ)]
  exact ⟨M, exists_isPrimitiveRootSystem_iterate hv1 hv⟩

end LocalFieldReconstruction.MixedChar
