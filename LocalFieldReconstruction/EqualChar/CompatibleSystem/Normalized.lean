module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Analytic.Rigidity
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.AnalyticSystems
public import LocalFieldReconstruction.EqualChar.CompatibleSystem.SpecialSystems

/-!
# Normalized compatible systems

A compatible system is normalized when it is special and its limit coefficients of index `0` are
those of the identity: `1` on the diagonal and `0` elsewhere. In the paper's terms, its limit is a
special admissible map whose analytic part is the identity. These systems are closed under
composition and inverses, under conjugation by special systems, and under conjugation by Frobenius
systems. An analytic system composed with a Frobenius system is normalized only when both factors
are trivial. These facts make the field isomorphism attached to a system of Galois type unique,
which is how its equivariance is proved: the normalized systems play the role of the property that
characterizes it ([Abrashkin 2010, §§3.5, 3.6][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.CompatibleSystem.IsNormalized`: special, with the limit coefficients of
  index `0` of the identity.

## Main statements

* `LocalFieldReconstruction.CompatibleSystem.IsNormalized.comp`,
  `LocalFieldReconstruction.CompatibleSystem.IsNormalized.symm`: closure under composition and
  inverses.
* `LocalFieldReconstruction.CompatibleSystem.IsNormalized.conj`: closure under conjugation by a
  special system.
* `LocalFieldReconstruction.CompatibleSystem.IsNormalized.frobeniusConj`: closure under conjugation
  by a Frobenius system.
* `LocalFieldReconstruction.CompatibleSystem.IsNormalized.eq_one_of_analyticSystem_comp`: an
  analytic system composed with a Frobenius system is normalized only for the identity coordinate
  and the zero classes.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open Filter

namespace LocalFieldReconstruction

namespace CompatibleSystem

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {N0 : ℕ}

/-! ## Composition -/

/-- Composition of compatible systems is associative. -/
theorem comp_assoc (φ ψ χ : CompatibleSystem Ω p N0) : (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) :=
  CompatibleSystem.ext fun _ ↦ rfl

/-- The identity system is a left unit for the composition. -/
@[simp]
theorem id_comp (φ : CompatibleSystem Ω p N0) : CompatibleSystem.id.comp φ = φ :=
  CompatibleSystem.ext fun _ ↦ LinearMap.id_comp _

/-- The identity system is a right unit for the composition. -/
@[simp]
theorem comp_id (φ : CompatibleSystem Ω p N0) : φ.comp CompatibleSystem.id = φ :=
  CompatibleSystem.ext fun _ ↦ LinearMap.comp_id _

variable [NeZero N0] [IsAlgClosed Ω]

/-! ## The coefficients of the identity system -/

/-- The coefficients of the identity system: at every level, the coefficient of indices `a`, `b`
and `0` is `1` if `a = b` and `0` otherwise. -/
theorem coeff_id_zero (s : ℕ) (a b : PrimeToPNat p) :
    (CompatibleSystem.id : CompatibleSystem Ω p N0).coeff s a b 0 = if a = b then 1 else 0 := by
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  have h := artinSchreierCoeff_frobeniusDual p (natCard_powFixedSubfield (F := Ω) p (N0 * p ^ s))
    0 a b 0
  rw [frobeniusDual_zero, Nat.cast_zero, neg_zero] at h
  have h' : (CompatibleSystem.id : CompatibleSystem Ω p N0).coeff s a b 0 =
      ((if a = b ∧ (0 : ZMod (N0 * p ^ s)) = 0 then 1 else 0 :
        powFixedSubfield Ω p (N0 * p ^ s)) : Ω) := congrArg Subtype.val h
  rw [h']
  by_cases hab : a = b <;> simp [hab]

/-- The limit coefficients of index `0` of the identity system are `1` on the diagonal and `0`
elsewhere. -/
theorem infCoeff_id_zero (a b : PrimeToPNat p) :
    (CompatibleSystem.id : CompatibleSystem Ω p N0).infCoeff a b 0 = if a = b then 1 else 0 := by
  obtain ⟨s, hs⟩ := ((isSpecial_id (Ω := Ω) (p := p) (N0 := N0)).1.eventually_coeff_eq_infCoeff
    a b 0).exists
  rw [← hs, Nat.cast_zero, neg_zero, coeff_id_zero]

/-! ## Normalized systems -/

/-- A compatible system is normalized when it is special and its limit coefficients of index `0`
are `1` on the diagonal and `0` elsewhere: its limit is a special admissible map whose analytic
part is the identity ([Abrashkin 2010, §3.6][Abrashkin2010]). -/
def IsNormalized (φ : CompatibleSystem Ω p N0) : Prop :=
  φ.IsSpecial ∧ ∀ a b : PrimeToPNat p, φ.infCoeff a b 0 = if a = b then 1 else 0

/-- The identity system is normalized. -/
theorem isNormalized_id : (CompatibleSystem.id : CompatibleSystem Ω p N0).IsNormalized :=
  ⟨isSpecial_id, infCoeff_id_zero⟩

/-- Composing a special system on the left with a normalized one does not change its limit
coefficients of index `0`. -/
theorem IsNormalized.infCoeff_comp_left {φ ψ : CompatibleSystem Ω p N0} (hφ : φ.IsNormalized)
    (hψ : ψ.IsSpecial) (a b : PrimeToPNat p) :
    (φ.comp ψ).infCoeff a b 0 = ψ.infCoeff a b 0 := by
  rw [infCoeff_comp_zero hφ.1.1 hψ.1 (fun s ↦ (hψ.2 s).2)]
  simp only [hφ.2, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_filter, PrimeToPNat.mem_finsetLE, not_and_or] at h
    rcases h with h | h
    · exact (hψ.1.infCoeff_eq_zero_of_gt (not_le.1 h)).symm
    · exact absurd le_rfl h

/-- Composing a special system on the right with a normalized one does not change its limit
coefficients of index `0`. -/
theorem IsNormalized.infCoeff_comp_right {φ ψ : CompatibleSystem Ω p N0} (hφ : φ.IsNormalized)
    (hψ : ψ.IsSpecial) (a b : PrimeToPNat p) :
    (ψ.comp φ).infCoeff a b 0 = ψ.infCoeff a b 0 := by
  rw [infCoeff_comp_zero hψ.1 hφ.1.1 (fun s ↦ (hφ.1.2 s).2)]
  simp only [hφ.2, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_filter, PrimeToPNat.mem_finsetLE, not_and_or] at h
    rcases h with h | h
    · exact absurd le_rfl h
    · exact (hψ.1.infCoeff_eq_zero_of_gt (not_le.1 h)).symm

/-- The composite of two normalized systems is normalized. -/
theorem IsNormalized.comp {φ ψ : CompatibleSystem Ω p N0} (hφ : φ.IsNormalized)
    (hψ : ψ.IsNormalized) : (φ.comp ψ).IsNormalized :=
  ⟨hφ.1.comp hψ.1, fun a b ↦ (hφ.infCoeff_comp_left hψ.1 a b).trans (hψ.2 a b)⟩

/-- The inverse of a normalized system is normalized. -/
theorem IsNormalized.symm {φ : CompatibleSystem Ω p N0} (hφ : φ.IsNormalized) :
    (φ.symm hφ.1.2).IsNormalized :=
  ⟨hφ.1.symm, fun a b ↦ by
    rw [← hφ.infCoeff_comp_left hφ.1.symm, comp_symm, infCoeff_id_zero]⟩

/-- If `ψ` and `ψ'` are special with the same limit coefficients of index `0`, so are `φ.comp ψ`
and `φ.comp ψ'`, for a special `φ`. -/
theorem infCoeff_comp_congr_right {φ ψ ψ' : CompatibleSystem Ω p N0} (hφ : φ.IsSpecial)
    (hψ : ψ.IsSpecial) (hψ' : ψ'.IsSpecial)
    (h : ∀ a b : PrimeToPNat p, ψ.infCoeff a b 0 = ψ'.infCoeff a b 0) (a b : PrimeToPNat p) :
    (φ.comp ψ).infCoeff a b 0 = (φ.comp ψ').infCoeff a b 0 := by
  rw [infCoeff_comp_zero hφ.1 hψ.1 (fun s ↦ (hψ.2 s).2),
    infCoeff_comp_zero hφ.1 hψ'.1 (fun s ↦ (hψ'.2 s).2)]
  simp only [h]

/-- The conjugate `ψ'.comp (φ.comp ψ)` of a normalized system `φ` by a special system `ψ` with a
special left inverse `ψ'` is normalized: its analytic part is that of `ψ'.comp ψ`, the identity. -/
theorem IsNormalized.conj {φ ψ ψ' : CompatibleSystem Ω p N0} (hφ : φ.IsNormalized)
    (hψ : ψ.IsSpecial) (hψ' : ψ'.IsSpecial) (h : ψ'.comp ψ = CompatibleSystem.id) :
    (ψ'.comp (φ.comp ψ)).IsNormalized :=
  ⟨hψ'.comp (hφ.1.comp hψ), fun a b ↦ by
    rw [infCoeff_comp_congr_right hψ' (hφ.1.comp hψ) hψ (hφ.infCoeff_comp_left hψ), h,
      infCoeff_id_zero]⟩

/-! ## Conjugation by a Frobenius system -/

section Frobenius

variable (n : ∀ s, ZMod (N0 * p ^ s)) (hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s)

omit hp [NeZero N0] in
include hn in
/-- The negated family of a compatible family of classes is compatible. -/
theorem levelRed_neg : ∀ s, levelRed p N0 (Nat.le_succ s) (-n (s + 1)) = -n s := fun s ↦ by
  rw [map_neg, hn]

/-- The coefficients of the conjugate of a compatible system `φ` by the Frobenius system of a
compatible family `n`: they are those of `φ`, twisted by the inverse of the power of exponent
`(-n s).val` of the Frobenius of the level field. -/
theorem coeff_frobeniusConj (φ : CompatibleSystem Ω p N0) (s : ℕ) (a b : PrimeToPNat p)
    (m : ZMod (N0 * p ^ s)) :
    ((frobeniusSystem (fun s ↦ -n s) (levelRed_neg n hn)).comp
        (φ.comp (frobeniusSystem n hn))).coeff s a b m =
      ((iterateFrobeniusEquiv (powFixedSubfield Ω p (N0 * p ^ s)) p (-n s).val).symm
        (levelCoeff p N0 (φ.toLinearMap s) a b m) : Ω) := by
  let := ZMod.algebra (powFixedSubfield Ω p (N0 * p ^ s)) p
  have hN := natCard_powFixedSubfield (F := Ω) p (N0 * p ^ s)
  have h := artinSchreierCoeff_frobeniusDual_comp p hN
    (φ.toLinearMap s ∘ₗ (frobeniusDual p (n s).val : levelSpace Ω p N0 s ≃ₗ[ZMod p]
      levelSpace Ω p N0 s)) (-n s).val a b m
  rw [artinSchreierCoeff_comp_frobeniusDual] at h
  have hm : m + (((-n s).val : ℕ) : ZMod (N0 * p ^ s)) + (((n s).val : ℕ) : ZMod (N0 * p ^ s)) =
      m := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel_right]
  rw [hm] at h
  exact congrArg Subtype.val h

/-- The conjugate of a normalized system by a Frobenius system is normalized: its coefficients are
those of the system twisted by a power of the Frobenius of the level field, which fixes `0` and
`1`. -/
theorem IsNormalized.frobeniusConj {φ : CompatibleSystem Ω p N0} (hφ : φ.IsNormalized) :
    ((frobeniusSystem (fun s ↦ -n s) (levelRed_neg n hn)).comp
        (φ.comp (frobeniusSystem n hn))).IsNormalized := by
  have hF := isFiltered_frobeniusSystem (Ω := Ω) (fun s ↦ -n s) (levelRed_neg n hn)
  have hF' := isFiltered_frobeniusSystem (Ω := Ω) n hn
  have hc : ∀ s a b m, ((frobeniusSystem (fun s ↦ -n s) (levelRed_neg n hn)).comp
      (φ.comp (frobeniusSystem n hn))).coeff s a b m = 0 ↔ φ.coeff s a b m = 0 :=
    fun s a b m ↦ by
      rw [coeff_frobeniusConj n hn, CompatibleSystem.coeff]
      simp
  have hadm : ((frobeniusSystem (fun s ↦ -n s) (levelRed_neg n hn)).comp
      (φ.comp (frobeniusSystem n hn))).EventuallyAdmissible := fun B ↦
    (hφ.1.1 B).mono fun s hs ↦ admissibleBelow_iff.2 fun a b ha hb m hm hlt ↦ (hc s a b _).2
      (admissibleBelow_iff.1 hs a b ha hb m hm hlt)
  refine ⟨⟨hadm, fun s ↦ ⟨(hF s).1.comp ((hφ.1.2 s).1.comp (hF' s).1),
    (hF s).2.comp ((hφ.1.2 s).2.comp (hF' s).2)⟩⟩, fun a b ↦ ?_⟩
  · obtain ⟨s, hs, hs'⟩ := ((hadm.eventually_coeff_eq_infCoeff a b 0).and
      (hφ.1.1.eventually_coeff_eq_infCoeff a b 0)).exists
    rw [← hs, coeff_frobeniusConj n hn]
    have h0 := hs'
    rw [hφ.2 a b, CompatibleSystem.coeff] at h0
    have h1 : levelCoeff p N0 (φ.toLinearMap s) a b (-((0 : ℕ) : ZMod (N0 * p ^ s))) =
        if a = b then 1 else 0 := by
      apply Subtype.val_injective
      rw [h0]
      split_ifs <;> rfl
    rw [h1]
    split_ifs <;> simp

end Frobenius

/-! ## Rigidity of the systems of field isomorphisms -/

/-- A formal coordinate whose analytic coefficients at the indices prime to `p` are those of the
identity is the identity. -/
theorem eq_one_of_analyticCoeff_eq {κ : Type*} [Field κ] [CharP κ p]
    {ψ : TauCeti.FormalCoordinate κ}
    (h : ∀ a b : PrimeToPNat p, analyticCoeff ψ.toPowerSeries a b = if a = b then 1 else 0) :
    ψ = 1 := by
  refine eq_of_analyticCoeff_eq p 1 fun c b hc _ hpc hpb ↦ ?_
  have hc0 : (c : κ) ≠ 0 := fun h0 ↦ hpc ((CharP.cast_eq_zero_iff κ p c).1 h0)
  have h' := h ⟨c, by omega, hpc⟩ ⟨b, by omega, hpb⟩
  rw [h']
  split_ifs with e
  · obtain rfl : c = b := congrArg ((↑) : PrimeToPNat p → ℕ) e
    exact (analyticCoeff_one_self hc0).symm
  · exact (analyticCoeff_one_of_ne fun hcb ↦ e (PrimeToPNat.coe_injective hcb)).symm

/-- If the analytic system of a formal coordinate `ψ` composed with the Frobenius system of a
compatible family `n` is normalized, then every class `n s` vanishes and `ψ` is the identity
coordinate: the system of a field isomorphism of the towers is normalized only for the identity
([Abrashkin 2010, §3.5][Abrashkin2010]). -/
theorem IsNormalized.eq_one_of_analyticSystem_comp
    {ψ : TauCeti.FormalCoordinate (powFixedSubfield Ω p (N0 * p ^ 0))}
    {n : ∀ s, ZMod (N0 * p ^ s)} {hn : ∀ s, levelRed p N0 (Nat.le_succ s) (n (s + 1)) = n s}
    (h : ((analyticSystem ψ).comp (frobeniusSystem n hn)).IsNormalized) :
    (∀ s, n s = 0) ∧ ψ = 1 := by
  have h0 := (isSpecial_comp_frobeniusSystem_iff ψ n hn).1 h.1
  refine ⟨h0, eq_one_of_analyticCoeff_eq fun a b ↦ ?_⟩
  obtain rfl : n = 0 := funext h0
  have h2 := h.2 a b
  rw [frobeniusSystem_zero, comp_id, infCoeff_analyticSystem_zero] at h2
  apply Subtype.val_injective
  rw [h2]
  split_ifs <;> rfl

end CompatibleSystem

end LocalFieldReconstruction
