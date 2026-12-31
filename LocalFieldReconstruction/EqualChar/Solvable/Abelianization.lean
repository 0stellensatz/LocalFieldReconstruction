module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Solvable.Reduction
public import LocalFieldReconstruction.LocalField.TameCharacter

/-!
# A local field of positive characteristic is determined by its abelianization

Let `K₀` be a nonarchimedean local field of positive characteristic, `K₁` a nonarchimedean local
field, and `α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m` an isomorphism of topological
groups, for some `1 ≤ m`, with no condition on the filtrations. This file shows that `K₀` and `K₁`
are isomorphic.

Let `p` be the residue characteristic of `K₀`, which is its characteristic. The field `K₁` has
characteristic `p` too (`LocalFieldReconstruction.charP_of_continuousMulEquiv_solvableQuotient`),
so the residue fields of `K₀` and `K₁` have `q₀` and `q₁` elements, both powers of `p`. For every
`n`, a continuous character of `Field.absoluteGaloisGroup K` with values in the commutative group
`Multiplicative (ZMod n)` factors through `SolvableQuotient K m`, so `α` identifies these characters
of `K₀` with those of `K₁`. When `n ≠ 0` is prime to `p`, they are `n * n` exactly when `n` divides
the order of the residue field less one
(`LocalFieldReconstruction.natCard_continuousMonoidHom_eq_mul_self_iff`). For `n = q₀ - 1` this
shows that `q₀ - 1` divides `q₁ - 1`, and symmetrically, so `q₀ = q₁`, and the two fields are
isomorphic (`LocalFieldReconstruction.nonempty_ringEquiv_of_natCard_residueField_eq`).

The torsion subgroup of the abelianization, of order `q₀ - 1` by the reciprocity map, is how the
implementation notes of `LocalFieldReconstruction.Main` read the order of the residue field off
`α`. The characters used here see the same group without the reciprocity map: their values on tame
inertia are the characters of its coinvariants under Frobenius, a cyclic group of order `q₀ - 1`.

## Main statements

* `LocalFieldReconstruction.natCard_continuousMonoidHom_eq_of_solvableQuotient`: an isomorphism
  `SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m`, for `1 ≤ m`, identifies the continuous
  characters with values in `Multiplicative (ZMod n)` of the two absolute Galois groups.
* `LocalFieldReconstruction.natCard_residueField_eq_of_continuousMulEquiv_solvableQuotient`: it
  forces the residue fields of `K₀` and `K₁` to have the same order, `K₀` being of positive
  characteristic.
* `LocalFieldReconstruction.nonempty_ringEquiv_of_continuousMulEquiv_solvableQuotient`: `K₀` and
  `K₁` are isomorphic.
-/

@[expose] public section

open ValuativeRel

namespace LocalFieldReconstruction

/-- For `1 ≤ m`, an isomorphism `α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m` identifies
the continuous characters of `Field.absoluteGaloisGroup K₀` with values in
`Multiplicative (ZMod n)` with those of `Field.absoluteGaloisGroup K₁`: they all factor through the
solvable quotients (`LocalFieldReconstruction.solvableLift`). -/
theorem natCard_continuousMonoidHom_eq_of_solvableQuotient {K₀ K₁ : Type*} [Field K₀] [Field K₁]
    {m : ℕ} (hm : 1 ≤ m) (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) (n : ℕ) :
    Nat.card (Field.absoluteGaloisGroup K₀ →ₜ* Multiplicative (ZMod n)) =
      Nat.card (Field.absoluteGaloisGroup K₁ →ₜ* Multiplicative (ZMod n)) := by
  refine Nat.card_eq_of_bijective
    (fun ψ ↦ ((solvableLift n hm ψ).comp α.symm.toContinuousMonoidHom).comp
      (SolvableQuotient.mkHom K₁ m)) ⟨fun ψ₁ ψ₂ h ↦ ?_, fun χ ↦ ?_⟩
  · refine DFunLike.ext _ _ fun σ ↦ ?_
    obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (α (QuotientGroup.mk σ))
    have hs : α.symm (QuotientGroup.mk τ) = QuotientGroup.mk σ := by
      rw [hτ, ContinuousMulEquiv.symm_apply_apply]
    have h' : solvableLift n hm ψ₁ (α.symm (QuotientGroup.mk τ)) =
        solvableLift n hm ψ₂ (α.symm (QuotientGroup.mk τ)) := DFunLike.congr_fun h τ
    rwa [hs, solvableLift_mk, solvableLift_mk] at h'
  · refine ⟨((solvableLift n hm χ).comp α.toContinuousMonoidHom).comp
      (SolvableQuotient.mkHom K₀ m), DFunLike.ext _ _ fun τ ↦ ?_⟩
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (α.symm (QuotientGroup.mk τ))
    change solvableLift n hm _ (α.symm (QuotientGroup.mk τ)) = χ τ
    rw [← hσ, solvableLift_mk]
    change solvableLift n hm χ (α (QuotientGroup.mk σ)) = χ τ
    rw [hσ, ContinuousMulEquiv.apply_symm_apply, solvableLift_mk]

variable {K₀ K₁ : Type}
  [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
  [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁] [IsNonarchimedeanLocalField K₁]

/-- The order of the residue field of a local field of characteristic `p`, less one, is prime to
`p`, as the order is a positive power of `p`. -/
theorem coprime_natCard_residueField_sub_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    (Nat.card 𝓀[K] - 1).Coprime p := by
  obtain ⟨N, hN, hq⟩ := exists_natCard_residueField_eq_pow K p
  rw [hq, Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro h
  have h1 : p ∣ p ^ N - (p ^ N - 1) := Nat.dvd_sub (dvd_pow_self p hN.ne') h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.out.pos)] at h1
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 h1)

/-- If `K₀` and `K₁` have characteristic `p` and isomorphic solvable quotients of a level `1 ≤ m`,
then the order of the residue field of `K₀`, less one, divides that of `K₁`: the continuous
characters of the absolute Galois groups with values in `Multiplicative (ZMod n)`, for
`n = Nat.card 𝓀[K₀] - 1`, are `n * n` for `K₀`, hence for `K₁`. -/
theorem natCard_residueField_sub_one_dvd (p : ℕ) [Fact p.Prime] [CharP K₀ p] [CharP K₁ p]
    {m : ℕ} (hm : 1 ≤ m) (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) :
    Nat.card 𝓀[K₀] - 1 ∣ Nat.card 𝓀[K₁] - 1 := by
  have hc (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      [CharP K p] : ringChar 𝓀[K] = p :=
    (ringChar_residueField_eq_ringChar K
      (by rw [ringChar.eq K p]; exact (Fact.out : p.Prime).ne_zero)).trans (ringChar.eq K p)
  have : NeZero (Nat.card 𝓀[K₀] - 1) := ⟨by
    have := Finite.one_lt_card (α := 𝓀[K₀])
    omega⟩
  have h₀ := coprime_natCard_residueField_sub_one K₀ p
  refine (natCard_continuousMonoidHom_eq_mul_self_iff K₁ (by rw [hc K₁]; exact h₀)).1 ?_
  rw [← natCard_continuousMonoidHom_eq_of_solvableQuotient hm α]
  exact (natCard_continuousMonoidHom_eq_mul_self_iff K₀ (by rw [hc K₀]; exact h₀)).2 dvd_rfl

/-- If `K₀` has positive characteristic and `SolvableQuotient K₀ m` and `SolvableQuotient K₁ m`
are isomorphic topological groups, for some `1 ≤ m`, then the residue fields of `K₀` and `K₁` have
the same order. -/
theorem natCard_residueField_eq_of_continuousMulEquiv_solvableQuotient (h₀ : ringChar K₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) :
    Nat.card 𝓀[K₀] = Nat.card 𝓀[K₁] := by
  have := fact_prime_of_ringChar_residueField K₀ _ rfl
  have := charP_of_ringChar_ne_zero K₀ _ h₀ rfl
  have := charP_of_continuousMulEquiv_solvableQuotient (ringChar 𝓀[K₀]) α hm
  have h := Nat.dvd_antisymm (natCard_residueField_sub_one_dvd (ringChar 𝓀[K₀]) hm α)
    (natCard_residueField_sub_one_dvd (ringChar 𝓀[K₀]) hm α.symm)
  have := Finite.one_lt_card (α := 𝓀[K₀])
  have := Finite.one_lt_card (α := 𝓀[K₁])
  omega

/-- A local field `K₀` of positive characteristic and a local field `K₁` with an isomorphism
`SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m`, for some `1 ≤ m`, are isomorphic. -/
theorem nonempty_ringEquiv_of_continuousMulEquiv_solvableQuotient (h₀ : ringChar K₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) (α : SolvableQuotient K₀ m ≃ₜ* SolvableQuotient K₁ m) :
    Nonempty (K₀ ≃+* K₁) := by
  have := fact_prime_of_ringChar_residueField K₀ _ rfl
  have := charP_of_ringChar_ne_zero K₀ _ h₀ rfl
  have := charP_of_continuousMulEquiv_solvableQuotient (ringChar 𝓀[K₀]) α hm
  exact nonempty_ringEquiv_of_natCard_residueField_eq (ringChar 𝓀[K₀])
    (natCard_residueField_eq_of_continuousMulEquiv_solvableQuotient h₀ hm α)

end LocalFieldReconstruction
