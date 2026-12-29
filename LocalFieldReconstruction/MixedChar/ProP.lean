module

public import Mathlib
public import LocalFieldReconstruction.MixedChar.Characteristic
public import LocalFieldReconstruction.MixedChar.CyclotomicCharacter
public import LocalFieldReconstruction.MixedChar.Descent
public import LocalFieldReconstruction.MixedChar.NormField.Lift
public import LocalFieldReconstruction.MixedChar.ProP.Setup
public import LocalFieldReconstruction.MixedChar.Reduction
public import LocalFieldReconstruction.MixedChar.Tilt.Extend
public import LocalFieldReconstruction.MixedChar.Untilt.Basic

/-!
# Abrashkin's theorem for maximal pro-`p` quotients in characteristic `0`

Let `K₀`, `K₁` be nonarchimedean local fields, `K₀` of characteristic `0` and residue
characteristic `p`, and `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` an isomorphism respecting the
upper ramification filtrations at the positive indices. Then `g` is induced by an isomorphism of
algebraic closures extending a field isomorphism `K₀ ≃+* K₁`
([Abrashkin 2010, Thm. A, §7][Abrashkin2010]), by the field of norms
([Wintenberger 1983][Wintenberger1983]).

The proof assembles the steps of `LocalFieldReconstruction/MixedChar/`:

1. `K₁` has characteristic `0` and residue characteristic `p`
   (`LocalFieldReconstruction.MixedChar.ringChar_eq_zero_of_proP`), so both fields are finite
   extensions of `ℚ_[p]`.
2. The class-field tower of `K₀` and its transport along `g` are upper towers of the same degree;
   their fields of norms `E₀`, `E₁` inside the tilt field are local fields of characteristic `p`,
   and `g` induces a filtered isomorphism of their maximal pro-`p` quotients, to which the theorem
   in characteristic `p` applies
   (`LocalFieldReconstruction.MixedChar.exists_normField_equiv_of_proP`).
3. The isomorphism `θ` of algebraic closures of `E₀`, `E₁` it gives is conjugate-equivariant for an
   isomorphism `α` of the absolute Galois groups of `K₀`, `K₁` lifting `g`, by rigidity in
   characteristic `p`; read inside the tilt field it preserves the unit ball
   (`LocalFieldReconstruction.MixedChar.NormFieldData.exists_continuousMulEquiv_algClosureAct`).
4. It extends by density to an `α`-equivariant automorphism of the tilt
   (`LocalFieldReconstruction.MixedChar.extendPreTilt`); `α` preserves the cyclotomic character
   (`LocalFieldReconstruction.MixedChar.cyclotomicCharacter_padicGaloisEquiv_trans`), so the
   automorphism untilts to an `α`-equivariant automorphism of the algebraic closure of `ℚ_[p]`
   mapping `K₀` onto `K₁` (`LocalFieldReconstruction.MixedChar.exists_ringEquiv_of_tilt`), which
   descends to the fields
   (`LocalFieldReconstruction.MixedChar.exists_conjugate_eq_of_ringEquiv_padicAlgCl`).

## Main statements

* `LocalFieldReconstruction.MixedChar.proPTheorem₀`: the theorem for maximal pro-`p` quotients in
  characteristic `0`, in the form `LocalFieldReconstruction.MixedChar.ProPTheorem₀`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Wintenberger1983] J.-P. Wintenberger, *Le corps des normes de certaines extensions infinies de
  corps locaux; applications*, Ann. Sci. École Norm. Sup. (4) **16** (1983), no. 1, 59–89.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open TauCeti

/-- **Abrashkin's theorem for maximal pro-`p` quotients in characteristic `0`**: every isomorphism
of the maximal pro-`p` quotients of the absolute Galois groups of local fields `K₀`, `K₁`
respecting the upper ramification filtrations at the positive indices, with `K₀` of characteristic
`0` and residue characteristic `p`, is induced by an isomorphism of algebraic closures extending a
field isomorphism `K₀ ≃+* K₁` ([Abrashkin 2010, Thm. A, §7][Abrashkin2010]). -/
theorem proPTheorem₀ : ProPTheorem₀ := by
  intro K₀ K₁ _ _ _ _ _ _ _ _ p hK h₀ g hg
  have := fact_prime_of_ringChar_residueField K₀ p h₀
  have h₁ := ringChar_residueField_eq_of_proP hK h₀ g hg
  have hK₁ := ringChar_eq_zero_of_proP hK h₀ g hg
  let := finitePadicExtensionOfRingChar K₀ p hK h₀
  let := finitePadicExtensionOfRingChar K₁ p hK₁ h₁
  have : CharP K₀ 0 := ringChar.of_eq hK
  have : CharZero K₀ := CharP.charP_to_charZero K₀
  have : CharP K₁ 0 := ringChar.of_eq hK₁
  have : CharZero K₁ := CharP.charP_to_charZero K₁
  -- the fields of norms and the theorem in characteristic `p`
  obtain ⟨D₀, D₁, hd, hH⟩ := exists_normFieldData_pair hK h₀ g hg
  have := D₀.isNonarchimedeanLocalField_top
  have := D₁.isNonarchimedeanLocalField_top
  obtain ⟨hA, g', f, θ, hθ, hconj, hmk⟩ := exists_normField_equiv_of_proP hg hd hH
  -- the lift `α` of `g`, and the isomorphism of the algebraic closures of the norm fields
  obtain ⟨α, hαg, -, hball, hequiv⟩ :=
    NormFieldData.exists_continuousMulEquiv_algClosureAct hA hθ hconj hmk
  -- its extension to the tilt
  let J := extendPreTilt p (NormFieldData.algClosureRingEquiv D₀ D₁ θ) hball
    D₀.exists_mem_algClosure_ne_zero_norm_lt_one D₀.dense_perfectClosure_algClosure
    D₁.dense_perfectClosure_algClosure
  let α' := ((padicGaloisEquiv K₀ p).symm.trans (α.trans (padicGaloisEquiv K₁ p))).toMulEquiv
  have hJ : ∀ σ x, J (σ • x) = α' σ • J x := by
    intro σ x
    obtain ⟨τ, rfl⟩ := (padicGaloisEquiv K₀ p).surjective σ
    have hα' : α' (padicGaloisEquiv K₀ p τ) = padicGaloisEquiv K₁ p (α τ) := by simp [α']
    rw [hα']
    exact extendPreTilt_smul _ hball _ _ _
      (fun z hz ↦ D₀.tiltGalois_mem_algClosure_toSubfield τ hz) (hequiv τ) x
  -- the untilt, and the descent to the fields
  obtain ⟨h, hh, hKh⟩ :=
    exists_ringEquiv_of_tilt α' (cyclotomicCharacter_padicGaloisEquiv_trans α) J hJ
  obtain ⟨f, θ, hθ, hconj⟩ := exists_conjugate_eq_of_ringEquiv_padicAlgCl α h hh hKh
  exact ⟨f, θ, hθ, fun σ ↦ by rw [hconj, hαg]⟩

end LocalFieldReconstruction.MixedChar
