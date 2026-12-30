module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.WildInertia.Basic
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import LocalFieldReconstruction.EqualChar.ProP.Characteristic
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Rank
public import LocalFieldReconstruction.MixedChar.ClassFieldTower

/-!
# The characteristics of a local field from its maximal pro-`p` quotient, in characteristic zero

Let `K₀` and `K₁` be nonarchimedean local fields, `K₀` of characteristic `0` and of residue
characteristic `p`, and `g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p` an isomorphism mapping
`proPFiltration K₀ p v` onto `proPFiltration K₁ p v` for every `0 < (v : ℝ)`. These are the
hypotheses of the theorem for maximal pro-`p` quotients in characteristic `0`. This file shows that
`K₁` then has residue characteristic `p` and characteristic `0`, as
[Abrashkin 2010, §7][Abrashkin2010] uses.

The residue characteristic is read off the filtration. If the residue field of `K₁` had a
characteristic `ℓ ≠ p`, the upper ramification groups of positive index of `K₁`, which lie in its
wild inertia subgroup, a pro-`ℓ` group, would lie in the pro-`p` kernel, so the filtration of
`ProPQuotient K₁ p` would vanish in positive index. That of `K₀` does not at index `1`: the
class-field tower of `K₀` (`LocalFieldReconstruction.MixedChar.exists_isUpperTower`) has a first
step of index `Nat.card 𝓀[K₀] > 1`, which the upper ramification group at `1` and the second group,
containing the pro-`p` kernel, generate.

The characteristic is then read off finite generation, as in
`LocalFieldReconstruction.charP_of_continuousMulEquiv`: the maximal pro-`p` quotient of a local
field of characteristic `p` is not topologically finitely generated, and that of `K₀` is.

## Main statements

* `LocalFieldReconstruction.MixedChar.wildInertiaSubgroup_le_proPKernel`: for `p` different from
  the residue characteristic, the wild inertia subgroup lies in the pro-`p` kernel.
* `LocalFieldReconstruction.MixedChar.proPFiltration_one_ne_bot`: in characteristic `0`, the
  filtration of the maximal pro-`p` quotient does not vanish at index `1`.
* `LocalFieldReconstruction.MixedChar.ringChar_residueField_eq_of_proP`: `K₁` has residue
  characteristic `p`.
* `LocalFieldReconstruction.MixedChar.ringChar_eq_zero_of_proP`: `K₁` has characteristic `0`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open TauCeti TauCeti.LocalFieldsRamification ValuativeRel

section Wild

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- For a prime `p` other than the residue characteristic `ℓ` of `K`, the wild inertia subgroup
lies in the pro-`p` kernel: it is pro-`ℓ` (`TauCeti.isProP_wildInertiaSubgroup`), so its image in
each finite `p`-group quotient is an `ℓ`-group and a `p`-group at once, hence trivial. -/
theorem wildInertiaSubgroup_le_proPKernel (p : ℕ) [Fact p.Prime] (hp : ringChar 𝓀[K] ≠ p) :
    wildInertiaSubgroup K ≤ proPKernel K p := by
  set ℓ := ringChar 𝓀[K] with hℓdef
  have hℓ : Fact ℓ.Prime := fact_prime_of_ringChar_residueField K ℓ rfl
  have : CharP 𝓀[K] ℓ := ringChar.charP _
  have hP := isProP_wildInertiaSubgroup K ℓ
  intro σ hσ
  refine Subgroup.mem_iInf.mpr fun U ↦ Subgroup.mem_iInf.mpr fun hU ↦ ?_
  let V : OpenNormalSubgroup (wildInertiaSubgroup K) :=
    U.comap (wildInertiaSubgroup K).subtype continuous_subtypeVal
  obtain ⟨k, hk⟩ := isProP_iff.mp hP V (QuotientGroup.mk ⟨σ, hσ⟩)
  obtain ⟨m, hm⟩ := hU (QuotientGroup.mk σ)
  have hk' : (QuotientGroup.mk σ : Field.absoluteGaloisGroup K ⧸ U.toSubgroup) ^ ℓ ^ k = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
    exact hk
  have hcop : Nat.Coprime (ℓ ^ k) (p ^ m) :=
    Nat.Coprime.pow k m ((Nat.coprime_primes hℓ.out Fact.out).mpr hp)
  have h1 := pow_gcd_eq_one.mpr ⟨hk', hm⟩
  rw [hcop, pow_one, QuotientGroup.eq_one_iff] at h1
  exact h1

/-- For a prime `p` other than the residue characteristic of `K`, the filtration of the maximal
pro-`p` quotient vanishes in positive index: the upper ramification groups of positive index lie
in the wild inertia subgroup
(`TauCeti.localAbsoluteUpperRamificationGroup_le_wildInertiaSubgroup`). -/
theorem proPFiltration_eq_bot_of_ne (p : ℕ) [Fact p.Prime] (hp : ringChar 𝓀[K] ≠ p)
    {v : RamificationIndexDomain} (hv : 0 < (v : ℝ)) : proPFiltration K p v = ⊥ := by
  rw [proPFiltration, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact (localAbsoluteUpperRamificationGroup_le_wildInertiaSubgroup K hv).trans
    (wildInertiaSubgroup_le_proPKernel K p hp)

end Wild

section Tower

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CharZero K]

/-- In characteristic `0`, the filtration of the maximal pro-`p` quotient, for `p` the residue
characteristic, does not vanish at index `1`. The class-field tower `H` of `K`
(`LocalFieldReconstruction.MixedChar.exists_isUpperTower`) contains the pro-`p` kernel, and `H 0`,
the whole group, is generated by the upper ramification group at `1` and `H 1`, of index
`Nat.card 𝓀[K] > 1`; so the upper ramification group at `1` does not lie in the pro-`p` kernel. -/
theorem proPFiltration_one_ne_bot {p : ℕ} (hp : ringChar 𝓀[K] = p) :
    proPFiltration K p ⟨1, by norm_num⟩ ≠ ⊥ := by
  intro h
  obtain ⟨H, hH, hker, -⟩ := exists_isUpperTower K hp
  rw [proPFiltration, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
  have hsup := hH.sup_eq 0 ⟨1, by norm_num⟩ (by norm_num) (by norm_num)
  rw [hH.zero, sup_eq_right.mpr (h.trans (hker 1))] at hsup
  have hidx := hH.relIndex 0
  rw [hH.zero, hsup, Subgroup.relIndex_top_right, Subgroup.index_top] at hidx
  exact (Finite.one_lt_card (α := 𝓀[K])).ne hidx

end Tower

section Characteristic

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁]

/-- Under the hypotheses of the theorem for maximal pro-`p` quotients in characteristic `0`, `K₁`
has the residue characteristic `p` of `K₀`. Otherwise the filtration of `ProPQuotient K₁ p` would
vanish in positive index (`LocalFieldReconstruction.MixedChar.proPFiltration_eq_bot_of_ne`), and so
would that of `ProPQuotient K₀ p`, its image under `g.symm`, which it does not at index `1`
(`LocalFieldReconstruction.MixedChar.proPFiltration_one_ne_bot`). -/
theorem ringChar_residueField_eq_of_proP {p : ℕ} (hK : ringChar K₀ = 0)
    (h₀ : ringChar 𝓀[K₀] = p) (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ringChar 𝓀[K₁] = p := by
  have : CharP K₀ 0 := ringChar.of_eq hK
  have : CharZero K₀ := CharP.charP_to_charZero K₀
  have := fact_prime_of_ringChar_residueField K₀ p h₀
  by_contra hne
  have h1 := hg ⟨1, by norm_num⟩ (by norm_num)
  rw [proPFiltration_eq_bot_of_ne K₁ p hne (by norm_num),
    Subgroup.map_eq_bot_iff_of_injective _ (by exact g.injective)] at h1
  exact proPFiltration_one_ne_bot K₀ h₀ h1

/-- Under the hypotheses of the theorem for maximal pro-`p` quotients in characteristic `0`, `K₁`
has characteristic `0`. Otherwise it would have the characteristic `p` of its residue field
(`LocalFieldReconstruction.MixedChar.ringChar_residueField_eq_of_proP`,
`LocalFieldReconstruction.charP_of_ringChar_ne_zero`), and `ProPQuotient K₁ p` would not be
topologically finitely generated
(`LocalFieldReconstruction.not_isTopologicallyFinitelyGenerated_proPQuotient`), while
`ProPQuotient K₀ p` is, `p` being nonzero in `K₀`
(`LocalFieldReconstruction.isTopologicallyFinitelyGenerated_proPQuotient`). -/
theorem ringChar_eq_zero_of_proP {p : ℕ} (hK : ringChar K₀ = 0)
    (h₀ : ringChar 𝓀[K₀] = p) (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ v : RamificationIndexDomain, 0 < (v : ℝ) →
      (proPFiltration K₀ p v).map (g : ProPQuotient K₀ p →* ProPQuotient K₁ p) =
        proPFiltration K₁ p v) :
    ringChar K₁ = 0 := by
  have h₁ := ringChar_residueField_eq_of_proP hK h₀ g hg
  have : CharP K₀ 0 := ringChar.of_eq hK
  have : CharZero K₀ := CharP.charP_to_charZero K₀
  have hp := fact_prime_of_ringChar_residueField K₀ p h₀
  by_contra hne
  have : CharP K₁ p := charP_of_ringChar_ne_zero K₁ p hne h₁
  have : NeZero (p : K₀) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  exact not_isTopologicallyFinitelyGenerated_proPQuotient K₁ p
    ((TauCeti.isTopologicallyFinitelyGenerated_congr g).mp
      (isTopologicallyFinitelyGenerated_proPQuotient K₀ p))

end Characteristic

end LocalFieldReconstruction.MixedChar
