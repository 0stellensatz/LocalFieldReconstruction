module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Tame.Geometric

/-!
# Characters of order prime to the residue characteristic

Let `K` be a nonarchimedean local field whose residue field has `q` elements and characteristic
`p`, and `n ≠ 0` an integer prime to `p`. This file counts the continuous characters of
`Field.absoluteGaloisGroup K` with values in `Multiplicative (ZMod n)`: there are `n * n` of them
exactly when `n` divides `q - 1`.

Such a character is trivial on the wild inertia subgroup, which is pro-`p`
(`TauCeti.isProP_wildInertiaSubgroup`), so it factors through the tame quotient
`TauCeti.tameQuotient K`. That quotient is the profinite group `TauCeti.IwasawaGroupGeometric K`
presented by two generators `σ`, `τ` and the relation `σ⁻¹ τ σ = τ ^ q`
(`TauCeti.nonempty_continuousMulEquiv_iwasawaGroup`, `TauCeti.iwasawaGeometricEquiv`). A character
of it is determined by its values `a`, `b` at the generators, and these are subject only to the
relation, which in the commutative group `Multiplicative (ZMod n)` reads `b = b ^ q`. So every pair
`(a, b)` occurs exactly when `(q : ZMod n) = 1`, that is, when `n` divides `q - 1`.

## Main statements

* `LocalFieldReconstruction.natCard_continuousMonoidHom_eq_iwasawaGroup`: the characters of the
  absolute Galois group with values in `Multiplicative (ZMod n)` are as many as those of the Iwasawa
  group.
* `LocalFieldReconstruction.natCard_continuousMonoidHom_eq_mul_self_iff`: they are `n * n` exactly
  when `n` divides `Nat.card 𝓀[K] - 1`.
-/

@[expose] public section

open ValuativeRel TauCeti

namespace LocalFieldReconstruction

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {n : ℕ} [NeZero n]

/-! ## Factoring through the tame quotient -/

section Tame

variable {K}

/-- A continuous character of the absolute Galois group of `K` with values in
`Multiplicative (ZMod n)`, for `n` prime to the residue characteristic, is trivial on the wild
inertia subgroup, a pro-`p` group (`TauCeti.isProP_wildInertiaSubgroup`). -/
theorem wildInertiaSubgroup_le_ker (hn : n.Coprime (ringChar 𝓀[K]))
    (ψ : Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod n)) :
    wildInertiaSubgroup K ≤ (ψ : Field.absoluteGaloisGroup K →* Multiplicative (ZMod n)).ker := by
  have h := (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).ker_eq_top_of_coprime_card
    (f := (ψ : Field.absoluteGaloisGroup K →* Multiplicative (ZMod n)).comp
      (wildInertiaSubgroup K).subtype) (ψ.continuous.comp continuous_subtypeVal)
    (by simpa using hn)
  intro g hg
  have hg' : (⟨g, hg⟩ : wildInertiaSubgroup K) ∈
      ((ψ : Field.absoluteGaloisGroup K →* Multiplicative (ZMod n)).comp
        (wildInertiaSubgroup K).subtype).ker := h ▸ Subgroup.mem_top _
  exact hg'

/-- The descent of a continuous character `ψ` of the absolute Galois group of `K` with values in
`Multiplicative (ZMod n)`, for `n` prime to the residue characteristic, to the tame quotient. -/
noncomputable def tameLift (hn : n.Coprime (ringChar 𝓀[K]))
    (ψ : Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod n)) :
    tameQuotient K →ₜ* Multiplicative (ZMod n) where
  toMonoidHom := QuotientGroup.lift _ (ψ : Field.absoluteGaloisGroup K →* Multiplicative (ZMod n))
    (wildInertiaSubgroup_le_ker hn ψ)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ψ.continuous

/-- The descent of `ψ` to the tame quotient takes the value `ψ σ` at the class of `σ`. -/
@[simp]
theorem tameLift_toTameQuotient (hn : n.Coprime (ringChar 𝓀[K]))
    (ψ : Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod n))
    (σ : Field.absoluteGaloisGroup K) : tameLift hn ψ (toTameQuotient K σ) = ψ σ := by
  rw [toTameQuotient_apply]
  rfl

variable (K) in
/-- For `n` prime to the residue characteristic, the continuous characters of the absolute Galois
group of `K` with values in `Multiplicative (ZMod n)` are as many as those of the Iwasawa group
`TauCeti.IwasawaGroupGeometric K`: precomposition with the projection onto the tame quotient, and
with its identification with the Iwasawa group, is a bijection. -/
theorem natCard_continuousMonoidHom_eq_iwasawaGroup (hn : n.Coprime (ringChar 𝓀[K])) :
    Nat.card (Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod n)) =
      Nat.card (IwasawaGroupGeometric K →ₜ* Multiplicative (ZMod n)) := by
  let e := (nonempty_continuousMulEquiv_iwasawaGroup K).some.trans (iwasawaGeometricEquiv K)
  refine (Nat.card_eq_of_bijective
    (fun χ : IwasawaGroupGeometric K →ₜ* Multiplicative (ZMod n) ↦
      (χ.comp e.toContinuousMonoidHom).comp (toTameQuotient K)) ⟨fun χ₁ χ₂ h ↦ ?_, fun ψ ↦ ?_⟩).symm
  · refine DFunLike.ext _ _ fun x ↦ ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨σ, rfl⟩ := toTameQuotient_surjective K y
    exact DFunLike.congr_fun h σ
  · refine ⟨(tameLift hn ψ).comp e.symm.toContinuousMonoidHom, ?_⟩
    refine DFunLike.ext _ _ fun σ ↦ ?_
    simp

end Tame

/-! ## Characters of the Iwasawa group -/

section Iwasawa

/-- The values of a continuous character of the Iwasawa group at the two generators. -/
noncomputable def iwasawaEval (χ : IwasawaGroupGeometric K →ₜ* Multiplicative (ZMod n)) :
    Multiplicative (ZMod n) × Multiplicative (ZMod n) :=
  (χ (iwasawaSigmaGeometric K), χ (iwasawaTauGeometric K))

/-- A continuous character of the Iwasawa group is determined by its values at the generators. -/
theorem iwasawaEval_injective : Function.Injective (iwasawaEval K (n := n)) := fun _ _ h ↦
  presentedProfiniteGroup.hom_ext_of fun ⟨i⟩ ↦ by
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- When `n` divides `Nat.card 𝓀[K] - 1`, every pair of values at the generators is taken by a
continuous character of the Iwasawa group: the relation `σ⁻¹ τ σ = τ ^ q` holds in
`Multiplicative (ZMod n)` for any values, as `(q : ZMod n) = 1`. -/
theorem iwasawaEval_surjective (h : n ∣ Nat.card 𝓀[K] - 1) :
    Function.Surjective (iwasawaEval K (n := n)) := by
  have hq : ((Nat.card 𝓀[K] : ℕ) : ZMod n) = 1 := by
    have h1 : 1 ≤ Nat.card 𝓀[K] := Nat.card_pos
    rw [← Nat.sub_add_cancel h1, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 h, zero_add,
      Nat.cast_one]
  rintro ⟨a, b⟩
  let f : ULift.{0} (Fin 2) → Multiplicative (ZMod n) := fun i ↦ ![a, b] i.down
  let ψ := freeProfiniteGroup.lift f
  have hψ : ∀ r ∈ ({iwasawaRelatorGeometric K} : Set _), ψ r = 1 := by
    rintro r rfl
    rw [iwasawaRelatorGeometric_def]
    simp only [map_mul, map_inv, map_pow, ψ, freeProfiniteGroup.lift_of, f]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [inv_mul_cancel_comm, mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, nsmul_eq_mul, hq, one_mul]
  refine ⟨presentedProfiniteGroup.lift ψ hψ, ?_⟩
  simp [iwasawaEval, ψ, f]

/-- If the continuous characters of the Iwasawa group with values in `Multiplicative (ZMod n)` are
`n * n`, then `n` divides `Nat.card 𝓀[K] - 1`: some character then takes the value
`Multiplicative.ofAdd 1` at `τ`, and the relation `σ⁻¹ τ σ = τ ^ q` gives `(q : ZMod n) = 1`. -/
theorem dvd_of_natCard_continuousMonoidHom_eq
    (h : Nat.card (IwasawaGroupGeometric K →ₜ* Multiplicative (ZMod n)) = n * n) :
    n ∣ Nat.card 𝓀[K] - 1 := by
  have hbij : Function.Bijective (iwasawaEval K (n := n)) := by
    refine (Function.Injective.bijective_of_nat_card_le (iwasawaEval_injective K) ?_)
    simp [h]
  obtain ⟨χ, hχ⟩ := hbij.2 (1, Multiplicative.ofAdd 1)
  have hτ : χ (iwasawaTauGeometric K) = Multiplicative.ofAdd 1 := congrArg Prod.snd hχ
  have hrel := congrArg χ (inv_iwasawaSigmaGeometric_mul_iwasawaTauGeometric_mul K)
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm, map_pow, hτ] at hrel
  replace hrel := congrArg Multiplicative.toAdd hrel
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hrel
  have h1 : 1 ≤ Nat.card 𝓀[K] := Nat.card_pos
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_one, ← hrel, sub_self]

end Iwasawa

/-- For `n ≠ 0` prime to the residue characteristic, the continuous characters of the absolute
Galois group of `K` with values in `Multiplicative (ZMod n)` are `n * n` exactly when `n` divides
`Nat.card 𝓀[K] - 1`. -/
theorem natCard_continuousMonoidHom_eq_mul_self_iff (hn : n.Coprime (ringChar 𝓀[K])) :
    Nat.card (Field.absoluteGaloisGroup K →ₜ* Multiplicative (ZMod n)) = n * n ↔
      n ∣ Nat.card 𝓀[K] - 1 := by
  rw [natCard_continuousMonoidHom_eq_iwasawaGroup K hn]
  refine ⟨dvd_of_natCard_continuousMonoidHom_eq K, fun h ↦ ?_⟩
  rw [Nat.card_eq_of_bijective _ ⟨iwasawaEval_injective K, iwasawaEval_surjective K h⟩]
  simp

end LocalFieldReconstruction
