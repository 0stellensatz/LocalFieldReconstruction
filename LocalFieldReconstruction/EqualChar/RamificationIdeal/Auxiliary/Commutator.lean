module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Constant

/-!
# The equation (4.6) for X^c

Let `K` be a nonarchimedean local field of characteristic `p` with uniformizer `π`, let `P` be the
parameters of the auxiliary field K₁ = `AuxField K π P`, let `d` be Magnus data of `K` with
`d.π = π` and with the trace basis as `d.α`, and let `𝔦` be a two-sided ideal of
`magnusAlgebra p N0` that contains the level ideal `magnusLevelIdeal C (M + 1) 3`. Write x for the
image of X^c = `auxXc π P M d C v0` in `(magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M`, and σ for
`lTensorHom (auxFrob π P M)`. This file proves Abrashkin's equation (4.6)
([Abrashkin 2010, §4.6][Abrashkin2010]): modulo the coboundaries Ψ z − σ(Ψ z), the difference x − σx
is Ψ R, for an explicit three-sum element R of the Laurent model 𝓛. Here Ψ is the reduction modulo
`𝔦` after Λ₁ = `WordSeries.map (auxLaurent π P M)`.

## Main definitions

* `LocalFieldReconstruction.auxReduce π P h𝔦`: the map Ψ.
* `LocalFieldReconstruction.auxCobound π P h𝔦`: the coboundaries Ψ z − σ(Ψ z).
* `LocalFieldReconstruction.auxNegligible π P h𝔦`: the series `g` with Ψ g a coboundary. The paper's
  g ≈ g′ is `g - g' ∈ auxNegligible π P h𝔦`.
* `LocalFieldReconstruction.auxD hN a n`: the generator D_{an} in 𝓛.
* `LocalFieldReconstruction.auxR5 P M hN C`: the right side R of (4.6).

## Main statements

* `LocalFieldReconstruction.orderGE_one_le_auxNegligible`,
  `LocalFieldReconstruction.sub_iterate_mem_auxNegligible`,
  `LocalFieldReconstruction.mem_auxNegligible_of_auxReduce_eq_zero`: series of positive order,
  differences g − σ_𝓛^u g, and the kernel of Ψ are negligible.
* `LocalFieldReconstruction.stabilizer_eq_of_equiv`: equivalent right sides give the same stabilizer
  in Γ₁ = `auxGaloisGroup π P`.
* `LocalFieldReconstruction.mul_mem_of_mem_auxRamificationIdeal`,
  `LocalFieldReconstruction.levelExtend_mul_eq_zero_of_levelExtend_eq_zero`: the products of 𝔦₂ =
  `auxRamificationIdeal d C M v0` with the augmentation ideal J lie in `𝔦`.
* `LocalFieldReconstruction.auxX_sub_frobenius_eq`,
  `LocalFieldReconstruction.auxXc_sub_frobenius_eq_auxReduce`,
  `LocalFieldReconstruction.omega_mul_equiv_zero`: steps 1 to 3 of the proof of (4.6).
* `LocalFieldReconstruction.auxXc_sub_frobenius_equiv_auxR5`: the equation (4.6).

## Notation

The local notation `𝓛` is the Laurent model `WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])⸨X⸩`
and `σ𝓛` is its Frobenius `WordSeries.map (laurentFrobenius p 𝓀[K])`.

## Implementation notes

* The negligible terms use only the level hypothesis `h𝔦`, so that they apply before the
  ramification hypotheses are known. The proof of (4.6) also assumes `h𝔦B`, the paper's B^(v0) J + J
  B^(v0) ⊆ `𝔦`, on generators. Every σ-shift is forward.
* x is not a declaration of its own: the statements write it out as
  `levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0)`, so that the lemmas on
  `LocalFieldReconstruction.levelExtend` rewrite it as they stand.
* ω̃ y is negligible for every `y` of order at least `0` with constant coefficient `0`
  (`LocalFieldReconstruction.omega_mul_equiv_zero` for y = σ_𝓛 w), so, unlike the paper, no c = 0 is
  needed, and the products are taken on both sides.
* The commutator sum runs over s₂ ∈ (M − N*, s₁), as in the paper, that is u ∈ [M − s, N* − 1): the
  expansion of σ_𝓛 w stops at u = N* − 2. Allowing s₂ = M − N* would break p ∣ qγ at M = 0.
* The terms with a factor D_{0n}, from the letter `MagnusLetter.zero` of ẽ₁′, are negligible, and a₁
  = 0 never occurs because ω̃ has no term at `MagnusLetter.zero`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel
open scoped LaurentSeries PowerSeries TensorProduct

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open TauCeti.LocalFieldsRamification (RamificationIndexDomain)

/-! ## Negligible terms -/

section Negligible

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 C : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)} [𝔦.IsTwoSided]
  (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)

/-- The Laurent model 𝓛. It spells `𝓀[K]` without the coercion `↥`, which the notation precheck
cannot check. -/
local notation "𝓛" =>
  WordSeries (MagnusLetter p N0) (WittVector p (IsLocalRing.ResidueField 𝒪[K]))⸨X⸩

/-- The Frobenius σ_𝓛 of the Laurent model. -/
local notation "σ𝓛" => WordSeries.map (laurentFrobenius p (IsLocalRing.ResidueField 𝒪[K]))

/-- The map Ψ: Λ₁ = `WordSeries.map (auxLaurent π P M)` followed by the reduction modulo `𝔦`. -/
def auxReduce : 𝓛 →+* (magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M :=
  (levelExtend (finite_levelLetters C) h𝔦).comp (WordSeries.map (auxLaurent π P M))

/-- Ψ is Λ₁ = `WordSeries.map (auxLaurent π P M)` followed by
`LocalFieldReconstruction.levelExtend`. -/
theorem auxReduce_apply (g : 𝓛) :
    auxReduce π P h𝔦 g =
      levelExtend (finite_levelLetters C) h𝔦 (WordSeries.map (auxLaurent π P M) g) :=
  rfl

/-- Ψ takes σ_𝓛 to σ. -/
theorem auxReduce_map_laurentFrobenius (g : 𝓛) :
    auxReduce π P h𝔦 (σ𝓛 g) = lTensorHom (auxFrob π P M) (auxReduce π P h𝔦 g) := by
  rw [auxReduce_apply, auxReduce_apply, map_auxLaurent_map_laurentFrobenius,
    levelExtend_map (finite_levelLetters C) h𝔦]

/-- The image of Ψ is fixed by Γ₁. -/
theorem lTensorHom_auxAction_auxReduce {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ auxGaloisGroup π P) (g : 𝓛) :
    lTensorHom (auxAction π P M τ hτ) (auxReduce π P h𝔦 g) = auxReduce π P h𝔦 g := by
  rw [auxReduce_apply, levelExtend_map (finite_levelLetters C) h𝔦, map_auxAction_map_auxLaurent]

/-- The coboundaries Ψ z − σ(Ψ z). -/
def auxCobound : AddSubgroup ((magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M) :=
  ((auxReduce π P h𝔦).toAddMonoidHom -
    (lTensorHom (𝔦 := 𝔦) (auxFrob π P M)).toRingHom.toAddMonoidHom.comp
      (auxReduce π P h𝔦).toAddMonoidHom).range

/-- The coboundaries are the Ψ z − σ(Ψ z). -/
theorem mem_auxCobound {y : (magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M} :
    y ∈ auxCobound π P h𝔦 ↔ ∃ z, auxReduce π P h𝔦 z -
      lTensorHom (auxFrob π P M) (auxReduce π P h𝔦 z) = y :=
  Iff.rfl

/-- The negligible series: those `g` with Ψ g a coboundary. The paper's g ≈ g′ is
`g - g' ∈ auxNegligible π P h𝔦`. -/
def auxNegligible : AddSubgroup 𝓛 :=
  (auxCobound π P h𝔦).comap (auxReduce π P h𝔦).toAddMonoidHom

/-- A series is negligible when its image under Ψ is a coboundary. -/
theorem mem_auxNegligible {g : 𝓛} :
    g ∈ auxNegligible π P h𝔦 ↔ auxReduce π P h𝔦 g ∈ auxCobound π P h𝔦 :=
  Iff.rfl

/-- The kernel of Ψ is negligible. -/
theorem mem_auxNegligible_of_auxReduce_eq_zero {g : 𝓛} (h : auxReduce π P h𝔦 g = 0) :
    g ∈ auxNegligible π P h𝔦 := by
  rw [mem_auxNegligible, h]
  exact zero_mem _

/-- The series of positive order are negligible: they are Artin–Schreier coboundaries in 𝓛. -/
theorem orderGE_one_le_auxNegligible : (orderGE 1 : AddSubgroup 𝓛) ≤ auxNegligible π P h𝔦 :=
  fun g hg ↦ (mem_auxCobound π P h𝔦).2 ⟨artinSchreierSolution g, by
    rw [← auxReduce_map_laurentFrobenius, ← map_sub,
      artinSchreierSolution_sub_map_laurentFrobenius hg]
    rfl⟩

/-- The σ-shift: g ≈ σ_𝓛^u g. -/
theorem sub_iterate_mem_auxNegligible (g : 𝓛) (u : ℕ) :
    g - (⇑σ𝓛)^[u] g ∈ auxNegligible π P h𝔦 := by
  refine (mem_auxCobound π P h𝔦).2 ⟨∑ j ∈ Finset.range u, (⇑σ𝓛)^[j] g, ?_⟩
  rw [← auxReduce_map_laurentFrobenius, ← map_sub]
  exact congrArg _ (sub_iterate_eq (σ𝓛).toAddMonoidHom g u).symm

/-- If x − σx ≡ Ψ g and x′ − σx′ ≡ Ψ g′ modulo coboundaries, and g ≈ g′, then x and x′ have the same
stabilizer in Γ₁. -/
theorem stabilizer_eq_of_equiv {x x' : (magnusAlgebra p N0 ⧸ 𝔦) ⊗[ℤ] auxCoeff π P M}
    {g g' : 𝓛}
    (hx : x - lTensorHom (auxFrob π P M) x - auxReduce π P h𝔦 g ∈ auxCobound π P h𝔦)
    (hx' : x' - lTensorHom (auxFrob π P M) x' - auxReduce π P h𝔦 g' ∈ auxCobound π P h𝔦)
    (hg : g - g' ∈ auxNegligible π P h𝔦) {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ auxGaloisGroup π P) :
    lTensorHom (auxAction π P M τ hτ) x = x ↔ lTensorHom (auxAction π P M τ hτ) x' = x' := by
  obtain ⟨z, hz⟩ := (mem_auxCobound π P h𝔦).1 (add_mem (sub_mem hx hx') hg)
  refine stabilizer_eq_of_sub_sub_eq
    (lTensorHom (𝔦 := 𝔦) (auxFrob π P M)).toRingHom.toAddMonoidHom
    (fun τ : auxGaloisGroup π P ↦
      (lTensorHom (𝔦 := 𝔦) (auxAction π P M τ τ.property)).toRingHom.toAddMonoidHom)
    (fun y hy τ ↦ ?_) (z := auxReduce π P h𝔦 z)
    (fun τ ↦ lTensorHom_auxAction_auxReduce π P h𝔦 τ.property z) ?_ ⟨τ, hτ⟩
  · obtain ⟨n, rfl⟩ := auxCoeff_lTensor_fixed π P y hy
    change lTensorHom (auxAction π P M τ τ.property) (n ⊗ₜ[ℤ] 1) = n ⊗ₜ[ℤ] 1
    rw [lTensorHom_tmul, map_one]
  · change x - lTensorHom (auxFrob π P M) x - (x' - lTensorHom (auxFrob π P M) x') =
      auxReduce π P h𝔦 z - lTensorHom (auxFrob π P M) (auxReduce π P h𝔦 z)
    rw [hz, show (auxReduce π P h𝔦).toAddMonoidHom (g - g') = auxReduce π P h𝔦 (g - g') from rfl,
      map_sub]
    abel

end Negligible

/-! ## Products in the Laurent model -/

section Order

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {ι : Type*}

/-- Constant series commute with every series. -/
private theorem C_mul_comm {R : Type*} [CommRing R] (x : R) (f : WordSeries ι R) :
    WordSeries.C x * f = f * WordSeries.C x :=
  WordSeries.ext fun w ↦ by rw [WordSeries.coeff_C_mul, WordSeries.coeff_mul_C, mul_comm]

/-- The coefficients of the iterates of a coefficientwise map. -/
private theorem coeff_iterate_map {R : Type*} [Semiring R] (φ : R →+* R) (n : ℕ)
    (w : FreeMonoid ι) (f : WordSeries ι R) :
    WordSeries.coeff w ((⇑(WordSeries.map φ))^[n] f) = (⇑φ)^[n] (WordSeries.coeff w f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', WordSeries.coeff_map, ih]

/-- The orders add up in a product. -/
theorem mul_mem_orderGE {m n : ℕ} {f g : WordSeries ι (WittVector p k)⸨X⸩} (hf : f ∈ orderGE m)
    (hg : g ∈ orderGE n) : f * g ∈ orderGE (m + n) := by
  choose a ha using mem_orderGE.1 hf
  choose b hb using mem_orderGE.1 hg
  refine mem_orderGE.2 fun w ↦
    ⟨∑ x ∈ Finset.HasMulAntidiagonal.mulAntidiagonal w, a x.1 * b x.2, ?_⟩
  rw [WordSeries.coeff_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ha, hb, ← map_mul, pow_add]
  ring_nf

/-- The image of a series over the Witt vectors under the constants lies in `orderGE 0`. -/
theorem map_C_mem_orderGE_zero (f : WordSeries ι (WittVector p k)) :
    WordSeries.map HahnSeries.C f ∈ orderGE 0 :=
  mem_orderGE.2 fun w ↦ ⟨PowerSeries.C (WordSeries.coeff w f), by
    rw [WordSeries.coeff_map, pow_zero, one_mul, HahnSeries.ofPowerSeries_C]⟩

/-- Multiplying by the constant `HahnSeries.single (-m) 1` lowers the order bound by `m`. -/
theorem C_single_mul_mem_orderGE {m n : ℕ} {f : WordSeries ι (WittVector p k)⸨X⸩}
    (hf : f ∈ orderGE (n + m)) :
    WordSeries.C (HahnSeries.single (-(m : ℤ)) (1 : WittVector p k)) * f ∈ orderGE n := by
  refine mem_orderGE.2 fun w ↦ ?_
  obtain ⟨g, hg⟩ := mem_orderGE.1 hf w
  refine ⟨g, ?_⟩
  rw [WordSeries.coeff_C_mul, hg, map_mul, map_mul, HahnSeries.ofPowerSeries_X_pow,
    HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single, one_mul,
    show -(m : ℤ) + ((n + m : ℕ) : ℤ) = n by push_cast; ring]

end Order

/-! ## The generators D in the Laurent model -/

section Generators

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}
  (hN : Nat.card k = p ^ N0)

/-- The generator D_{an} = `D hN a n` in the Laurent model, with constant coefficients. -/
def auxD (a : PrimeToPNat p) (n : ZMod N0) : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  WordSeries.map HahnSeries.C (D hN a n)

/-- The coefficient of `auxD hN a n` at the letter `MagnusLetter.mk b r`. -/
private theorem coeff_auxD_mk (a b : PrimeToPNat p) (n : ZMod N0) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk b r)) (auxD hN a n) =
      if b = a then HahnSeries.C (WittVector.frobenius^[n.val] (traceBasis hN r)) else 0 := by
  rw [auxD, WordSeries.coeff_map, D_eq_sum, WordSeries.coeff_sum]
  by_cases hba : b = a
  · subst hba
    rw [ite_eq_left rfl, Finset.sum_eq_single r]
    · rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_left rfl, mul_one]
    · intro r' _ hr'
      rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right fun h ↦
        hr' (MagnusLetter.mk_inj.1 (FreeMonoid.of_injective h)).2.symm, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  · rw [ite_eq_right hba, Finset.sum_eq_zero fun r' _ ↦ by
      rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right fun h ↦
        hba (MagnusLetter.mk_inj.1 (FreeMonoid.of_injective h)).1, mul_zero], map_zero]

/-- The coefficient of `auxD hN a n` at a word that is not a letter `MagnusLetter.mk b r` is `0`. -/
private theorem coeff_auxD_eq_zero (a : PrimeToPNat p) (n : ZMod N0)
    {w : FreeMonoid (MagnusLetter p N0)} (hw : ∀ b r, w ≠ FreeMonoid.of (MagnusLetter.mk b r)) :
    WordSeries.coeff w (auxD hN a n) = 0 := by
  rw [auxD, WordSeries.coeff_map, D_eq_sum, WordSeries.coeff_sum, Finset.sum_eq_zero fun r _ ↦ by
    rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right (hw a r), mul_zero], map_zero]

omit [Fact p.Prime] in
/-- The letter `MagnusLetter.zero` is not a letter `MagnusLetter.mk b r`. -/
private theorem of_zero_ne_of_mk (b : PrimeToPNat p) (r : Fin N0) :
    FreeMonoid.of (MagnusLetter.zero : MagnusLetter p N0) ≠ FreeMonoid.of (MagnusLetter.mk b r) :=
  fun h ↦ by cases FreeMonoid.of_injective h

/-- The coefficient of a combination of the `auxD hN a n` at a letter `MagnusLetter.mk b r`. -/
private theorem coeff_sum_C_mul_auxD_mk (F : Finset (PrimeToPNat p))
    (c : PrimeToPNat p → (WittVector p k)⸨X⸩) (n : ZMod N0) {b : PrimeToPNat p} (hb : b ∈ F)
    (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk b r))
        (∑ a ∈ F, WordSeries.C (c a) * auxD hN a n) =
      c b * HahnSeries.C (WittVector.frobenius^[n.val] (traceBasis hN r)) := by
  rw [WordSeries.coeff_sum, Finset.sum_eq_single_of_mem b hb fun a _ hab ↦ by
    rw [WordSeries.coeff_C_mul, coeff_auxD_mk, ite_eq_right (Ne.symm hab), mul_zero],
    WordSeries.coeff_C_mul, coeff_auxD_mk, ite_eq_left rfl]

/-- A combination of the `auxD hN a n` vanishes at the words that are not letters
`MagnusLetter.mk b r`. -/
private theorem coeff_sum_C_mul_auxD_eq_zero (F : Finset (PrimeToPNat p))
    (c : PrimeToPNat p → (WittVector p k)⸨X⸩) (n : ZMod N0) {w : FreeMonoid (MagnusLetter p N0)}
    (hw : ∀ b r, w ≠ FreeMonoid.of (MagnusLetter.mk b r)) :
    WordSeries.coeff w (∑ a ∈ F, WordSeries.C (c a) * auxD hN a n) = 0 := by
  rw [WordSeries.coeff_sum]
  exact Finset.sum_eq_zero fun a _ ↦ by
    rw [WordSeries.coeff_C_mul, coeff_auxD_eq_zero hN a n hw, mul_zero]

/-- The Frobenius σ_𝓛 raises the index of `auxD hN a n` by one. -/
theorem map_laurentFrobenius_auxD (a : PrimeToPNat p) (n : ZMod N0) :
    WordSeries.map (laurentFrobenius p k) (auxD hN a n) = auxD hN a (n + 1) := by
  rw [auxD, auxD, ← coeffFrobenius_D, coeffFrobenius_eq_map]
  exact WordSeries.ext fun w ↦ by simp

/-- The iterates of σ_𝓛 on `auxD hN a n`. -/
theorem iterate_map_laurentFrobenius_auxD (a : PrimeToPNat p) (n : ZMod N0) (j : ℕ) :
    (⇑(WordSeries.map (laurentFrobenius p k)))^[j] (auxD hN a n) = auxD hN a (n + j) := by
  induction j with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_laurentFrobenius_auxD, Nat.cast_succ, add_assoc]

end Generators

/-! ## The right side R of (4.6) -/

section Element

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}
  (P : AuxData p) (M : ℕ) (hN : Nat.card k = p ^ N0) (C : ℕ)

/-- The right side R of (4.6): with E_s(a) = `auxExpand k P (P.auxEs a s)` and T the Laurent
variable, it is the sum of T^(−a p^s q) E_s(a) D_{as}, minus the sum of T^(−(a₁ + a₂) p^s q) E_s(a₁)
D_{a₁s} D_{a₂s}, minus the sum of T^(−(a₁ p^(s₁+N*) + a₂ p^(s₂+N*))) E_{s₁}(a₁) [D_{a₁s₁},
D_{a₂s₂}], over s, s₁ ≤ M, over a, a₁, a₂ ≤ C prime to `p`, and over M − N* < s₂ < s₁. No term has a
factor D_{0n} ([Abrashkin 2010, §4.6][Abrashkin2010]). -/
def auxR5 : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  ∑ s ∈ Finset.range (M + 1), ∑ a ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
      WordSeries.C (HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) 1 *
        auxExpand k P (P.auxEs a s)) * auxD hN a s -
    ∑ s ∈ Finset.range (M + 1), ∑ a₁ ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
      ∑ a₂ ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
        WordSeries.C (HahnSeries.single (-(((a₁ + a₂ : ℕ) * P.q * p ^ s : ℕ) : ℤ)) 1 *
          auxExpand k P (P.auxEs a₁ s)) * (auxD hN a₁ s * auxD hN a₂ s) -
    ∑ s₁ ∈ Finset.range (M + 1), ∑ s₂ ∈ Finset.Ioo ((M : ℤ) - P.Nstar) s₁,
      ∑ a₁ ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
      ∑ a₂ ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
        WordSeries.C (HahnSeries.single
            (-((a₁ * p ^ (s₁ + P.Nstar) + a₂ * p ^ (s₂ + P.Nstar).toNat : ℕ) : ℤ)) 1 *
          auxExpand k P (P.auxEs a₁ s₁)) *
          (auxD hN a₁ s₁ * auxD hN a₂ s₂ - auxD hN a₂ s₂ * auxD hN a₁ s₁)

/-- The terms of ω_s at the letters of level at most `C`, in the generators `auxD`. -/
def omegaC (s : ℕ) : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  ∑ a ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
    WordSeries.C (HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) 1 *
      auxExpand k P (P.auxEs a s)) * auxD hN a s

/-- The terms of ẽ₁′ at the letters `MagnusLetter.mk a r` of level at most `C`, shifted. -/
def twistC (t : ℕ) (n : ZMod N0) : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  ∑ a ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
    WordSeries.C (HahnSeries.single (-((a * p ^ t : ℕ) : ℤ)) (1 : WittVector p k)) * auxD hN a n

private theorem map_laurentFrobenius_twistC (t : ℕ) (n : ZMod N0) :
    WordSeries.map (laurentFrobenius p k) (twistC hN C t n) = twistC hN C (t + 1) (n + 1) := by
  simp only [twistC, map_sum, map_mul, WordSeries.map_C, laurentFrobenius_single, map_one,
    map_laurentFrobenius_auxD]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (p : ℤ) * -((a * p ^ t : ℕ) : ℤ) = -((a * p ^ (t + 1) : ℕ) : ℤ) by push_cast; ring]

private theorem iterate_map_laurentFrobenius_twistC (t : ℕ) (n : ZMod N0) (j : ℕ) :
    (⇑(WordSeries.map (laurentFrobenius p k)))^[j] (twistC hN C t n) =
      twistC hN C (t + j) (n + j) := by
  induction j with
  | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, add_zero, add_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_laurentFrobenius_twistC, Nat.cast_succ, add_assoc,
      add_assoc]

private theorem constantCoeff_twistC (t : ℕ) (n : ZMod N0) :
    WordSeries.constantCoeff (twistC hN C t n) = 0 := by
  rw [WordSeries.constantCoeff_apply, twistC]
  exact coeff_sum_C_mul_auxD_eq_zero hN _ _ _ fun b r h ↦ FreeMonoid.of_ne_one _ h.symm

/-- The products of `twistC hN C t n` with a series of `orderGE (C * p ^ t + 1)` lie in
`orderGE 1`. -/
private theorem twistC_mul_mem_orderGE {t : ℕ} (n : ZMod N0)
    {f : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩} (hf : f ∈ orderGE (C * p ^ t + 1)) :
    f * twistC hN C t n ∈ orderGE 1 ∧ twistC hN C t n * f ∈ orderGE 1 := by
  have key (a : PrimeToPNat p) (ha : a ∈ (PrimeToPNat.finite_setOf_le p C).toFinset) :
      f * auxD hN a n ∈ orderGE (1 + (a : ℕ) * p ^ t) ∧
        auxD hN a n * f ∈ orderGE (1 + (a : ℕ) * p ^ t) := by
    have haC : (a : ℕ) ≤ C := (PrimeToPNat.finite_setOf_le p C).mem_toFinset.1 ha
    have hf' : f ∈ orderGE (1 + (a : ℕ) * p ^ t) :=
      orderGE_antitone (by have := Nat.mul_le_mul_right (p ^ t) haC; omega) hf
    refine ⟨mul_mem_orderGE (n := 0) hf' (map_C_mem_orderGE_zero _), ?_⟩
    have h := mul_mem_orderGE (m := 0) (map_C_mem_orderGE_zero (D hN a n)) hf'
    rwa [zero_add] at h
  rw [twistC, Finset.mul_sum, Finset.sum_mul]
  refine ⟨sum_mem fun a ha ↦ ?_, sum_mem fun a ha ↦ ?_⟩
  · rw [← mul_assoc, ← C_mul_comm, mul_assoc]
    exact C_single_mul_mem_orderGE (key a ha).1
  · rw [mul_assoc]
    exact C_single_mul_mem_orderGE (key a ha).2

/-- `auxR5` in terms of `omegaC` and `twistC`. -/
private theorem auxR5_eq : auxR5 P M hN C = ∑ s ∈ Finset.range (M + 1), omegaC P hN C s -
    ∑ s ∈ Finset.range (M + 1), omegaC P hN C s * twistC hN C (s + P.Nstar) s -
    ∑ s₁ ∈ Finset.range (M + 1), ∑ s₂ ∈ Finset.Ioo ((M : ℤ) - P.Nstar) s₁,
      (omegaC P hN C s₁ * twistC hN C (s₂ + P.Nstar).toNat s₂ -
        twistC hN C (s₂ + P.Nstar).toNat s₂ * omegaC P hN C s₁) := by
  have hC (x y : (WittVector p k)⸨X⸩) (A B : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩) :
      WordSeries.C x * A * (WordSeries.C y * B) = WordSeries.C (x * y) * (A * B) := by
    calc WordSeries.C x * A * (WordSeries.C y * B) = WordSeries.C x * (A * WordSeries.C y) * B := by
          simp only [mul_assoc]
      _ = _ := by rw [← C_mul_comm, map_mul]; simp only [mul_assoc]
  have hC' (x y : (WittVector p k)⸨X⸩)
      (A B : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩) :
      WordSeries.C x * A * (WordSeries.C y * B) - WordSeries.C y * B * (WordSeries.C x * A) =
        WordSeries.C (x * y) * (A * B - B * A) := by
    rw [hC, hC, mul_comm y x, mul_sub]
  have hs (m n e : ℕ) (E : (WittVector p k)⸨X⸩) (h : m + n = e) :
      HahnSeries.single (-(e : ℤ)) (1 : WittVector p k) * E =
        HahnSeries.single (-(m : ℤ)) 1 * E * HahnSeries.single (-(n : ℤ)) 1 := by
    rw [mul_right_comm, HahnSeries.single_mul_single, mul_one, ← h]
    push_cast
    ring_nf
  rw [auxR5]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [omegaC, twistC, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [hC]
    refine congrArg (WordSeries.C · * _) (hs _ _ _ _ ?_)
    rw [AuxData.q, pow_add]
    ring
  · refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [omegaC, twistC, Finset.sum_mul_sum, Finset.sum_mul_sum]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [hC']
    refine congrArg (WordSeries.C · * _) (hs _ _ _ _ ?_)
    rw [AuxData.q, pow_add]
    ring

end Element

/-! ## The equation (4.6) -/

section Commutator

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 : ℕ} (d : MagnusData K p N0) {C : ℕ} {v0 : RamificationIndexDomain} {δ : ℝ}
  {𝔦 : Ideal (magnusAlgebra p N0)} [𝔦.IsTwoSided] (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)
  (hd : d.π = π) (hα : ⇑d.α = traceBasis d.hN)
  (hS2 : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
    p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0))
  (hadm : IsAuxAdmissible P N0 C M (v0 : ℝ) δ)
  (h𝔦B : ∀ a ∈ ramificationIdeal d v0, ∀ j ∈ WordSeries.filtration 1, a * j ∈ 𝔦 ∧ j * a ∈ 𝔦)

local notation "𝓛" =>
  WordSeries (MagnusLetter p N0) (WittVector p (IsLocalRing.ResidueField 𝒪[K]))⸨X⸩
local notation "σ𝓛" => WordSeries.map (laurentFrobenius p (IsLocalRing.ResidueField 𝒪[K]))

/-- Membership of a difference in `auxNegligible` is equality in the quotient. -/
private theorem sub_mem_auxNegligible_iff {g g' : 𝓛} :
    g - g' ∈ auxNegligible π P h𝔦 ↔ QuotientAddGroup.mk' (auxNegligible π P h𝔦) g =
      QuotientAddGroup.mk' (auxNegligible π P h𝔦) g' :=
  QuotientAddGroup.eq_iff_sub_mem.symm

private theorem mk'_iterate (g : 𝓛) (u : ℕ) :
    QuotientAddGroup.mk' (auxNegligible π P h𝔦) ((⇑σ𝓛)^[u] g) =
      QuotientAddGroup.mk' (auxNegligible π P h𝔦) g :=
  ((sub_mem_auxNegligible_iff π P h𝔦).1 (sub_iterate_mem_auxNegligible π P h𝔦 g u)).symm

private theorem mk'_eq_of_auxReduce_eq {g g' : 𝓛} (h : auxReduce π P h𝔦 g = auxReduce π P h𝔦 g') :
    QuotientAddGroup.mk' (auxNegligible π P h𝔦) g =
      QuotientAddGroup.mk' (auxNegligible π P h𝔦) g' :=
  (sub_mem_auxNegligible_iff π P h𝔦).1
    (mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦 (by rw [map_sub, h, sub_self]))

private theorem mk'_eq_zero {g : 𝓛} (h : g ∈ auxNegligible π P h𝔦) :
    QuotientAddGroup.mk' (auxNegligible π P h𝔦) g = 0 :=
  (QuotientAddGroup.eq_zero_iff g).2 h

/-- Ψ ∘ σ_𝓛^j agrees on two series with the same coefficients at the empty word, at the letters
`MagnusLetter.mk` of level at most `C`, at the letter `MagnusLetter.zero`, and at every word of
length at least `2`. -/
private theorem auxReduce_iterate_congr {f g : 𝓛}
    (h1 : WordSeries.coeff 1 f = WordSeries.coeff 1 g)
    (hmk : ∀ (a : PrimeToPNat p) r, (a : ℕ) ≤ C →
      WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) f =
        WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) g)
    (hzero : WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) f =
      WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) g)
    (h2 : ∀ w : FreeMonoid (MagnusLetter p N0), 2 ≤ w.toList.length →
      WordSeries.coeff w f = WordSeries.coeff w g) (j : ℕ) :
    auxReduce π P h𝔦 ((⇑σ𝓛)^[j] f) = auxReduce π P h𝔦 ((⇑σ𝓛)^[j] g) := by
  rw [auxReduce_apply, auxReduce_apply, levelExtend_apply (finite_levelLetters C) h𝔦,
    levelExtend_apply (finite_levelLetters C) h𝔦]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' := WordSeries.mem_levelWords.1
    ((WordSeries.finite_levelWords (finite_levelLetters C) 3).mem_toFinset.1 hw)
  have hc : WordSeries.coeff w f = WordSeries.coeff w g := by
    rcases hl : w.toList with _ | ⟨x, _ | ⟨y, l⟩⟩
    · exact (FreeMonoid.ext hl : w = 1) ▸ h1
    · rw [show w = FreeMonoid.of x from FreeMonoid.ext hl]
      rcases x with ⟨a, r⟩ | ⟨⟨⟩⟩
      · exact hmk a r (hw'.2 (MagnusLetter.mk a r) (by rw [hl]; exact List.mem_singleton_self _))
      · exact hzero
    · exact h2 w (by rw [hl]; simp)
  rw [WordSeries.coeff_map, WordSeries.coeff_map, coeff_iterate_map, coeff_iterate_map, hc]

include hα in
/-- Modulo `𝔦`, the series ω_s and `omegaC` agree after any number of applications of σ_𝓛, when
`d.α` is the trace basis. -/
private theorem auxReduce_iterate_auxOmegaS (s j : ℕ) :
    auxReduce π P h𝔦 ((⇑σ𝓛)^[j] (auxOmegaS P d.α s)) =
      auxReduce π P h𝔦 ((⇑σ𝓛)^[j] (omegaC P d.hN C s)) := by
  refine auxReduce_iterate_congr π P h𝔦 ?_ (fun b r hb ↦ ?_) ?_ (fun w hw ↦ ?_) j
  · rw [coeff_one_auxOmegaS, omegaC,
      coeff_sum_C_mul_auxD_eq_zero _ _ _ _ fun b r h ↦ FreeMonoid.of_ne_one _ h.symm]
  · rw [coeff_auxOmegaS_mk, omegaC, coeff_sum_C_mul_auxD_mk _ _ _ _
      ((PrimeToPNat.finite_setOf_le p C).mem_toFinset.2 hb), congrFun hα r,
      iterate_frobenius_eq_iterate_val d.hN s, mul_comm]
  · rw [coeff_auxOmegaS_zero, omegaC,
      coeff_sum_C_mul_auxD_eq_zero _ _ _ _ of_zero_ne_of_mk]
  · rw [coeff_auxOmegaS_of_two_le P d.α s hw, omegaC,
      coeff_sum_C_mul_auxD_eq_zero _ _ _ _ fun b r h ↦ by rw [h] at hw; simp at hw]

include hα in
/-- Modulo `𝔦`, ẽ₁′ = `auxTwistEL P M d.α d.α₀ - 1` is its term `Z` at the letter
`MagnusLetter.zero` plus the shift `twistC d.hN C (M + P.Nstar) M` of its terms at the letters of
level at most `C`, when `d.α` is the trace basis. -/
private theorem exists_auxReduce_auxTwistEL_sub_one :
    ∃ Z : 𝓛, Z ∈ orderGE 0 ∧ WordSeries.constantCoeff Z = 0 ∧
      auxReduce π P h𝔦 (auxTwistEL P M d.α d.α₀ - 1) =
        auxReduce π P h𝔦 (Z + twistC d.hN C (M + P.Nstar) M) := by
  refine ⟨WordSeries.map HahnSeries.C (WordSeries.C (WittVector.frobenius^[M] d.α₀) *
    WordSeries.X MagnusLetter.zero), map_C_mem_orderGE_zero _, by simp, ?_⟩
  have hq (m : ℕ) : m * P.q * p ^ M = m * p ^ (M + P.Nstar) := by rw [AuxData.q, pow_add]; ring
  have hne (w : FreeMonoid (MagnusLetter p N0)) (hw : w ≠ 1) :
      WordSeries.coeff w (1 : 𝓛) = 0 := by
    rw [WordSeries.coeff_one, ite_eq_right hw]
  refine auxReduce_iterate_congr π P h𝔦 ?_ (fun b r hb ↦ ?_) ?_ (fun w hw ↦ ?_) 0
  · rw [WordSeries.coeff_sub, coeff_one_auxTwistEL, WordSeries.coeff_one, ite_eq_left rfl, sub_self,
      WordSeries.coeff_add, twistC,
      coeff_sum_C_mul_auxD_eq_zero _ _ _ _ fun b r h ↦ FreeMonoid.of_ne_one _ h.symm, add_zero,
      WordSeries.coeff_map, WordSeries.coeff_C_mul, WordSeries.coeff_X,
      ite_eq_right (FreeMonoid.of_ne_one _).symm, mul_zero, map_zero]
  · rw [WordSeries.coeff_sub, coeff_auxTwistEL_mk, hne _ (FreeMonoid.of_ne_one _), sub_zero,
      WordSeries.coeff_add, twistC, coeff_sum_C_mul_auxD_mk _ _ _ _
        ((PrimeToPNat.finite_setOf_le p C).mem_toFinset.2 hb),
      WordSeries.coeff_map, WordSeries.coeff_C_mul, WordSeries.coeff_X,
      ite_eq_right (of_zero_ne_of_mk b r).symm, mul_zero, map_zero, zero_add,
      congrFun hα r, iterate_frobenius_eq_iterate_val d.hN M, hq, mul_comm]
  · rw [WordSeries.coeff_sub, coeff_auxTwistEL_zero, hne _ (FreeMonoid.of_ne_one _), sub_zero,
      WordSeries.coeff_add, twistC,
      coeff_sum_C_mul_auxD_eq_zero _ _ _ _ of_zero_ne_of_mk,
      add_zero, WordSeries.coeff_map, WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_left rfl,
      mul_one]
  · have hw1 : ∀ x, w ≠ FreeMonoid.of x := fun x h ↦ by rw [h] at hw; simp at hw
    rw [WordSeries.coeff_sub, coeff_auxTwistEL_of_two_le P M _ _ hw,
      hne _ fun h ↦ by rw [h] at hw; simp at hw, sub_zero, WordSeries.coeff_add, twistC,
      coeff_sum_C_mul_auxD_eq_zero _ _ _ _ fun b r ↦ hw1 _, add_zero, WordSeries.coeff_map,
      WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right (hw1 _), mul_zero, map_zero]

omit [𝔦.IsTwoSided] in
include h𝔦 h𝔦B in
/-- The products of 𝔦₂ = `auxRamificationIdeal d C M v0` with J + L, for the augmentation ideal J
and the level ideal L = `magnusLevelIdeal C (M + 1) 3`, lie in `𝔦` on both sides: B^(v0) J and J
B^(v0) do by `h𝔦B`, J² J and J J² lie in J³, and L is two-sided. -/
theorem mul_mem_of_mem_auxRamificationIdeal {a b : magnusAlgebra p N0}
    (ha : a ∈ auxRamificationIdeal d C M v0)
    (hb : b ∈ WordSeries.filtration 1 ⊔ magnusLevelIdeal C (M + 1) 3) : a * b ∈ 𝔦 ∧ b * a ∈ 𝔦 := by
  obtain ⟨b₁, hb₁, l, hl, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨a₁, ha₁, a', ha', rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨a₂, ha₂, a₃, ha₃, rfl⟩ := Submodule.mem_sup.1 ha'
  have h3 {u : magnusAlgebra p N0} (hu : u ∈ WordSeries.filtration 3) : u ∈ 𝔦 :=
    h𝔦 (WordSeries.filtration_le_levelIdeal _ _ 3 hu)
  refine ⟨?_, ?_⟩
  · rw [mul_add, add_mul, add_mul]
    exact add_mem (add_mem (h𝔦B _ ha₁ _ hb₁).1 (add_mem
      (h3 (WordSeries.mul_mem_filtration (m := 2) (n := 1) ha₂ hb₁))
      (h𝔦 (Ideal.mul_mem_right _ _ ha₃)))) (h𝔦 (Ideal.mul_mem_left _ _ hl))
  · rw [add_mul, mul_add, mul_add]
    exact add_mem (add_mem (h𝔦B _ ha₁ _ hb₁).2 (add_mem
      (h3 (WordSeries.mul_mem_filtration (m := 1) (n := 2) hb₁ ha₂))
      (h𝔦 (Ideal.mul_mem_left _ _ ha₃)))) (h𝔦 (Ideal.mul_mem_right _ _ hl))

include h𝔦B in
/-- The products of a series congruent to `0` modulo 𝔦₂ = `auxRamificationIdeal d C M v0` with a
series with constant coefficient `0` vanish modulo `𝔦`, on both sides
(`LocalFieldReconstruction.mul_mem_of_mem_auxRamificationIdeal`). -/
theorem levelExtend_mul_eq_zero_of_levelExtend_eq_zero
    {x y : WordSeries (MagnusLetter p N0) (auxCoeff π P M)}
    (hx : levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0) x = 0)
    (hy : WordSeries.constantCoeff y = 0) :
    levelExtend (finite_levelLetters C) h𝔦 (x * y) = 0 ∧
      levelExtend (finite_levelLetters C) h𝔦 (y * x) = 0 := by
  have hprod {a b : magnusAlgebra p N0} (ha : a ∈ auxRamificationIdeal d C M v0)
      (hb : b ∈ WordSeries.filtration 1 ⊔ magnusLevelIdeal C (M + 1) 3) :=
    mul_mem_of_mem_auxRamificationIdeal d h𝔦 h𝔦B ha hb
  have h𝔧 : WordSeries.levelIdeal (levelLetters (N0 := N0) C)
      (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤
      WordSeries.filtration 1 ⊔ magnusLevelIdeal C (M + 1) 3 := le_sup_right
  have hy' := mem_levelKer_of_constantCoeff_eq_zero (finite_levelLetters C) h𝔧 le_sup_left hy
  have hx' := mem_levelKer.2 hx
  exact ⟨mem_levelKer.1 (mul_mem_levelKer (finite_levelLetters C) h𝔦
      (levelIdeal_le_auxRamificationIdeal d C M v0) h𝔧 (fun a ha b hb ↦ (hprod ha hb).1) hx' hy'),
    mem_levelKer.1 (mul_mem_levelKer (finite_levelLetters C) h𝔦 h𝔧
      (levelIdeal_le_auxRamificationIdeal d C M v0) (fun b hb a ha ↦ (hprod ha hb).2) hy' hx')⟩

include hα hS2 h𝔦B in
/-- The terms β_s of the split (4.4), after `j` applications of σ_𝓛, vanish modulo `𝔦` when
multiplied on either side by a series with constant coefficient `0`. -/
private theorem auxReduce_iterate_auxOmegaPart_compl_mul (s j : ℕ) {y : 𝓛}
    (hy : WordSeries.constantCoeff y = 0) :
    auxReduce π P h𝔦 ((⇑σ𝓛)^[j] (auxOmegaPart P d.α (auxGammaSet C (v0 : ℝ))ᶜ s) * y) = 0 ∧
      auxReduce π P h𝔦 (y * (⇑σ𝓛)^[j] (auxOmegaPart P d.α (auxGammaSet C (v0 : ℝ))ᶜ s)) = 0 := by
  have hy' : WordSeries.constantCoeff (WordSeries.map (auxLaurent π P M) y) = 0 := by
    rw [WordSeries.constantCoeff_map, hy, map_zero]
  rw [auxReduce_apply, auxReduce_apply, map_mul (WordSeries.map (auxLaurent π P M)),
    map_mul (WordSeries.map (auxLaurent π P M))]
  exact levelExtend_mul_eq_zero_of_levelExtend_eq_zero π P d h𝔦 h𝔦B
    (levelExtend_map_auxLaurent_iterate_auxOmegaPart_compl_eq_zero π P d hα hS2 s j) hy'

include hα hS2 hadm h𝔦B in
/-- ω̃ y vanishes modulo `auxNegligible` for every series `y` of `orderGE 0` with constant
coefficient `0`: by (4.4), ω̃ = Σ_s σ_𝓛^(M−s) (γ_s + β_s); the products σ_𝓛^(M−s) γ_s y lie in
`orderGE 1`, and the products σ_𝓛^(M−s) β_s y vanish modulo `𝔦`. -/
private theorem auxOmega_mul_mem_auxNegligible {y : 𝓛} (hy : WordSeries.constantCoeff y = 0)
    (hy' : y ∈ orderGE 0) :
    auxOmega P M d.α d.α₀ * y ∈ auxNegligible π P h𝔦 := by
  rw [auxOmega_eq_sum, Finset.sum_mul]
  refine sum_mem fun s _ ↦ ?_
  rw [auxOmegaS_eq_add P d.α (auxGammaSet C (v0 : ℝ)) s, iterate_map_add, add_mul]
  refine add_mem (orderGE_one_le_auxNegligible π P h𝔦 (mul_mem_orderGE (m := 1) (n := 0)
    (orderGE_antitone ?_ (iterate_map_laurentFrobenius_mem_orderGE
      (auxOmegaPart_auxGammaSet_mem_orderGE P M d.α hadm s) (M - s))) hy'))
    (mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦
      (auxReduce_iterate_auxOmegaPart_compl_mul π P d h𝔦 hα hS2 h𝔦B s (M - s) hy).1)
  exact Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (Nat.succ_pos _)

include hd in
/-- Step 1 of (4.6), the identity (4.3) modulo `𝔦`: for every `c` with constant coefficient `1`,
with x the image of X^c = `auxX π P M d c`, ω̄ = Ψ ω̃ and ē = Ψ ẽ₁′, x − σx = ω̄ + ω̄ σx − (σx ē − ē
σx) − ω̄ ē ([Abrashkin 2010, §4.4][Abrashkin2010]). -/
theorem auxX_sub_frobenius_eq (hNN : N0 ∣ P.Nstar) {c : magnusAlgebra p N0}
    (hc : WordSeries.constantCoeff c = 1) :
    levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c) -
        lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) =
      auxReduce π P h𝔦 (auxOmega P M d.α d.α₀) +
        auxReduce π P h𝔦 (auxOmega P M d.α d.α₀) *
          lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) -
        (lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c)) *
            auxReduce π P h𝔦 (auxTwistEL P M d.α d.α₀ - 1) -
          auxReduce π P h𝔦 (auxTwistEL P M d.α d.α₀ - 1) *
            lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxX π P M d c))) -
        auxReduce π P h𝔦 (auxOmega P M d.α d.α₀) *
          auxReduce π P h𝔦 (auxTwistEL P M d.α d.α₀ - 1) := by
  have hL := congrArg (levelExtend (finite_levelLetters C) h𝔦) (auxX_equation π P d (M := M) c)
  rw [map_mul, map_mul, map_add, map_add, map_one,
    ← levelExtend_map (finite_levelLetters C) h𝔦 (auxFrob π P M)] at hL
  have hX := constantCoeff_auxX π P d (M := M) hc
  have hcc {y : WordSeries (MagnusLetter p N0) (auxCoeff π P M)}
      (hy : WordSeries.constantCoeff y = 0) :
      levelExtend (finite_levelLetters C) h𝔦 y ∈ (WordSeries.filtration 1).toAddSubgroup.map
        (levelExtend (finite_levelLetters C) h𝔦).toAddMonoidHom :=
    ⟨y, WordSeries.mem_filtration_one_iff.2 hy, rfl⟩
  have hω : levelExtend (finite_levelLetters C) h𝔦 (auxFrobE π P M d) -
      levelExtend (finite_levelLetters C) h𝔦 (auxTwistE π P M d) =
        auxReduce π P h𝔦 (auxOmega P M d.α d.α₀) := by
    rw [auxReduce_apply, map_auxLaurent_auxOmega π P d hd hNN, map_sub]
  have he : levelExtend (finite_levelLetters C) h𝔦 (auxTwistE π P M d) - 1 =
      auxReduce π P h𝔦 (auxTwistEL P M d.α d.α₀ - 1) := by
    rw [auxReduce_apply, map_sub, map_one, map_auxLaurent_auxTwistEL π P d hd hNN, map_sub,
      map_one]
  rw [sub_eq_of_mul_one_add_eq_of_mul_mul_eq_zero hL ?_ (hcc hX) ?_ ?_ ?_, hω, he]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨z, hz, rfl⟩
    change levelExtend (finite_levelLetters C) h𝔦 a * levelExtend (finite_levelLetters C) h𝔦 b *
      levelExtend (finite_levelLetters C) h𝔦 z = 0
    rw [← map_mul, ← map_mul]
    exact mem_levelKer.1 (pow_three_mem_levelKer (finite_levelLetters C) h𝔦
      (WordSeries.mem_filtration_one_iff.1 ha) (WordSeries.mem_filtration_one_iff.1 hb)
      (WordSeries.mem_filtration_one_iff.1 hz))
  · rw [levelExtend_map (finite_levelLetters C) h𝔦]
    exact hcc (by rw [WordSeries.constantCoeff_map, hX, map_zero])
  · rw [← map_sub]
    exact hcc (by rw [map_sub, constantCoeff_auxFrobE, constantCoeff_auxTwistE, sub_self])
  · rw [← map_one (levelExtend (finite_levelLetters C) h𝔦), ← map_sub]
    exact hcc (by rw [map_sub, constantCoeff_auxTwistE, map_one, sub_self])

include hd hα hS2 hadm h𝔦B in
/-- Step 2 of (4.6): in step 1 for x the image of X^c = `auxXc π P M d C v0`, σx may be replaced by
Ψ(σ_𝓛 w), for w = `auxW P M d.α C v0`, since their difference lies in the image of 𝔦₂ =
`auxRamificationIdeal d C M v0`, whose products with ω̄ and ē vanish modulo `𝔦`
([Abrashkin 2010, §4.6][Abrashkin2010]). -/
theorem auxXc_sub_frobenius_eq_auxReduce :
    levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0) -
        lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0)) =
      auxReduce π P h𝔦 (auxOmega P M d.α d.α₀ +
        auxOmega P M d.α d.α₀ * σ𝓛 (auxW P M d.α C v0) -
        (σ𝓛 (auxW P M d.α C v0) * (auxTwistEL P M d.α d.α₀ - 1) -
          (auxTwistEL P M d.α d.α₀ - 1) * σ𝓛 (auxW P M d.α C v0)) -
        auxOmega P M d.α d.α₀ * (auxTwistEL P M d.α d.α₀ - 1)) := by
  have hy : levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
      (WordSeries.map (auxFrob π P M) (auxXc π P M d C v0 -
        WordSeries.map (auxLaurent π P M) (auxW P M d.α C v0))) = 0 := by
    rw [← levelExtend_map, levelExtend_auxXc_sub_eq_zero π P d hd hα hS2 hadm, map_zero]
  have hω0 : WordSeries.constantCoeff
      (WordSeries.map (auxLaurent π P M) (auxOmega P M d.α d.α₀)) = 0 := by
    rw [WordSeries.constantCoeff_map, WordSeries.constantCoeff_apply, coeff_one_auxOmega, map_zero]
  have he0 : WordSeries.constantCoeff
      (WordSeries.map (auxLaurent π P M) (auxTwistEL P M d.α d.α₀ - 1)) = 0 := by
    rw [WordSeries.constantCoeff_map, map_sub, map_one, WordSeries.constantCoeff_apply,
      coeff_one_auxTwistEL, sub_self, map_zero]
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η, lTensorHom (auxFrob π P M)
      (levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0)) =
        auxReduce π P h𝔦 (σ𝓛 (auxW P M d.α C v0)) + η ∧
      auxReduce π P h𝔦 (auxOmega P M d.α d.α₀) * η = 0 ∧
      η * auxReduce π P h𝔦 (auxTwistEL P M d.α d.α₀ - 1) = 0 ∧
      auxReduce π P h𝔦 (auxTwistEL P M d.α d.α₀ - 1) * η = 0 := by
    refine ⟨levelExtend (finite_levelLetters C) h𝔦 (WordSeries.map (auxFrob π P M)
      (auxXc π P M d C v0 - WordSeries.map (auxLaurent π P M) (auxW P M d.α C v0))), ?_, ?_, ?_, ?_⟩
    · rw [auxReduce_apply, map_auxLaurent_map_laurentFrobenius, ← map_add, ← map_add,
        add_sub_cancel, levelExtend_map (finite_levelLetters C) h𝔦]
    · rw [auxReduce_apply, ← map_mul]
      exact (levelExtend_mul_eq_zero_of_levelExtend_eq_zero π P d h𝔦 h𝔦B hy hω0).2
    · rw [auxReduce_apply, ← map_mul]
      exact (levelExtend_mul_eq_zero_of_levelExtend_eq_zero π P d h𝔦 h𝔦B hy he0).1
    · rw [auxReduce_apply, ← map_mul]
      exact (levelExtend_mul_eq_zero_of_levelExtend_eq_zero π P d h𝔦 h𝔦B hy he0).2
  rw [auxX_sub_frobenius_eq π P d h𝔦 hd hadm.dvd_Nstar (constantCoeff_auxC π P d), hη, mul_add,
    add_mul, mul_add, h1, h2, h3]
  simp only [map_add, map_sub, map_mul, add_zero]

include hα hS2 hadm h𝔦B in
/-- Step 3 of (4.6): ω̃ σ_𝓛 w is negligible, for w = `auxW P M d.α C v0`. Unlike the paper, this
needs no c = 0, and the argument is two-sided ([Abrashkin 2010, §4.6][Abrashkin2010]). -/
theorem omega_mul_equiv_zero :
    auxOmega P M d.α d.α₀ * σ𝓛 (auxW P M d.α C v0) ∈ auxNegligible π P h𝔦 := by
  have hy : WordSeries.constantCoeff (σ𝓛 (auxW P M d.α C v0)) = 0 := by
    rw [WordSeries.constantCoeff_map, constantCoeff_auxW, map_zero]
  exact auxOmega_mul_mem_auxNegligible π P d h𝔦 hα hS2 hadm h𝔦B hy (orderGE_antitone
    (Nat.zero_le _) (iterate_map_laurentFrobenius_mem_orderGE (auxW_mem_orderGE P M d.α hadm) 1))

include hα in
/-- Step 5 of (4.6), for ω̃: ω̃ = Σ_s σ_𝓛^(M−s) ω_s ≈ Σ_s ω_s, and ω_s ≈ `omegaC`. -/
private theorem auxOmega_sub_sum_mem :
    auxOmega P M d.α d.α₀ - ∑ s ∈ Finset.range (M + 1), omegaC P d.hN C s ∈
      auxNegligible π P h𝔦 := by
  rw [sub_mem_auxNegligible_iff, auxOmega_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mk'_iterate]
  exact mk'_eq_of_auxReduce_eq π P h𝔦 (auxReduce_iterate_auxOmegaS π P d h𝔦 hα s 0)

include hα hS2 hadm h𝔦B in
/-- Steps 5 and 6 of (4.6), for ω̃ ẽ₁′: its term at `MagnusLetter.zero` is negligible. -/
private theorem auxOmega_mul_sub_sum_mem :
    auxOmega P M d.α d.α₀ * (auxTwistEL P M d.α d.α₀ - 1) -
      ∑ s ∈ Finset.range (M + 1), omegaC P d.hN C s * twistC d.hN C (s + P.Nstar) s ∈
      auxNegligible π P h𝔦 := by
  obtain ⟨Z, hZo, hZc, hΨe⟩ := exists_auxReduce_auxTwistEL_sub_one π P d h𝔦 hα
  have hΨ : auxReduce π P h𝔦 (auxOmega P M d.α d.α₀ * (auxTwistEL P M d.α d.α₀ - 1)) =
      auxReduce π P h𝔦 (auxOmega P M d.α d.α₀ * Z +
        auxOmega P M d.α d.α₀ * twistC d.hN C (M + P.Nstar) M) := by
    rw [map_mul, hΨe, ← map_mul, mul_add]
  rw [sub_mem_auxNegligible_iff, mk'_eq_of_auxReduce_eq π P h𝔦 hΨ, map_add,
    mk'_eq_zero π P h𝔦 (auxOmega_mul_mem_auxNegligible π P d h𝔦 hα hS2 hadm h𝔦B hZc hZo),
    zero_add, auxOmega_eq_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsM : s ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  rw [← mk'_iterate π P h𝔦 (omegaC P d.hN C s * twistC d.hN C (s + P.Nstar) s) (M - s),
    iterate_map_mul, iterate_map_laurentFrobenius_twistC, ← Nat.cast_add, Nat.add_sub_of_le hsM,
    show s + P.Nstar + (M - s) = M + P.Nstar by omega]
  exact mk'_eq_of_auxReduce_eq π P h𝔦 (by
    rw [map_mul, map_mul, auxReduce_iterate_auxOmegaS π P d h𝔦 hα s (M - s)])

include hα hS2 hadm h𝔦B in
/-- Step 4 of (4.6): the commutator of σ_𝓛 w and ẽ₁′. Its terms σ_𝓛^(u+1) γ_s, for M − s ≤ u < N* −
1, shifted back by s₂ = M − 1 − u, give M − N* < s₂ < s₁; the remainder of σ_𝓛 w and the letter
`MagnusLetter.zero` of ẽ₁′ give negligible terms. -/
private theorem commutator_sub_sum_mem :
    (σ𝓛 (auxW P M d.α C v0) * (auxTwistEL P M d.α d.α₀ - 1) -
        (auxTwistEL P M d.α d.α₀ - 1) * σ𝓛 (auxW P M d.α C v0)) -
      ∑ s₁ ∈ Finset.range (M + 1), ∑ s₂ ∈ Finset.Ioo ((M : ℤ) - P.Nstar) s₁,
        (omegaC P d.hN C s₁ * twistC d.hN C (s₂ + P.Nstar).toNat s₂ -
          twistC d.hN C (s₂ + P.Nstar).toNat s₂ * omegaC P d.hN C s₁) ∈
      auxNegligible π P h𝔦 := by
  obtain ⟨Z, hZo, hZc, hΨe⟩ := exists_auxReduce_auxTwistEL_sub_one π P d h𝔦 hα
  have hp := (Fact.out : p.Prime).pos
  have hσw : σ𝓛 (auxW P M d.α C v0) ∈ orderGE 1 :=
    orderGE_antitone (Nat.mul_pos (pow_pos hp 1) (Nat.succ_pos _))
      (iterate_map_laurentFrobenius_mem_orderGE (auxW_mem_orderGE P M d.α hadm) 1)
  obtain ⟨rem, hrem, hσw'⟩ : ∃ rem ∈ orderGE ((C * p ^ M + 1) * P.q), σ𝓛 (auxW P M d.α C v0) =
      ∑ s ∈ Finset.range (M + 1), ∑ u ∈ Finset.Ico (M - s) (P.Nstar - 1),
        (⇑σ𝓛)^[u + 1] (auxOmegaPart P d.α (auxGammaSet C (v0 : ℝ)) s) + rem :=
    ⟨_, map_laurentFrobenius_auxW_sub_sum_mem_orderGE P M d.α hadm, (add_sub_cancel _ _).symm⟩
  have hrem' : rem ∈ orderGE (C * p ^ (M + P.Nstar) + 1) := orderGE_antitone (by
    rw [AuxData.q, pow_add, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ hp) _) hrem
  have hΨ : auxReduce π P h𝔦 (σ𝓛 (auxW P M d.α C v0) * (auxTwistEL P M d.α d.α₀ - 1) -
      (auxTwistEL P M d.α d.α₀ - 1) * σ𝓛 (auxW P M d.α C v0)) =
      auxReduce π P h𝔦 ((σ𝓛 (auxW P M d.α C v0) * Z - Z * σ𝓛 (auxW P M d.α C v0)) +
        (σ𝓛 (auxW P M d.α C v0) * twistC d.hN C (M + P.Nstar) M -
          twistC d.hN C (M + P.Nstar) M * σ𝓛 (auxW P M d.α C v0))) := by
    rw [map_sub, map_mul, map_mul, hΨe, ← map_mul, ← map_mul, ← map_sub, mul_add, add_mul,
      add_sub_add_comm]
  have hrE := twistC_mul_mem_orderGE d.hN C (M : ZMod N0) hrem'
  have hwZ := mul_mem_orderGE hσw hZo
  have hZw := mul_mem_orderGE hZo hσw
  rw [add_zero] at hwZ
  rw [zero_add] at hZw
  rw [sub_mem_auxNegligible_iff, mk'_eq_of_auxReduce_eq π P h𝔦 hΨ, map_add,
    mk'_eq_zero π P h𝔦 (orderGE_one_le_auxNegligible π P h𝔦 (sub_mem hwZ hZw)), zero_add, hσw',
    add_mul, mul_add, add_sub_add_comm, map_add, mk'_eq_zero π P h𝔦
      (orderGE_one_le_auxNegligible π P h𝔦 (sub_mem hrE.1 hrE.2)), add_zero, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsM : s ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum, map_sum]
  refine Finset.sum_nbij' (fun u ↦ (M : ℤ) - 1 - u) (fun s₂ ↦ ((M : ℤ) - 1 - s₂).toNat)
    (fun u hu ↦ ?_) (fun s₂ hs₂ ↦ ?_) (fun u hu ↦ ?_) (fun s₂ hs₂ ↦ ?_) (fun u hu ↦ ?_)
  · rw [Finset.mem_Ico] at hu
    rw [Finset.mem_Ioo]
    omega
  · rw [Finset.mem_Ioo] at hs₂
    rw [Finset.mem_Ico]
    omega
  · omega
  · rw [Finset.mem_Ioo] at hs₂
    omega
  have hu' := Finset.mem_Ico.1 hu
  have hE : (⇑σ𝓛)^[u + 1] (twistC d.hN C ((M : ℤ) - 1 - u + P.Nstar).toNat
      (((M : ℤ) - 1 - u : ℤ) : ZMod N0)) = twistC d.hN C (M + P.Nstar) M := by
    rw [iterate_map_laurentFrobenius_twistC]
    congr 1
    · omega
    · push_cast
      ring
  have hβ := auxReduce_iterate_auxOmegaPart_compl_mul π P d h𝔦 hα hS2 h𝔦B s (u + 1)
    (constantCoeff_twistC d.hN C (M + P.Nstar) (M : ZMod N0))
  refine (mk'_eq_of_auxReduce_eq π P h𝔦 ?_).trans (mk'_iterate π P h𝔦 _ (u + 1))
  rw [iterate_map_sub, iterate_map_mul, iterate_map_mul, hE,
    eq_sub_of_add_eq (auxOmegaS_eq_add P d.α (auxGammaSet C (v0 : ℝ)) s).symm, iterate_map_sub,
    sub_mul, mul_sub, map_sub, map_sub, map_sub, map_sub, hβ.1, hβ.2, sub_zero, sub_zero, map_mul,
    map_mul, map_mul, map_mul, auxReduce_iterate_auxOmegaS π P d h𝔦 hα s (u + 1)]

include hd hα hS2 hadm h𝔦B in
/-- The equation (4.6): with x the image of X^c = `auxXc π P M d C v0` modulo `𝔦`, x − σx −
Ψ(`auxR5 P M d.hN C`) is a coboundary. Unlike the paper, this needs no c = 0 for ω̃ σ_𝓛 w. The terms
with a factor D_{0n} are negligible, so R has none ([Abrashkin 2010, §4.6][Abrashkin2010]). -/
theorem auxXc_sub_frobenius_equiv_auxR5 :
    levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0) -
        lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0)) -
      auxReduce π P h𝔦 (auxR5 P M d.hN C) ∈ auxCobound π P h𝔦 := by
  rw [auxXc_sub_frobenius_eq_auxReduce π P d h𝔦 hd hα hS2 hadm h𝔦B, ← map_sub]
  refine (mem_auxNegligible π P h𝔦).1 ?_
  convert sub_mem (sub_mem (add_mem (auxOmega_sub_sum_mem π P d h𝔦 hα)
    (omega_mul_equiv_zero π P d h𝔦 hα hS2 hadm h𝔦B))
    (commutator_sub_sum_mem π P d h𝔦 hα hS2 hadm h𝔦B))
    (auxOmega_mul_sub_sum_mem π P d h𝔦 hα hS2 hadm h𝔦B) using 1
  rw [auxR5_eq]
  abel

end Commutator

end LocalFieldReconstruction
