module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Expansion

/-!
# The constant of X and the choice of X^c

Let `K` be a nonarchimedean local field of characteristic `p` with uniformizer `π`, let `P` be the
parameters of the auxiliary field, and let `d` be Magnus data of `K` with uniformizer `π` whose
basis `d.α` is the trace basis. This file carries out the step of Abrashkin's study of the element X
= `auxX π P M d 1` that relates it to the Laurent model ([Abrashkin 2010, §4.5][Abrashkin2010]).

In the Laurent model 𝓛, with Frobenius σ_𝓛 = `WordSeries.map (laurentFrobenius p k)`, the equation w
− σ_𝓛 w = Σ_s σ_𝓛^(M−s) γ_s has a solution w = `auxW P M α C v0`, where γ_s are the terms of the
split (4.4) of ω_s at the letters `MagnusLetter.mk a r` with `a ≤ C` and p^s a < v0, and σ_𝓛 w is
congruent to the truncated sum (4.5) modulo series of high order. Modulo the ideal 𝔦₂ =
`auxRamificationIdeal d C M v0`, the sum of the ramification ideal `ramificationIdeal d v0`, the
square `TauCeti.WordSeries.filtration 2` of the augmentation ideal and the level ideal
`magnusLevelIdeal C (M + 1) 3`, and under the hypothesis S2 at v0 recalled in the implementation
notes, the difference X − Λ₁ w, for Λ₁ = `WordSeries.map (auxLaurent π P M)`, is fixed by the
Frobenius of O′, so it is the image of a series `a` over `ℤ_[p]` with constant coefficient `0`. The
paper omits this constant. Replacing X by X^c = `auxX π P M d c` for c = 1 − a kills it: X^c is
congruent to Λ₁ w modulo 𝔦₂, and the lift α̃ of the paper is not changed.

## Main definitions

* `LocalFieldReconstruction.orderGE n`: the series of 𝓛 whose coefficients are power series
  divisible by `PowerSeries.X ^ n`.
* `LocalFieldReconstruction.artinSchreierSolution γ`: the solution w of w − σ_𝓛 w = γ.
* `LocalFieldReconstruction.auxGammaSet C v0`, `LocalFieldReconstruction.auxW P M α C v0`: the pairs
  `(a, s)` of the terms γ_s, and the solution w.
* `LocalFieldReconstruction.auxRamificationIdeal d C M v0`: the ideal 𝔦₂.
* `LocalFieldReconstruction.auxC π P M d C v0`, `LocalFieldReconstruction.auxXc π P M d C v0`: the
  series c = 1 − a and the element X^c.

## Main statements

* `LocalFieldReconstruction.artinSchreierSolution_sub_map_laurentFrobenius`,
  `LocalFieldReconstruction.artinSchreierSolution_eq_sum_add`,
  `LocalFieldReconstruction.artinSchreierSolution_mem_orderGE`: the solution of w − σ_𝓛 w = γ.
* `LocalFieldReconstruction.auxW_sub_map_laurentFrobenius`,
  `LocalFieldReconstruction.constantCoeff_auxW`,
  `LocalFieldReconstruction.map_laurentFrobenius_auxW_sub_sum_mem_orderGE`: the solution w and the
  truncation (4.5) of σ_𝓛 w.
* `LocalFieldReconstruction.levelExtend_map_auxLaurent_iterate_auxOmegaPart_compl_eq_zero`: the
  terms β_s of the split (4.4) vanish modulo 𝔦₂.
* `LocalFieldReconstruction.levelExtend_auxX_one_sub_map_auxFrob_sub_eq_zero`: X − σX is congruent
  modulo 𝔦₂ to the image under Λ₁ of Σ_s σ_𝓛^(M−s) γ_s.
* `LocalFieldReconstruction.exists_levelExtend_auxX_one_sub_eq`: X − Λ₁ w is congruent modulo 𝔦₂ to
  the image of a series over `ℤ_[p]` with constant coefficient `0`.
* `LocalFieldReconstruction.levelExtend_auxXc_sub_eq_zero`: X^c is congruent to Λ₁ w modulo 𝔦₂.

## Implementation notes

* The orders are carried by the family `LocalFieldReconstruction.orderGE n` rather than by the one
  subgroup of series of positive order, which is `orderGE 1`: the solution w and the remainder of
  (4.5) need the bounds C p^M + 1 and (C p^M + 1) q.
* The terms γ_s are those at the letters `MagnusLetter.mk a r` with `a ≤ C` and p^s a < v0
  (`LocalFieldReconstruction.auxGammaSet`): for `a > C` the order of the coefficient can be
  negative. The letters with `a > C` have level above `C` and vanish modulo 𝔦₂, so they are put with
  the terms β_s; the paper works at level `C` throughout.
* The truncation (4.5) is stated for σ_𝓛 w, over `u ∈ Finset.Ico (M - s) (P.Nstar - 1)`, with a
  remainder of order at least (C p^M + 1) q; the form for w itself is not needed.
* The vanishing of the β_s takes as a hypothesis S2 at v0: `p ^ s • D d.hN a n` lies in the
  extension of scalars `extendIdeal d.hN (auxRamificationIdeal d C M v0)` of 𝔦₂ whenever v0 ≤ p^s a,
  for every `n`.
* The Witt–Artin–Schreier sequence is applied to
  `(magnusAlgebra p N0 ⧸ auxRamificationIdeal d C M v0) ⊗[ℤ] auxCoeff π P M`, through
  `LocalFieldReconstruction.exists_eq_tmul_of_lTensorHom_eq` and
  `LocalFieldReconstruction.auxCoeff_lTensor_fixed`. The quotient by 𝔦₂ need not be free over the
  integers modulo `p ^ (M + 1)`, and those statements do not ask it to be; no explicit module J ⧸
  (B^(v0) + J²) is built.
* The constant coefficient of `a` is normalized with the augmentation
  `LocalFieldReconstruction.dualApply`, induced by the constant coefficient, which is defined on the
  quotient by 𝔦₂.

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

/-! ## Iterates and multiples -/

section Iterate

/-- The coefficients of the iterates of a coefficientwise map. -/
private theorem coeff_iterate_map {ι R : Type*} [Semiring R] (φ : R →+* R) (n : ℕ)
    (w : FreeMonoid ι) (f : WordSeries ι R) :
    WordSeries.coeff w ((⇑(WordSeries.map φ))^[n] f) = (⇑φ)^[n] (WordSeries.coeff w f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', WordSeries.coeff_map, ih]

/-- The coefficients of a natural multiple. -/
private theorem coeff_nsmul {ι R : Type*} [CommRing R] (n : ℕ) (f : WordSeries ι R)
    (w : FreeMonoid ι) : WordSeries.coeff w (n • f) = n • WordSeries.coeff w f := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, WordSeries.coeff_add, ih, succ_nsmul]

/-- The iterates of an additive endomorphism commute with finite sums. -/
private theorem iterate_map_sum {A F κ : Type*} [AddCommMonoid A] [FunLike F A A]
    [AddMonoidHomClass F A A] (σ : F) (n : ℕ) (s : Finset κ) (f : κ → A) :
    (⇑σ)^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, (⇑σ)^[n] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, iterate_map_add, ih]

variable {A F : Type*} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (σ : F)

/-- If `w - σ w = γ`, then `w` is the sum of the `(⇑σ)^[u] γ` for `u < N` plus `(⇑σ)^[N] w`. -/
private theorem eq_sum_add_iterate {w γ : A} (h : w - σ w = γ) (N : ℕ) :
    w = ∑ u ∈ Finset.range N, (⇑σ)^[u] γ + (⇑σ)^[N] w := by
  induction N with
  | zero => simp
  | succ N ih =>
    conv_lhs => rw [ih]
    rw [Finset.sum_range_succ, add_assoc]
    congr 1
    rw [← h, iterate_map_sub, Function.iterate_succ_apply, sub_add_cancel]

/-- The truncation of `σ w` for a solution `w` of w − σ w = Σ_s σ^(M−s) γ_s: it differs from the sum
of the `(⇑σ)^[u + 1] (γ s)` over `u ∈ Finset.Ico (M - s) N` by `(⇑σ)^[N + 1] w` and by the terms
with `N ≤ u` and `u < M - s + N`. -/
private theorem map_sub_sum_eq (γ : ℕ → A) (M N : ℕ) {w : A}
    (h : w - σ w = ∑ s ∈ Finset.range (M + 1), (⇑σ)^[M - s] (γ s)) :
    σ w - ∑ s ∈ Finset.range (M + 1), ∑ u ∈ Finset.Ico (M - s) N, (⇑σ)^[u + 1] (γ s) =
      (⇑σ)^[N + 1] w + ∑ s ∈ Finset.range (M + 1),
        ∑ u ∈ Finset.Ico (M - s) (M - s + N) \ Finset.Ico (M - s) N, (⇑σ)^[u + 1] (γ s) := by
  have h2 (u : ℕ) : (⇑σ)^[u + 1] (∑ s ∈ Finset.range (M + 1), (⇑σ)^[M - s] (γ s)) =
      ∑ s ∈ Finset.range (M + 1), (⇑σ)^[M - s + u + 1] (γ s) := by
    rw [iterate_map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Function.iterate_add_apply, show u + 1 + (M - s) = M - s + u + 1 by omega]
  have h3 (s : ℕ) : ∑ u ∈ Finset.Ico (M - s) (M - s + N), (⇑σ)^[u + 1] (γ s) =
      ∑ u ∈ Finset.range N, (⇑σ)^[M - s + u + 1] (γ s) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hσw : σ w = ∑ s ∈ Finset.range (M + 1),
      ∑ u ∈ Finset.Ico (M - s) (M - s + N), (⇑σ)^[u + 1] (γ s) + (⇑σ)^[N + 1] w := by
    have h1 := eq_sum_add_iterate σ h (N + 1)
    rw [Finset.sum_range_succ', Function.iterate_zero_apply] at h1
    rw [Finset.sum_congr rfl fun s _ ↦ h3 s, Finset.sum_comm,
      ← Finset.sum_congr rfl fun u _ ↦ h2 u]
    calc σ w = w - (w - σ w) := (sub_sub_cancel _ _).symm
      _ = _ := by
        rw [h]
        conv_lhs => rw [h1]
        abel
  rw [hσw, Finset.sum_congr rfl fun s _ ↦ (Finset.sum_sdiff (f := fun u ↦ (⇑σ)^[u + 1] (γ s))
    (Finset.Ico_subset_Ico_right (Nat.le_add_left N (M - s)))).symm, Finset.sum_add_distrib]
  abel

end Iterate

/-! ## The order of the coefficients in the Laurent model -/

section Order

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] {ι : Type*}

/-- The word series over the Laurent series `(WittVector p k)⸨X⸩` all of whose coefficients are
power series divisible by `PowerSeries.X ^ n`. For `n = 1` these are the series of the Laurent model
whose coefficients have positive order. -/
def orderGE (n : ℕ) : AddSubgroup (WordSeries ι (WittVector p k)⸨X⸩) where
  carrier := {f | ∀ w, ∃ g : PowerSeries (WittVector p k),
    WordSeries.coeff w f = HahnSeries.ofPowerSeries ℤ _ (PowerSeries.X ^ n * g)}
  zero_mem' w := ⟨0, by rw [WordSeries.coeff_zero, mul_zero, map_zero]⟩
  add_mem' {f g} hf hg w := by
    obtain ⟨a, ha⟩ := hf w
    obtain ⟨b, hb⟩ := hg w
    exact ⟨a + b, by rw [WordSeries.coeff_add, ha, hb, mul_add, map_add]⟩
  neg_mem' {f} hf w := by
    obtain ⟨a, ha⟩ := hf w
    exact ⟨-a, by rw [WordSeries.coeff_neg, ha, mul_neg, map_neg]⟩

/-- A series lies in `orderGE n` if and only if each of its coefficients is the image of a power
series divisible by `PowerSeries.X ^ n`. -/
theorem mem_orderGE {n : ℕ} {f : WordSeries ι (WittVector p k)⸨X⸩} :
    f ∈ orderGE n ↔ ∀ w, ∃ g : PowerSeries (WittVector p k),
      WordSeries.coeff w f = HahnSeries.ofPowerSeries ℤ _ (PowerSeries.X ^ n * g) :=
  Iff.rfl

/-- The subgroups `orderGE n` decrease with `n`. -/
theorem orderGE_antitone :
    Antitone (orderGE : ℕ → AddSubgroup (WordSeries ι (WittVector p k)⸨X⸩)) := by
  intro m n h f hf
  refine mem_orderGE.2 fun w ↦ ?_
  obtain ⟨g, hg⟩ := mem_orderGE.1 hf w
  exact ⟨PowerSeries.X ^ (n - m) * g, by rw [hg, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]⟩

/-- The part of positive order of a Laurent series, as a power series. -/
def posPart (f : (WittVector p k)⸨X⸩) : PowerSeries (WittVector p k) :=
  PowerSeries.X * PowerSeries.mk fun i ↦ f.coeff ((i + 1 : ℕ) : ℤ)

/-- The part of positive order of a power series. -/
private theorem posPart_ofPowerSeries (h : PowerSeries (WittVector p k)) :
    posPart (HahnSeries.ofPowerSeries ℤ _ h) =
      h - PowerSeries.C (PowerSeries.constantCoeff h) := by
  ext i
  rcases i with _ | i
  · simp [posPart]
  · rw [posPart, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      HahnSeries.ofPowerSeries_apply_coeff, map_sub, PowerSeries.coeff_C,
      ite_eq_right i.succ_ne_zero, sub_zero]

/-- A power series divisible by `PowerSeries.X ^ n`, for `n ≠ 0`, is its own part of positive
order. -/
private theorem posPart_ofPowerSeries_X_pow_mul {n : ℕ} (hn : n ≠ 0)
    (g : PowerSeries (WittVector p k)) :
    posPart (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.X ^ n * g)) = PowerSeries.X ^ n * g := by
  rw [posPart_ofPowerSeries, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hn,
    zero_mul, map_zero, sub_zero]

/-- The part of positive order of `0` is `0`. -/
private theorem posPart_zero : posPart (0 : (WittVector p k)⸨X⸩) = 0 := by
  rw [← map_zero (HahnSeries.ofPowerSeries ℤ (WittVector p k)), posPart_ofPowerSeries, map_zero,
    map_zero, sub_zero]

/-- The part of positive order has constant coefficient `0`. -/
theorem constantCoeff_posPart (f : (WittVector p k)⸨X⸩) :
    PowerSeries.constantCoeff (posPart f) = 0 := by
  rw [posPart, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- If `PowerSeries.X ^ n` divides `f`, then `PowerSeries.X ^ (p ^ u * n)` divides its image under
the `u`-th iterate of the Frobenius `PowerSeries.expandMap p WittVector.frobenius` of the power
series. -/
private theorem X_pow_dvd_iterate_expandMap {n : ℕ} {f : PowerSeries (WittVector p k)}
    (h : PowerSeries.X ^ n ∣ f) (u : ℕ) :
    PowerSeries.X ^ (p ^ u * n) ∣ (⇑(PowerSeries.expandMap p WittVector.frobenius))^[u] f := by
  induction u with
  | zero => simpa using h
  | succ u ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact PowerSeries.X_pow_mul_dvd_expandMap p _ ih

/-- The `u`-th iterate of the Frobenius σ_𝓛 = `WordSeries.map (laurentFrobenius p k)` of the Laurent
model multiplies the order bound by `p ^ u`. -/
theorem iterate_map_laurentFrobenius_mem_orderGE {n : ℕ} {f : WordSeries ι (WittVector p k)⸨X⸩}
    (hf : f ∈ orderGE n) (u : ℕ) :
    (⇑(WordSeries.map (laurentFrobenius p k)))^[u] f ∈ orderGE (p ^ u * n) := by
  refine mem_orderGE.2 fun w ↦ ?_
  obtain ⟨g, hg⟩ := mem_orderGE.1 hf w
  obtain ⟨g', hg'⟩ := X_pow_dvd_iterate_expandMap (dvd_mul_right (PowerSeries.X ^ n) g) u
  exact ⟨g', by rw [coeff_iterate_map, hg, iterate_laurentFrobenius_ofPowerSeries, hg']⟩

end Order

/-! ## The equation w − σ_𝓛 w = γ -/

section ArtinSchreier

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] {ι : Type*}

/-- The family of power series that solves the equations of `artinSchreierSolution γ` word by
word. -/
def artinSchreierSolutionCoeff (γ : WordSeries ι (WittVector p k)⸨X⸩) :
    FreeMonoid ι → PowerSeries (WittVector p k) :=
  (PowerSeries.exists_sub_expandMap_eq p WittVector.frobenius (Equiv.refl (FreeMonoid ι))
    fun w ↦ constantCoeff_posPart (WordSeries.coeff w γ)).choose

/-- The equations solved by `artinSchreierSolutionCoeff γ`, its constant coefficients, and the
transfer of divisibility by `PowerSeries.X ^ c`. -/
private theorem artinSchreierCoeff_spec (γ : WordSeries ι (WittVector p k)⸨X⸩) :
    (∀ w, artinSchreierSolutionCoeff γ w -
        PowerSeries.expandMap p WittVector.frobenius (artinSchreierSolutionCoeff γ w) =
          posPart (WordSeries.coeff w γ)) ∧
      (∀ w, PowerSeries.constantCoeff (artinSchreierSolutionCoeff γ w) = 0) ∧
      ∀ c, (∀ w, PowerSeries.X ^ c ∣ posPart (WordSeries.coeff w γ)) →
        ∀ w, PowerSeries.X ^ c ∣ artinSchreierSolutionCoeff γ w :=
  (PowerSeries.exists_sub_expandMap_eq p WittVector.frobenius (Equiv.refl (FreeMonoid ι))
    fun w ↦ constantCoeff_posPart (WordSeries.coeff w γ)).choose_spec

/-- The solution `w` of the Artin–Schreier equation w − σ_𝓛 w = γ in the Laurent model, for σ_𝓛 =
`WordSeries.map (laurentFrobenius p k)`: word by word, the sum of the σ^u applied to the part of
positive order of the coefficient of `γ`, which converges X-adically. When the coefficients of `γ`
have positive order, `w` solves the equation
(`LocalFieldReconstruction.artinSchreierSolution_sub_map_laurentFrobenius`)
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
def artinSchreierSolution (γ : WordSeries ι (WittVector p k)⸨X⸩) :
    WordSeries ι (WittVector p k)⸨X⸩ :=
  WordSeries.mk fun w ↦ HahnSeries.ofPowerSeries ℤ _ (artinSchreierSolutionCoeff γ w)

/-- The coefficients of `artinSchreierSolution γ`. -/
private theorem coeff_artinSchreierSolution (γ : WordSeries ι (WittVector p k)⸨X⸩)
    (w : FreeMonoid ι) :
    WordSeries.coeff w (artinSchreierSolution γ) =
      HahnSeries.ofPowerSeries ℤ _ (artinSchreierSolutionCoeff γ w) :=
  WordSeries.coeff_mk _ _

/-- If the coefficients of `γ` have positive order, then `artinSchreierSolution γ` solves w − σ_𝓛 w
= γ. -/
theorem artinSchreierSolution_sub_map_laurentFrobenius {γ : WordSeries ι (WittVector p k)⸨X⸩}
    (hγ : γ ∈ orderGE 1) :
    artinSchreierSolution γ - WordSeries.map (laurentFrobenius p k) (artinSchreierSolution γ) =
      γ := by
  refine WordSeries.ext fun w ↦ ?_
  obtain ⟨g, hg⟩ := mem_orderGE.1 hγ w
  rw [WordSeries.coeff_sub, WordSeries.coeff_map, coeff_artinSchreierSolution,
    laurentFrobenius_ofPowerSeries, ← map_sub, (artinSchreierCoeff_spec γ).1 w, hg,
    posPart_ofPowerSeries_X_pow_mul one_ne_zero]

/-- If the coefficients of `γ` are divisible by `PowerSeries.X ^ c`, then so are those of
`artinSchreierSolution γ`. -/
theorem artinSchreierSolution_mem_orderGE {c : ℕ} {γ : WordSeries ι (WittVector p k)⸨X⸩}
    (hγ : γ ∈ orderGE c) : artinSchreierSolution γ ∈ orderGE c := by
  have hdvd (w : FreeMonoid ι) : PowerSeries.X ^ c ∣ posPart (WordSeries.coeff w γ) := by
    obtain ⟨g, hg⟩ := mem_orderGE.1 hγ w
    rcases eq_or_ne c 0 with rfl | hc
    · rw [pow_zero]
      exact one_dvd _
    · rw [hg, posPart_ofPowerSeries_X_pow_mul hc]
      exact dvd_mul_right _ _
  refine mem_orderGE.2 fun w ↦ ?_
  obtain ⟨g, hg⟩ := (artinSchreierCoeff_spec γ).2.2 c hdvd w
  exact ⟨g, by rw [coeff_artinSchreierSolution, hg]⟩

/-- The tail form of the solution: `artinSchreierSolution γ` is the sum of the σ_𝓛^u γ over `u < N`
plus σ_𝓛^N applied to itself. -/
theorem artinSchreierSolution_eq_sum_add {γ : WordSeries ι (WittVector p k)⸨X⸩}
    (hγ : γ ∈ orderGE 1) (N : ℕ) :
    artinSchreierSolution γ =
      ∑ u ∈ Finset.range N, (⇑(WordSeries.map (laurentFrobenius p k)))^[u] γ +
        (⇑(WordSeries.map (laurentFrobenius p k)))^[N] (artinSchreierSolution γ) :=
  eq_sum_add_iterate _ (artinSchreierSolution_sub_map_laurentFrobenius hγ) N

/-- `artinSchreierSolution γ` vanishes at the words where `γ` vanishes. -/
theorem coeff_artinSchreierSolution_eq_zero {γ : WordSeries ι (WittVector p k)⸨X⸩}
    {w : FreeMonoid ι} (hw : WordSeries.coeff w γ = 0) :
    WordSeries.coeff w (artinSchreierSolution γ) = 0 := by
  have hfix : PowerSeries.expandMap p WittVector.frobenius (artinSchreierSolutionCoeff γ w) =
      artinSchreierSolutionCoeff γ w := by
    have h := (artinSchreierCoeff_spec γ).1 w
    rw [hw, posPart_zero, sub_eq_zero] at h
    exact h.symm
  have hX : PowerSeries.X ^ 1 ∣ artinSchreierSolutionCoeff γ w := by
    rw [pow_one]
    exact PowerSeries.X_dvd_iff.2 ((artinSchreierCoeff_spec γ).2.1 w)
  have h0 : artinSchreierSolutionCoeff γ w = 0 := PowerSeries.eq_zero_of_forall_X_pow_dvd fun m ↦ by
    have h := X_pow_dvd_iterate_expandMap hX m
    rw [Function.iterate_fixed hfix, mul_one] at h
    exact (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le).trans h
  rw [coeff_artinSchreierSolution, h0, map_zero]

end ArtinSchreier

/-! ## The solution w and the truncation (4.5) -/

section AuxW

variable {p : ℕ}

/-- The pairs `(a, s)` with `a ≤ C` and p^s a < v0. The terms of ω_s
(`LocalFieldReconstruction.auxOmegaS`) at the letters `MagnusLetter.mk a r` with `(a, s)` in this
set are the terms γ_s of the split (4.4), and those with `(a, s)` in its complement are the terms
β_s ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
def auxGammaSet (C : ℕ) (v0 : ℝ) : Set (PrimeToPNat p × ℕ) :=
  {x | (x.1 : ℕ) ≤ C ∧ (p : ℝ) ^ x.2 * ((x.1 : ℕ) : ℝ) < v0}

variable [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] (P : AuxData p) (M : ℕ)
  {N0 : ℕ} (α : Fin N0 → WittVector p k)

/-- For admissible parameters, the coefficients of γ_s are divisible by
`PowerSeries.X ^ (C * p ^ M + 1)`. -/
theorem auxOmegaPart_auxGammaSet_mem_orderGE {C : ℕ} {v0 δ : ℝ}
    (hadm : IsAuxAdmissible P N0 C M v0 δ) (s : ℕ) :
    auxOmegaPart P α (auxGammaSet C v0) s ∈ orderGE (C * p ^ M + 1) :=
  mem_orderGE.2 (exists_coeff_auxOmegaPart_eq_X_pow_mul P M α hadm (Z := auxGammaSet C v0) (s := s)
    fun _ ha ↦ ha)

/-- The solution w of w − σ_𝓛 w = Σ_s σ_𝓛^(M−s) γ_s over `s ≤ M`, for the terms γ_s of the split
(4.4) ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
def auxW (C : ℕ) (v0 : ℝ) : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  artinSchreierSolution (∑ s ∈ Finset.range (M + 1),
    (⇑(WordSeries.map (laurentFrobenius p k)))^[M - s] (auxOmegaPart P α (auxGammaSet C v0) s))

/-- For admissible parameters, the coefficients of Σ_s σ_𝓛^(M−s) γ_s are divisible by
`PowerSeries.X ^ (C * p ^ M + 1)`. -/
theorem sum_iterate_auxOmegaPart_mem_orderGE {C : ℕ} {v0 δ : ℝ}
    (hadm : IsAuxAdmissible P N0 C M v0 δ) :
    ∑ s ∈ Finset.range (M + 1), (⇑(WordSeries.map (laurentFrobenius p k)))^[M - s]
      (auxOmegaPart P α (auxGammaSet C v0) s) ∈ orderGE (C * p ^ M + 1) :=
  sum_mem fun s _ ↦ orderGE_antitone (Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos _))
    (iterate_map_laurentFrobenius_mem_orderGE (auxOmegaPart_auxGammaSet_mem_orderGE P M α hadm s)
      (M - s))

/-- For admissible parameters, w = `auxW P M α C v0` solves w − σ_𝓛 w = Σ_s σ_𝓛^(M−s) γ_s. -/
theorem auxW_sub_map_laurentFrobenius {C : ℕ} {v0 δ : ℝ} (hadm : IsAuxAdmissible P N0 C M v0 δ) :
    auxW P M α C v0 - WordSeries.map (laurentFrobenius p k) (auxW P M α C v0) =
      ∑ s ∈ Finset.range (M + 1), (⇑(WordSeries.map (laurentFrobenius p k)))^[M - s]
        (auxOmegaPart P α (auxGammaSet C v0) s) :=
  artinSchreierSolution_sub_map_laurentFrobenius
    (orderGE_antitone (Nat.le_add_left 1 _) (sum_iterate_auxOmegaPart_mem_orderGE P M α hadm))

/-- For admissible parameters, the coefficients of w = `auxW P M α C v0` are divisible by
`PowerSeries.X ^ (C * p ^ M + 1)`. -/
theorem auxW_mem_orderGE {C : ℕ} {v0 δ : ℝ} (hadm : IsAuxAdmissible P N0 C M v0 δ) :
    auxW P M α C v0 ∈ orderGE (C * p ^ M + 1) :=
  artinSchreierSolution_mem_orderGE (sum_iterate_auxOmegaPart_mem_orderGE P M α hadm)

/-- The constant coefficient of w = `auxW P M α C v0` is `0`. -/
theorem constantCoeff_auxW (C : ℕ) (v0 : ℝ) : WordSeries.constantCoeff (auxW P M α C v0) = 0 := by
  rw [WordSeries.constantCoeff_apply, auxW]
  refine coeff_artinSchreierSolution_eq_zero ?_
  simp [WordSeries.coeff_sum, coeff_iterate_map]

/-- The truncation (4.5) of σ_𝓛 w, for w = `auxW P M α C v0` and admissible parameters: σ_𝓛 w is the
sum of the σ_𝓛^(u+1) γ_s over `s ≤ M` and `u ∈ Finset.Ico (M - s) (P.Nstar - 1)`, up to a series
whose coefficients are divisible by `PowerSeries.X ^ ((C * p ^ M + 1) * P.q)`
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem map_laurentFrobenius_auxW_sub_sum_mem_orderGE {C : ℕ} {v0 δ : ℝ}
    (hadm : IsAuxAdmissible P N0 C M v0 δ) :
    WordSeries.map (laurentFrobenius p k) (auxW P M α C v0) -
        ∑ s ∈ Finset.range (M + 1), ∑ u ∈ Finset.Ico (M - s) (P.Nstar - 1),
          (⇑(WordSeries.map (laurentFrobenius p k)))^[u + 1]
            (auxOmegaPart P α (auxGammaSet C v0) s) ∈
      orderGE ((C * p ^ M + 1) * P.q) := by
  have hhigh (j : ℕ) (hj : P.Nstar ≤ j) {x : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩}
      (hx : x ∈ orderGE (C * p ^ M + 1)) :
      (⇑(WordSeries.map (laurentFrobenius p k)))^[j] x ∈ orderGE ((C * p ^ M + 1) * P.q) := by
    refine orderGE_antitone ?_ (iterate_map_laurentFrobenius_mem_orderGE hx j)
    rw [mul_comm (p ^ j)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hj)
  rw [map_sub_sum_eq (WordSeries.map (laurentFrobenius p k)) (auxOmegaPart P α (auxGammaSet C v0))
    M (P.Nstar - 1) (auxW_sub_map_laurentFrobenius P M α hadm),
    Nat.sub_add_cancel P.one_le_Nstar]
  refine add_mem (hhigh _ le_rfl (auxW_mem_orderGE P M α hadm))
    (sum_mem fun s _ ↦ sum_mem fun u hu ↦
      hhigh _ ?_ (auxOmegaPart_auxGammaSet_mem_orderGE P M α hadm s))
  rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hu
  omega

end AuxW

/-! ## Reductions modulo an ideal -/

section Reduction

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {S : Set ι} {M : ℕ} {O : Type*} [CommRing O]
  {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided] (hS : S.Finite)
  (h𝔦 : WordSeries.levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦)

/-- The reduction depends only on the coefficients at the words of `WordSeries.levelWords S 3`. -/
private theorem levelExtend_congr {f g : WordSeries ι O}
    (h : ∀ w ∈ WordSeries.levelWords S 3, WordSeries.coeff w f = WordSeries.coeff w g) :
    levelExtend hS h𝔦 f = levelExtend hS h𝔦 g := by
  rw [levelExtend_apply, levelExtend_apply]
  exact Finset.sum_congr rfl fun w hw ↦ by
    rw [h w ((WordSeries.finite_levelWords hS 3).mem_toFinset.1 hw)]

/-- A series in `WordSeries.filtration n` reduces to `0` modulo an ideal containing
`WordSeries.filtration n`. -/
private theorem levelExtend_eq_zero_of_mem_filtration {n : ℕ}
    (hn : WordSeries.filtration n ≤ 𝔦) {y : WordSeries ι O} (hy : y ∈ WordSeries.filtration n) :
    levelExtend hS h𝔦 y = 0 := by
  rw [levelExtend_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w.toList.length < n
  · rw [(WordSeries.mem_filtration y n).1 hy w hw, TensorProduct.tmul_zero]
  · rw [Ideal.Quotient.eq_zero_iff_mem.2
      (hn (WordSeries.monomial_mem_filtration w 1 (not_lt.1 hw))), TensorProduct.zero_tmul]

/-- The augmentation `LocalFieldReconstruction.dualApply` of the map ε that the constant coefficient
induces on the quotient sends the reduction of `g` to the constant coefficient of `g`. -/
private theorem dualApply_levelExtend [CharP O (p ^ (M + 1))]
    (hε : ∀ a ∈ 𝔦, (PadicInt.toZModPow (M + 1)).comp WordSeries.constantCoeff a = 0)
    (g : WordSeries ι O) :
    dualApply (Ideal.Quotient.lift 𝔦 ((PadicInt.toZModPow (M + 1)).comp WordSeries.constantCoeff)
      hε).toAddMonoidHom (levelExtend hS h𝔦 g) = WordSeries.constantCoeff g := by
  classical
  rw [levelExtend_apply, map_sum, Finset.sum_eq_single 1]
  · simp [dualApply_tmul, WordSeries.constantCoeff_apply]
  · intro w _ hw
    simp [dualApply_tmul, WordSeries.constantCoeff_apply, Ne.symm hw]
  · intro h
    exact absurd ((WordSeries.finite_levelWords hS 3).mem_toFinset.2 ⟨by simp, by simp⟩) h

end Reduction

section DCoeff

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}
  (hN : Nat.card k = p ^ N0)

/-- The coefficient of `D hN a n` at the letter `MagnusLetter.mk b r`. -/
private theorem coeff_of_mk_D (a b : PrimeToPNat p) (n : ZMod N0) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk b r)) (D hN a n) =
      if b = a then WittVector.frobenius^[n.val] (traceBasis hN r) else 0 := by
  rw [D_eq_sum, WordSeries.coeff_sum]
  by_cases hba : b = a
  · subst hba
    rw [ite_eq_left rfl, Finset.sum_eq_single r]
    · rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_left rfl, mul_one]
    · intro r' _ hr'
      rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right fun h ↦
        hr' (MagnusLetter.mk_inj.1 (FreeMonoid.of_injective h)).2.symm, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  · rw [ite_eq_right hba]
    exact Finset.sum_eq_zero fun r' _ ↦ by
      rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right fun h ↦
        hba (MagnusLetter.mk_inj.1 (FreeMonoid.of_injective h)).1, mul_zero]

/-- The coefficient of `D hN a n` at a word that is not a letter `MagnusLetter.mk b r` is `0`. -/
private theorem coeff_D_eq_zero (a : PrimeToPNat p) (n : ZMod N0)
    {w : FreeMonoid (MagnusLetter p N0)} (hw : ∀ b r, w ≠ FreeMonoid.of (MagnusLetter.mk b r)) :
    WordSeries.coeff w (D hN a n) = 0 := by
  rw [D_eq_sum, WordSeries.coeff_sum]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [WordSeries.coeff_C_mul, WordSeries.coeff_X, ite_eq_right (hw a r), mul_zero]

end DCoeff

/-! ## The ideal 𝔦₂ -/

section Ramification

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {N0 : ℕ} (d : MagnusData K p N0) (C M : ℕ)
  (v0 : RamificationIndexDomain)

/-- The ideal 𝔦₂ = B^(v0) + J² + L of Abrashkin's algebra: the sum of the ramification ideal
`ramificationIdeal d v0`, of the square `TauCeti.WordSeries.filtration 2` of the augmentation ideal,
and of the level ideal L = `magnusLevelIdeal C (M + 1) 3`
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
def auxRamificationIdeal : Ideal (magnusAlgebra p N0) :=
  ramificationIdeal d v0 ⊔ (WordSeries.filtration 2 ⊔ magnusLevelIdeal C (M + 1) 3)

/-- `auxRamificationIdeal d C M v0` is two-sided. -/
instance instIsTwoSidedAuxRamificationIdeal : (auxRamificationIdeal d C M v0).IsTwoSided := by
  unfold auxRamificationIdeal
  infer_instance

/-- `auxRamificationIdeal d C M v0` contains the level ideal `magnusLevelIdeal C (M + 1) 3`, stated
as the level ideal of the letters of level at most `C` modulo `p ^ (M + 1)`, as
`LocalFieldReconstruction.levelExtend` takes it. -/
theorem levelIdeal_le_auxRamificationIdeal :
    WordSeries.levelIdeal (levelLetters C) (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤
      auxRamificationIdeal d C M v0 :=
  le_sup_right.trans le_sup_right

/-- `auxRamificationIdeal d C M v0` contains the square of the augmentation ideal. -/
private theorem filtration_two_le_auxRamificationIdeal :
    WordSeries.filtration 2 ≤ auxRamificationIdeal d C M v0 :=
  le_sup_left.trans le_sup_right

open scoped TauCeti.WordSeries.WithPiTopology in
/-- `auxRamificationIdeal d C M v0` lies in the sum of the augmentation ideal and the level ideal:
the ramification ideal is the closed ideal generated by elements with constant coefficient `0`. -/
private theorem auxRamificationIdeal_le :
    auxRamificationIdeal d C M v0 ≤ WordSeries.filtration 1 ⊔ magnusLevelIdeal C (M + 1) 3 := by
  have hL : (magnusLevelIdeal C (M + 1) 3 : Ideal (magnusAlgebra p N0)) ≤
      WordSeries.filtration 1 ⊔ magnusLevelIdeal C (M + 1) 3 := le_sup_right
  refine sup_le ?_ (sup_le ?_ hL)
  · refine (magnusIdeal_le_iff (proPMagnusEmbedding d) (isClosed_of_magnusLevelIdeal_le hL)).2
      fun γ _ ↦ Ideal.mem_sup_left ?_
    rw [WordSeries.mem_filtration_one_iff, map_sub,
      (isMagnusEmbedding_proPMagnusEmbedding d).constantCoeff_eq_one, map_one, sub_self]
  · exact (WordSeries.filtration_antitone (by norm_num : 1 ≤ 2)).trans le_sup_left

/-- The constant coefficients of the elements of `auxRamificationIdeal d C M v0` vanish modulo
`p ^ (M + 1)`. -/
private theorem toZModPow_constantCoeff_eq_zero {a : magnusAlgebra p N0}
    (ha : a ∈ auxRamificationIdeal d C M v0) :
    (PadicInt.toZModPow (M + 1)).comp WordSeries.constantCoeff a = 0 := by
  obtain ⟨f, hf, l, hl, rfl⟩ := Submodule.mem_sup.1 (auxRamificationIdeal_le d C M v0 ha)
  rw [RingHom.comp_apply, map_add, WordSeries.mem_filtration_one_iff.1 hf, zero_add,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, WordSeries.constantCoeff_apply]
  exact mem_magnusLevelIdeal.1 hl 1 (by simp) (by simp)

end Ramification

/-! ## The constant and the choice of X^c -/

section Constant

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 : ℕ} (d : MagnusData K p N0) {C : ℕ} {v0 : RamificationIndexDomain} {δ : ℝ}

omit [Fact (Irreducible π)] in
/-- The iterates of `laurentFrobenius p k` on the constants. -/
private theorem iterate_laurentFrobenius_C {k : Type*} [CommRing k] (u : ℕ) (w : WittVector p k) :
    (laurentFrobenius p k)^[u] (HahnSeries.C w) = HahnSeries.C (WittVector.frobenius^[u] w) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, iterate_laurentFrobenius_single, mul_zero]

/-- The terms β_s of the split (4.4) vanish modulo 𝔦₂ = `auxRamificationIdeal d C M v0` after any
number `j` of applications of σ_𝓛 and the map Λ₁ = `WordSeries.map (auxLaurent π P M)`, when `d.α`
is the trace basis and every `p ^ s • D d.hN a n` with v0 ≤ p^s a lies in
`extendIdeal d.hN (auxRamificationIdeal d C M v0)`: the letters with `a > C` have level above `C`,
and for `a ≤ C` and v0 ≤ p^s a the terms at the letters `MagnusLetter.mk a r` are the images of
`p ^ s • D d.hN a (s + j)` times a central Laurent series
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem levelExtend_map_auxLaurent_iterate_auxOmegaPart_compl_eq_zero (hα : ⇑d.α = traceBasis d.hN)
    (hS2 : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0),
      (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
        p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0))
    (s j : ℕ) :
    levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
        (WordSeries.map (auxLaurent π P M)
          ((⇑(WordSeries.map (laurentFrobenius p 𝓀[K])))^[j]
            (auxOmegaPart P d.α (auxGammaSet C (v0 : ℝ))ᶜ s))) = 0 := by
  classical
  choose g hg using fun a ↦ exists_coeff_auxOmegaS_mk_eq_pow_mul P d.α a s
  obtain ⟨F, hF⟩ : ∃ F : Finset (PrimeToPNat p),
      ∀ a, a ∈ F ↔ (a : ℕ) ≤ C ∧ (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) :=
    ⟨((PrimeToPNat.finite_setOf_le p C).inter_of_left
      {a | (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ)}).toFinset, fun _ ↦ Set.Finite.mem_toFinset _⟩
  obtain ⟨T, hT⟩ : ∃ T : PrimeToPNat p → (WittVector p 𝓀[K])⸨X⸩, ∀ a, T a =
      (laurentFrobenius p 𝓀[K])^[j]
        (HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) 1 * auxExpand 𝓀[K] P (g a)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hcongr :
      levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
          (WordSeries.map (auxLaurent π P M)
            ((⇑(WordSeries.map (laurentFrobenius p 𝓀[K])))^[j]
              (auxOmegaPart P d.α (auxGammaSet C (v0 : ℝ))ᶜ s))) =
        levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
          (∑ a ∈ F, WordSeries.C (auxLaurent π P M (T a)) *
            WordSeries.map ((auxLaurent π P M).comp HahnSeries.C)
              (p ^ s • D d.hN a ((s + j : ℕ) : ZMod N0))) := by
    refine levelExtend_congr _ _ fun w hw ↦ ?_
    rw [WordSeries.coeff_map, WordSeries.coeff_sum]
    simp only [WordSeries.coeff_C_mul, WordSeries.coeff_map, RingHom.comp_apply, ← map_mul,
      ← map_sum, coeff_nsmul]
    congr 1
    rw [coeff_iterate_map]
    rcases hwl : w.toList with _ | ⟨x, _ | ⟨y, l⟩⟩
    · rw [show w = 1 from FreeMonoid.ext hwl, coeff_one_auxOmegaPart, iterate_map_zero]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      rw [coeff_D_eq_zero d.hN a _ fun b r ↦ (FreeMonoid.of_ne_one _).symm, smul_zero, map_zero,
        mul_zero]
    · have hx : x ∈ levelLetters C :=
        (WordSeries.mem_levelWords.1 hw).2 x (by rw [hwl]; exact List.mem_singleton_self x)
      rw [show w = FreeMonoid.of x from FreeMonoid.ext hwl]
      rcases x with ⟨b, r⟩ | ⟨⟨⟩⟩
      · have hb : (b : ℕ) ≤ C := hx
        by_cases hbZ : (b, s) ∈ auxGammaSet C (v0 : ℝ)
        · rw [coeff_auxOmegaPart_mk_of_notMem P d.α (Z := (auxGammaSet C (v0 : ℝ))ᶜ) r
            (not_not_intro hbZ), iterate_map_zero]
          refine (Finset.sum_eq_zero fun a ha ↦ ?_).symm
          have hba : b ≠ a := fun h ↦ absurd ((hF a).1 ha).2 (not_le.2 (h ▸ hbZ.2))
          rw [coeff_of_mk_D, ite_eq_right hba, smul_zero, map_zero, mul_zero]
        · have hbF : b ∈ F := (hF b).2 ⟨hb, not_lt.1 fun h ↦ hbZ ⟨hb, h⟩⟩
          rw [coeff_auxOmegaPart_mk_of_mem P d.α r (hbZ : (b, s) ∈ (auxGammaSet C (v0 : ℝ))ᶜ),
            hg b r, Finset.sum_eq_single_of_mem b hbF fun a _ hab ↦ by
              rw [coeff_of_mk_D, ite_eq_right fun h ↦ hab h.symm, smul_zero, map_zero, mul_zero],
            coeff_of_mk_D, ite_eq_left rfl, iterate_map_mul, iterate_map_mul,
            iterate_laurentFrobenius_C, iterate_laurentFrobenius_C, ← hT b, iterate_map_pow,
            Function.iterate_fixed (map_natCast WittVector.frobenius p) j,
            ← Function.iterate_add_apply, hα, add_comm j s,
            iterate_frobenius_eq_iterate_val d.hN (s + j), nsmul_eq_mul, Nat.cast_pow, map_mul]
          ring
      · rw [coeff_auxOmegaPart_zero, iterate_map_zero]
        refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
        rw [coeff_D_eq_zero d.hN a _ fun b r h ↦ Sum.inr_ne_inl (FreeMonoid.of_injective h),
          smul_zero, map_zero, mul_zero]
    · have h2 : 2 ≤ w.toList.length := by
        rw [hwl]
        simp
      rw [coeff_auxOmegaPart_of_two_le P d.α _ s h2, iterate_map_zero]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      rw [coeff_D_eq_zero d.hN a _ fun b r h ↦ by simp [h] at hwl, smul_zero, map_zero, mul_zero]
  rw [hcongr, map_sum]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [levelExtend_C_mul, levelExtend_map_eq_zero_of_mem _ _ d.hN _ (hS2 a s _ ((hF a).1 ha).2),
    mul_zero]

/-- When the uniformizer `d.π` of the Magnus data is `π`, `N0` divides `P.Nstar`, `d.α` is the trace
basis and every `p ^ s • D d.hN a n` with v0 ≤ p^s a lies in
`extendIdeal d.hN (auxRamificationIdeal d C M v0)`, the difference X − σX, for X = `auxX π P M d 1`
and σ the Frobenius of O′, is congruent modulo 𝔦₂ = `auxRamificationIdeal d C M v0` to the image
Λ₁(Σ_s σ_𝓛^(M−s) γ_s) of the right side of the equation of w: by (4.2), X − σX is ω plus products of
two series with constant coefficient `0`, which lie in J², and ω = Λ₁(Σ_s σ_𝓛^(M−s) (γ_s + β_s)),
where the β_s vanish modulo 𝔦₂ ([Abrashkin 2010, §§4.4–4.5][Abrashkin2010]). -/
theorem levelExtend_auxX_one_sub_map_auxFrob_sub_eq_zero (hd : d.π = π) (hNN : N0 ∣ P.Nstar)
    (hα : ⇑d.α = traceBasis d.hN)
    (hS2 : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0),
      (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
        p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0)) :
    levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
        (auxX π P M d 1 - WordSeries.map (auxFrob π P M) (auxX π P M d 1) -
          WordSeries.map (auxLaurent π P M) (∑ s ∈ Finset.range (M + 1),
            (⇑(WordSeries.map (laurentFrobenius p 𝓀[K])))^[M - s]
              (auxOmegaPart P d.α (auxGammaSet C (v0 : ℝ)) s))) = 0 := by
  have hX : WordSeries.constantCoeff (auxX π P M d 1) = 0 := constantCoeff_auxX π P d (map_one _)
  have hω : auxFrobE π P M d - auxTwistE π P M d =
      WordSeries.map (auxLaurent π P M) (∑ s ∈ Finset.range (M + 1),
        (⇑(WordSeries.map (laurentFrobenius p 𝓀[K])))^[M - s]
          (auxOmegaPart P d.α (auxGammaSet C (v0 : ℝ)) s)) +
      WordSeries.map (auxLaurent π P M) (∑ s ∈ Finset.range (M + 1),
        (⇑(WordSeries.map (laurentFrobenius p 𝓀[K])))^[M - s]
          (auxOmegaPart P d.α (auxGammaSet C (v0 : ℝ))ᶜ s)) := by
    rw [← map_auxLaurent_auxOmega π P d hd hNN, auxOmega_eq_sum, ← map_add,
      ← Finset.sum_add_distrib]
    simp only [auxOmegaS_eq_add P d.α (auxGammaSet C (v0 : ℝ)), iterate_map_add]
  rw [sub_eq_of_mul_one_add_eq (auxX_equation π P d 1), hω,
    show ∀ a b c e : WordSeries (MagnusLetter p N0) (auxCoeff π P M),
      a + b + c - e - a = b + (c - e) from fun _ _ _ _ ↦ by abel, map_add, map_sum, map_sum,
    Finset.sum_eq_zero fun s _ ↦ levelExtend_map_auxLaurent_iterate_auxOmegaPart_compl_eq_zero
      π P d hα hS2 s (M - s), zero_add]
  refine levelExtend_eq_zero_of_mem_filtration _ _
    (filtration_two_le_auxRamificationIdeal d C M v0)
    (sub_mem (WordSeries.mul_mem_filtration (m := 1) (n := 1) ?_ ?_)
      (WordSeries.mul_mem_filtration (m := 1) (n := 1) ?_ ?_)) <;>
    rw [WordSeries.mem_filtration_one_iff]
  · rw [map_sub, constantCoeff_auxFrobE, map_one, sub_self]
  · rw [WordSeries.constantCoeff_map, hX, map_zero]
  · exact hX
  · rw [map_sub, constantCoeff_auxTwistE, map_one, sub_self]

/-- The constant of X: for admissible parameters, when the uniformizer `d.π` of the Magnus data is
`π`, `d.α` is the trace basis and every `p ^ s • D d.hN a n` with v0 ≤ p^s a lies in
`extendIdeal d.hN (auxRamificationIdeal d C M v0)`, the difference X − Λ₁ w between X =
`auxX π P M d 1` and the image of w = `auxW P M d.α C v0` is congruent modulo 𝔦₂ =
`auxRamificationIdeal d C M v0` to the image of a series `a` over `ℤ_[p]` with constant coefficient
`0`. Its reduction is fixed by the Frobenius of O′, so the Witt–Artin–Schreier sequence gives `a`;
it is applied to the quotient by 𝔦₂, which need not be a free module over the integers modulo
`p ^ (M + 1)`. The constant coefficient of `a` is then removed with the augmentation. The paper
omits this constant ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem exists_levelExtend_auxX_one_sub_eq (hd : d.π = π) (hα : ⇑d.α = traceBasis d.hN)
    (hS2 : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0),
      (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
        p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0))
    (hadm : IsAuxAdmissible P N0 C M (v0 : ℝ) δ) :
    ∃ a : magnusAlgebra p N0, WordSeries.constantCoeff a = 0 ∧
      levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
          (auxX π P M d 1 - WordSeries.map (auxLaurent π P M) (auxW P M d.α C (v0 : ℝ))) =
        levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
          (WordSeries.map (padicToO p M) a) := by
  have hfix : lTensorHom (auxFrob π P M)
      (levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
        (auxX π P M d 1 - WordSeries.map (auxLaurent π P M) (auxW P M d.α C (v0 : ℝ)))) =
      levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
        (auxX π P M d 1 - WordSeries.map (auxLaurent π P M) (auxW P M d.α C (v0 : ℝ))) := by
    rw [levelExtend_map, eq_comm, ← sub_eq_zero, ← map_sub]
    convert levelExtend_auxX_one_sub_map_auxFrob_sub_eq_zero π P d hd hadm.dvd_Nstar hα hS2 using 2
    rw [← auxW_sub_map_laurentFrobenius P M d.α hadm]
    simp only [map_sub, map_auxLaurent_map_laurentFrobenius π P]
    abel
  obtain ⟨a, ha⟩ := exists_eq_tmul_of_lTensorHom_eq (finite_levelLetters C)
    (levelIdeal_le_auxRamificationIdeal d C M v0) (auxFrob π P M)
    (fun x hx ↦ auxCoeff_lTensor_fixed π P x hx) hfix
  have hca : (padicToO p M (WordSeries.constantCoeff a) : auxCoeff π P M) = 0 := by
    have h := congrArg (dualApply (Ideal.Quotient.lift (auxRamificationIdeal d C M v0)
      ((PadicInt.toZModPow (M + 1)).comp WordSeries.constantCoeff)
      fun _ hb ↦ toZModPow_constantCoeff_eq_zero d C M v0 hb).toAddMonoidHom) ha
    rw [dualApply_levelExtend, dualApply_levelExtend, WordSeries.constantCoeff_map, map_sub,
      WordSeries.constantCoeff_map, constantCoeff_auxX π P d (map_one _),
      constantCoeff_auxW P M d.α C (v0 : ℝ), map_zero, sub_zero] at h
    exact h.symm
  refine ⟨a - WordSeries.C (WordSeries.constantCoeff a), by
    rw [map_sub, WordSeries.constantCoeff_C, sub_self], ?_⟩
  rw [ha, map_sub, WordSeries.map_C, hca, map_zero, sub_zero]

variable (M C v0) in
open Classical in
/-- The series c = 1 − a, for the series `a` of
`LocalFieldReconstruction.exists_levelExtend_auxX_one_sub_eq` when it exists, and `1` otherwise. Its
constant coefficient is `1` (`LocalFieldReconstruction.constantCoeff_auxC`). -/
def auxC : magnusAlgebra p N0 :=
  if h : ∃ a : magnusAlgebra p N0, WordSeries.constantCoeff a = 0 ∧
      levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
          (auxX π P M d 1 - WordSeries.map (auxLaurent π P M) (auxW P M d.α C (v0 : ℝ))) =
        levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
          (WordSeries.map (padicToO p M) a)
  then 1 - h.choose else 1

/-- The constant coefficient of c = `auxC π P M d C v0` is `1`. -/
theorem constantCoeff_auxC : WordSeries.constantCoeff (auxC π P M d C v0) = 1 := by
  rw [auxC]
  split_ifs with h
  · rw [map_sub, map_one, h.choose_spec.1, sub_zero]
  · exact map_one _

variable (M C v0) in
/-- The element X^c = `auxX π P M d c` for c = `auxC π P M d C v0`. It is congruent to the image Λ₁
w of w = `auxW P M d.α C v0` modulo 𝔦₂ (`LocalFieldReconstruction.levelExtend_auxXc_sub_eq_zero`):
the constant of X, which the paper omits, is killed without changing the lift α̃. -/
abbrev auxXc : WordSeries (MagnusLetter p N0) (auxCoeff π P M) :=
  auxX π P M d (auxC π P M d C v0)

/-- The products of series with constant coefficient `0` in the identity for X^c lie in J². -/
private theorem mem_filtration_two {ι R : Type*} [CommRing R] {u A F X : WordSeries ι R}
    (hA : WordSeries.constantCoeff A = 0) (hF : WordSeries.constantCoeff F = 1)
    (hX : WordSeries.constantCoeff X = 0) :
    u * ((F - 1) * A - A * (F - 1)) - u * (A * (F * X)) ∈ WordSeries.filtration 2 := by
  have hF1 : F - 1 ∈ WordSeries.filtration 1 :=
    WordSeries.mem_filtration_one_iff.2 (by rw [map_sub, hF, map_one, sub_self])
  have hA1 : A ∈ WordSeries.filtration 1 := WordSeries.mem_filtration_one_iff.2 hA
  have hFX : F * X ∈ WordSeries.filtration 1 :=
    Ideal.mul_mem_left _ F (WordSeries.mem_filtration_one_iff.2 hX)
  exact sub_mem (Ideal.mul_mem_left _ u (sub_mem
    (WordSeries.mul_mem_filtration (m := 1) (n := 1) hF1 hA1)
    (WordSeries.mul_mem_filtration (m := 1) (n := 1) hA1 hF1)))
    (Ideal.mul_mem_left _ u (WordSeries.mul_mem_filtration (m := 1) (n := 1) hA1 hFX))

/-- For admissible parameters, when the uniformizer `d.π` of the Magnus data is `π`, `d.α` is the
trace basis and every `p ^ s • D d.hN a n` with v0 ≤ p^s a lies in
`extendIdeal d.hN (auxRamificationIdeal d C M v0)`, X^c = `auxXc π P M d C v0` is congruent to the
image Λ₁ w of w = `auxW P M d.α C v0` modulo 𝔦₂ = `auxRamificationIdeal d C M v0`: the choice X :=
X^c kills the constant that the paper omits. Since 1 + X^c = (σ^M f)⁻¹ c (σ^M f) (1 + X) and c = 1 −
a, X^c is congruent to X − a modulo J², and X − a to Λ₁ w modulo 𝔦₂. The lift α̃ of the paper is not
changed ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem levelExtend_auxXc_sub_eq_zero (hd : d.π = π) (hα : ⇑d.α = traceBasis d.hN)
    (hS2 : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0),
      (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
        p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0))
    (hadm : IsAuxAdmissible P N0 C M (v0 : ℝ) δ) :
    levelExtend (finite_levelLetters C) (levelIdeal_le_auxRamificationIdeal d C M v0)
      (auxXc π P M d C v0 - WordSeries.map (auxLaurent π P M) (auxW P M d.α C (v0 : ℝ))) = 0 := by
  have hex := exists_levelExtend_auxX_one_sub_eq π P d hd hα hS2 hadm
  have hc : auxC π P M d C v0 = 1 - hex.choose := by rw [auxC, dite_eq_left hex]
  have hā : WordSeries.constantCoeff
      (WordSeries.map (padicToO p M) hex.choose : WordSeries (MagnusLetter p N0) (auxCoeff π P M)) =
        0 := by
    rw [WordSeries.constantCoeff_map, hex.choose_spec.1, map_zero]
  have h1 := one_add_auxX_mul π P d (M := M) (auxC π P M d C v0) 1
  rw [mul_one, hc, map_sub (WordSeries.map (padicToO p M)),
    map_one (WordSeries.map (padicToO p M))] at h1
  have huF := (WordSeries.unitOfConstantCoeffEqOne (auxFrobF π P M d)
    (constantCoeff_auxFrobF π P d)).inv_mul
  rw [WordSeries.val_unitOfConstantCoeffEqOne] at huF
  have key : ∀ u A F X L : WordSeries (MagnusLetter p N0) (auxCoeff π P M),
      u * (1 - A) * F * (1 + X) - 1 - L = u * ((F - 1) * A - A * (F - 1)) - u * (A * (F * X)) +
        (u * F - 1) * (1 + X - A) + (X - L - A) := fun _ _ _ _ _ ↦ by noncomm_ring
  rw [auxXc, hc, eq_sub_of_add_eq' h1, key, huF, sub_self, zero_mul, add_zero, map_add,
    levelExtend_eq_zero_of_mem_filtration _ _ (filtration_two_le_auxRamificationIdeal d C M v0)
      (mem_filtration_two hā (constantCoeff_auxFrobF π P d) (constantCoeff_auxX π P d (map_one _))),
    zero_add, map_sub]
  exact sub_eq_zero.2 hex.choose_spec.2

end Constant

end LocalFieldReconstruction
