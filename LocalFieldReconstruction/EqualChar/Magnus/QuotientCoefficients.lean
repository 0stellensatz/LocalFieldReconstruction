module

public import Mathlib
public import TauCeti.Algebra.Module.ZMod.Dual
public import LocalFieldReconstruction.WordSeries.Level
public import LocalFieldReconstruction.EqualChar.Magnus.Descent

/-!
# Word series modulo an ideal, with coefficients of characteristic `p ^ (M + 1)`

Let A be the word series `WordSeries ι ℤ_[p]` over the `p`-adic integers and `S` a finite set of
letters. The finite algebra B of [Abrashkin 2010, §4.3.3][Abrashkin2010], the noncommutative power
series in the letters of `S` modulo `p ^ (M + 1)` and modulo the cube of their augmentation ideal,
is the quotient of A by the level ideal `levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3`. A
two-sided ideal of B is therefore a two-sided ideal `𝔦` of A containing that level ideal, and B
modulo it is `WordSeries ι ℤ_[p] ⧸ 𝔦`, a finite ring killed by `p ^ (M + 1)`
(`pow_smul_eq_zero_of_le`). For a commutative ring `O` of characteristic `p ^ (M + 1)`, the paper's
B ⊗ O read modulo an ideal I ([Abrashkin 2010, §4.3.3, pp.29–30][Abrashkin2010]) is the ring
`(WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O`: by right exactness, (B ⊗ O) / (I ⊗ O) is (B / I) ⊗ O, and over
rings killed by `p ^ (M + 1)` the tensor product over `ZMod (p ^ (M + 1))` is the one over `ℤ`.

This file maps the word series over `O` to that ring, by `levelExtend hS h𝔦`, which sends `g` to the
sum of the `Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ[ℤ] coeff w g` over the finitely many words `w` of
`levelWords S 3`; the words of length at least `3`, or with a letter outside `S`, vanish modulo `𝔦`.
It is a ring homomorphism, natural in `O`, compatible with enlarging `𝔦`, and on the series with
coefficients in `ℤ_[p]` it is `a ↦ Ideal.Quotient.mk 𝔦 a ⊗ₜ 1`. Its kernel `levelKer O hS h𝔦`
carries the bookkeeping of congruences modulo `𝔦`, products included (`mul_mem_levelKer`).

Three facts the paper uses without proof enter in the forms in which they are used: the
Witt–Artin–Schreier sequence for an arbitrary finite coefficient module, here as the hypotheses
`hinj` and `hker` of `levelExtend_map_padicToO_eq_zero_iff` and `exists_eq_tmul_of_lTensorHom_eq`;
the invariance of stabilizers under the changes of right-hand side of an Artin–Schreier equation by
a coboundary, here abstractly as `stabilizer_eq_of_sub_sub_eq`; and the separation of the points of
`WordSeries ι ℤ_[p] ⧸ 𝔦` by its homomorphisms to `ZMod (p ^ (M + 1))`, here as
`exists_dualApply_ne_zero`.

## Main definitions

* `LocalFieldReconstruction.padicToO p M`: the ring homomorphism `ℤ_[p] →+* O`, the only one.
* `LocalFieldReconstruction.levelExtend hS h𝔦`: the reduction
  `WordSeries ι O →+* (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O`.
* `LocalFieldReconstruction.lTensorHom φ`: the map induced on the second factor by `φ : O →+* O'`.
* `LocalFieldReconstruction.levelKer O hS h𝔦`: the kernel of `levelExtend hS h𝔦`.
* `LocalFieldReconstruction.dualApply μ`: the map `(WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O →+ O` induced by
  a homomorphism `μ : WordSeries ι ℤ_[p] ⧸ 𝔦 →+ ZMod (p ^ (M + 1))`.

## Main statements

* `LocalFieldReconstruction.instIsTwoSidedSup`, `LocalFieldReconstruction.instIsTwoSidedISup`: the
  suprema of two-sided ideals are two-sided.
* `LocalFieldReconstruction.isClosed_of_magnusLevelIdeal_le`: an ideal of Abrashkin's algebra
  containing a level ideal is closed.
* `LocalFieldReconstruction.eq_padicToO`: every ring homomorphism `ℤ_[p] →+* O` is `padicToO p M`.
* `LocalFieldReconstruction.levelExtend_map_padicToO`, `LocalFieldReconstruction.levelExtend_map`,
  `LocalFieldReconstruction.levelExtend_factor`: the reduction on series over `ℤ_[p]`, its
  naturality in `O`, and its compatibility with enlarging `𝔦`.
* `LocalFieldReconstruction.levelExtend_map_padicToO_eq_zero_iff`,
  `LocalFieldReconstruction.exists_eq_tmul_of_lTensorHom_eq`: the consequences of the
  Witt–Artin–Schreier sequence, from its two halves as hypotheses.
* `LocalFieldReconstruction.stabilizer_eq_of_sub_sub_eq`, `LocalFieldReconstruction.sub_iterate_eq`:
  solutions of two Artin–Schreier equations whose right-hand sides differ by a coboundary have the
  same stabilizer, and the shift of a term by a power of the Frobenius is such a change.
* `LocalFieldReconstruction.levelExtend_map_eq_sum`,
  `LocalFieldReconstruction.exists_dualApply_ne_zero`: the reduction of a series over the Witt
  vectors of a finite field through its components, and a functional detecting it when it does not
  vanish.
* `LocalFieldReconstruction.mul_mem_levelKer`, `LocalFieldReconstruction.pow_three_mem_levelKer`:
  products of congruences, and the vanishing of the cube of the augmentation ideal.

## Implementation notes

* The tensor product is over `ℤ`, so that `O` needs no `Module (ZMod (p ^ (M + 1)))` structure; both
  factors being killed by `p ^ (M + 1)`, it is the tensor product over `ZMod (p ^ (M + 1))`. The
  ring structure is `Algebra.TensorProduct`, of the noncommutative ring `WordSeries ι ℤ_[p] ⧸ 𝔦` and
  the commutative ring `O`.
* `levelExtend hS h𝔦` takes the inclusion `h𝔦` of the level ideal as an argument, from which `𝔦`,
  `S`, `p` and `M` are inferred; only its multiplicativity uses it. Its kernel takes `O` explicitly,
  as `levelKer O hS h𝔦`, since nothing else determines it.
* Changing the ideal ("dropping the terms in `𝔦'`") is done through the quotient maps
  `Ideal.Quotient.factor`, on elements of the tensor products, with no submodule `𝔦' ⊗ O` of the
  tensor product (`levelExtend_factor`, `levelKer_mono`). `mul_mem_levelKer` writes an element of
  `levelKer O hS h𝔦₂` as coming from `𝔦₂ ⊗[ℤ] O` by the right exactness of the tensor product
  (`rTensor_exact`), after replacing `𝔦₂` by `𝔦₂ ⊔ 𝔦`, which contains `𝔦`.
* Mathlib has `Ideal.IsTwoSided` instances for `⊥`, `⊤`, infima, products, preimages and kernels,
  but none for suprema, which is why this file declares them. Tau Ceti's
  `TauCeti.RingTheory.Ideal.Operations`, not imported here, has the one for `⊔` as
  `Ideal.isTwoSided_sup`; both are `Prop`-valued, so a file importing both sees no diamond.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

open TauCeti (WordSeries)
open TauCeti.WordSeries
open scoped TensorProduct

/-! ## Two-sided ideals -/

section TwoSided

variable {R : Type*} [Semiring R]

/-- The supremum of two two-sided ideals is two-sided. -/
instance (priority := low) instIsTwoSidedSup (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] :
    (I ⊔ J).IsTwoSided where
  mul_mem_of_left b ha := by
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp ha
    rw [add_mul]
    exact add_mem (Ideal.mem_sup_left (I.mul_mem_right b hi))
      (Ideal.mem_sup_right (J.mul_mem_right b hj))

/-- The supremum of a family of two-sided ideals is two-sided. -/
instance (priority := low) instIsTwoSidedISup {κ : Sort*} (I : κ → Ideal R)
    [∀ i, (I i).IsTwoSided] : (⨆ i, I i).IsTwoSided where
  mul_mem_of_left b ha :=
    Submodule.iSup_induction I (motive := fun x ↦ x * b ∈ ⨆ i, I i) ha
      (fun i x hx ↦ Ideal.mem_iSup_of_mem i ((I i).mul_mem_right b hx))
      (by rw [zero_mul]; exact zero_mem _)
      (fun x y hx hy ↦ by rw [add_mul]; exact add_mem hx hy)

end TwoSided

section Closed

variable {p : ℕ} [Fact p.Prime]

open scoped TauCeti.WordSeries.WithPiTopology in
/-- An ideal of Abrashkin's algebra containing a level ideal is closed: it is open, as a union of
cosets of the open level ideal (`isOpen_magnusLevelIdeal`). -/
theorem isClosed_of_magnusLevelIdeal_le {N0 C M n : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)}
    (h : magnusLevelIdeal C M n ≤ 𝔦) : IsClosed (𝔦 : Set (magnusAlgebra p N0)) :=
  AddSubgroup.isClosed_of_isOpen 𝔦.toAddSubgroup
    (AddSubgroup.isOpen_mono (H₁ := (magnusLevelIdeal C M n).toAddSubgroup) h
      (isOpen_magnusLevelIdeal C M n))

end Closed

/-! ## The coefficients modulo `p ^ (M + 1)` -/

section PadicToO

variable (p : ℕ) [Fact p.Prime] (M : ℕ) {O : Type*} [CommRing O] [CharP O (p ^ (M + 1))]

/-- The ring homomorphism `ℤ_[p] →+* O` to a ring of characteristic `p ^ (M + 1)`, through
`ZMod (p ^ (M + 1))`; by `eq_padicToO` it is the only one. -/
def padicToO : ℤ_[p] →+* O :=
  (ZMod.castHom (dvd_refl _) O).comp (PadicInt.toZModPow (M + 1))

variable {p M} in
/-- A ring homomorphism `ℤ_[p] →+* O` sends `x` to its approximation modulo `p ^ (M + 1)` by a
natural number. -/
private theorem apply_eq_appr (φ : ℤ_[p] →+* O) (x : ℤ_[p]) :
    φ x = (PadicInt.appr x (M + 1) : O) := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec (M + 1) x)
  have h : φ (x - PadicInt.appr x (M + 1)) = 0 := by
    rw [← hy, map_mul, map_pow, map_natCast, ← Nat.cast_pow, CharP.cast_eq_zero, mul_zero]
  rwa [map_sub, map_natCast, sub_eq_zero] at h

/-- Every ring homomorphism `ℤ_[p] →+* O` to a ring of characteristic `p ^ (M + 1)` is
`padicToO p M`. -/
theorem eq_padicToO (φ : ℤ_[p] →+* O) : φ = padicToO p M :=
  RingHom.ext fun x ↦ by rw [apply_eq_appr φ x, apply_eq_appr (padicToO p M) x]

end PadicToO

/-! ## The reduction modulo `𝔦` -/

section LevelExtend

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {S : Set ι} {M : ℕ} {O : Type*} [CommRing O]
  {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided]

/-- Both factors of a word of `levelWords S n` lie in `levelWords S n`. -/
private theorem mem_levelWords_of_mul {n : ℕ} {u v : FreeMonoid ι}
    (h : u * v ∈ levelWords S n) : u ∈ levelWords S n ∧ v ∈ levelWords S n := by
  rw [mem_levelWords, FreeMonoid.toList_mul, List.length_append] at h
  refine ⟨⟨by omega, fun x hx ↦ h.2 x (List.mem_append_left _ hx)⟩,
    ⟨by omega, fun x hx ↦ h.2 x (List.mem_append_right _ hx)⟩⟩

omit [𝔦.IsTwoSided] in
/-- A monomial at a word outside `levelWords S 3` lies in every ideal containing the level ideal. -/
theorem monomial_mem_of_not_mem_levelWords
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) {w : FreeMonoid ι}
    (hw : w ∉ levelWords S 3) (c : ℤ_[p]) : monomial w c ∈ 𝔦 := by
  classical
  refine h𝔦 fun v hv hvS ↦ ?_
  rw [coeff_monomial]
  split_ifs with h
  · exact absurd (h ▸ ⟨hv, hvS⟩) hw
  · exact zero_mem _

omit [𝔦.IsTwoSided] in
/-- The coefficients of a natural multiple. -/
private theorem coeff_nsmul {R : Type*} [CommRing R] (n : ℕ) (f : WordSeries ι R)
    (w : FreeMonoid ι) : coeff w (n • f) = n • coeff w f := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, coeff_add, ih, succ_nsmul]

/-- The classes of monomials multiply by concatenating the words. -/
private theorem mk_monomial_mul (u v : FreeMonoid ι) :
    Ideal.Quotient.mk 𝔦 (monomial u 1) * Ideal.Quotient.mk 𝔦 (monomial v 1) =
      Ideal.Quotient.mk 𝔦 (monomial (u * v) 1) := by
  rw [← map_mul, monomial_mul_monomial, one_mul]

/-- The reduction of a word series `g` over `O` modulo `𝔦`, as an element of
`(WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O`: the sum of the `Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ coeff w g`
over the words `w` of `levelWords S 3`, the paper's reduction of B ⊗ O modulo I
([Abrashkin 2010, §4.3.3, pp.29–30][Abrashkin2010]). -/
def levelExtend (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) :
    WordSeries ι O →+* (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O where
  toFun g := ∑ w ∈ (finite_levelWords hS 3).toFinset,
    Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ[ℤ] coeff w g
  map_zero' := by simp
  map_add' f g := by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_one' := by
    classical
    rw [Finset.sum_eq_single 1]
    · simp only [coeff_one, ↓reduceIte]
      rfl
    · intro w _ hw
      simp only [coeff_one, hw, ↓reduceIte, TensorProduct.tmul_zero]
    · intro h
      exact absurd ((finite_levelWords hS 3).mem_toFinset.2 ⟨by simp, by simp⟩) h
  map_mul' f g := by
    classical
    set W := (finite_levelWords hS 3).toFinset with hW
    have hmem : ∀ w, w ∈ W ↔ w ∈ levelWords S 3 := fun w ↦ (finite_levelWords hS 3).mem_toFinset
    let F : FreeMonoid ι × FreeMonoid ι → (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O := fun x ↦
      Ideal.Quotient.mk 𝔦 (monomial (x.1 * x.2) 1) ⊗ₜ[ℤ] (coeff x.1 f * coeff x.2 g)
    have hF : ∀ x, F x ≠ 0 → x.1 * x.2 ∈ W := fun x hx ↦ by
      by_contra h
      refine hx ?_
      simp only [F, Ideal.Quotient.eq_zero_iff_mem.2
        (monomial_mem_of_not_mem_levelWords h𝔦 (fun h' ↦ h ((hmem _).2 h')) 1),
        TensorProduct.zero_tmul]
    calc ∑ w ∈ W, Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ[ℤ] coeff w (f * g)
        = ∑ w ∈ W, ∑ x ∈ W ×ˢ W with x.1 * x.2 = w, F x := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [coeff_mul, TensorProduct.tmul_sum]
          refine Finset.sum_congr (Finset.ext fun x ↦ ?_) fun x hx ↦ ?_
          · rw [Finset.HasMulAntidiagonal.mem_mulAntidiagonal, Finset.mem_filter,
              Finset.mem_product]
            refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
            have := mem_levelWords_of_mul (((hmem _).1 hw) |> (h ▸ ·))
            exact ⟨(hmem _).2 this.1, (hmem _).2 this.2⟩
          · simp only [F, (Finset.mem_filter.1 hx).2]
      _ = ∑ x ∈ W ×ˢ W with x.1 * x.2 ∈ W, F x := Finset.sum_fiberwise_eq_sum_filter _ _ _ _
      _ = ∑ x ∈ W ×ˢ W, F x := Finset.sum_filter_of_ne fun x _ hx ↦ hF x hx
      _ = (∑ w ∈ W, Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ[ℤ] coeff w f) *
            ∑ w ∈ W, Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ[ℤ] coeff w g := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, mk_monomial_mul]

/-- `levelExtend hS h𝔦 g` is the sum over `levelWords S 3` of the
`Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ coeff w g`. -/
theorem levelExtend_apply (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (g : WordSeries ι O) :
    levelExtend hS h𝔦 g = ∑ w ∈ (finite_levelWords hS 3).toFinset,
      Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ[ℤ] coeff w g :=
  rfl

/-- The reduction of the monomial `monomial w c`, for any word `w`. -/
theorem levelExtend_monomial (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (w : FreeMonoid ι) (c : O) :
    levelExtend hS h𝔦 (monomial w c) = Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ[ℤ] c := by
  classical
  rw [levelExtend_apply]
  by_cases hw : w ∈ levelWords S 3
  · rw [Finset.sum_eq_single w (fun v _ hv ↦ by
      simp only [coeff_monomial, hv, ↓reduceIte, TensorProduct.tmul_zero])
      (fun h ↦ absurd ((finite_levelWords hS 3).mem_toFinset.2 hw) h)]
    simp only [coeff_monomial, ↓reduceIte]
  · rw [Ideal.Quotient.eq_zero_iff_mem.2 (monomial_mem_of_not_mem_levelWords h𝔦 hw 1),
      TensorProduct.zero_tmul]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvw : v ≠ w := fun h ↦ hw (h ▸ (finite_levelWords hS 3).mem_toFinset.1 hv)
    simp only [coeff_monomial, hvw, ↓reduceIte, TensorProduct.tmul_zero]

/-- The reduction of the constant series `C c` is `1 ⊗ₜ c`. -/
theorem levelExtend_C (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (c : O) :
    levelExtend hS h𝔦 (C c : WordSeries ι O) = 1 ⊗ₜ[ℤ] c := by
  rw [show (C c : WordSeries ι O) = monomial 1 c from ext fun w ↦ by rw [coeff_C, coeff_monomial],
    levelExtend_monomial, show (monomial 1 1 : WordSeries ι ℤ_[p]) = 1 from
      ext fun w ↦ by rw [coeff_monomial, coeff_one], map_one]

/-- Multiplying by a constant series `C c` multiplies the reduction by `1 ⊗ₜ c`. -/
theorem levelExtend_C_mul (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (c : O)
    (g : WordSeries ι O) :
    levelExtend hS h𝔦 (C c * g) = (1 ⊗ₜ[ℤ] c) * levelExtend hS h𝔦 g := by
  rw [map_mul, levelExtend_C]

/-- Modulo `𝔦`, a series over `ℤ_[p]` is the sum of its monomials at the words of
`levelWords S 3`. -/
theorem mk_eq_sum (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (a : WordSeries ι ℤ_[p]) :
    Ideal.Quotient.mk 𝔦 a = ∑ w ∈ (finite_levelWords hS 3).toFinset,
      Ideal.Quotient.mk 𝔦 (monomial w (coeff w a)) := by
  classical
  rw [← map_sum, Ideal.Quotient.eq]
  refine h𝔦 fun v hv hvS ↦ ?_
  rw [coeff_sub, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq, (finite_levelWords hS 3).mem_toFinset.2 ⟨hv, hvS⟩,
    ↓reduceIte, sub_self]
  exact zero_mem _

section CharP

variable [CharP O (p ^ (M + 1))]

/-- A coefficient in `ℤ_[p]` moves across the tensor product through `padicToO p M`. -/
theorem mk_monomial_tmul_padicToO
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (w : FreeMonoid ι)
    (c : ℤ_[p]) :
    Ideal.Quotient.mk 𝔦 (monomial w 1) ⊗ₜ[ℤ] padicToO p M c =
      Ideal.Quotient.mk 𝔦 (monomial w c) ⊗ₜ[ℤ] (1 : O) := by
  classical
  have h1 : Ideal.Quotient.mk 𝔦 (monomial w c) =
      PadicInt.appr c (M + 1) • Ideal.Quotient.mk 𝔦 (monomial w 1) := by
    rw [← map_nsmul, Ideal.Quotient.eq]
    refine h𝔦 fun v _ _ ↦ ?_
    rw [coeff_sub, coeff_nsmul, coeff_monomial, coeff_monomial]
    split_ifs
    · rw [nsmul_eq_mul, mul_one]
      exact PadicInt.appr_spec (M + 1) c
    · rw [smul_zero, sub_zero]
      exact zero_mem _
  rw [h1, apply_eq_appr, ← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.smul_tmul,
    Nat.cast_smul_eq_nsmul, nsmul_one]

/-- On the series with coefficients in `ℤ_[p]`, the reduction is
`a ↦ Ideal.Quotient.mk 𝔦 a ⊗ₜ 1`. -/
theorem levelExtend_map_padicToO (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (a : WordSeries ι ℤ_[p]) :
    levelExtend hS h𝔦 (map (padicToO p M) a : WordSeries ι O) =
      Ideal.Quotient.mk 𝔦 a ⊗ₜ[ℤ] (1 : O) := by
  rw [levelExtend_apply, mk_eq_sum hS h𝔦, TensorProduct.sum_tmul]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [coeff_map, mk_monomial_tmul_padicToO h𝔦]

end CharP

end LevelExtend

section Naturality

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {S : Set ι} {M : ℕ} {O O' : Type*} [CommRing O]
  [CommRing O'] {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided]

/-- The map `(WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O →ₐ[ℤ] (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O'` induced by a
ring homomorphism `φ : O →+* O'` on the second factor. -/
def lTensorHom (φ : O →+* O') :
    (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O →ₐ[ℤ] (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O' :=
  Algebra.TensorProduct.map (AlgHom.id ℤ _) φ.toIntAlgHom

/-- `lTensorHom φ` applies `φ` to the second factor. -/
@[simp]
theorem lTensorHom_tmul (φ : O →+* O') (n : WordSeries ι ℤ_[p] ⧸ 𝔦) (o : O) :
    lTensorHom φ (n ⊗ₜ[ℤ] o) = n ⊗ₜ[ℤ] φ o :=
  rfl

/-- The reduction is natural in the coefficients: `lTensorHom φ` commutes with the coefficientwise
map `map φ`. -/
theorem levelExtend_map (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (φ : O →+* O')
    (g : WordSeries ι O) :
    lTensorHom φ (levelExtend hS h𝔦 g) = levelExtend hS h𝔦 (map φ g) := by
  simp only [levelExtend_apply, map_sum, lTensorHom_tmul, coeff_map]

/-- The reduction modulo a larger ideal `𝔦'` is the image of the reduction modulo `𝔦` under the
quotient map `Ideal.Quotient.factor h` on the first factor. -/
theorem levelExtend_factor (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦)
    {𝔦' : Ideal (WordSeries ι ℤ_[p])} [𝔦'.IsTwoSided]
    (h𝔦' : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦') (h : 𝔦 ≤ 𝔦')
    (g : WordSeries ι O) :
    Algebra.TensorProduct.map (Ideal.Quotient.factor h).toIntAlgHom (AlgHom.id ℤ O)
      (levelExtend hS h𝔦 g) = levelExtend hS h𝔦' g := by
  simp only [levelExtend_apply, map_sum, Algebra.TensorProduct.map_tmul, RingHom.toIntAlgHom_coe,
    Ideal.Quotient.factor_mk, AlgHom.id_apply]

end Naturality

/-! ## The Witt–Artin–Schreier sequence -/

section Injectivity

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {S : Set ι} {M : ℕ} {O : Type*} [CommRing O]
  [CharP O (p ^ (M + 1))] {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided]

/-- The quotient of A by an ideal containing the level ideal is killed by `p ^ (M + 1)`. -/
theorem pow_smul_eq_zero_of_le
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦)
    (n : WordSeries ι ℤ_[p] ⧸ 𝔦) : p ^ (M + 1) • n = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective n
  rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
  refine h𝔦 fun w _ _ ↦ ?_
  rw [coeff_nsmul, nsmul_eq_mul, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- If `n ↦ n ⊗ₜ 1` is injective on `WordSeries ι ℤ_[p] ⧸ 𝔦` (one half of the Witt–Artin–Schreier
sequence), a series over `ℤ_[p]` reduces to `0` exactly when it lies in `𝔦`. -/
theorem levelExtend_map_padicToO_eq_zero_iff (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦)
    (hinj : Function.Injective fun n : WordSeries ι ℤ_[p] ⧸ 𝔦 ↦ n ⊗ₜ[ℤ] (1 : O))
    (a : WordSeries ι ℤ_[p]) :
    levelExtend hS h𝔦 (map (padicToO p M) a : WordSeries ι O) = 0 ↔ a ∈ 𝔦 := by
  rw [levelExtend_map_padicToO, ← Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun h ↦ hinj (h.trans (TensorProduct.zero_tmul _ _).symm),
    fun h ↦ by rw [h, TensorProduct.zero_tmul]⟩

/-- If the elements fixed by `lTensorHom σO` are the `n ⊗ₜ 1` (the other half of the
Witt–Artin–Schreier sequence), every such element is the reduction of a series over `ℤ_[p]`. -/
theorem exists_eq_tmul_of_lTensorHom_eq (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (σO : O →+* O)
    (hker : ∀ x : (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O, lTensorHom σO x = x →
      ∃ n : WordSeries ι ℤ_[p] ⧸ 𝔦, x = n ⊗ₜ[ℤ] 1)
    {x : (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O} (hx : lTensorHom σO x = x) :
    ∃ a : WordSeries ι ℤ_[p], x = levelExtend hS h𝔦 (map (padicToO p M) a) := by
  obtain ⟨n, rfl⟩ := hker x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective n
  exact ⟨a, (levelExtend_map_padicToO hS h𝔦 a).symm⟩

end Injectivity

/-! ## Coefficients in the Witt vectors of a finite field -/

section WittBridge

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {S : Set ι} {M : ℕ} {O : Type*} [CommRing O]
  [CharP O (p ^ (M + 1))] {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided]
  {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}

local notation "𝕎" => WittVector p

/-- The reduction of the image of a series `g` over `𝕎 k` under `φ : 𝕎 k →+* O`, through the
components of `g` in the basis `traceBasis hN`. -/
theorem levelExtend_map_eq_sum (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (hN : Nat.card k = p ^ N0)
    (φ : 𝕎 k →+* O) (g : WordSeries ι (𝕎 k)) :
    levelExtend hS h𝔦 (map φ g) =
      ∑ r, Ideal.Quotient.mk 𝔦 (component hN r g) ⊗ₜ[ℤ] φ (traceBasis hN r) := by
  conv_lhs => rw [← sum_C_mul_extendCoeff_component hN g]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_C, levelExtend_C_mul, extendCoeff_eq_map, ← RingHom.comp_apply (map φ),
    ← map_comp, eq_padicToO p M (φ.comp (algebraMap ℤ_[p] (𝕎 k))), levelExtend_map_padicToO,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- A series over `𝕎 k` in the extension of scalars of `𝔦` reduces to `0`. -/
theorem levelExtend_map_eq_zero_of_mem (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (hN : Nat.card k = p ^ N0)
    (φ : 𝕎 k →+* O) {g : WordSeries ι (𝕎 k)} (hg : g ∈ extendIdeal hN 𝔦) :
    levelExtend hS h𝔦 (map φ g) = 0 := by
  rw [levelExtend_map_eq_sum hS h𝔦 hN]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (mem_extendIdeal.1 hg r), TensorProduct.zero_tmul]

end WittBridge

/-! ## Functionals on the quotient -/

section Dual

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {S : Set ι} {M : ℕ} {O O' : Type*} [CommRing O]
  [CharP O (p ^ (M + 1))] [CommRing O'] [CharP O' (p ^ (M + 1))]
  {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided]

local notation "𝕎" => WittVector p

/-- The map `(WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O →+ O` sending `n ⊗ₜ o` to the image of `μ n` in `O`
times `o`, for a homomorphism `μ : WordSeries ι ℤ_[p] ⧸ 𝔦 →+ ZMod (p ^ (M + 1))`. -/
def dualApply (μ : WordSeries ι ℤ_[p] ⧸ 𝔦 →+ ZMod (p ^ (M + 1))) :
    (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O →+ O :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mul.comp ((ZMod.castHom (dvd_refl _) O).toAddMonoidHom.comp μ))
    fun r m n ↦ by
      change ZMod.castHom (dvd_refl _) O (μ (r • m)) * n =
        ZMod.castHom (dvd_refl (p ^ (M + 1))) O (μ m) * (r • n)
      rw [map_zsmul, map_zsmul, smul_mul_assoc, mul_smul_comm]

/-- `dualApply μ (n ⊗ₜ o)` is the image of `μ n` in `O` times `o`. -/
theorem dualApply_tmul (μ : WordSeries ι ℤ_[p] ⧸ 𝔦 →+ ZMod (p ^ (M + 1)))
    (n : WordSeries ι ℤ_[p] ⧸ 𝔦) (o : O) :
    dualApply μ (n ⊗ₜ[ℤ] o) = ZMod.castHom (dvd_refl _) O (μ n) * o :=
  rfl

/-- `dualApply μ` commutes with the maps induced by ring homomorphisms `O →+* O'`. -/
theorem dualApply_lTensorHom (μ : WordSeries ι ℤ_[p] ⧸ 𝔦 →+ ZMod (p ^ (M + 1))) (φ : O →+* O')
    (x : (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O) :
    dualApply μ (lTensorHom φ x) = φ (dualApply μ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul n o =>
    rw [lTensorHom_tmul, dualApply_tmul, dualApply_tmul, map_mul,
      ← RingHom.comp_apply φ (ZMod.castHom _ O),
      Subsingleton.elim (φ.comp (ZMod.castHom (dvd_refl _) O)) (ZMod.castHom (dvd_refl _) O')]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `dualApply μ` is linear over the second factor. -/
theorem dualApply_mul_one_tmul (μ : WordSeries ι ℤ_[p] ⧸ 𝔦 →+ ZMod (p ^ (M + 1)))
    (x : (WordSeries ι ℤ_[p] ⧸ 𝔦) ⊗[ℤ] O) (o : O) :
    dualApply μ (x * (1 ⊗ₜ[ℤ] o)) = dualApply μ x * o := by
  induction x using TensorProduct.inductionOn with
  | tmul n o' => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, dualApply_tmul, dualApply_tmul,
      mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}

/-- If a series `g` over `𝕎 k` is not in the extension of scalars of `𝔦`, some homomorphism
`μ : WordSeries ι ℤ_[p] ⧸ 𝔦 →+ ZMod (p ^ (M + 1))` sends the reduction of its image under
`φ : 𝕎 k →+* O` to the image under `φ` of a Witt vector `γ` not divisible by `p ^ (M + 1)`: the
components of `g` are not all in `𝔦`, and the homomorphisms to `ZMod (p ^ (M + 1))` separate the
points of the quotient (`TauCeti.exists_addMonoidHom_zmod_apply_ne_zero`). -/
theorem exists_dualApply_ne_zero (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (hN : Nat.card k = p ^ N0)
    (φ : 𝕎 k →+* O) {g : WordSeries ι (𝕎 k)} (hg : g ∉ extendIdeal hN 𝔦) :
    ∃ μ : WordSeries ι ℤ_[p] ⧸ 𝔦 →+ ZMod (p ^ (M + 1)),
      dualApply μ (levelExtend hS h𝔦 (map φ g)) =
        φ (∑ r, ((μ (Ideal.Quotient.mk 𝔦 (component hN r g))).val : 𝕎 k) * traceBasis hN r) ∧
      ∑ r, ((μ (Ideal.Quotient.mk 𝔦 (component hN r g))).val : 𝕎 k) * traceBasis hN r ∉
        WittVector.wittKer p k (M + 1) := by
  classical
  obtain ⟨r, hr⟩ := not_forall.1 (mt mem_extendIdeal.2 hg)
  have : NeZero (p ^ (M + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨μ, hμ⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero (pow_smul_eq_zero_of_le h𝔦)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hr)
  refine ⟨μ, ?_, ?_⟩
  · rw [levelExtend_map_eq_sum hS h𝔦 hN, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [dualApply_tmul, map_mul, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val]
  · rw [WittVector.wittKer_eq_span, Ideal.mem_span_singleton']
    rintro ⟨δ, hδ⟩
    apply hμ
    have hγ : WittVector.trace hN ((∑ s, ((μ (Ideal.Quotient.mk 𝔦 (component hN s g))).val : 𝕎 k) *
        traceBasis hN s) * traceDualBasis hN r) =
          (μ (Ideal.Quotient.mk 𝔦 (component hN r g))).val := by
      rw [Finset.sum_mul, map_sum]
      simp only [← map_natCast (algebraMap ℤ_[p] (𝕎 k)), mul_assoc,
        WittVector.trace_algebraMap_mul, trace_traceBasis_mul_traceDualBasis, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hδ' : WittVector.trace hN (δ * (p : 𝕎 k) ^ (M + 1) * traceDualBasis hN r) =
        (p : ℤ_[p]) ^ (M + 1) * WittVector.trace hN (δ * traceDualBasis hN r) := by
      rw [show δ * (p : 𝕎 k) ^ (M + 1) * traceDualBasis hN r = algebraMap ℤ_[p] (𝕎 k)
        ((p : ℤ_[p]) ^ (M + 1)) * (δ * traceDualBasis hN r) by rw [map_pow, map_natCast]; ring,
        WittVector.trace_algebraMap_mul]
    rw [hδ, hγ] at hδ'
    have h2 := congrArg (PadicInt.toZModPow (M + 1)) hδ'
    rw [map_natCast, ZMod.natCast_zmod_val, map_mul, map_pow, map_natCast, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul] at h2
    exact h2

/-- A Witt vector not divisible by `p ^ (M + 1)` is congruent modulo `p ^ (M + 1)` to `p ^ j` times
a unit, for some `j ≤ M` (`WittVector.exists_eq_pow_p_mul'`). -/
theorem exists_eq_pow_mul_unit {γ : 𝕎 k} (hγ : γ ∉ WittVector.wittKer p k (M + 1)) :
    ∃ j ≤ M, ∃ γ0 : (𝕎 k)ˣ, γ - (p : 𝕎 k) ^ j * γ0 ∈ WittVector.wittKer p k (M + 1) := by
  have hγ0 : γ ≠ 0 := fun h ↦ hγ (h ▸ zero_mem _)
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' γ hγ0
  refine ⟨m, not_lt.1 fun hm ↦ hγ ?_, b, by rw [hb, sub_self]; exact zero_mem _⟩
  rw [WittVector.wittKer_eq_span, hb, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ hm).mul_right _

end Dual

/-! ## Stabilizers of solutions of Artin–Schreier equations -/

section Stabilizer

variable {G N N' : Type*} [AddCommGroup N] [AddCommGroup N'] (σN : N →+ N) (ρ : G → N →+ N)

/-- Let `σN` be an additive endomorphism of `N` and `ρ` an action on `N` fixing the elements fixed
by `σN`. If the right-hand sides `x - σN x` and `x' - σN x'` of two Artin–Schreier equations differ
by the coboundary `z - σN z` of a `ρ`-fixed `z`, then `x` and `x'` have the same stabilizer: indeed
`x - x' - z` is fixed by `σN`. -/
theorem stabilizer_eq_of_sub_sub_eq (hρ : ∀ y, σN y = y → ∀ g, ρ g y = y) {x x' z : N}
    (hz : ∀ g, ρ g z = z) (h : (x - σN x) - (x' - σN x') = z - σN z) (g : G) :
    ρ g x = x ↔ ρ g x' = x' := by
  have hy : σN (x - x' - z) = x - x' - z := by
    rw [map_sub, map_sub]
    calc σN x - σN x' - σN z = (x - x' - z) + ((z - σN z) - ((x - σN x) - (x' - σN x'))) := by
          abel
      _ = x - x' - z := by rw [h, sub_self, add_zero]
  have h2 := hρ _ hy g
  rw [map_sub, map_sub, hz] at h2
  have h3 : ρ g x - x = ρ g x' - x' :=
    calc ρ g x - x = (ρ g x - ρ g x' - z) - (x - x' - z) + (ρ g x' - x') := by abel
      _ = ρ g x' - x' := by rw [h2, sub_self, zero_add]
  rw [← sub_eq_zero, h3, sub_eq_zero]

/-- Replacing `y` by `σN^[u] y` changes it by a coboundary: `y - σN^[u] y` is `z - σN z` for the sum
`z` of the `σN^[j] y` with `j < u`. -/
theorem sub_iterate_eq (y : N) (u : ℕ) :
    y - (⇑σN)^[u] y = (∑ j ∈ Finset.range u, (⇑σN)^[j] y) -
      σN (∑ j ∈ Finset.range u, (⇑σN)^[j] y) := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  simp_rw [← Function.iterate_succ_apply' σN]
  rw [Finset.sum_range_sub', Function.iterate_zero_apply]

variable {σN ρ} in
/-- An equivariant map `μ` sends an element fixed by `ρ g` to one fixed by `ρ' g`. -/
theorem stabilizer_le_of_map (μ : N →+ N') (ρ' : G → N' →+ N')
    (hμ : ∀ g x, μ (ρ g x) = ρ' g (μ x)) {g : G} {x : N} (h : ρ g x = x) :
    ρ' g (μ x) = μ x := by
  rw [← hμ, h]

end Stabilizer

/-! ## Congruences modulo `𝔦` -/

section LevelKer

variable {p : ℕ} [Fact p.Prime] {ι : Type*} {S : Set ι} {M : ℕ} {O : Type*} [CommRing O]
  {𝔦 : Ideal (WordSeries ι ℤ_[p])} [𝔦.IsTwoSided]

variable (O) in
/-- The kernel of the reduction `levelExtend hS h𝔦`: the series over `O` congruent to `0` modulo
`𝔦`. -/
def levelKer (hS : S.Finite) (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) :
    Ideal (WordSeries ι O) :=
  RingHom.ker (levelExtend hS h𝔦)

/-- `levelKer O hS h𝔦` is two-sided, as a kernel. -/
instance instIsTwoSidedLevelKer (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) :
    (levelKer O hS h𝔦).IsTwoSided :=
  inferInstanceAs (RingHom.ker _).IsTwoSided

/-- A series lies in `levelKer O hS h𝔦` if and only if its reduction is `0`. -/
theorem mem_levelKer {hS : S.Finite}
    {h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦} {x : WordSeries ι O} :
    x ∈ levelKer O hS h𝔦 ↔ levelExtend hS h𝔦 x = 0 :=
  RingHom.mem_ker

/-- The image of an element of `𝔦` is congruent to `0` modulo `𝔦`. -/
theorem map_padicToO_mem_levelKer [CharP O (p ^ (M + 1))] (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) {a : WordSeries ι ℤ_[p]}
    (ha : a ∈ 𝔦) : map (padicToO p M) a ∈ levelKer O hS h𝔦 := by
  rw [mem_levelKer, levelExtend_map_padicToO, Ideal.Quotient.eq_zero_iff_mem.2 ha,
    TensorProduct.zero_tmul]

/-- A congruence modulo `𝔦` holds modulo every larger ideal. -/
theorem levelKer_mono (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦)
    {𝔦' : Ideal (WordSeries ι ℤ_[p])} [𝔦'.IsTwoSided]
    (h𝔦' : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦') (h : 𝔦 ≤ 𝔦') :
    levelKer O hS h𝔦 ≤ levelKer O hS h𝔦' := fun x hx ↦ by
  rw [mem_levelKer] at hx ⊢
  rw [← levelExtend_factor hS h𝔦 h𝔦' h, hx, map_zero]

/-- A congruence modulo `𝔦` is preserved by the coefficientwise map `map φ` of a ring homomorphism
`φ : O →+* O'`, by the naturality `levelExtend_map`. -/
theorem map_mem_levelKer {O' : Type*} [CommRing O'] (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (φ : O →+* O')
    {x : WordSeries ι O} (hx : x ∈ levelKer O hS h𝔦) : map φ x ∈ levelKer O' hS h𝔦 := by
  rw [mem_levelKer] at hx ⊢
  rw [← levelExtend_map, hx, map_zero]

/-- `levelKer O hS h𝔦` is stable under multiplication by constants on the left. -/
theorem C_mul_mem_levelKer {hS : S.Finite}
    {h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦} (c : O)
    {x : WordSeries ι O} (hx : x ∈ levelKer O hS h𝔦) : C c * x ∈ levelKer O hS h𝔦 :=
  Ideal.mul_mem_left _ _ hx

/-- `levelKer O hS h𝔦` is stable under multiplication by constants on the right. -/
theorem mul_C_mem_levelKer {hS : S.Finite}
    {h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦} (c : O)
    {x : WordSeries ι O} (hx : x ∈ levelKer O hS h𝔦) : x * C c ∈ levelKer O hS h𝔦 :=
  Ideal.mul_mem_right _ _ hx

/-- Modulo an ideal containing the augmentation ideal `filtration 1`, every series with constant
coefficient `0` is congruent to `0`. -/
theorem mem_levelKer_of_constantCoeff_eq_zero (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) (h1 : filtration 1 ≤ 𝔦)
    {y : WordSeries ι O} (hy : constantCoeff y = 0) : y ∈ levelKer O hS h𝔦 := by
  classical
  rw [mem_levelKer, levelExtend_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w = 1
  · rw [hw, ← constantCoeff_apply, hy, TensorProduct.tmul_zero]
  · have : monomial w 1 ∈ 𝔦 := h1 (mem_filtration_one_iff.2 (by
      simp only [constantCoeff_apply, coeff_monomial, Ne.symm hw, ↓reduceIte]))
    rw [Ideal.Quotient.eq_zero_iff_mem.2 this, TensorProduct.zero_tmul]

/-- A product of three series with constant coefficient `0` is congruent to `0` modulo `𝔦`: the cube
of the augmentation ideal vanishes modulo the level ideal. -/
theorem pow_three_mem_levelKer (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦) {x y z : WordSeries ι O}
    (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (hz : constantCoeff z = 0) :
    x * y * z ∈ levelKer O hS h𝔦 := by
  have h3 : x * y * z ∈ filtration 3 := mul_mem_filtration
    (mul_mem_filtration (mem_filtration_one_iff.2 hx) (mem_filtration_one_iff.2 hy))
    (mem_filtration_one_iff.2 hz)
  rw [mem_levelKer, levelExtend_apply]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [(mem_filtration _ 3).1 h3 w ((finite_levelWords hS 3).mem_toFinset.1 hw).1,
    TensorProduct.tmul_zero]

/-- The composite of the inclusion of `𝔦'` and the projection onto `A ⧸ 𝔦`, as a `ℤ`-linear map. -/
def idealToQuotient (𝔦 𝔦' : Ideal (WordSeries ι ℤ_[p])) [𝔦.IsTwoSided] :
    Submodule.restrictScalars ℤ 𝔦' →ₗ[ℤ] WordSeries ι ℤ_[p] ⧸ 𝔦 :=
  (Ideal.Quotient.mk 𝔦).toIntAlgHom.toLinearMap ∘ₗ Submodule.subtype _

/-- An element of `levelKer O hS h𝔦'`, for `𝔦 ≤ 𝔦'`, has an image in `(A ⧸ 𝔦) ⊗[ℤ] O` that comes
from `𝔦' ⊗[ℤ] O`, by the right exactness of the tensor product. -/
private theorem exists_rTensor_eq (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦)
    {𝔦' : Ideal (WordSeries ι ℤ_[p])} [𝔦'.IsTwoSided]
    (h𝔦' : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦') (h : 𝔦 ≤ 𝔦')
    {x : WordSeries ι O} (hx : x ∈ levelKer O hS h𝔦') :
    ∃ t : Submodule.restrictScalars ℤ 𝔦' ⊗[ℤ] O,
      LinearMap.rTensor O (idealToQuotient 𝔦 𝔦') t = levelExtend hS h𝔦 x := by
  let g : (WordSeries ι ℤ_[p] ⧸ 𝔦) →ₗ[ℤ] WordSeries ι ℤ_[p] ⧸ 𝔦' :=
    (Ideal.Quotient.factor h).toIntAlgHom.toLinearMap
  have hexact : Function.Exact (idealToQuotient 𝔦 𝔦') g := fun z ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨fun hz ↦ ⟨⟨a, Ideal.Quotient.eq_zero_iff_mem.1 hz⟩, rfl⟩, ?_⟩
    rintro ⟨⟨b, hb⟩, hba⟩
    change Ideal.Quotient.mk 𝔦 b = Ideal.Quotient.mk 𝔦 a at hba
    change Ideal.Quotient.factor h (Ideal.Quotient.mk 𝔦 a) = 0
    rw [← hba, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hb
  have hsurj : Function.Surjective g := Ideal.Quotient.factor_surjective h
  have hg : ∀ t, LinearMap.rTensor O g t =
      Algebra.TensorProduct.map (Ideal.Quotient.factor h).toIntAlgHom (AlgHom.id ℤ O) t :=
    fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a b => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
  obtain ⟨t, ht⟩ := (rTensor_exact O hexact hsurj (levelExtend hS h𝔦 x)).1 (by
    rw [hg, levelExtend_factor hS h𝔦 h𝔦' h, ← mem_levelKer]
    exact hx)
  exact ⟨t, ht⟩

/-- Products of elements of `𝔦₂ ⊗ O` and `𝔧 ⊗ O` lie in `𝔦 ⊗ O` when `𝔦₂ * 𝔧 ≤ 𝔦`. -/
private theorem rTensor_mul_rTensor_eq_zero {𝔦₂ 𝔧 : Ideal (WordSeries ι ℤ_[p])}
    (hprod : ∀ a ∈ 𝔦₂, ∀ b ∈ 𝔧, a * b ∈ 𝔦) (t₁ : Submodule.restrictScalars ℤ 𝔦₂ ⊗[ℤ] O)
    (t₂ : Submodule.restrictScalars ℤ 𝔧 ⊗[ℤ] O) :
    LinearMap.rTensor O (idealToQuotient 𝔦 𝔦₂) t₁ *
      LinearMap.rTensor O (idealToQuotient 𝔦 𝔧) t₂ = 0 := by
  induction t₁ using TensorProduct.inductionOn with
  | tmul a c =>
    induction t₂ using TensorProduct.inductionOn with
    | tmul b d =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      change (Ideal.Quotient.mk 𝔦 a.val * Ideal.Quotient.mk 𝔦 b.val) ⊗ₜ[ℤ] (c * d) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hprod a.val a.property b.val b.property),
        TensorProduct.zero_tmul]
    | add u v hu hv => rw [map_add, mul_add, hu, hv, add_zero]
  | add u v hu hv => rw [map_add, add_mul, hu, hv, add_zero]

/-- Congruences multiply: if `x` is congruent to `0` modulo `𝔦₂`, `y` modulo `𝔧`, and the products
of the elements of `𝔦₂` and `𝔧` lie in `𝔦`, then `x * y` is congruent to `0` modulo `𝔦`. No
inclusion between `𝔦` and `𝔦₂` or `𝔧` is needed. -/
theorem mul_mem_levelKer (hS : S.Finite)
    (h𝔦 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦)
    {𝔦₂ 𝔧 : Ideal (WordSeries ι ℤ_[p])} [𝔦₂.IsTwoSided] [𝔧.IsTwoSided]
    (h𝔦₂ : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔦₂)
    (h𝔧 : levelIdeal S (Ideal.span {(p : ℤ_[p]) ^ (M + 1)}) 3 ≤ 𝔧)
    (hprod : ∀ a ∈ 𝔦₂, ∀ b ∈ 𝔧, a * b ∈ 𝔦) {x y : WordSeries ι O}
    (hx : x ∈ levelKer O hS h𝔦₂) (hy : y ∈ levelKer O hS h𝔧) : x * y ∈ levelKer O hS h𝔦 := by
  have hprod' : ∀ a ∈ 𝔦₂ ⊔ 𝔦, ∀ b ∈ 𝔧 ⊔ 𝔦, a * b ∈ 𝔦 := fun a ha b hb ↦ by
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Submodule.mem_sup.1 hb
    rw [add_mul, mul_add, mul_add]
    exact add_mem (add_mem (hprod a₁ ha₁ b₁ hb₁) (𝔦.mul_mem_left _ hb₂))
      (add_mem (𝔦.mul_mem_right _ ha₂) (𝔦.mul_mem_right _ ha₂))
  obtain ⟨t₁, ht₁⟩ := exists_rTensor_eq hS h𝔦 (h𝔦₂.trans le_sup_left) le_sup_right
    (levelKer_mono hS h𝔦₂ (h𝔦₂.trans le_sup_left) le_sup_left hx)
  obtain ⟨t₂, ht₂⟩ := exists_rTensor_eq hS h𝔦 (h𝔧.trans le_sup_left) le_sup_right
    (levelKer_mono hS h𝔧 (h𝔧.trans le_sup_left) le_sup_left hy)
  rw [mem_levelKer, map_mul, ← ht₁, ← ht₂]
  exact rTensor_mul_rTensor_eq_zero hprod' t₁ t₂

end LevelKer

end LocalFieldReconstruction
