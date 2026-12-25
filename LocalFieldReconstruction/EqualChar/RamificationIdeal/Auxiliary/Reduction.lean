module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Commutator
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.ExplicitIdeal

/-!
# The reduction of X^c to one term

Let `K`, `P`, `d`, v0 and the two-sided ideal `𝔦` be as in the equation (4.6) for X^c
(`LocalFieldReconstruction.auxXc_sub_frobenius_equiv_auxR5`): for the image x of X^c =
`auxXc π P M d C v0` modulo `𝔦`, the Frobenius σ and the reduction Ψ = `auxReduce π P h𝔦`, the
difference x − σx is Ψ R modulo coboundaries, where R = `auxR5 P M d.hN C` is a sum of three sums.
Assume also that the extension of scalars of `𝔦` contains F_γ = `explicitGen d.hN γ` for γ > v0, the
inductive assumption in the proof of Theorem B. Then R may be replaced by the single term t₁^(−b)
F′_γ with γ = v0, where b = q v0 − m* and F′_γ is F_γ without the commutator terms with n₂ ≤ M − N*
([Abrashkin 2010, §4.7][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.auxMonomial n G`: the series t₁^n G of the Laurent model.
* `LocalFieldReconstruction.auxValues P M C`: the values γ of the terms of level `(C, M + 1)` of the
  F′_γ.
* `LocalFieldReconstruction.auxR5Lin P M hN C`: the sum of the t₁^(−qγ + m*) F′_γ over these values.
* `LocalFieldReconstruction.auxTop P M hN C v0`: its term t₁^(−b) F′_γ with γ = v0.

## Main statements

* `LocalFieldReconstruction.exists_auxExpand_auxEs_eq`: the linear part of the series E_s(a, ·).
* `LocalFieldReconstruction.pos_or_nsmul_D_mul_D_mem_extendIdeal`,
  `LocalFieldReconstruction.pos_or_nsmul_commutator_mem_extendIdeal`,
  `LocalFieldReconstruction.pos_or_nsmul_D_mem_extendIdeal`: Lemmas 4.6, 4.7 and 4.8 of the paper.
* `LocalFieldReconstruction.auxR5_sub_auxR5Lin_mem_auxNegligible`: R is equivalent to the sum of the
  t₁^(−qγ + m*) F′_γ.
* `LocalFieldReconstruction.explicitGenCut_sub_explicitGen_mem_extendIdeal`: Lemma 4.9 of the paper,
  F′_γ ≡ F_γ for γ ≥ v0.
* `LocalFieldReconstruction.auxR5_sub_auxTop_mem_auxNegligible`,
  `LocalFieldReconstruction.auxXc_sub_frobenius_equiv_auxTop`: only the term with γ = v0 remains.
* `LocalFieldReconstruction.auxXc_fixed_of_mem`: if the extension of scalars of `𝔦` contains F′_γ
  for γ = v0, then x is fixed by Γ₁ = `auxGaloisGroup π P`.
* `LocalFieldReconstruction.mem_auxValues_of_explicitGenCut_notMem`,
  `LocalFieldReconstruction.exists_q_mul_eq_of_mem_auxValues`: otherwise v0 is one of the values,
  and q v0 is an integer divisible by `p`.

## Implementation notes

* v0 is a real number and F_γ is defined for rational γ, so that a statement on F_γ with γ = v0 is
  quantified over the `γ : ℚ` with `(γ : ℝ) = v0`; for an irrational v0 the term `auxTop` is `0`.
  The exponent −qγ + m* is `-P.breakIndex γ`.
* R has only terms of level `(C, M + 1)`, so that F′_γ enters `auxR5Lin` and `auxTop` through its
  terms of that level, `explicitGenCutLevel hN C (M + 1) (M - P.Nstar) γ`. Modulo `𝔦` this makes no
  difference (`LocalFieldReconstruction.explicitGenCut_mem_extendIdeal_iff_of_level`).
* Lemmas 4.6 to 4.8 are stated for the square of Θ* = t₁^(m*) alone, as an alternative: either its
  term has a positive exponent of t₁, and then so have the terms of the higher powers of Θ*, or its
  coefficient lies in the extension of scalars of `𝔦`. The exponent `0` falls under the second case,
  so that no constant term remains.
* The inductive assumption is about the elements F_γ, not about the ideal A(v0+) they generate, so
  that no closure of ideals is involved. The products of `ramificationIdeal d v0` with the
  augmentation ideal are taken on both sides, as the commutators need.
* The paper concludes with p F_γ ∈ B_k^(v0+) for γ = v0, which it does not prove. It is not used
  here.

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

/-! ## The extension of scalars -/

section Extend

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ}
  (hN : Nat.card k = p ^ N0)

/-- If the products of the elements of `𝔞` with the elements of `𝔟` lie in `𝔠`, then the products of
the elements of the extensions of scalars of `𝔞` and `𝔟` lie in the extension of scalars of `𝔠`. -/
theorem mul_mem_extendIdeal_of_mul_mem {ι : Type*} {𝔞 𝔟 𝔠 : Ideal (WordSeries ι ℤ_[p])}
    (hprod : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b ∈ 𝔠) {x y : WordSeries ι (WittVector p k)}
    (hx : x ∈ extendIdeal hN 𝔞) (hy : y ∈ extendIdeal hN 𝔟) : x * y ∈ extendIdeal hN 𝔠 := fun t ↦ by
  rw [component_mul]
  exact sum_mem fun r _ ↦ sum_mem fun s _ ↦ 𝔠.smul_of_tower_mem _ (hprod _ (hx r) _ (hy s))

/-- Above `magnusLevelIdeal C M n`, the extension of scalars contains `explicitGenCut hN N γ` if and
only if it contains its terms of level `(C, M)`, `explicitGenCutLevel hN C M N γ`. -/
theorem explicitGenCut_mem_extendIdeal_iff_of_level {C M n : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)}
    (h : magnusLevelIdeal C M n ≤ 𝔦) (N : ℤ) (γ : ℚ) :
    explicitGenCut hN N γ ∈ extendIdeal hN 𝔦 ↔
      explicitGenCutLevel hN C M N γ ∈ extendIdeal hN 𝔦 := by
  have hd := extendIdeal_mono hN h ((extendIdeal_levelIdeal hN _ _ _).ge
    (explicitGenCut_sub_explicitGenCutLevel_mem_levelIdeal hN C M n N γ))
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · have h' := sub_mem hF hd
    rwa [sub_sub_cancel] at h'
  · have h' := add_mem hd hF
    rwa [sub_add_cancel] at h'

/-- If the extension of scalars of an ideal contains `p ^ s • W`, then it contains W times the
constant p^s a. -/
private theorem C_mul_mem_of_nsmul_mem {ι : Type*} {𝔞 : Ideal (WordSeries ι ℤ_[p])}
    {W : WordSeries ι (WittVector p k)} {s : ℕ} (h : p ^ s • W ∈ extendIdeal hN 𝔞) (a : ℕ) :
    WordSeries.C ((p : WittVector p k) ^ s * (a : WittVector p k)) * W ∈ extendIdeal hN 𝔞 := by
  have h' := C_mul_mem_extendIdeal hN (a : WittVector p k) h
  rwa [nsmul_eq_mul, ← mul_assoc, map_natCast, ← Nat.cast_mul, ← map_natCast WordSeries.C, mul_comm,
    Nat.cast_mul, Nat.cast_pow] at h'

/-- If the extension of scalars of an ideal contains W times the constant p^s a, for `a` prime to
`p`, then it contains `p ^ s • W`: the integer `a` is a unit of the Witt vectors. -/
private theorem nsmul_mem_of_C_mul_mem {ι : Type*} {𝔞 : Ideal (WordSeries ι ℤ_[p])}
    {W : WordSeries ι (WittVector p k)} {s : ℕ} (a : PrimeToPNat p)
    (h : WordSeries.C ((p : WittVector p k) ^ s * ((a : ℕ) : WittVector p k)) * W ∈
      extendIdeal hN 𝔞) : p ^ s • W ∈ extendIdeal hN 𝔞 := by
  have ha : IsUnit ((a : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr a.not_dvd))
  obtain ⟨u, hu⟩ : IsUnit ((a : ℕ) : WittVector p k) := by
    simpa using ha.map (algebraMap ℤ_[p] (WittVector p k))
  have h' := C_mul_mem_extendIdeal hN (↑u⁻¹ : WittVector p k) h
  rwa [← mul_assoc, ← map_mul, ← hu, mul_left_comm, Units.inv_mul, mul_one, ← Nat.cast_pow,
    map_natCast, ← nsmul_eq_mul] at h'

end Extend

/-! ## The series t₁^n G -/

section Monomial

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] {ι : Type*}

/-- The series t₁^n G of the Laurent model, for an integer `n` and a series `G` over the Witt
vectors of `k`; the Laurent variable stands for the uniformizer t₁ of the auxiliary field. -/
def auxMonomial (n : ℤ) : WordSeries ι (WittVector p k) →+ WordSeries ι (WittVector p k)⸨X⸩ :=
  (AddMonoidHom.mulLeft (WordSeries.C (HahnSeries.single n 1))).comp
    (WordSeries.map HahnSeries.C).toAddMonoidHom

/-- `auxMonomial n G` is the constant `HahnSeries.single n 1` times the image of `G`. -/
theorem auxMonomial_apply (n : ℤ) (G : WordSeries ι (WittVector p k)) : auxMonomial n G =
    WordSeries.C (HahnSeries.single n 1) * WordSeries.map HahnSeries.C G :=
  rfl

/-- For `0 < n` and a power series `f` in t₁, the series t₁^n f G lies in `orderGE 1`. -/
private theorem C_single_mul_mul_map_C_mem_orderGE {n : ℤ} (hn : 0 < n)
    (f : PowerSeries (WittVector p k)) (G : WordSeries ι (WittVector p k)) :
    WordSeries.C (HahnSeries.single n 1 * HahnSeries.ofPowerSeries ℤ _ f) *
      WordSeries.map HahnSeries.C G ∈ orderGE 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((1 + m : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  refine mem_orderGE.2 fun w ↦ ⟨PowerSeries.X ^ m * f * PowerSeries.C (WordSeries.coeff w G), ?_⟩
  rw [WordSeries.coeff_C_mul, WordSeries.coeff_map, ← HahnSeries.ofPowerSeries_X_pow,
    ← HahnSeries.ofPowerSeries_C, ← map_mul, ← map_mul, pow_add]
  ring_nf

/-- For `0 < n`, the series t₁^n G lies in `orderGE 1`. -/
theorem auxMonomial_mem_orderGE {n : ℤ} (hn : 0 < n) (G : WordSeries ι (WittVector p k)) :
    auxMonomial n G ∈ orderGE 1 := by
  simpa [auxMonomial_apply] using C_single_mul_mul_map_C_mem_orderGE hn 1 G

end Monomial

/-! ## The linear part of E_s -/

section Linear

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] (P : AuxData p)

/-- The linear part of the series E_s(a, ·), at Θ* = t₁^(m*): E_s(a, Θ*) = p^s a Θ* + p^s Θ*² g(Θ*)
for a power series `g` over `ℤ_[p]` ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem exists_auxExpand_auxEs_eq (a s : ℕ) : ∃ g : PowerSeries ℤ_[p],
    auxExpand k P (P.auxEs a s) =
      ((p ^ s * a : ℕ) : (WittVector p k)⸨X⸩) * HahnSeries.single (P.mstar : ℤ) 1 +
        ((p ^ s : ℕ) : (WittVector p k)⸨X⸩) *
          (HahnSeries.single (2 * P.mstar : ℤ) 1 * auxExpand k P g) := by
  obtain ⟨h, hh⟩ := P.pow_dvd_auxEs a s
  have hps : (p : ℤ_[p]) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hcoeff (i : ℕ) :
      PowerSeries.coeff i (P.auxEs a s) = (p : ℤ_[p]) ^ s * PowerSeries.coeff i h := by
    rw [hh, ← map_natCast (PowerSeries.C (R := ℤ_[p])), ← map_pow, PowerSeries.coeff_C_mul]
  have h0 : PowerSeries.coeff 0 h = 0 := by
    have := hcoeff 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, P.constantCoeff_auxEs] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hps
  have h1 : PowerSeries.coeff 1 h = a :=
    mul_left_cancel₀ hps ((hcoeff 1).symm.trans (P.coeff_one_auxEs a s))
  obtain ⟨g, hg⟩ : (PowerSeries.X : PowerSeries ℤ_[p]) ^ 2 ∣
      h - (a : PowerSeries ℤ_[p]) * PowerSeries.X := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [← map_natCast (PowerSeries.C (R := ℤ_[p])), map_sub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    interval_cases m <;> simp [h0, h1]
  have hX : auxExpand k P PowerSeries.X = HahnSeries.single (P.mstar : ℤ) 1 := by
    rw [auxExpand_apply, PowerSeries.map_X, PowerSeries.expand_X, HahnSeries.ofPowerSeries_X_pow]
  refine ⟨g, ?_⟩
  rw [hh, sub_eq_iff_eq_add.1 hg, map_mul, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast,
    map_natCast, hX, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
  push_cast
  ring

end Linear

/-! ## The terms of the F′_γ at a finite level -/

section Terms

variable {p : ℕ} [hp : Fact p.Prime]

/-- The linear terms of level `(C, M)`. -/
def levelTerms1 (p C M : ℕ) : Finset (FTerm1 p) :=
  (Finset.range M ×ˢ (PrimeToPNat.finite_setOf_le p C).toFinset).preimage (fun x ↦ (x.s, x.a))
    (Function.Injective.injOn fun _ _ h ↦ FTerm1.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

omit hp in
private theorem mem_levelTerms1 {C M : ℕ} {x : FTerm1 p} :
    x ∈ levelTerms1 p C M ↔ x.IsLevel C M := by
  rw [levelTerms1, Finset.mem_preimage, Finset.mem_product, Finset.mem_range,
    Set.Finite.mem_toFinset]
  exact and_comm

omit hp in
/-- A sum over the parameters of the linear terms of level `(C, M)` is a sum over these terms. -/
private theorem sum_levelTerms1 {B : Type*} [AddCommMonoid B] {C M : ℕ}
    (f : ℕ → PrimeToPNat p → B) :
    ∑ s ∈ Finset.range M, ∑ a ∈ (PrimeToPNat.finite_setOf_le p C).toFinset, f s a =
      ∑ x ∈ levelTerms1 p C M, f x.s x.a := by
  rw [← Finset.sum_product']
  exact (Finset.sum_preimage (fun x : FTerm1 p ↦ (x.s, x.a)) _ _ (fun y ↦ f y.1 y.2)
    fun y _ hy ↦ absurd ⟨⟨y.2, y.1⟩, rfl⟩ hy).symm

/-- The quadratic terms of level `(C, M)`. -/
def levelTerms2 (p C M : ℕ) : Finset (FTerm2 p) :=
  (Finset.range M ×ˢ ((PrimeToPNat.finite_setOf_le p C).toFinset ×ˢ
    (PrimeToPNat.finite_setOf_le p C).toFinset)).preimage (fun x ↦ (x.n, x.a₁, x.a₂))
    (Function.Injective.injOn fun _ _ h ↦ FTerm2.ext (congrArg (·.2.1) h) (congrArg (·.2.2) h)
      (congrArg (·.1) h))

omit hp in
private theorem mem_levelTerms2 {C M : ℕ} {x : FTerm2 p} :
    x ∈ levelTerms2 p C M ↔ x.IsLevel C M := by
  rw [levelTerms2, Finset.mem_preimage, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  exact and_comm.trans and_assoc

omit hp in
/-- The analogue of `sum_levelTerms1` for the quadratic terms. -/
private theorem sum_levelTerms2 {B : Type*} [AddCommMonoid B] {C M : ℕ}
    (f : ℕ → PrimeToPNat p → PrimeToPNat p → B) :
    ∑ s ∈ Finset.range M, ∑ a₁ ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
        ∑ a₂ ∈ (PrimeToPNat.finite_setOf_le p C).toFinset, f s a₁ a₂ =
      ∑ x ∈ levelTerms2 p C M, f x.n x.a₁ x.a₂ := by
  simp only [← Finset.sum_product' (PrimeToPNat.finite_setOf_le p C).toFinset]
  rw [← Finset.sum_product']
  exact (Finset.sum_preimage (fun x : FTerm2 p ↦ (x.n, x.a₁, x.a₂)) _ _
    (fun y ↦ f y.1 y.2.1 y.2.2) fun y _ hy ↦ absurd ⟨⟨y.2.1, y.2.2, y.1⟩, rfl⟩ hy).symm

/-- The commutator terms of level `(C, M)` with exponent `FTerm3.n₂` above `N`. -/
def cutTerms3 (p C M : ℕ) (N : ℤ) : Finset (FTerm3 p) :=
  ((Finset.range M).sigma fun n₁ ↦ Finset.Ioo N n₁ ×ˢ
    ((PrimeToPNat.finite_setOf_le p C).toFinset ×ˢ
      (PrimeToPNat.finite_setOf_le p C).toFinset)).preimage
    (fun x ↦ ⟨x.n₁, x.n₂, x.a₁, x.a₂⟩)
    (Function.Injective.injOn fun x y h ↦ by
      rw [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, Prod.mk.injEq] at h
      exact FTerm3.ext h.2.2.1 h.2.2.2 h.1 h.2.1)

omit hp in
private theorem mem_cutTerms3 {C M : ℕ} {N : ℤ} {x : FTerm3 p} :
    x ∈ cutTerms3 p C M N ↔ x.IsLevel C M ∧ N < x.n₂ := by
  rw [cutTerms3, Finset.mem_preimage, Finset.mem_sigma, Finset.mem_product, Finset.mem_product,
    Finset.mem_range, Finset.mem_Ioo, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  exact ⟨fun h ↦ ⟨⟨h.2.2.1, h.2.2.2, h.1⟩, h.2.1.1⟩, fun h ↦ ⟨h.1.2.2, ⟨h.2, x.lt⟩, h.1.1, h.1.2.1⟩⟩

omit hp in
/-- The analogue of `sum_levelTerms1` for the commutator terms with exponent `FTerm3.n₂` above
`N`. -/
private theorem sum_cutTerms3 {B : Type*} [AddCommMonoid B] {C M : ℕ} {N : ℤ}
    (f : ℕ → ℤ → PrimeToPNat p → PrimeToPNat p → B) :
    ∑ n₁ ∈ Finset.range M, ∑ n₂ ∈ Finset.Ioo N n₁,
        ∑ a₁ ∈ (PrimeToPNat.finite_setOf_le p C).toFinset,
        ∑ a₂ ∈ (PrimeToPNat.finite_setOf_le p C).toFinset, f n₁ n₂ a₁ a₂ =
      ∑ x ∈ cutTerms3 p C M N, f x.n₁ x.n₂ x.a₁ x.a₂ := by
  simp only [← Finset.sum_product' (PrimeToPNat.finite_setOf_le p C).toFinset]
  simp only [← Finset.sum_product' (Finset.Ioo N _)]
  rw [Finset.sum_sigma']
  exact (Finset.sum_preimage
    (fun x : FTerm3 p ↦ (⟨x.n₁, x.n₂, x.a₁, x.a₂⟩ :
      Σ _ : ℕ, ℤ × PrimeToPNat p × PrimeToPNat p)) _ _
    (fun y ↦ f y.1 y.2.1 y.2.2.1 y.2.2.2) fun y hy hy' ↦
      absurd ⟨⟨y.2.2.1, y.2.2.2, y.1, y.2.1, by
        rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_Ioo] at hy
        exact hy.2.1.2⟩, rfl⟩ hy').symm

variable (P : AuxData p) (M C : ℕ)

/-- The values γ of the terms of level `(C, M + 1)` of the F′_γ: only the commutator terms with n₂ >
M − N* are allowed. These are finitely many rational numbers. -/
def auxValues : Finset ℚ :=
  (levelTerms1 p C (M + 1)).image FTerm1.value ∪
    ((levelTerms2 p C (M + 1)).image FTerm2.value ∪
      (cutTerms3 p C (M + 1) ((M : ℤ) - P.Nstar)).image FTerm3.value)

variable {P M C}

omit hp in
/-- A rational number lies in `auxValues P M C` if and only if it is the value of a linear or
quadratic term of level `(C, M + 1)`, or of a commutator term of that level with n₂ > M − N*. -/
theorem mem_auxValues {γ : ℚ} : γ ∈ auxValues P M C ↔
    (∃ x : FTerm1 p, x.IsLevel C (M + 1) ∧ x.value = γ) ∨
      (∃ x : FTerm2 p, x.IsLevel C (M + 1) ∧ x.value = γ) ∨
        ∃ x : FTerm3 p, (x.IsLevel C (M + 1) ∧ (M : ℤ) - P.Nstar < x.n₂) ∧ x.value = γ := by
  simp only [auxValues, Finset.mem_union, Finset.mem_image, mem_levelTerms1, mem_levelTerms2,
    mem_cutTerms3]

/-- The elements of `auxValues P M C` are at least `1`. -/
theorem one_le_of_mem_auxValues {γ : ℚ} (hγ : γ ∈ auxValues P M C) : 1 ≤ γ := by
  rcases mem_auxValues.1 hγ with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ <;> exact x.one_le_value

/-- For `γ` in `auxValues P M C`, the product of q = `P.q` and `γ` is an integer divisible by `p`.
For γ = v0 this is what the lemmas on `LocalFieldReconstruction.AuxData.breakIndex` assume, so that
b = q v0 − m* is an integer prime to `p` ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem exists_q_mul_eq_of_mem_auxValues {γ : ℚ} (hγ : γ ∈ auxValues P M C) :
    ∃ k : ℤ, (P.q : ℝ) * (γ : ℝ) = k ∧ (p : ℤ) ∣ k := by
  rcases mem_auxValues.1 hγ with ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ | ⟨x, hx, rfl⟩
  · exact P.q_mul_value1_eq x
  · exact P.q_mul_value2_eq x
  · exact P.q_mul_value3_eq x hx.2

omit hp in
/-- For admissible parameters, the elements of `auxValues P M C` below v0 are at most v0 − δ. -/
theorem IsAuxAdmissible.le_sub_of_mem_auxValues {N0 : ℕ} {v0 δ : ℝ}
    (h : IsAuxAdmissible P N0 C M v0 δ) {γ : ℚ} (hγ : γ ∈ auxValues P M C) (hlt : (γ : ℝ) < v0) :
    (γ : ℝ) ≤ v0 - δ := by
  rcases mem_auxValues.1 hγ with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, ⟨hx, -⟩, rfl⟩
  · have e : (x.value : ℝ) = (p : ℝ) ^ (x.s : ℤ) * ((x.a : ℕ) : ℝ) := by simp [FTerm1.value]
    rw [e] at hlt ⊢
    exact h.sep_one _ x.a.coe_pos hx.1 _ hlt
  · have e : (x.value : ℝ) =
        (p : ℝ) ^ (x.n : ℤ) * ((x.a₁ : ℕ) : ℝ) + (p : ℝ) ^ (x.n : ℤ) * ((x.a₂ : ℕ) : ℝ) := by
      simp [FTerm2.value, mul_add]
    rw [e] at hlt ⊢
    exact h.sep_two _ _ x.a₁.coe_pos hx.1 x.a₂.coe_pos hx.2.1 _ _ hlt
  · have e : (x.value : ℝ) =
        (p : ℝ) ^ (x.n₁ : ℤ) * ((x.a₁ : ℕ) : ℝ) + (p : ℝ) ^ x.n₂ * ((x.a₂ : ℕ) : ℝ) := by
      simp [FTerm3.value]
    rw [e] at hlt ⊢
    exact h.sep_two _ _ x.a₁.coe_pos hx.1 x.a₂.coe_pos hx.2.1 _ _ hlt

omit hp in
/-- For admissible parameters, a value p^s a below v0, with a ≤ C, is at most v0 − δ. -/
private theorem IsAuxAdmissible.pow_mul_le {N0 : ℕ} {v0 δ : ℝ} (h : IsAuxAdmissible P N0 C M v0 δ)
    {a : PrimeToPNat p} (ha : (a : ℕ) ≤ C) {s : ℕ} (hs : ¬v0 ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ)) :
    (p : ℝ) ^ s * ((a : ℕ) : ℝ) ≤ v0 - δ := by
  rw [← zpow_natCast] at hs ⊢
  exact h.sep_one _ a.coe_pos ha s (not_le.1 hs)

variable {k : Type*} [Field k] [Finite k] [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0)

/-- If `γ ≠ 0` is not in `auxValues P M C`, then F′_γ has no term of level `(C, M + 1)`. -/
theorem explicitGenCutLevel_eq_zero_of_notMem_auxValues {γ : ℚ} (hγ : γ ≠ 0)
    (h : γ ∉ auxValues P M C) :
    explicitGenCutLevel hN C (M + 1) ((M : ℤ) - P.Nstar) γ = 0 := by
  rw [mem_auxValues, not_or, not_or] at h
  have e1 : (FTerm1.fiber p γ).filter (FTerm1.IsLevel C (M + 1)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦ h.1 ⟨x, hl, FTerm1.mem_fiber.1 hx⟩
  have e2 : (FTerm2.fiber p γ).filter (FTerm2.IsLevel C (M + 1)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦ h.2.1 ⟨x, hl, FTerm2.mem_fiber.1 hx⟩
  have e3 : ((FTerm3.fiber p γ).filter fun x ↦ (M : ℤ) - P.Nstar < x.n₂).filter
      (FTerm3.IsLevel C (M + 1)) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx hl ↦ h.2.2 ⟨x, ⟨hl, (Finset.mem_filter.1 hx).2⟩,
      FTerm3.mem_fiber.1 (Finset.mem_filter.1 hx).1⟩
  rw [explicitGenCutLevel, ite_eq_right hγ, e1, e2, e3, explicitGenOf]
  simp

/-- If the extension of scalars of an ideal above `magnusLevelIdeal C (M + 1) n` does not contain
F′_γ, for `γ ≠ 0`, then `γ` is the value of a term of level `(C, M + 1)` of F′_γ. For γ = v0,
`LocalFieldReconstruction.exists_q_mul_eq_of_mem_auxValues` then gives the integer b = q v0 − m*
prime to `p` ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem mem_auxValues_of_explicitGenCut_notMem {n : ℕ} {𝔦 : Ideal (magnusAlgebra p N0)}
    (h𝔦 : magnusLevelIdeal C (M + 1) n ≤ 𝔦) {γ : ℚ} (hγ : γ ≠ 0)
    (hF : explicitGenCut hN ((M : ℤ) - P.Nstar) γ ∉ extendIdeal hN 𝔦) : γ ∈ auxValues P M C := by
  by_contra h
  refine hF ((explicitGenCut_mem_extendIdeal_iff_of_level hN h𝔦 _ γ).2 ?_)
  rw [explicitGenCutLevel_eq_zero_of_notMem_auxValues hN hγ h]
  exact zero_mem _

end Terms

/-! ## The sum over the values -/

section Sum

variable {p : ℕ} [hp : Fact p.Prime] (P : AuxData p) (M : ℕ) {k : Type*} [Field k] [Finite k]
  [CharP k p] {N0 : ℕ} (hN : Nat.card k = p ^ N0) (C : ℕ)

/-- The sum of the t₁^(−qγ + m*) F′_γ over the values γ in `auxValues P M C`, each F′_γ with only
its terms of level `(C, M + 1)`. It is what remains of the right side R = `auxR5 P M hN C` of (4.6)
when each E_s(a, Θ*) is replaced by its linear part p^s a Θ*
([Abrashkin 2010, §4.7][Abrashkin2010]). -/
def auxR5Lin : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  ∑ γ ∈ auxValues P M C, auxMonomial (-P.breakIndex γ)
    (explicitGenCutLevel hN C (M + 1) ((M : ℤ) - P.Nstar) γ)

/-- A finite sum, regrouped by the values `v x` of its indices. -/
private theorem sum_sum_fiber {τ B : Type*} [AddCommMonoid B] {S : Finset τ} {v : τ → ℚ}
    {Γ : Finset ℚ} (hS : ∀ x ∈ S, v x ∈ Γ) {F : ℚ → Finset τ}
    (hF : ∀ γ x, x ∈ F γ ↔ x ∈ S ∧ v x = γ) (f : ℚ → τ → B) :
    ∑ γ ∈ Γ, ∑ x ∈ F γ, f γ x = ∑ x ∈ S, f (v x) x := by
  rw [← Finset.sum_fiberwise_of_maps_to hS]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [show F γ = S.filter (v · = γ) from Finset.ext fun x ↦ by rw [hF, Finset.mem_filter]]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]

/-- `auxR5Lin P M hN C` as a sum over the terms of the F′_γ. -/
private theorem auxR5Lin_eq : auxR5Lin P M hN C =
    ∑ x ∈ levelTerms1 p C (M + 1), auxMonomial (-P.breakIndex x.value) (fTerm1 hN x) -
      ∑ x ∈ levelTerms2 p C (M + 1), auxMonomial (-P.breakIndex x.value) (fTerm2 hN x) -
      ∑ x ∈ cutTerms3 p C (M + 1) ((M : ℤ) - P.Nstar),
        auxMonomial (-P.breakIndex x.value) (fTerm3 hN x) := by
  have h (γ : ℚ) (hγ : γ ∈ auxValues P M C) : auxMonomial (-P.breakIndex γ)
      (explicitGenCutLevel hN C (M + 1) ((M : ℤ) - P.Nstar) γ) =
      ∑ x ∈ (FTerm1.fiber p γ).filter (FTerm1.IsLevel C (M + 1)),
          auxMonomial (-P.breakIndex γ) (fTerm1 hN x) -
        ∑ x ∈ (FTerm2.fiber p γ).filter (FTerm2.IsLevel C (M + 1)),
          auxMonomial (-P.breakIndex γ) (fTerm2 hN x) -
        ∑ x ∈ ((FTerm3.fiber p γ).filter fun x ↦ (M : ℤ) - P.Nstar < x.n₂).filter
          (FTerm3.IsLevel C (M + 1)), auxMonomial (-P.breakIndex γ) (fTerm3 hN x) := by
    rw [explicitGenCutLevel, ite_eq_right (zero_lt_one.trans_le (one_le_of_mem_auxValues hγ)).ne',
      explicitGenOf, map_sub, map_sub, map_sum, map_sum, map_sum]
  rw [auxR5Lin, Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_sum_fiber (S := levelTerms1 p C (M + 1)) (v := FTerm1.value) ?_ ?_
      fun γ x ↦ auxMonomial (-P.breakIndex γ) (fTerm1 hN x),
    sum_sum_fiber (S := levelTerms2 p C (M + 1)) (v := FTerm2.value) ?_ ?_
      fun γ x ↦ auxMonomial (-P.breakIndex γ) (fTerm2 hN x),
    sum_sum_fiber (S := cutTerms3 p C (M + 1) ((M : ℤ) - P.Nstar)) (v := FTerm3.value) ?_ ?_
      fun γ x ↦ auxMonomial (-P.breakIndex γ) (fTerm3 hN x)]
  · exact fun x hx ↦ mem_auxValues.2 (.inr (.inr ⟨x, mem_cutTerms3.1 hx, rfl⟩))
  · intro γ x
    rw [Finset.mem_filter, Finset.mem_filter, FTerm3.mem_fiber, mem_cutTerms3]
    tauto
  · exact fun x hx ↦ mem_auxValues.2 (.inr (.inl ⟨x, mem_levelTerms2.1 hx, rfl⟩))
  · intro γ x
    rw [Finset.mem_filter, FTerm2.mem_fiber, mem_levelTerms2, and_comm]
  · exact fun x hx ↦ mem_auxValues.2 (.inl ⟨x, mem_levelTerms1.1 hx, rfl⟩)
  · intro γ x
    rw [Finset.mem_filter, FTerm1.mem_fiber, mem_levelTerms1, and_comm]

/-- The right side R = `auxR5 P M hN C` of (4.6) as a sum over the same terms. -/
private theorem auxR5_reindex : auxR5 P M hN C =
    ∑ x ∈ levelTerms1 p C (M + 1),
        WordSeries.C (HahnSeries.single (-((x.a * P.q * p ^ x.s : ℕ) : ℤ)) 1 *
          auxExpand k P (P.auxEs x.a x.s)) * auxD hN x.a x.s -
      ∑ x ∈ levelTerms2 p C (M + 1),
        WordSeries.C (HahnSeries.single (-(((x.a₁ + x.a₂ : ℕ) * P.q * p ^ x.n : ℕ) : ℤ)) 1 *
          auxExpand k P (P.auxEs x.a₁ x.n)) * (auxD hN x.a₁ x.n * auxD hN x.a₂ x.n) -
      ∑ x ∈ cutTerms3 p C (M + 1) ((M : ℤ) - P.Nstar),
        WordSeries.C (HahnSeries.single (-((x.a₁ * p ^ (x.n₁ + P.Nstar) +
            x.a₂ * p ^ (x.n₂ + P.Nstar).toNat : ℕ) : ℤ)) 1 *
          auxExpand k P (P.auxEs x.a₁ x.n₁)) *
          (auxD hN x.a₁ x.n₁ * auxD hN x.a₂ x.n₂ - auxD hN x.a₂ x.n₂ * auxD hN x.a₁ x.n₁) := by
  rw [auxR5, sum_levelTerms1, sum_levelTerms2, sum_cutTerms3]

open Classical in
/-- The term of `auxR5Lin P M hN C` with γ = v0: the series t₁^(−b) F′_γ for the rational number γ
equal to v0, with b = q v0 − m* and only the terms of level `(C, M + 1)` of F′_γ, and `0` if v0 is
irrational ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
def auxTop (v0 : ℝ) : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  if h : ∃ γ : ℚ, (γ : ℝ) = v0 then
    auxMonomial (-P.breakIndex v0)
      (explicitGenCutLevel hN C (M + 1) ((M : ℤ) - P.Nstar) h.choose)
  else 0

/-- For a rational number `γ` equal to v0, `auxTop P M hN C v0` is t₁^(−b) F′_γ. -/
theorem auxTop_eq {v0 : ℝ} {γ : ℚ} (hγ : (γ : ℝ) = v0) : auxTop P M hN C v0 =
    auxMonomial (-P.breakIndex v0) (explicitGenCutLevel hN C (M + 1) ((M : ℤ) - P.Nstar) γ) := by
  have h : ∃ γ : ℚ, (γ : ℝ) = v0 := ⟨γ, hγ⟩
  rw [auxTop, dite_eq_left h, Rat.cast_injective (h.choose_spec.trans hγ.symm)]

/-- For an irrational v0, `auxTop P M hN C v0` is `0`. -/
theorem auxTop_eq_zero {v0 : ℝ} (h : ∀ γ : ℚ, (γ : ℝ) ≠ v0) : auxTop P M hN C v0 = 0 :=
  dite_eq_right (not_exists.2 h)

end Sum

/-! ## Lemmas 4.6 to 4.9 -/

section Lemmas

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] (P : AuxData p) {M N0 : ℕ} (d : MagnusData K p N0) {C : ℕ}
  {v0 : RamificationIndexDomain} {δ : ℝ} {𝔦 : Ideal (magnusAlgebra p N0)}
  (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)
  (hS2 : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
    p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0))
  (hadm : IsAuxAdmissible P N0 C M (v0 : ℝ) δ)
  (h𝔦B : ∀ a ∈ ramificationIdeal d v0, ∀ j ∈ WordSeries.filtration 1, a * j ∈ 𝔦 ∧ j * a ∈ 𝔦)
  (hIH : ∀ γ : ℚ, (v0 : ℝ) < γ → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦)

include h𝔦 hS2 h𝔦B in
/-- If p^s a₁ ≥ v0 or p^s a₂ ≥ v0, then p^s D_{a₁n₁} D_{a₂n₂} lies in the extension of scalars of
`𝔦`: the factor p^s goes to that generator, which gives an element of the extension of scalars of
`auxRamificationIdeal d C M v0` for every index `n₁` or `n₂` by `hS2`, and the other generator lies
in the augmentation ideal (`LocalFieldReconstruction.mul_mem_of_mem_auxRamificationIdeal`). -/
theorem nsmul_D_mul_D_mem_extendIdeal {a₁ a₂ : PrimeToPNat p} {s : ℕ}
    (h : (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a₁ : ℕ) : ℝ) ∨ (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a₂ : ℕ) : ℝ))
    (n₁ n₂ : ZMod N0) : p ^ s • (D d.hN a₁ n₁ * D d.hN a₂ n₂) ∈ extendIdeal d.hN 𝔦 := by
  have hD (a : PrimeToPNat p) (n : ZMod N0) : D d.hN a n ∈
      extendIdeal d.hN (WordSeries.filtration 1 ⊔ magnusLevelIdeal C (M + 1) 3) :=
    filtration_le_extendIdeal d.hN le_sup_left (D_mem_filtration_one d.hN a n)
  rcases h with h | h
  · rw [← smul_mul_assoc]
    exact mul_mem_extendIdeal_of_mul_mem d.hN
      (fun a ha b hb ↦ (mul_mem_of_mem_auxRamificationIdeal d h𝔦 h𝔦B ha hb).1) (hS2 _ _ _ h)
      (hD _ _)
  · rw [← mul_smul_comm]
    exact mul_mem_extendIdeal_of_mul_mem d.hN
      (fun b hb a ha ↦ (mul_mem_of_mem_auxRamificationIdeal d h𝔦 h𝔦B ha hb).2) (hD _ _)
      (hS2 _ _ _ h)

include h𝔦 hS2 h𝔦B in
/-- The commutator form of `nsmul_D_mul_D_mem_extendIdeal`. -/
private theorem nsmul_commutator_mem_extendIdeal {a₁ a₂ : PrimeToPNat p} {s : ℕ}
    (h : (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a₁ : ℕ) : ℝ) ∨ (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a₂ : ℕ) : ℝ))
    (n₁ n₂ : ZMod N0) :
    p ^ s • (D d.hN a₁ n₁ * D d.hN a₂ n₂ - D d.hN a₂ n₂ * D d.hN a₁ n₁) ∈ extendIdeal d.hN 𝔦 := by
  rw [smul_sub]
  exact sub_mem (nsmul_D_mul_D_mem_extendIdeal d h𝔦 hS2 h𝔦B h n₁ n₂)
    (nsmul_D_mul_D_mem_extendIdeal d h𝔦 hS2 h𝔦B h.symm n₂ n₁)

include h𝔦 hS2 hadm h𝔦B in
/-- For a₁, a₂ ≤ C, either the exponent −(a₁ + a₂) p^s q + 2m* of t₁ in the term with Θ*² of the
second sum of (4.6) is positive, or p^s D_{a₁s} D_{a₂s} lies in the extension of scalars of `𝔦`. The
second case is p^s a₁ ≥ v0 or p^s a₂ ≥ v0 ([Abrashkin 2010, Lem. 4.6][Abrashkin2010]). -/
theorem pos_or_nsmul_D_mul_D_mem_extendIdeal {a₁ a₂ : PrimeToPNat p} (ha₁ : (a₁ : ℕ) ≤ C)
    (ha₂ : (a₂ : ℕ) ≤ C) (s : ℕ) :
    0 < -(((a₁ + a₂ : ℕ) * P.q * p ^ s : ℕ) : ℤ) + 2 * P.mstar ∨
      p ^ s • (D d.hN a₁ s * D d.hN a₂ s) ∈ extendIdeal d.hN 𝔦 := by
  by_cases h : (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a₁ : ℕ) : ℝ) ∨ (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a₂ : ℕ) : ℝ)
  · exact .inr (nsmul_D_mul_D_mem_extendIdeal d h𝔦 hS2 h𝔦B h _ _)
  rw [not_or, not_le, not_le] at h
  have h' := hadm.lt_exponent_two (s := s) a₁.coe_pos ha₁ a₂.coe_pos ha₂
    (by rw [zpow_natCast]; exact h.1) (by rw [zpow_natCast]; exact h.2)
  rw [zpow_natCast] at h'
  have h0 : (0 : ℝ) ≤ 2 * C * (p : ℝ) ^ M := by positivity
  have h1 : (0 : ℝ) < ((-(((a₁ + a₂ : ℕ) * P.q * p ^ s : ℕ) : ℤ) + 2 * P.mstar : ℤ) : ℝ) := by
    push_cast
    linarith
  exact .inl (by exact_mod_cast h1)

include h𝔦 hS2 hadm h𝔦B in
/-- For a₁, a₂ ≤ C and s₂ < s₁, either the exponent −(p^s₁ a₁ + p^s₂ a₂) q + 2m* of t₁ in the term
with Θ*² of the third sum of (4.6) is positive, or p^s₁ [D_{a₁s₁}, D_{a₂s₂}] lies in the extension
of scalars of `𝔦`. The second case is p^s₁ a₁ ≥ v0 or p^s₁ a₂ ≥ v0, with the exponent s₁ for both
generators. The exponent of `p` with s₂ is written with `Int.toNat`, which is exact for the s₂ > M −
N* of the sum ([Abrashkin 2010, Lem. 4.7][Abrashkin2010]). -/
theorem pos_or_nsmul_commutator_mem_extendIdeal {a₁ a₂ : PrimeToPNat p} (ha₁ : (a₁ : ℕ) ≤ C)
    (ha₂ : (a₂ : ℕ) ≤ C) {s₁ : ℕ} {s₂ : ℤ} (hs : s₂ < s₁) :
    0 < -((a₁ * p ^ (s₁ + P.Nstar) + a₂ * p ^ (s₂ + P.Nstar).toNat : ℕ) : ℤ) + 2 * P.mstar ∨
      p ^ s₁ • (D d.hN a₁ s₁ * D d.hN a₂ s₂ - D d.hN a₂ s₂ * D d.hN a₁ s₁) ∈
        extendIdeal d.hN 𝔦 := by
  by_cases h : (v0 : ℝ) ≤ (p : ℝ) ^ s₁ * ((a₁ : ℕ) : ℝ) ∨ (v0 : ℝ) ≤ (p : ℝ) ^ s₁ * ((a₂ : ℕ) : ℝ)
  · exact .inr (nsmul_commutator_mem_extendIdeal d h𝔦 hS2 h𝔦B h _ _)
  rw [not_or, not_le, not_le] at h
  have h' := hadm.lt_exponent_two (s := s₁) a₁.coe_pos ha₁ a₂.coe_pos ha₂
    (by rw [zpow_natCast]; exact h.1) (by rw [zpow_natCast]; exact h.2)
  rw [zpow_natCast] at h'
  have h0 : (0 : ℝ) ≤ 2 * C * (p : ℝ) ^ M := by positivity
  have hle : ((a₂ : ℕ) : ℝ) * (p : ℝ) ^ (s₂ + P.Nstar).toNat ≤
      ((a₂ : ℕ) : ℝ) * (p : ℝ) ^ (s₁ + P.Nstar) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega))
      (Nat.cast_nonneg _)
  have h1 : (0 : ℝ) < ((-((a₁ * p ^ (s₁ + P.Nstar) + a₂ * p ^ (s₂ + P.Nstar).toNat : ℕ) : ℤ) +
      2 * P.mstar : ℤ) : ℝ) := by
    rw [AuxData.q] at h'
    push_cast at h' ⊢
    rw [pow_add] at hle ⊢
    linarith
  exact .inl (by exact_mod_cast h1)

include h𝔦 hS2 hadm h𝔦B in
/-- The quadratic terms of value greater than 2(v0 − δ) lie in the extension of scalars of `𝔦`: at
level `(C, M + 1)`, one of their summands p^n a₁ and p^n a₂ is at least v0. -/
private theorem fTerm2_mem_extendIdeal_of_lt {x : FTerm2 p}
    (hx : 2 * ((v0 : ℝ) - δ) < x.value) : fTerm2 d.hN x ∈ extendIdeal d.hN 𝔦 := by
  by_cases hl : x.IsLevel C (M + 1)
  · refine C_mul_mem_of_nsmul_mem d.hN (nsmul_D_mul_D_mem_extendIdeal d h𝔦 hS2 h𝔦B ?_ _ _) _
    by_contra h
    rw [not_or] at h
    rw [FTerm2.value] at hx
    push_cast at hx
    linarith [hadm.pow_mul_le hl.1 h.1, hadm.pow_mul_le hl.2.1 h.2]
  · exact extendIdeal_mono d.hN h𝔦 ((extendIdeal_levelIdeal d.hN _ _ _).ge
      (fTerm2_mem_levelIdeal_of_not_isLevel d.hN hl 3))

include h𝔦 hS2 hadm h𝔦B in
/-- The commutator terms of value greater than 2(v0 − δ) lie in the extension of scalars of `𝔦`: at
level `(C, M + 1)`, p^n₁ a₁ or p^n₁ a₂ is at least v0. -/
private theorem fTerm3_mem_extendIdeal_of_lt {x : FTerm3 p}
    (hx : 2 * ((v0 : ℝ) - δ) < x.value) : fTerm3 d.hN x ∈ extendIdeal d.hN 𝔦 := by
  by_cases hl : x.IsLevel C (M + 1)
  · refine C_mul_mem_of_nsmul_mem d.hN (nsmul_commutator_mem_extendIdeal d h𝔦 hS2 h𝔦B ?_ _ _) _
    by_contra h
    rw [not_or] at h
    have hle : (p : ℝ) ^ x.n₂ * ((x.a₂ : ℕ) : ℝ) ≤ (p : ℝ) ^ (x.n₁ : ℤ) * ((x.a₂ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) x.lt.le) (Nat.cast_nonneg _)
    rw [FTerm3.value] at hx
    push_cast at hx
    rw [zpow_natCast] at hle
    linarith [hadm.pow_mul_le hl.1 h.1, hadm.pow_mul_le hl.2.1 h.2]
  · exact extendIdeal_mono d.hN h𝔦 ((extendIdeal_levelIdeal d.hN _ _ _).ge
      (fTerm3_mem_levelIdeal_of_not_isLevel d.hN hl 3))

include h𝔦 hS2 hadm h𝔦B hIH in
/-- Either the exponent −a p^s q + 2m* of t₁ in the term with Θ*² of the first sum of (4.6) is
positive, or p^s D_{as} lies in the extension of scalars of `𝔦`. In the second case, which includes
the exponent `0`, the value γ = p^s a exceeds v0 and 2(v0 − δ), so that the extension of scalars of
`𝔦` contains F_γ, by the inductive assumption `hIH`, and its quadratic and commutator terms; what
remains of F_γ is p^s a D_{as} ([Abrashkin 2010, Lem. 4.8][Abrashkin2010]). -/
theorem pos_or_nsmul_D_mem_extendIdeal (a : PrimeToPNat p) (s : ℕ) :
    0 < -((a * P.q * p ^ s : ℕ) : ℤ) + 2 * P.mstar ∨ p ^ s • D d.hN a s ∈ extendIdeal d.hN 𝔦 := by
  refine or_iff_not_imp_left.2 fun h ↦ nsmul_mem_of_C_mul_mem d.hN a ?_
  have h' : -((a : ℕ) : ℝ) * (p : ℝ) ^ (s : ℤ) * P.q + (2 : ℕ) * P.mstar ≤ 0 := by
    have : ((-((a * P.q * p ^ s : ℕ) : ℤ) + 2 * P.mstar : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast not_lt.1 h
    push_cast at this
    rw [zpow_natCast]
    push_cast
    linarith
  have h1 := hadm.lt_of_exponent_nonpos le_rfl h'
  have h2 := hadm.two_mul_lt_of_exponent_nonpos le_rfl h'
  rw [zpow_natCast] at h1 h2
  set γ : ℚ := (p : ℚ) ^ s * ((a : ℕ) : ℚ)
  have hγ : (γ : ℝ) = (p : ℝ) ^ s * ((a : ℕ) : ℝ) := by simp [γ]
  rw [← hγ] at h1 h2
  have hF := hIH γ h1
  rw [explicitGen_of_ne_zero _ (by exact_mod_cast (hadm.v0_pos.trans h1).ne'), explicitGenOf,
    FTerm1.fiber_pow_mul, Finset.sum_singleton] at hF
  have h3 := add_mem (add_mem hF (sum_mem fun x hx ↦
    fTerm3_mem_extendIdeal_of_lt P d h𝔦 hS2 hadm h𝔦B (x := x) (by rwa [FTerm3.mem_fiber.1 hx])))
    (sum_mem fun x hx ↦
      fTerm2_mem_extendIdeal_of_lt P d h𝔦 hS2 hadm h𝔦B (x := x) (by rwa [FTerm2.mem_fiber.1 hx]))
  rwa [sub_add_cancel, sub_add_cancel] at h3

include h𝔦 hS2 hadm h𝔦B in
/-- For γ ≥ v0, F′_γ and F_γ agree modulo the extension of scalars of `𝔦`: it contains every
commutator term of F_γ with n₂ ≤ M − N*. If such a term is of level `(C, M + 1)`, then a₁, a₂ ≤ C,
so that p^n₂ a₂ ≤ C p^M / q < δ and p^n₁ a₁ > v0 − δ, and then p^n₁ a₁ ≥ v0 by the choice of δ. The
other terms lie in the extension of scalars of `magnusLevelIdeal C (M + 1) 3`, an ideal contained in
`𝔦` ([Abrashkin 2010, Lem. 4.9][Abrashkin2010]). -/
theorem explicitGenCut_sub_explicitGen_mem_extendIdeal {γ : ℚ} (hγ : (v0 : ℝ) ≤ γ) :
    explicitGenCut d.hN ((M : ℤ) - P.Nstar) γ - explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦 := by
  have hγ0 : γ ≠ 0 := by exact_mod_cast (hadm.v0_pos.trans_le hγ).ne'
  rw [explicitGenCut, explicitGen, ite_eq_right hγ0, ite_eq_right hγ0, explicitGenOf, explicitGenOf,
    ← Finset.sum_filter_add_sum_filter_not (FTerm3.fiber p γ) (fun x ↦ (M : ℤ) - P.Nstar < x.n₂),
    sub_sub_sub_cancel_left, add_sub_cancel_left]
  refine sum_mem fun x hx ↦ ?_
  obtain ⟨hx, hn⟩ := Finset.mem_filter.1 hx
  by_cases hl : x.IsLevel C (M + 1)
  · refine C_mul_mem_of_nsmul_mem d.hN
      (nsmul_commutator_mem_extendIdeal d h𝔦 hS2 h𝔦B (.inl ?_) _ _) _
    -- p^n₂ a₂ is at most C p^M / q, which is less than δ by condition a) of the paper's §4.3.4 (the
    -- paper refers to "4.3.2 a)")
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have h₂ : (p : ℝ) ^ x.n₂ * ((x.a₂ : ℕ) : ℝ) ≤ C * (p : ℝ) ^ M / P.q := by
      have h1 : (p : ℝ) ^ x.n₂ ≤ (p : ℝ) ^ M / P.q := by
        rw [AuxData.q, Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hp0.ne']
        exact zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (not_lt.1 hn)
      rw [mul_comm (C : ℝ), mul_div_right_comm]
      exact mul_le_mul h1 (by exact_mod_cast hl.2.1) (Nat.cast_nonneg _) (by positivity)
    have hv : (γ : ℝ) =
        (p : ℝ) ^ x.n₁ * ((x.a₁ : ℕ) : ℝ) + (p : ℝ) ^ x.n₂ * ((x.a₂ : ℕ) : ℝ) := by
      rw [← FTerm3.mem_fiber.1 hx, FTerm3.value]
      push_cast
      ring
    by_contra h
    linarith [hadm.pow_mul_le hl.1 h, hadm.C_mul_lt_delta]
  · exact extendIdeal_mono d.hN h𝔦 ((extendIdeal_levelIdeal d.hN _ _ _).ge
      (fTerm3_mem_levelIdeal_of_not_isLevel d.hN hl 3))

end Lemmas

/-! ## The reduction of (4.6) -/

section Reduction

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 : ℕ} (d : MagnusData K p N0) {C : ℕ} {v0 : RamificationIndexDomain} {δ : ℝ}
  {𝔦 : Ideal (magnusAlgebra p N0)} [𝔦.IsTwoSided] (h𝔦 : magnusLevelIdeal C (M + 1) 3 ≤ 𝔦)
  (hd : d.π = π) (hα : ⇑d.α = traceBasis d.hN)
  (hS2 : ∀ (a : PrimeToPNat p) (s : ℕ) (n : ZMod N0), (v0 : ℝ) ≤ (p : ℝ) ^ s * ((a : ℕ) : ℝ) →
    p ^ s • D d.hN a n ∈ extendIdeal d.hN (auxRamificationIdeal d C M v0))
  (hadm : IsAuxAdmissible P N0 C M (v0 : ℝ) δ)
  (h𝔦B : ∀ a ∈ ramificationIdeal d v0, ∀ j ∈ WordSeries.filtration 1, a * j ∈ 𝔦 ∧ j * a ∈ 𝔦)
  (hIH : ∀ γ : ℚ, (v0 : ℝ) < γ → explicitGen d.hN γ ∈ extendIdeal d.hN 𝔦)

/-- Ψ vanishes on the products of a Laurent series `c` and a series `G` in the extension of scalars
of `𝔦`. -/
theorem auxReduce_C_mul_map_C_eq_zero (hN : Nat.card 𝓀[K] = p ^ N0) (c : (WittVector p 𝓀[K])⸨X⸩)
    {G : WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])} (hG : G ∈ extendIdeal hN 𝔦) :
    auxReduce π P h𝔦 (WordSeries.C c * WordSeries.map HahnSeries.C G) = 0 := by
  have h : WordSeries.map (auxLaurent π P M) (WordSeries.map HahnSeries.C G) =
      WordSeries.map ((auxLaurent π P M).comp HahnSeries.C) G := WordSeries.ext fun w ↦ by simp
  rw [map_mul, auxReduce_apply π P h𝔦 (WordSeries.map HahnSeries.C G), h,
    levelExtend_map_eq_zero_of_mem (finite_levelLetters C) h𝔦 hN _ hG, mul_zero]

/-- Ψ vanishes on t₁^n G for `G` in the extension of scalars of `𝔦`. -/
theorem auxReduce_auxMonomial_eq_zero (hN : Nat.card 𝓀[K] = p ^ N0) (n : ℤ)
    {G : WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])} (hG : G ∈ extendIdeal hN 𝔦) :
    auxReduce π P h𝔦 (auxMonomial n G) = 0 :=
  auxReduce_C_mul_map_C_eq_zero π P h𝔦 hN _ hG

/-- In a term t₁^(−e) E_s(a, Θ*) W, the series E_s(a, Θ*) may be replaced by its linear part p^s a
Θ* if the remaining exponent −e + 2m* is positive or p^s W lies in the extension of scalars of
`𝔦`. -/
private theorem sub_auxMonomial_mem (hN : Nat.card 𝓀[K] = p ^ N0) (a s : ℕ) {e b : ℤ}
    (hb : b = e - P.mstar) {W : WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])}
    (h : 0 < -e + 2 * P.mstar ∨ p ^ s • W ∈ extendIdeal hN 𝔦) :
    WordSeries.C (HahnSeries.single (-e) 1 * auxExpand 𝓀[K] P (P.auxEs a s)) *
        WordSeries.map HahnSeries.C W -
      auxMonomial (-b) (WordSeries.C ((p : WittVector p 𝓀[K]) ^ s * (a : WittVector p 𝓀[K])) * W) ∈
      auxNegligible π P h𝔦 := by
  obtain ⟨g, hg⟩ := exists_auxExpand_auxEs_eq (k := 𝓀[K]) P a s
  have e1 : HahnSeries.single (-b) (1 : WittVector p 𝓀[K]) =
      HahnSeries.single (-e) 1 * HahnSeries.single (P.mstar : ℤ) 1 := by
    rw [HahnSeries.single_mul_single, one_mul, hb, neg_sub, sub_eq_neg_add]
  have e2 : HahnSeries.single (-e + 2 * P.mstar) (1 : WittVector p 𝓀[K]) =
      HahnSeries.single (-e) 1 * HahnSeries.single (2 * P.mstar : ℤ) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have key : WordSeries.C (HahnSeries.single (-e) 1 * auxExpand 𝓀[K] P (P.auxEs a s)) *
        WordSeries.map HahnSeries.C W -
      auxMonomial (-b) (WordSeries.C ((p : WittVector p 𝓀[K]) ^ s * (a : WittVector p 𝓀[K])) * W) =
      WordSeries.C (HahnSeries.single (-e + 2 * P.mstar) 1 * auxExpand 𝓀[K] P g) *
        WordSeries.map HahnSeries.C (p ^ s • W) := by
    have hm (n : ℕ) : WordSeries.map HahnSeries.C ((n : WordSeries (MagnusLetter p N0)
        (WittVector p 𝓀[K])) * W) = WordSeries.C (n : (WittVector p 𝓀[K])⸨X⸩) *
          WordSeries.map HahnSeries.C W := by
      rw [map_mul, map_natCast, map_natCast]
    rw [auxMonomial_apply, ← Nat.cast_pow, ← Nat.cast_mul, map_natCast, nsmul_eq_mul, hm, hm,
      ← mul_assoc, ← mul_assoc, ← sub_mul, ← map_mul, ← map_mul, ← map_sub, hg, e1, e2]
    congr 2
    ring
  rw [key]
  rcases h with h | h
  · exact orderGE_one_le_auxNegligible π P h𝔦 (by
      rw [auxExpand_apply]
      exact C_single_mul_mul_map_C_mem_orderGE h _ _)
  · exact mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦
      (auxReduce_C_mul_map_C_eq_zero π P h𝔦 hN _ h)

include hS2 hadm h𝔦B hIH in
/-- The right side R = `auxR5 P M d.hN C` of (4.6) is equivalent to the sum of the t₁^(−qγ + m*)
F′_γ: by Lemmas 4.6 to 4.8 each E_s(a, Θ*) may be replaced by p^s a Θ*, and the terms that remain
are the terms of the F′_γ, with n = s, n₁ = s₁ and n₂ = s₂
([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem auxR5_sub_auxR5Lin_mem_auxNegligible :
    auxR5 P M d.hN C - auxR5Lin P M d.hN C ∈ auxNegligible π P h𝔦 := by
  have key (a b c a' b' c' : WordSeries (MagnusLetter p N0) (WittVector p 𝓀[K])⸨X⸩) :
      a - b - c - (a' - b' - c') = a - a' - (b - b') - (c - c') := by abel
  rw [auxR5_reindex, auxR5Lin_eq, key, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine sub_mem (sub_mem (sum_mem fun x hx ↦ ?_) (sum_mem fun x hx ↦ ?_))
    (sum_mem fun x hx ↦ ?_)
  · refine sub_auxMonomial_mem π P h𝔦 d.hN _ _ (AuxData.breakIndex_eq ?_)
      (pos_or_nsmul_D_mem_extendIdeal P d h𝔦 hS2 hadm h𝔦B hIH x.a x.s)
    rw [FTerm1.value]
    push_cast
    ring
  · have hl := mem_levelTerms2.1 hx
    rw [auxD, auxD, ← map_mul]
    refine sub_auxMonomial_mem π P h𝔦 d.hN _ _ (AuxData.breakIndex_eq ?_)
      (pos_or_nsmul_D_mul_D_mem_extendIdeal P d h𝔦 hS2 hadm h𝔦B hl.1 hl.2.1 x.n)
    rw [FTerm2.value]
    push_cast
    ring
  · obtain ⟨hl, hn⟩ := mem_cutTerms3.1 hx
    rw [auxD, auxD, ← map_mul, ← map_mul, ← map_sub]
    refine sub_auxMonomial_mem π P h𝔦 d.hN _ _ (AuxData.breakIndex_eq ?_)
      (pos_or_nsmul_commutator_mem_extendIdeal P d h𝔦 hS2 hadm h𝔦B hl.1 hl.2.1 x.lt)
    obtain ⟨e, he⟩ : ∃ e : ℕ, x.n₂ + P.Nstar = e := ⟨(x.n₂ + P.Nstar).toNat, by omega⟩
    have hpe : (p : ℝ) ^ x.n₂ * (p : ℝ) ^ P.Nstar = (p : ℝ) ^ e := by
      rw [← zpow_natCast, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero), he, zpow_natCast]
    rw [FTerm3.value, AuxData.q, he, Int.toNat_natCast]
    push_cast
    rw [← hpe, pow_add]
    ring

include hS2 hadm h𝔦B hIH in
/-- The terms t₁^(−qγ + m*) F′_γ with γ ≠ v0 are negligible. If γ < v0, then γ ≤ v0 − δ and the
exponent is positive. If γ > v0, then the extension of scalars of `𝔦` contains F_γ, and so F′_γ by
Lemma 4.9. -/
private theorem auxMonomial_mem_auxNegligible_of_ne {γ : ℚ} (hγ : γ ∈ auxValues P M C)
    (hne : (γ : ℝ) ≠ v0) : auxMonomial (-P.breakIndex γ)
      (explicitGenCutLevel d.hN C (M + 1) ((M : ℤ) - P.Nstar) γ) ∈ auxNegligible π P h𝔦 := by
  rcases hne.lt_or_gt with h | h
  · refine orderGE_one_le_auxNegligible π P h𝔦 (auxMonomial_mem_orderGE ?_ _)
    have h1 := hadm.pos_exponent_of_le (hadm.le_sub_of_mem_auxValues hγ h)
    have h2 := Int.floor_le ((P.q : ℝ) * (γ : ℝ))
    have h3 : (⌊(P.q : ℝ) * (γ : ℝ)⌋ : ℝ) < P.mstar := by linarith
    have h4 : ⌊(P.q : ℝ) * (γ : ℝ)⌋ < (P.mstar : ℤ) := by exact_mod_cast h3
    rw [AuxData.breakIndex]
    omega
  · refine mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦
      (auxReduce_auxMonomial_eq_zero π P h𝔦 d.hN _
        ((explicitGenCut_mem_extendIdeal_iff_of_level d.hN h𝔦 _ γ).1 ?_))
    have h' := add_mem (explicitGenCut_sub_explicitGen_mem_extendIdeal P d h𝔦 hS2 hadm h𝔦B h.le)
      (hIH γ h)
    rwa [sub_add_cancel] at h'

include hS2 hadm h𝔦B hIH in
/-- The right side R = `auxR5 P M d.hN C` of (4.6) is equivalent to its single term t₁^(−b) F′_γ
with γ = v0 ([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem auxR5_sub_auxTop_mem_auxNegligible :
    auxR5 P M d.hN C - auxTop P M d.hN C v0 ∈ auxNegligible π P h𝔦 := by
  have hne {γ : ℚ} (hγ : γ ∈ auxValues P M C) (h : (γ : ℝ) ≠ v0) :=
    auxMonomial_mem_auxNegligible_of_ne π P d h𝔦 hS2 hadm h𝔦B hIH hγ h
  rw [← sub_add_sub_cancel _ (auxR5Lin P M d.hN C)]
  refine add_mem (auxR5_sub_auxR5Lin_mem_auxNegligible π P d h𝔦 hS2 hadm h𝔦B hIH) ?_
  rw [auxR5Lin]
  by_cases h : ∃ γ : ℚ, (γ : ℝ) = v0
  · obtain ⟨γ, hγ⟩ := h
    rw [auxTop_eq P M d.hN C hγ]
    by_cases hm : γ ∈ auxValues P M C
    · rw [← Finset.add_sum_erase _ _ hm, hγ, add_sub_cancel_left]
      refine sum_mem fun γ' hγ' ↦ hne (Finset.mem_of_mem_erase hγ') fun h ↦
        Finset.ne_of_mem_erase hγ' (Rat.cast_injective (h.trans hγ.symm))
    · rw [explicitGenCutLevel_eq_zero_of_notMem_auxValues d.hN
        (by exact_mod_cast (hγ ▸ hadm.v0_pos).ne') hm, map_zero, sub_zero]
      exact sum_mem fun γ' hγ' ↦ hne hγ' fun h ↦
        hm (Rat.cast_injective (h.trans hγ.symm) ▸ hγ')
  · rw [auxTop_eq_zero P M d.hN C (not_exists.1 h), sub_zero]
    exact sum_mem fun γ' hγ' ↦ hne hγ' (not_exists.1 h γ')

include hd hα hS2 hadm h𝔦B hIH in
/-- The equation for X^c after its final simplification: for the image x of X^c =
`auxXc π P M d C v0` modulo `𝔦`, x − σx − Ψ(t₁^(−b) F′_γ) is a coboundary, where γ = v0 and b = q v0
− m* (`LocalFieldReconstruction.auxTop_eq`). If v0 is irrational, then x − σx is a coboundary
([Abrashkin 2010, §4.7][Abrashkin2010]). -/
theorem auxXc_sub_frobenius_equiv_auxTop :
    levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0) -
        lTensorHom (auxFrob π P M) (levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0)) -
      auxReduce π P h𝔦 (auxTop P M d.hN C v0) ∈ auxCobound π P h𝔦 := by
  have h := add_mem (auxXc_sub_frobenius_equiv_auxR5 π P d h𝔦 hd hα hS2 hadm h𝔦B)
    ((mem_auxNegligible π P h𝔦).1
      (auxR5_sub_auxTop_mem_auxNegligible π P d h𝔦 hS2 hadm h𝔦B hIH))
  rwa [map_sub, sub_add_sub_cancel] at h

include hd hα hS2 hadm h𝔦B hIH in
/-- If the extension of scalars of `𝔦` contains F′_γ for γ = v0, then the image of X^c =
`auxXc π P M d C v0` modulo `𝔦` is fixed by Γ₁ = `auxGaloisGroup π P`: the difference x − σx is then
a coboundary, as it is for `0`, so that x and `0` have the same stabilizer in Γ₁. For an irrational
v0 the condition is empty. -/
theorem auxXc_fixed_of_mem
    (hF : ∀ γ : ℚ, (γ : ℝ) = v0 →
      explicitGenCut d.hN ((M : ℤ) - P.Nstar) γ ∈ extendIdeal d.hN 𝔦)
    (τ : Field.absoluteGaloisGroup K) (hτ : τ ∈ auxGaloisGroup π P) :
    lTensorHom (auxAction π P M τ hτ)
        (levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0)) =
      levelExtend (finite_levelLetters C) h𝔦 (auxXc π P M d C v0) := by
  have h0 : auxReduce π P h𝔦 (auxTop P M d.hN C v0) = 0 := by
    by_cases h : ∃ γ : ℚ, (γ : ℝ) = v0
    · obtain ⟨γ, hγ⟩ := h
      rw [auxTop_eq P M d.hN C hγ]
      exact auxReduce_auxMonomial_eq_zero π P h𝔦 d.hN _
        ((explicitGenCut_mem_extendIdeal_iff_of_level d.hN h𝔦 _ γ).1 (hF γ hγ))
    · rw [auxTop_eq_zero P M d.hN C (not_exists.1 h), map_zero]
  refine (stabilizer_eq_of_equiv π P h𝔦 (x' := 0) (g' := 0)
    (auxXc_sub_frobenius_equiv_auxTop π P d h𝔦 hd hα hS2 hadm h𝔦B hIH) ?_ ?_ hτ).2 (map_zero _)
  · rw [map_zero, map_zero, sub_zero, sub_zero]
    exact zero_mem _
  · rw [sub_zero]
    exact mem_auxNegligible_of_auxReduce_eq_zero π P h𝔦 h0

end Reduction

end LocalFieldReconstruction
