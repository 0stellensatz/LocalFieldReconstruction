module

public import Mathlib
public import LocalFieldReconstruction.LocalField.CohenStructure

/-!
# `p`-bases of separable algebraic extensions in characteristic `p`

Let `K` be a field of characteristic `p` and `t : K` an element such that every element of `K` is
`∑ i : Fin p, a i ^ p * t ^ (i : ℕ)` for some `a : Fin p → K`. If `L` is a separable algebraic
extension of `K`, possibly infinite, then `L` is spanned over `K` by the `p`-th powers of its
elements (`Field.span_map_pow_expChar_pow_eq_top_of_isSeparable`), so the same holds in `L` with `t`
replaced by `algebraMap K L t`, and by induction on `m` every element of `L` is
`∑ i : Fin (p ^ m), a i ^ p ^ m * algebraMap K L t ^ (i : ℕ)` for some `a : Fin (p ^ m) → L`. If
moreover `t` is not a `p`-th power in `K`, it is not one in `L` either, since a `p`-th root of `t`
in `L` is both separable and purely inseparable over `K`. Then `t` has degree `p` over the subfield
of `p`-th powers of `L` (`irreducible_X_pow_sub_C_of_prime`), and these expansions are unique: the
powers `t ^ (i : ℕ)`, `i : Fin (p ^ m)`, form a basis of `L` over its subfield of `p ^ m`-th powers.
For `m = 1` this says that `t` is a `p`-basis of `L`, as it is of `K`
([Matsumura 1987, Thm. 25.3, Thm. 26.7][Matsumura1987]).

A uniformizer `π` of a nonarchimedean local field `K` of characteristic `p` satisfies both
hypotheses. Through `LocalFieldReconstruction.powerSeriesEquiv`, an element of `𝒪[K]` is a power
series over the residue field, which is perfect, and sorting its coefficients by their index modulo
`p` writes it as `∑ i : Fin p, g i ^ p * PowerSeries.X ^ (i : ℕ)`; an element of `K` is a fraction
of two of them, whose denominator becomes a `p`-th power once both terms are multiplied by the
`(p - 1)`-th power of the denominator. And `π` is not a `p`-th power, since through
`LocalFieldReconstruction.laurentSeriesEquiv` it has order `1` as a Laurent series. So `π` is a
`p`-basis of every separable algebraic extension of `K`, the remark with which the construction of
liftings begins ([Abrashkin 2010, §1.1][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.powSubfield F p m`: the subfield of `p ^ m`-th powers of `F`.
* `LocalFieldReconstruction.pBasis`: the basis of `F` over `powSubfield F p m` made of the powers
  `t ^ (i : ℕ)`, `i : Fin (p ^ m)`, of a `p`-basis `t` of `F`.

## Main statements

* `LocalFieldReconstruction.exists_eq_sum_pow_mul_pow_of_forall`,
  `LocalFieldReconstruction.eq_zero_of_sum_pow_mul_pow_eq_zero`: in a single field, existence of the
  expansions with `p ^ m`-th powers from the one with `p`-th powers, and their uniqueness when `t`
  is not a `p`-th power.
* `LocalFieldReconstruction.exists_eq_sum_pow_mul_algebraMap_pow`,
  `LocalFieldReconstruction.pow_ne_algebraMap`: both hypotheses on `t` pass from `K` to a separable
  algebraic extension `L`.
* `LocalFieldReconstruction.exists_eq_sum_pow_mul_pow`,
  `LocalFieldReconstruction.sum_pow_mul_pow_eq_zero_iff`,
  `LocalFieldReconstruction.existsUnique_eq_sum_pow_mul_pow`: the expansions in `L` exist and are
  unique.
* `LocalFieldReconstruction.exists_eq_sum_pow_mul_X_pow`: the expansion of a power series over a
  perfect field in `PowerSeries.X`.
* `LocalFieldReconstruction.exists_eq_sum_pow_mul_uniformizer_pow`,
  `LocalFieldReconstruction.pow_ne_uniformizer`,
  `LocalFieldReconstruction.existsUnique_eq_sum_pow_mul_uniformizer_pow`: a uniformizer of a local
  field of characteristic `p` is a `p`-basis of the field and of its separable algebraic extensions.

## Implementation notes

* The subfield of `p ^ m`-th powers of `F` is `powSubfield F p m`, the field range of
  `iterateFrobenius F p m`; `LocalFieldReconstruction.mem_powSubfield_iff` unfolds it. Only
  `LocalFieldReconstruction.pBasis` mentions it in its statement: the other statements are written
  with explicit `p ^ m`-th powers `a i ^ p ^ m`.
* The two hypotheses on `t` are kept apart, as formulas rather than through a predicate: the
  existence of the expansions needs only the first, their uniqueness only the second. They are
  stated over `K` and carried to `L` by
  `LocalFieldReconstruction.exists_eq_sum_pow_mul_algebraMap_pow` and
  `LocalFieldReconstruction.pow_ne_algebraMap`, in the form that the statements about a single field
  `F` take as hypotheses.
* A separable algebraic extension is `Algebra.IsSeparable K L`, which makes every element integral.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [Matsumura1987] H. Matsumura, *Commutative Ring Theory*, translated by M. Reid, Cambridge Studies
  in Advanced Mathematics **8**, Cambridge University Press, Cambridge (1987).
-/

@[expose] public section

open Polynomial

namespace LocalFieldReconstruction

section PowSubfield

variable (F : Type*) [Field F] (p : ℕ) [ExpChar F p]

/-- The subfield of `p ^ m`-th powers of `F`, the image of `iterateFrobenius F p m`. -/
def powSubfield (m : ℕ) : Subfield F :=
  (iterateFrobenius F p m).fieldRange

variable {F p} in
/-- The elements of `powSubfield F p m` are the `p ^ m`-th powers of elements of `F`. -/
theorem mem_powSubfield_iff {m : ℕ} {x : F} : x ∈ powSubfield F p m ↔ ∃ y, y ^ p ^ m = x :=
  RingHom.mem_fieldRange

end PowSubfield

variable {p : ℕ} [hp : Fact p.Prime]

section Expansion

variable {F : Type*} [Field F] [CharP F p]

/-- The bijection from `Fin (p ^ m) × Fin p` to `Fin (p ^ (m + 1))` sending `(i, j)` to
`j + p * i`. -/
def powSuccEquiv (p m : ℕ) : Fin (p ^ m) × Fin p ≃ Fin (p ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ p m).symm)

omit hp in
private theorem powSuccEquiv_val (m : ℕ) (i : Fin (p ^ m)) (j : Fin p) :
    (powSuccEquiv p m (i, j) : ℕ) = j + p * i :=
  rfl

omit hp in
private theorem sum_fin_pow_zero {M : Type*} [AddCommMonoid M] (f : Fin (p ^ 0) → M) :
    ∑ i, f i = f ⟨0, by simp⟩ :=
  Fin.sum_univ_one f

/-- An expansion in `t` with `p ^ (m + 1)`-th powers, its terms gathered by the residue of the
exponent of `t` modulo `p`. -/
private theorem sum_pow_succ_eq (t : F) (m : ℕ) (a : Fin (p ^ (m + 1)) → F) :
    ∑ k, a k ^ p ^ (m + 1) * t ^ (k : ℕ) =
      ∑ j : Fin p, (∑ i : Fin (p ^ m), a (powSuccEquiv p m (i, j)) ^ p ^ m * t ^ (i : ℕ)) ^ p *
        t ^ (j : ℕ) := by
  rw [← (powSuccEquiv p m).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_pow_char, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [powSuccEquiv_val]
  generalize a (powSuccEquiv p m (i, j)) = y
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_succ]
  ring

/-- If every element of `F` is `∑ i : Fin p, b i ^ p * t ^ (i : ℕ)` for some `b : Fin p → F`, then
every element of `F` is `∑ i : Fin (p ^ m), a i ^ p ^ m * t ^ (i : ℕ)` for some
`a : Fin (p ^ m) → F`: expand each `b i` in turn and gather the exponents of `t` by their residue
modulo `p`. -/
theorem exists_eq_sum_pow_mul_pow_of_forall {t : F}
    (h : ∀ x : F, ∃ b : Fin p → F, x = ∑ i, b i ^ p * t ^ (i : ℕ)) (m : ℕ) (x : F) :
    ∃ a : Fin (p ^ m) → F, x = ∑ i, a i ^ p ^ m * t ^ (i : ℕ) := by
  induction m generalizing x with
  | zero => exact ⟨fun _ ↦ x, by rw [sum_fin_pow_zero]; simp⟩
  | succ m ih =>
    obtain ⟨b, rfl⟩ := h x
    choose c hc using fun j ↦ ih (b j)
    refine ⟨fun k ↦ c ((powSuccEquiv p m).symm k).2 ((powSuccEquiv p m).symm k).1, ?_⟩
    rw [sum_pow_succ_eq]
    simp only [Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hc j]

/-- The case `m = 1` of `LocalFieldReconstruction.eq_zero_of_sum_pow_mul_pow_eq_zero`. Over
`powSubfield F p 1`, `t` is a root of `X ^ p` minus the constant `t ^ p`, which is irreducible as
`t` is not a `p`-th power (`irreducible_X_pow_sub_C_of_prime`), so the minimal polynomial of `t` has
degree `p`. -/
private theorem eq_zero_of_sum_pow_mul_pow_eq_zero_one {t : F} (ht : ∀ s : F, s ^ p ≠ t)
    {b : Fin p → F} (h : ∑ i, b i ^ p * t ^ (i : ℕ) = 0) (i : Fin p) : b i = 0 := by
  classical
  let R : Subfield F := powSubfield F p 1
  have hR (y : F) : y ^ p ∈ R := mem_powSubfield_iff.2 ⟨y, by rw [pow_one]⟩
  let a : R := ⟨t ^ p, hR t⟩
  have hirr : Irreducible (X ^ p - C a) := by
    refine irreducible_X_pow_sub_C_of_prime hp.out fun c hc ↦ ?_
    obtain ⟨s, hs⟩ := mem_powSubfield_iff.1 c.property
    have hct : (c : F) = t := frobenius_inj F p (congrArg Subtype.val hc)
    exact ht s (by rw [pow_one] at hs; rw [hs, hct])
  have hmin : X ^ p - C a = minpoly R t :=
    minpoly.eq_of_irreducible_of_monic hirr
      (by simp only [map_sub, map_pow, aeval_X, aeval_C]; exact sub_eq_zero.2 rfl)
      (monic_X_pow_sub_C a hp.out.ne_zero)
  let q : R[X] := ∑ j : Fin p, C (⟨b j ^ p, hR (b j)⟩ : R) * X ^ (j : ℕ)
  have hq0 : aeval t q = 0 := by
    simp only [q, map_sum, map_mul, map_pow, aeval_C, aeval_X]
    exact h
  have hq : q = 0 := eq_zero_of_dvd_of_degree_lt (hmin ▸ minpoly.dvd R t hq0)
    (by rw [degree_X_pow_sub_C hp.out.pos]; exact degree_sum_fin_lt _)
  have := congrArg (fun r : R[X] ↦ r.coeff i) hq
  simpa [q, Fin.val_inj, Subtype.ext_iff, hp.out.ne_zero] using this

/-- If `t` is not a `p`-th power in `F`, the powers `t ^ (i : ℕ)`, `i : Fin (p ^ m)`, are linearly
independent over the subfield of `p ^ m`-th powers: `∑ i, a i ^ p ^ m * t ^ (i : ℕ) = 0` forces
every `a i` to vanish. -/
theorem eq_zero_of_sum_pow_mul_pow_eq_zero {t : F} (ht : ∀ s : F, s ^ p ≠ t) {m : ℕ}
    {a : Fin (p ^ m) → F} (h : ∑ i, a i ^ p ^ m * t ^ (i : ℕ) = 0) (i : Fin (p ^ m)) :
    a i = 0 := by
  induction m with
  | zero =>
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by simpa using i.isLt)
    subst hi
    rw [sum_fin_pow_zero] at h
    simpa using h
  | succ m ih =>
    rw [sum_pow_succ_eq] at h
    obtain ⟨⟨i, j⟩, rfl⟩ := (powSuccEquiv p m).surjective i
    exact ih (eq_zero_of_sum_pow_mul_pow_eq_zero_one ht h j) i

/-- If every element of `F` is `∑ i : Fin p, b i ^ p * t ^ (i : ℕ)` for some `b : Fin p → F` and `t`
is not a `p`-th power, the powers `t ^ (i : ℕ)`, `i : Fin (p ^ m)`, form a basis of `F` over its
subfield `powSubfield F p m` of `p ^ m`-th powers. For `m = 1`, this says that `t` is a `p`-basis of
`F` ([Matsumura 1987, p.202][Matsumura1987]). -/
noncomputable def pBasis {t : F} (h : ∀ x : F, ∃ b : Fin p → F, x = ∑ i, b i ^ p * t ^ (i : ℕ))
    (ht : ∀ s : F, s ^ p ≠ t) (m : ℕ) : Module.Basis (Fin (p ^ m)) (powSubfield F p m) F :=
  Module.Basis.mk (v := fun i : Fin (p ^ m) ↦ t ^ (i : ℕ))
    (Fintype.linearIndependent_iff.2 fun g hg i ↦ by
      choose a ha using fun j ↦ mem_powSubfield_iff.1 (g j).property
      have h0 : ∑ j, a j ^ p ^ m * t ^ (j : ℕ) = 0 := by
        rw [← hg]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [ha j]; rfl
      exact Subtype.ext (by rw [← ha i, eq_zero_of_sum_pow_mul_pow_eq_zero ht h0 i,
        zero_pow (pow_ne_zero m hp.out.ne_zero)]; rfl))
    ((Submodule.top_le_span_range_iff_forall_exists_fun _).2 fun x ↦ by
      obtain ⟨a, rfl⟩ := exists_eq_sum_pow_mul_pow_of_forall h m x
      exact ⟨fun i ↦ ⟨a i ^ p ^ m, mem_powSubfield_iff.2 ⟨a i, rfl⟩⟩, rfl⟩)

/-- The `i`-th vector of `LocalFieldReconstruction.pBasis` is `t ^ (i : ℕ)`. -/
@[simp]
theorem pBasis_apply {t : F} (h : ∀ x : F, ∃ b : Fin p → F, x = ∑ i, b i ^ p * t ^ (i : ℕ))
    (ht : ∀ s : F, s ^ p ≠ t) (m : ℕ) (i : Fin (p ^ m)) : pBasis h ht m i = t ^ (i : ℕ) :=
  Module.Basis.mk_apply ..

end Expansion

section Separable

open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] [CharP K p]

/-- If `t` is not a `p`-th power in `K`, it is not one in a separable algebraic extension `L`
either: a `p`-th root of `t` in `L` is both separable and purely inseparable over `K`, so it lies in
`K`. -/
theorem pow_ne_algebraMap {t : K} (ht : ∀ y : K, y ^ p ≠ t) (s : L) :
    s ^ p ≠ algebraMap K L t := by
  intro hs
  have : Algebra.IsSeparable K K⟮s⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2
      (Algebra.IsSeparable.isSeparable K s)
  have : IsPurelyInseparable K K⟮s⟯ :=
    (IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem K L p).2
      ⟨1, t, by rw [pow_one, hs]⟩
  have hmem := IntermediateField.mem_adjoin_simple_self K s
  rw [IntermediateField.eq_bot_of_isPurelyInseparable_of_isSeparable K⟮s⟯,
    IntermediateField.mem_bot] at hmem
  obtain ⟨y, rfl⟩ := hmem
  exact ht y ((algebraMap K L).injective (by rw [map_pow, hs]))

/-- If every element of `K` is `∑ i : Fin p, a i ^ p * t ^ (i : ℕ)` for some `a : Fin p → K`, the
same holds in a separable algebraic extension `L` of `K`, with `t` replaced by `algebraMap K L t`:
`L` is spanned over `K` by `p`-th powers (`Field.span_map_pow_expChar_pow_eq_top_of_isSeparable`),
and the span of the powers of `t` below `p` over the subfield of `p`-th powers of `L` is closed
under multiplication ([Matsumura 1987, Thm. 25.3, Thm. 26.7][Matsumura1987]). -/
theorem exists_eq_sum_pow_mul_algebraMap_pow {t : K}
    (hK : ∀ x : K, ∃ a : Fin p → K, x = ∑ i, a i ^ p * t ^ (i : ℕ)) (x : L) :
    ∃ a : Fin p → L, x = ∑ i, a i ^ p * algebraMap K L t ^ (i : ℕ) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set t' := algebraMap K L t
  let R : Subfield L := powSubfield L p 1
  have hR (y : L) : y ^ p ∈ R := mem_powSubfield_iff.2 ⟨y, by rw [pow_one]⟩
  let S : Submodule R L := Submodule.span R (Set.range fun i : Fin p ↦ t' ^ (i : ℕ))
  have hpow (n : ℕ) : t' ^ n ∈ S := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n p with hn | hn
      · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_add]
        exact S.smul_mem ⟨t' ^ p, hR t'⟩ (ih k (by have := hp.out.pos; omega))
  have hmul {x y : L} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
    induction hx using Submodule.span_induction with
    | mem _ hx' =>
      obtain ⟨i, rfl⟩ := hx'
      induction hy using Submodule.span_induction with
      | mem _ hy' =>
        obtain ⟨j, rfl⟩ := hy'
        rw [← pow_add]
        exact hpow _
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [mul_add]; exact S.add_mem h1 h2
      | smul r _ _ h => rw [mul_smul_comm]; exact S.smul_mem r h
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_mul]; exact S.add_mem h1 h2
    | smul r _ _ h => rw [smul_mul_assoc]; exact S.smul_mem r h
  have hK' (c : K) : algebraMap K L c ∈ S := by
    obtain ⟨a, rfl⟩ := hK c
    simp only [map_sum, map_mul, map_pow]
    exact S.sum_mem fun i _ ↦ S.smul_mem ⟨_, hR (algebraMap K L (a i))⟩ (hpow i)
  have hspan := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := K) p 1
    (v := (id : L → L)) (by rw [Set.range_id, Submodule.span_univ])
  have hx : x ∈ S := by
    have hx : x ∈ Submodule.span K (Set.range fun y : L ↦ id y ^ p ^ 1) :=
      hspan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨y, rfl⟩ := h
      simpa [Subfield.smul_def] using S.smul_mem ⟨_, hR y⟩ (hpow 0)
    | zero => exact S.zero_mem
    | add _ _ _ _ h1 h2 => exact S.add_mem h1 h2
    | smul c _ _ h => rw [Algebra.smul_def]; exact hmul (hK' c) h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
  choose a ha using fun i ↦ mem_powSubfield_iff.1 (c i).property
  refine ⟨a, hc.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [Subfield.smul_def, ← ha i, pow_one, smul_eq_mul]

/-- If every element of `K` is `∑ i : Fin p, a i ^ p * t ^ (i : ℕ)` for some `a : Fin p → K`, then
every element of a separable algebraic extension `L` of `K` is
`∑ i : Fin (p ^ m), a i ^ p ^ m * algebraMap K L t ^ (i : ℕ)` for some `a : Fin (p ^ m) → L`
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem exists_eq_sum_pow_mul_pow {t : K}
    (hK : ∀ x : K, ∃ a : Fin p → K, x = ∑ i, a i ^ p * t ^ (i : ℕ)) (m : ℕ) (x : L) :
    ∃ a : Fin (p ^ m) → L, x = ∑ i, a i ^ (p ^ m) * (algebraMap K L t) ^ (i : ℕ) :=
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  exists_eq_sum_pow_mul_pow_of_forall (exists_eq_sum_pow_mul_algebraMap_pow hK) m x

/-- If `t` is not a `p`-th power in `K`, then in a separable algebraic extension `L` of `K`, the sum
`∑ i, a i ^ p ^ m * algebraMap K L t ^ (i : ℕ)` vanishes only if every `a i` does. -/
theorem sum_pow_mul_pow_eq_zero_iff {t : K} (ht : ∀ y : K, y ^ p ≠ t) (m : ℕ)
    (a : Fin (p ^ m) → L) :
    ∑ i, a i ^ (p ^ m) * (algebraMap K L t) ^ (i : ℕ) = 0 ↔ ∀ i, a i = 0 := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  refine ⟨fun h ↦ eq_zero_of_sum_pow_mul_pow_eq_zero (pow_ne_algebraMap ht) h, fun h ↦ ?_⟩
  simp [h, hp.out.ne_zero]

/-- If every element of `K` is `∑ i : Fin p, a i ^ p * t ^ (i : ℕ)` for some `a : Fin p → K` and `t`
is not a `p`-th power in `K`, then every element of a separable algebraic extension `L` of `K` is
`∑ i : Fin (p ^ m), a i ^ p ^ m * algebraMap K L t ^ (i : ℕ)` for a unique `a : Fin (p ^ m) → L`
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem existsUnique_eq_sum_pow_mul_pow {t : K}
    (hK : ∀ x : K, ∃ a : Fin p → K, x = ∑ i, a i ^ p * t ^ (i : ℕ)) (ht : ∀ y : K, y ^ p ≠ t)
    (m : ℕ) (x : L) :
    ∃! a : Fin (p ^ m) → L, x = ∑ i, a i ^ (p ^ m) * (algebraMap K L t) ^ (i : ℕ) := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨a, ha⟩ := exists_eq_sum_pow_mul_pow hK m x
  refine ⟨a, ha, fun b hb ↦ funext fun i ↦ sub_eq_zero.1 ?_⟩
  refine (sum_pow_mul_pow_eq_zero_iff ht m (b - a)).1 ?_ i
  simp only [Pi.sub_apply, sub_pow_char_pow, sub_mul, Finset.sum_sub_distrib, ← ha, ← hb,
    sub_self]

end Separable

section LocalField

open ValuativeRel

/-- Over a perfect field `k` of characteristic `p`, every power series `f` is
`∑ i : Fin p, g i ^ p * PowerSeries.X ^ (i : ℕ)` for some `g : Fin p → PowerSeries k`: the terms of
`f` whose index is `i` modulo `p` make `PowerSeries.X ^ (i : ℕ)` times the `p`-th power of a power
series, as `k` is perfect (`PowerSeries.map_frobenius_expand`). -/
theorem exists_eq_sum_pow_mul_X_pow {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
    (f : PowerSeries k) :
    ∃ g : Fin p → PowerSeries k, f = ∑ i, g i ^ p * PowerSeries.X ^ (i : ℕ) := by
  refine ⟨fun i ↦ PowerSeries.mk fun q ↦
    (frobeniusEquiv k p).symm (PowerSeries.coeff (p * q + i) f), ?_⟩
  ext n
  rw [map_sum, Finset.sum_eq_single ⟨n % p, Nat.mod_lt n hp.out.pos⟩]
  · rw [PowerSeries.coeff_mul_X_pow', ite_eq_left (Nat.mod_le n p),
      ← PowerSeries.map_frobenius_expand p hp.out.ne_zero, PowerSeries.coeff_map,
      PowerSeries.coeff_expand, ite_eq_left (Nat.dvd_sub_mod n), PowerSeries.coeff_mk,
      frobenius_apply_frobeniusEquiv_symm, Nat.mul_div_cancel' (Nat.dvd_sub_mod n),
      Nat.sub_add_cancel (Nat.mod_le n p)]
  · intro j _ hj
    rw [PowerSeries.coeff_mul_X_pow', ← PowerSeries.map_frobenius_expand p hp.out.ne_zero,
      PowerSeries.coeff_map, PowerSeries.coeff_expand]
    split_ifs with h1 h2
    · obtain ⟨c, hc⟩ := h2
      have hn : n = p * c + j := by omega
      exact (hj (Fin.ext (by simp [hn, Nat.mod_eq_of_lt j.isLt]))).elim
    · exact map_zero _
    · rfl
  · simp

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharP K p]

/-- A uniformizer of a local field of characteristic `p` is not a `p`-th power: through
`LocalFieldReconstruction.laurentSeriesEquiv` it is `PowerSeries.X`, whose order `1` is not a
multiple of `p`. -/
theorem pow_ne_uniformizer {π : 𝒪[K]} (hπ : Irreducible π) (y : K) : y ^ p ≠ π := by
  intro hy
  set e := laurentSeriesEquiv p hπ
  have hX : e ((PowerSeries.X : PowerSeries 𝓀[K]) : LaurentSeries 𝓀[K]) = π := by
    rw [laurentSeriesEquiv_coe, powerSeriesEquiv_X]
  have h : e.symm y ^ p = ((PowerSeries.X : PowerSeries 𝓀[K]) : LaurentSeries 𝓀[K]) :=
    e.injective (by rw [map_pow, e.apply_symm_apply, hy, hX])
  have h' := congrArg HahnSeries.order h
  rw [HahnSeries.order_pow, HahnSeries.ofPowerSeries_X, HahnSeries.order_single one_ne_zero,
    nsmul_eq_mul] at h'
  have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) h'
  exact hp.out.one_lt.ne' (by exact_mod_cast this)

/-- For a uniformizer `π` of a local field `K` of characteristic `p`, every element of `K` is
`∑ i : Fin p, a i ^ p * (π : K) ^ (i : ℕ)` for some `a : Fin p → K`: through
`LocalFieldReconstruction.powerSeriesEquiv` this is
`LocalFieldReconstruction.exists_eq_sum_pow_mul_X_pow` for the elements of `𝒪[K]`, and an element of
`K` is a fraction of two of them, whose denominator becomes a `p`-th power once both terms are
multiplied by the `(p - 1)`-th power of the denominator. -/
theorem exists_eq_sum_pow_mul_uniformizer_pow {π : 𝒪[K]} (hπ : Irreducible π) (x : K) :
    ∃ a : Fin p → K, x = ∑ i, a i ^ p * (π : K) ^ (i : ℕ) := by
  have hO (z : 𝒪[K]) :
      ∃ a : Fin p → K, algebraMap 𝒪[K] K z = ∑ i, a i ^ p * (π : K) ^ (i : ℕ) := by
    obtain ⟨f, rfl⟩ := (powerSeriesEquiv p hπ).surjective z
    obtain ⟨g, rfl⟩ := exists_eq_sum_pow_mul_X_pow (p := p) f
    refine ⟨fun i ↦ algebraMap 𝒪[K] K (powerSeriesEquiv p hπ (g i)), ?_⟩
    simp only [map_sum, map_mul, map_pow, powerSeriesEquiv_X]
    rfl
  obtain ⟨z, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := 𝒪[K]) x
  obtain ⟨a, ha⟩ := hO (z * w ^ (p - 1))
  have hw0 : algebraMap 𝒪[K] K w ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
  refine ⟨fun i ↦ a i / algebraMap 𝒪[K] K w, ?_⟩
  have hp1 : algebraMap 𝒪[K] K w ^ p = algebraMap 𝒪[K] K w ^ (p - 1) * algebraMap 𝒪[K] K w := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  simp only [div_pow, div_mul_eq_mul_div, ← Finset.sum_div, ← ha, map_mul, map_pow]
  rw [div_eq_div_iff hw0 (pow_ne_zero p hw0), hp1]
  ring

/-- A uniformizer `π` of a local field `K` of characteristic `p` is a `p`-basis of every separable
algebraic extension `L` of `K`: every element of `L` is
`∑ i : Fin (p ^ m), a i ^ p ^ m * algebraMap K L π ^ (i : ℕ)` for a unique `a : Fin (p ^ m) → L`
([Abrashkin 2010, §1.1][Abrashkin2010]). -/
theorem existsUnique_eq_sum_pow_mul_uniformizer_pow {L : Type*} [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] {π : 𝒪[K]} (hπ : Irreducible π) (m : ℕ) (x : L) :
    ∃! a : Fin (p ^ m) → L, x = ∑ i, a i ^ (p ^ m) * (algebraMap K L π) ^ (i : ℕ) :=
  existsUnique_eq_sum_pow_mul_pow (exists_eq_sum_pow_mul_uniformizer_pow hπ)
    (pow_ne_uniformizer hπ) m x

end LocalField

end LocalFieldReconstruction
