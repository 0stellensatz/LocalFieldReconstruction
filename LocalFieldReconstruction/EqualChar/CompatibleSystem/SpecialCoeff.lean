module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Array

/-!
# The module of special coefficients

Let `κ` be a perfect field of characteristic `p`. In the paper, `κ` is the residue field of the
maximal `p`-extension of a local field of characteristic `p`, and the module $M_{K \infty}$ is
spanned topologically, over `κ`, by generators indexed by `a : PrimeToPNat p` and `n : ℤ`
([Abrashkin 2010, §3.1][Abrashkin2010]). This file models that module by `SpecialCoeff p κ`, the
families `D : PrimeToPNat p → (ℤ →₀ κ)`, where `D a n` is the coefficient of the generator
`specialGen p a n`, the paper's $D^\infty_{an}$, and develops the linear algebra that the paper does
on it.

The powers `frobeniusZPow κ p n` of the Frobenius of `κ`, for `n : ℤ`, are linearly independent over
an infinite `κ`: a combination `sigmaPoly p c` of them, with coefficients `c : ℤ →₀ κ`, that
vanishes on `κ` has `c = 0`. A family `D : SpecialCoeff p κ` acts on the classes of `κ⸨X⸩` modulo
the image of the Artin–Schreier map and the power series: `evalPolar p D` sends the class of
`HahnSeries.single (-(a : ℤ)) x` to `sigmaPoly p (D a) x`. Over an infinite `κ`, this action
determines `D`.

A column array `A : ColArray p κ` defines the linear map `arrayMap p A`, which sends `D` to the
family whose coefficient of index `(b, n)` is the sum, over the pairs `(a, m)`, of
`frobeniusZPow κ p (n + m) (A b (a, m)) * D a (n + m)`. This is how the paper writes a special
admissible system on the module that `SpecialCoeff p κ` models: the entry `A b (a, m)` is its
coefficient $\alpha_{a, b, -m}$, which vanishes unless `(a : ℕ) * p ^ m ≤ b`
([Abrashkin 2010, §3.4][Abrashkin2010]). The array `A` is special, `IsSpecialArray p A`, when its
entries vanish in this way and no diagonal entry `A b (b, 0)` vanishes, and a linear map `F` is
special admissible, `IsSpecialAdmissible p F`, when its array `arrayOf p F` is special and defines
`F`. A special admissible map is bijective, and both it and its inverse preserve the depth
filtration `depthLT p κ ρ`, which consists of the families whose coefficients of index `(a, n)` with
`ρ ≤ n` vanish, and which the shifts `twistInt p d` of the index `n` translate.

## Main statements

* `LocalFieldReconstruction.sigmaPoly_eq_zero_iff`: over an infinite `κ`, the powers of the
  Frobenius are linearly independent.
* `LocalFieldReconstruction.arrayOf_arrayMap`,
  `LocalFieldReconstruction.isSpecialAdmissible_arrayMap`: a triangular array is the array of the
  map that it defines, and the map that a special array defines is special admissible.
* `LocalFieldReconstruction.IsSpecialArray.arrayMap_injective`,
  `LocalFieldReconstruction.IsSpecialArray.arrayMap_surjective`,
  `LocalFieldReconstruction.IsSpecialAdmissible.bijective`: a special admissible map is bijective.
* `LocalFieldReconstruction.arrayMap_mem_depthLT`,
  `LocalFieldReconstruction.IsSpecialArray.mem_depthLT_of_arrayMap_mem`: the map that a special
  array defines preserves the depth filtration, and so does its inverse.
* `LocalFieldReconstruction.evalPolar_arrayMap`: `arrayMap p A` is the transpose of an additive
  endomorphism of the classes of `κ⸨X⸩` that is given by `A` on the classes of the monomials.
* `LocalFieldReconstruction.evalPolar_injective`: over an infinite `κ`, a family is determined by
  its action on the classes of `κ⸨X⸩`.

## Implementation notes

* The paper defines $M_{K \infty}$ as the submodule that its generators, which the
  `specialGen p a n` model, generate topologically in an inverse limit, over the finite unramified
  extensions of the local field in its maximal `p`-extension, of abelianized inertia groups modulo
  `p` with scalars extended to `κ` ([Abrashkin 2010, §3.1][Abrashkin2010]). For the topology of that
  inverse limit, the closure of the span of these generators is the whole inverse limit, which is
  not what the paper uses: every element of the module that it writes down is a sum that is infinite
  in `a` and finite in `n` for each `a`. This file corrects the definition accordingly:
  `SpecialCoeff p κ` is the module of those sums. It is the closure of the span for the finer
  topology in which the elements that vanish on the classes of the Laurent series with poles of
  order below a bound form a neighbourhood of `0`. The inverse limit is never built: a family `D` is
  compared with its elements through `evalPolar p D` only.
* The paper describes a special admissible system as a `κ`-linear isomorphism that commutes with the
  Frobenius and has a triangular expansion on the generators that the `specialGen p a 0` model
  ([Abrashkin 2010, §3.4][Abrashkin2010]). In `IsSpecialAdmissible p F`, the commutation with the
  Frobenius and the continuity that the paper leaves implicit are both expressed by the equality
  `F = arrayMap p (arrayOf p F)`, and the isomorphism by the condition that no diagonal entry
  vanishes, from which bijectivity follows.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open scoped LaurentSeries

namespace LocalFieldReconstruction

/-!
## The powers of the Frobenius

The standing assumption of this file is that `κ` is a perfect field of characteristic `p`. The
section on the module of special coefficients assumes only that `κ` is a field, and the types
`SpecialCoeff p κ` and `ColArray p κ` only that `κ` has a zero.
-/

section FrobeniusPowers

variable (κ : Type*) [Field κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p] [PerfectRing κ p]

/-- The power of exponent `n : ℤ` of the Frobenius automorphism of a perfect field `κ` of
characteristic `p`. -/
def frobeniusZPow (n : ℤ) : κ ≃+* κ := (frobeniusEquiv κ p : RingAut κ) ^ n

variable {κ}

/-- The power of exponent `0` of the Frobenius is the identity. -/
@[simp]
theorem frobeniusZPow_zero : frobeniusZPow κ p 0 = RingEquiv.refl κ := zpow_zero _

/-- The power of exponent `m + n` of the Frobenius is the composite of those of exponents `m` and
`n`. -/
theorem frobeniusZPow_add (m n : ℤ) (x : κ) :
    frobeniusZPow κ p (m + n) x = frobeniusZPow κ p m (frobeniusZPow κ p n x) := by
  rw [frobeniusZPow, zpow_add]
  rfl

/-- The power of exponent `n : ℕ` of the Frobenius sends `x` to `x ^ p ^ n`. -/
theorem frobeniusZPow_natCast (n : ℕ) (x : κ) : frobeniusZPow κ p n x = x ^ p ^ n := by
  rw [frobeniusZPow, zpow_natCast, ← iterateFrobeniusEquiv_eq_pow, iterateFrobeniusEquiv_def]

/-- The power of exponent `-(n : ℤ)` of the Frobenius is the inverse of
`iterateFrobeniusEquiv κ p n`. -/
theorem frobeniusZPow_neg_natCast_eq (n : ℕ) (x : κ) :
    frobeniusZPow κ p (-(n : ℤ)) x = (iterateFrobeniusEquiv κ p n).symm x := by
  rw [frobeniusZPow, zpow_neg, zpow_natCast, ← iterateFrobeniusEquiv_eq_pow]
  rfl

/-- The power of exponent `-(n : ℤ)` of the Frobenius is the `n`-th iterate of the inverse of the
Frobenius. -/
theorem frobeniusZPow_neg_natCast (n : ℕ) (x : κ) :
    frobeniusZPow κ p (-(n : ℤ)) x = (frobeniusEquiv κ p).symm^[n] x := by
  rw [frobeniusZPow, zpow_neg, zpow_natCast, ← inv_pow, RingAut.coe_pow]
  rfl

/-- If `x ^ p ^ N = x`, then the powers of the Frobenius whose exponents `m` and `n` are congruent
modulo `N` agree at `x`. -/
theorem frobeniusZPow_eq_of_pow_eq {x : κ} {N : ℕ} (hx : x ^ p ^ N = x) {m n : ℤ}
    (h : (m : ZMod N) = n) : frobeniusZPow κ p m x = frobeniusZPow κ p n x := by
  have h1 : (frobeniusEquiv κ p : RingAut κ) ^ (N : ℤ) ∈ MulAction.stabilizer (RingAut κ) x :=
    MulAction.mem_stabilizer_iff.2 ((frobeniusZPow_natCast p N x).trans hx)
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m n N).1 h
  have h2 := MulAction.mem_stabilizer_iff.1 (zpow_mem h1 q)
  rw [← zpow_mul] at h2
  rw [eq_add_of_sub_eq' hq, frobeniusZPow_add]
  exact congrArg (frobeniusZPow κ p m) h2.symm

/-- Over an infinite perfect field `κ` of characteristic `p`, the powers of the Frobenius of
exponent `n : ℤ` are distinct. -/
theorem frobeniusZPow_injective [Infinite κ] : Function.Injective (frobeniusZPow κ p) := by
  refine injective_zpow_iff_not_isOfFinOrder.2 fun h ↦ ?_
  obtain ⟨d, hd, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine Polynomial.X_pow_sub_X_ne_zero (R := κ) (Nat.one_lt_pow hd.ne' hp.out.one_lt)
    (Polynomial.zero_of_eval_zero _ fun x ↦ ?_)
  rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← iterateFrobeniusEquiv_def,
    iterateFrobeniusEquiv_eq_pow, h1, sub_eq_zero]
  rfl

/-- The combination, with coefficients `c`, of the powers of the Frobenius of a perfect field `κ` of
characteristic `p`: the additive map that sends `x` to the sum of the
`c n * frobeniusZPow κ p n x`. -/
def sigmaPoly (c : ℤ →₀ κ) : κ →+ κ where
  toFun x := c.sum fun n a ↦ a * frobeniusZPow κ p n x
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finsupp.sum_add]

/-- `sigmaPoly p c x` is the sum of the `c n * frobeniusZPow κ p n x`. -/
theorem sigmaPoly_apply (c : ℤ →₀ κ) (x : κ) :
    sigmaPoly p c x = c.sum fun n a ↦ a * frobeniusZPow κ p n x := rfl

/-- The combination with coefficients `0` is `0`. -/
@[simp]
theorem sigmaPoly_zero : sigmaPoly p (0 : ℤ →₀ κ) = 0 :=
  AddMonoidHom.ext fun x ↦ (sigmaPoly_apply p 0 x).trans Finsupp.sum_zero_index

/-- `sigmaPoly p c` is additive in the coefficients `c`. -/
theorem sigmaPoly_add (c d : ℤ →₀ κ) : sigmaPoly p (c + d) = sigmaPoly p c + sigmaPoly p d :=
  AddMonoidHom.ext fun x ↦ (sigmaPoly_apply p (c + d) x).trans
    (Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _)

/-- `sigmaPoly p c` is subtractive in the coefficients `c`. -/
theorem sigmaPoly_sub (c d : ℤ →₀ κ) : sigmaPoly p (c - d) = sigmaPoly p c - sigmaPoly p d :=
  eq_sub_of_add_eq (by rw [← sigmaPoly_add, sub_add_cancel])

/-- `sigmaPoly p c x` commutes with the finite sums of coefficients `c`. -/
theorem sigmaPoly_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ →₀ κ) (x : κ) :
    sigmaPoly p (∑ i ∈ s, f i) x = ∑ i ∈ s, sigmaPoly p (f i) x :=
  map_sum (AddMonoidHom.mk' (fun c ↦ sigmaPoly p c x) fun c d ↦ by rw [sigmaPoly_add]; rfl) f s

/-- `sigmaPoly p c x` is homogeneous in the coefficients `c`. -/
theorem sigmaPoly_smul (r : κ) (c : ℤ →₀ κ) (x : κ) :
    sigmaPoly p (r • c) x = r * sigmaPoly p c x := by
  rw [sigmaPoly_apply, Finsupp.sum_smul_index' fun _ ↦ zero_mul _, sigmaPoly_apply,
    Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

/-- The combination with the single coefficient `a` at `n` sends `x` to
`a * frobeniusZPow κ p n x`. -/
theorem sigmaPoly_single (n : ℤ) (a x : κ) :
    sigmaPoly p (Finsupp.single n a) x = a * frobeniusZPow κ p n x :=
  (sigmaPoly_apply p _ x).trans (Finsupp.sum_single_index (zero_mul _))

/-- Over an infinite perfect field `κ` of characteristic `p`, the powers of the Frobenius of
exponent `n : ℤ` are linearly independent over `κ`: a combination `sigmaPoly p c` of them vanishes
at every `x` if and only if `c = 0`. -/
theorem sigmaPoly_eq_zero_iff [Infinite κ] (c : ℤ →₀ κ) : (∀ x, sigmaPoly p c x = 0) ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h x ↦ by rw [h, sigmaPoly_zero, AddMonoidHom.zero_apply]⟩
  have hli := (linearIndependent_monoidHom κ κ).comp
    (fun n : ℤ ↦ ((frobeniusZPow κ p n : κ →+* κ) : κ →* κ))
    fun m n hmn ↦ frobeniusZPow_injective p (RingEquiv.ext fun x ↦ DFunLike.congr_fun hmn x)
  refine linearIndependent_iff.1 hli c (funext fun x ↦ ?_)
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  exact h x

end FrobeniusPowers

/-! ## The module of special coefficients -/

section Coefficients

/-- The module of special coefficients over `κ`: the families `D` of elements `D a n` of `κ`, for
`a : PrimeToPNat p` and `n : ℤ`, such that for each `a` only finitely many `D a n` are nonzero. The
family `D` stands for the sum of the multiples by the `D a n` of the generators of the module of the
paper that the `specialGen p a n` model. These sums form the closure of the span of these generators
for the uniform convergence on the classes of the Laurent series with poles of order below each
bound. This corrects the definition of the paper, which takes the closure in an inverse limit: for
the topology of the inverse limit, that closure is the whole inverse limit
([Abrashkin 2010, §3.1][Abrashkin2010]). -/
abbrev SpecialCoeff (p : ℕ) (κ : Type*) [Zero κ] : Type _ := PrimeToPNat p → (ℤ →₀ κ)

variable (p : ℕ) {κ : Type*} [Field κ]

/-- The family whose only nonzero coefficient is `1`, at the index `(a, n)`: the generator
$D^\infty_{an}$ of the paper ([Abrashkin 2010, §3.1][Abrashkin2010]). -/
def specialGen (a : PrimeToPNat p) (n : ℤ) : SpecialCoeff p κ := Pi.single a (Finsupp.single n 1)

/-- The coefficient of index `(b, m)` of `specialGen p a n` is `1` if `b = a` and `n = m`, and `0`
otherwise. -/
theorem specialGen_apply (a b : PrimeToPNat p) (n m : ℤ) :
    (specialGen p a n : SpecialCoeff p κ) b m = if b = a ∧ n = m then 1 else 0 := by
  by_cases h : b = a
  · subst h
    simp [specialGen, Finsupp.single_apply, eq_comm]
  · simp [specialGen, h]

variable (κ) in
/-- The families of depth below `ρ`: those whose coefficients of index `(a, n)` with `ρ ≤ n` vanish.
For `ρ = 0`, it is the submodule that the generators `specialGen p a n` with `n < 0` span
topologically ([Abrashkin 2010, Prop. 3.2][Abrashkin2010]). -/
def depthLT (ρ : ℤ) : Submodule κ (SpecialCoeff p κ) where
  carrier := {D | ∀ a n, ρ ≤ n → D a n = 0}
  add_mem' hD hE a n hn := by rw [Pi.add_apply, add_apply, hD a n hn, hE a n hn, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c D hD a n hn := by rw [Pi.smul_apply, smul_apply, hD a n hn, smul_zero]

variable {p} in
/-- `D` lies in `depthLT p κ ρ` if and only if its coefficients of index `(a, n)` with `ρ ≤ n`
vanish. -/
theorem mem_depthLT_iff {ρ : ℤ} {D : SpecialCoeff p κ} :
    D ∈ depthLT p κ ρ ↔ ∀ a n, ρ ≤ n → D a n = 0 := Iff.rfl

variable (κ) in
/-- The depth filtration is increasing. -/
theorem depthLT_mono : Monotone (depthLT p κ) := fun _ _ h _ hD a n hn ↦ hD a n (h.trans hn)

/-- The shift by `d` of the second index, as a linear automorphism of the module of special
coefficients: the coefficient of index `(a, n)` of `twistInt p d D` is `D a (n + d)`. It sends
`specialGen p a n` to `specialGen p a (n - d)`, as does, on the generators $D_{an}$ of the paper,
the `d`-th power of the map that the automorphism of the local field lifting the Frobenius of the
residue field and fixing the uniformizer induces ([Abrashkin 2010, Prop. 2.1][Abrashkin2010]). -/
def twistInt (d : ℤ) : SpecialCoeff p κ ≃ₗ[κ] SpecialCoeff p κ :=
  LinearEquiv.piCongrRight fun _ ↦ Finsupp.domLCongr (Equiv.addRight (-d))

/-- The coefficient of index `(a, n)` of `twistInt p d D` is `D a (n + d)`. -/
@[simp]
theorem twistInt_apply (d : ℤ) (D : SpecialCoeff p κ) (a : PrimeToPNat p) (n : ℤ) :
    twistInt p d D a n = D a (n + d) := by
  simp [twistInt, Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply]

/-- The shift by `0` is the identity. -/
theorem twistInt_zero : twistInt p (0 : ℤ) = LinearEquiv.refl κ (SpecialCoeff p κ) := by
  ext D a n
  simp

/-- The shift by `d + e` is the shift by `d` followed by the shift by `e`. -/
theorem twistInt_add (d e : ℤ) :
    twistInt (κ := κ) p (d + e) = (twistInt p d).trans (twistInt p e) := by
  ext D a n
  rw [LinearEquiv.trans_apply, twistInt_apply, twistInt_apply, twistInt_apply, add_comm d,
    add_assoc]

variable {p} in
/-- `twistInt p d D` has depth below `ρ` if and only if `D` has depth below `ρ + d`. -/
theorem mem_depthLT_twistInt {d ρ : ℤ} {D : SpecialCoeff p κ} :
    twistInt p d D ∈ depthLT p κ ρ ↔ D ∈ depthLT p κ (ρ + d) := by
  refine ⟨fun h a n hn ↦ ?_, fun h a n hn ↦ ?_⟩
  · have h' := h a (n - d) (by omega)
    rwa [twistInt_apply, sub_add_cancel] at h'
  · rw [twistInt_apply]
    exact h a (n + d) (by omega)

end Coefficients

/-! ## Column arrays and the maps that they define -/

section Arrays

variable (p : ℕ) [hp : Fact p.Prime] {κ : Type*} [Field κ] [CharP κ p] [PerfectRing κ p]

/-- The finitely supported function that sends `n` to `frobeniusZPow κ p n c * f (n + r)`: the shift
by `r` of `f`, multiplied by the conjugates of `c` under the powers of the Frobenius. -/
def shiftTwist (c : κ) (r : ℕ) (f : ℤ →₀ κ) : ℤ →₀ κ :=
  Finsupp.onFinset (f.support.image fun n ↦ n - (r : ℤ))
    (fun n ↦ frobeniusZPow κ p n c * f (n + r)) fun n hn ↦
    Finset.mem_image.2 ⟨n + r, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hn),
      add_sub_cancel_right _ _⟩

/-- The value at `n` of `shiftTwist p c r f` is `frobeniusZPow κ p n c * f (n + r)`. -/
@[simp]
theorem shiftTwist_apply (c : κ) (r : ℕ) (f : ℤ →₀ κ) (n : ℤ) :
    shiftTwist p c r f n = frobeniusZPow κ p n c * f (n + r) := rfl

/-- `shiftTwist p c r f` is additive in `f`. -/
theorem shiftTwist_add (c : κ) (r : ℕ) (f g : ℤ →₀ κ) :
    shiftTwist p c r (f + g) = shiftTwist p c r f + shiftTwist p c r g := by
  ext n
  simp [mul_add]

/-- `shiftTwist p c r f` is additive in `c`. -/
theorem shiftTwist_add_left (c c' : κ) (r : ℕ) (f : ℤ →₀ κ) :
    shiftTwist p (c + c') r f = shiftTwist p c r f + shiftTwist p c' r f := by
  ext n
  simp [add_mul]

/-- `shiftTwist p c r f` is homogeneous in `f`. -/
theorem shiftTwist_smul (c : κ) (r : ℕ) (a : κ) (f : ℤ →₀ κ) :
    shiftTwist p c r (a • f) = a • shiftTwist p c r f := by
  ext n
  simp [mul_left_comm]

/-- The combination of the powers of the Frobenius with coefficients `shiftTwist p c r f` sends `x`
to the value of the combination with coefficients `f` at `frobeniusZPow κ p (-(r : ℤ)) (c * x)`. -/
theorem sigmaPoly_shiftTwist (c : κ) (r : ℕ) (f : ℤ →₀ κ) (x : κ) :
    sigmaPoly p (shiftTwist p c r f) x = sigmaPoly p f (frobeniusZPow κ p (-(r : ℤ)) (c * x)) := by
  rw [sigmaPoly_apply, shiftTwist, Finsupp.onFinset_sum _ fun _ ↦ zero_mul _,
    Finset.sum_image (sub_left_injective.injOn), sigmaPoly_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sub_add_cancel, ← frobeniusZPow_add, map_mul, sub_eq_add_neg]
  ring

/-- The column arrays over `κ`: the families `A` of elements `A b (a, m)` of `κ`, for
`a b : PrimeToPNat p` and `m : ℕ`, such that for each `b` only finitely many `A b (a, m)` are
nonzero. The entry `A b (a, m)` stands for the coefficient $\alpha_{a, b, -m}$ of a special
admissible system ([Abrashkin 2010, §3.4][Abrashkin2010]). -/
abbrev ColArray (p : ℕ) (κ : Type*) [Zero κ] : Type _ := PrimeToPNat p → (PrimeToPNat p × ℕ →₀ κ)

/-- The linear map that a column `v` defines: it sends `D` to the finitely supported function whose
value at `n` is the sum, over the pairs `(a, m)`, of
`frobeniusZPow κ p (n + m) (v (a, m)) * D a (n + m)`. -/
def colMap (v : PrimeToPNat p × ℕ →₀ κ) : SpecialCoeff p κ →ₗ[κ] (ℤ →₀ κ) where
  toFun D := v.sum fun am c ↦ shiftTwist p (frobeniusZPow κ p (am.2 : ℤ) c) am.2 (D am.1)
  map_add' D E := by simp only [Pi.add_apply, shiftTwist_add, Finsupp.sum_add]
  map_smul' r D := by
    simp only [Pi.smul_apply, shiftTwist_smul, Finsupp.smul_sum, RingHom.id_apply]

/-- The value at `n` of `colMap p v D` is the sum, over the pairs `am`, of
`frobeniusZPow κ p (n + am.2) (v am) * D am.1 (n + am.2)`. -/
theorem colMap_apply (v : PrimeToPNat p × ℕ →₀ κ) (D : SpecialCoeff p κ) (n : ℤ) :
    colMap p v D n = v.sum fun am c ↦ frobeniusZPow κ p (n + am.2) c * D am.1 (n + am.2) := by
  simp only [colMap, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum_apply, shiftTwist_apply,
    ← frobeniusZPow_add]

/-- The combination of the powers of the Frobenius with coefficients `colMap p v D` sends `x` to the
sum, over the pairs `am`, of the values of the combinations with coefficients `D am.1` at
`v am * frobeniusZPow κ p (-(am.2 : ℤ)) x`. -/
theorem sigmaPoly_colMap (v : PrimeToPNat p × ℕ →₀ κ) (D : SpecialCoeff p κ) (x : κ) :
    sigmaPoly p (colMap p v D) x =
      v.sum fun am c ↦ sigmaPoly p (D am.1) (c * frobeniusZPow κ p (-(am.2 : ℤ)) x) := by
  refine (sigmaPoly_sum p v.support _ x).trans (Finset.sum_congr rfl fun am _ ↦ ?_)
  rw [sigmaPoly_shiftTwist, map_mul, ← frobeniusZPow_add, neg_add_cancel, frobeniusZPow_zero,
    RingEquiv.refl_apply]

/-- The linear endomorphism of the module of special coefficients that a column array `A` defines:
the coefficient of index `(b, n)` of `arrayMap p A D` is the sum, over the pairs `(a, m)`, of
`frobeniusZPow κ p (n + m) (A b (a, m)) * D a (n + m)`. It is the form of a special admissible
system on the module of the paper that `SpecialCoeff p κ` models: it commutes with the Frobenius and
sends the generator `specialGen p a 0` to the sum, over the pairs `(b, m)`, of the
`A b (a, m) • specialGen p b (-(m : ℤ))` ([Abrashkin 2010, §3.4][Abrashkin2010]). -/
def arrayMap (A : ColArray p κ) : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ :=
  LinearMap.pi fun b ↦ colMap p (A b)

/-- The component of index `b` of `arrayMap p A D` is `colMap p (A b) D`. -/
theorem arrayMap_apply (A : ColArray p κ) (D : SpecialCoeff p κ) (b : PrimeToPNat p) :
    arrayMap p A D b = colMap p (A b) D := rfl

/-- The coefficient of index `(b, -(m : ℤ))` of `arrayMap p A (specialGen p a 0)` is the entry
`A b (a, m)`. -/
theorem arrayMap_specialGen (A : ColArray p κ) (a b : PrimeToPNat p) (m : ℕ) :
    arrayMap p A (specialGen p a 0) b (-(m : ℤ)) = A b (a, m) := by
  rw [arrayMap_apply, colMap_apply, Finsupp.sum, Finset.sum_eq_single (a, m)]
  · simp [specialGen_apply]
  · rintro ⟨a', m'⟩ - h
    rw [specialGen_apply, ite_eq_right, mul_zero]
    rintro ⟨rfl, h0⟩
    exact h (by rw [show m' = m by omega])
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, map_zero, zero_mul]

/-- The coefficients of index `(b, n)` with `0 < n` of `arrayMap p A (specialGen p a 0)` vanish. -/
theorem arrayMap_specialGen_of_pos (A : ColArray p κ) (a b : PrimeToPNat p) {n : ℤ} (hn : 0 < n) :
    arrayMap p A (specialGen p a 0) b n = 0 := by
  rw [arrayMap_apply, colMap_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun am _ ↦ ?_
  rw [specialGen_apply, ite_eq_right, mul_zero]
  rintro ⟨-, h⟩
  omega

/-- The column array of a linear endomorphism `F` of the module of special coefficients: its entry
`arrayOf p F b (a, m)` is the coefficient of index `(b, -(m : ℤ))` of `F (specialGen p a 0)` if
`(a : ℕ) * p ^ m ≤ b`, and `0` otherwise. -/
def arrayOf (F : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ) : ColArray p κ := fun b ↦
  Finsupp.onFinset (PrimeToPNat.finsetLE p b ×ˢ Finset.range (b + 1))
    (fun am ↦ if (am.1 : ℕ) * p ^ am.2 ≤ b then F (specialGen p am.1 0) b (-(am.2 : ℤ)) else 0)
    fun am h ↦ by
      have h1 : (am.1 : ℕ) * p ^ am.2 ≤ b := not_not.1 fun h' ↦ h (ite_eq_right h')
      rw [Finset.mem_product, PrimeToPNat.mem_finsetLE, Finset.mem_range]
      exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)).trans h1,
        Nat.lt_succ_of_le ((Nat.lt_pow_self hp.out.one_lt).le.trans
          ((Nat.le_mul_of_pos_left _ am.1.coe_pos).trans h1))⟩

omit [CharP κ p] [PerfectRing κ p] in
/-- If `(a : ℕ) * p ^ m ≤ b`, then the entry `arrayOf p F b (a, m)` is the coefficient of index
`(b, -(m : ℤ))` of `F (specialGen p a 0)`. -/
theorem arrayOf_apply_of_le (F : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ) {a b : PrimeToPNat p}
    {m : ℕ} (h : (a : ℕ) * p ^ m ≤ b) :
    arrayOf p F b (a, m) = F (specialGen p a 0) b (-(m : ℤ)) := by
  rw [arrayOf, Finsupp.onFinset_apply, ite_eq_left h]

/-- If `D` has depth below `ρ`, then so has its image `arrayMap p A D` under the map that any column
array `A` defines. -/
theorem arrayMap_mem_depthLT (A : ColArray p κ) {ρ : ℤ} {D : SpecialCoeff p κ}
    (h : D ∈ depthLT p κ ρ) : arrayMap p A D ∈ depthLT p κ ρ := fun b n hn ↦ by
  rw [arrayMap_apply, colMap_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun am _ ↦ by rw [h am.1 (n + am.2) (by omega), mul_zero]

/-! ## Special arrays -/

/-- A column array is special when its entries `A b (a, m)` vanish unless `(a : ℕ) * p ^ m ≤ b`, and
its diagonal entries `A b (b, 0)` do not vanish. The first condition is the vanishing of the
coefficients of a special admissible system that the entries `A b (a, m)` stand for, unless
`(a : ℕ) * p ^ m ≤ b` ([Abrashkin 2010, §3.4][Abrashkin2010]); the second one makes the map that the
array defines bijective. -/
def IsSpecialArray (A : ColArray p κ) : Prop :=
  (∀ b a m, A b (a, m) ≠ 0 → (a : ℕ) * p ^ m ≤ b) ∧ ∀ b, A b (b, 0) ≠ 0

/-- A linear endomorphism `F` of the module of special coefficients is special admissible when its
column array is special and defines `F`. This is the form in which the paper describes a special
admissible system on the module that `SpecialCoeff p κ` models: an isomorphism that commutes with
the Frobenius and has a triangular expansion on the generators that the `specialGen p a 0` model
([Abrashkin 2010, §3.4][Abrashkin2010]). -/
def IsSpecialAdmissible (F : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ) : Prop :=
  IsSpecialArray p (arrayOf p F) ∧ F = arrayMap p (arrayOf p F)

/-- A column array `A` whose entries `A b (a, m)` vanish unless `(a : ℕ) * p ^ m ≤ b` is the column
array of the map that it defines. -/
theorem arrayOf_arrayMap {A : ColArray p κ}
    (hA : ∀ b a m, A b (a, m) ≠ 0 → (a : ℕ) * p ^ m ≤ b) : arrayOf p (arrayMap p A) = A := by
  ext b ⟨a, m⟩
  by_cases h : (a : ℕ) * p ^ m ≤ b
  · rw [arrayOf_apply_of_le p _ h, arrayMap_specialGen]
  · rw [arrayOf, Finsupp.onFinset_apply, ite_eq_right h, not_not.1 fun h' ↦ h (hA b a m h')]

/-- The map that a special column array defines is special admissible. -/
theorem isSpecialAdmissible_arrayMap {A : ColArray p κ} (hA : IsSpecialArray p A) :
    IsSpecialAdmissible p (arrayMap p A) := by
  rw [IsSpecialAdmissible, arrayOf_arrayMap p hA.1]
  exact ⟨hA, rfl⟩

/-- For a column array `A` whose entries `A b (a, m)` vanish unless `(a : ℕ) * p ^ m ≤ b`, the
component of index `b` of `arrayMap p A D` depends only on the components of `D` of index `a` with
`(a : ℕ) ≤ b`. -/
theorem arrayMap_apply_congr {A : ColArray p κ}
    (hA : ∀ b a m, A b (a, m) ≠ 0 → (a : ℕ) * p ^ m ≤ b) {D D' : SpecialCoeff p κ}
    {b : PrimeToPNat p} (h : ∀ a : PrimeToPNat p, (a : ℕ) ≤ b → D a = D' a) :
    arrayMap p A D b = arrayMap p A D' b := by
  ext n
  rw [arrayMap_apply, arrayMap_apply, colMap_apply, colMap_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun am ham ↦ ?_
  rw [h am.1 ((Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)).trans
    (hA b am.1 am.2 (Finsupp.mem_support_iff.1 ham)))]

/-- For a column array `A` whose entries `A b (a, m)` vanish unless `(a : ℕ) * p ^ m ≤ b`, the
coefficient of index `(b, n)` of `arrayMap p A D` is the sum of the diagonal term
`frobeniusZPow κ p n (A b (b, 0)) * D b n` and of the same coefficient for the family
`Function.update D b 0`, which involves only the components of `D` of index `a` with `a < b`. -/
theorem arrayMap_apply_self {A : ColArray p κ}
    (hA : ∀ b a m, A b (a, m) ≠ 0 → (a : ℕ) * p ^ m ≤ b) (D : SpecialCoeff p κ)
    (b : PrimeToPNat p) (n : ℤ) :
    arrayMap p A D b n =
      frobeniusZPow κ p n (A b (b, 0)) * D b n + arrayMap p A (Function.update D b 0) b n := by
  have hD : Pi.single b (D b) + Function.update D b 0 = D := by
    ext c : 1
    by_cases h : c = b
    · subst h
      simp
    · simp [h]
  conv_lhs => rw [← hD, map_add]
  rw [Pi.add_apply, add_apply]
  congr 1
  rw [arrayMap_apply, colMap_apply, Finsupp.sum, Finset.sum_eq_single (b, 0)]
  · simp
  · rintro ⟨a, m⟩ ham h
    by_cases hab : a = b
    · subst hab
      have hm : m ≠ 0 := fun hm ↦ h (by rw [hm])
      exact absurd (hA a a m (Finsupp.mem_support_iff.1 ham)) (not_le.2
        (lt_mul_of_one_lt_right a.coe_pos (Nat.one_lt_pow hm hp.out.one_lt)))
    · simp [hab]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, map_zero, zero_mul]

section Bijectivity

variable {p} {A : ColArray p κ} {F : SpecialCoeff p κ →ₗ[κ] SpecialCoeff p κ}

private theorem IsSpecialArray.apply_eq_zero (hA : IsSpecialArray p A) {D : SpecialCoeff p κ}
    {ρ : ℤ} {b₀ : PrimeToPNat p} (h : ∀ b ≤ b₀, ∀ n, ρ ≤ n → arrayMap p A D b n = 0)
    (b : PrimeToPNat p) : b ≤ b₀ → ∀ n, ρ ≤ n → D b n = 0 := by
  refine (measure fun b : PrimeToPNat p ↦ (b : ℕ)).wf.induction
    (C := fun b ↦ b ≤ b₀ → ∀ n, ρ ≤ n → D b n = 0) b fun b ih hb n hn ↦ ?_
  have key := arrayMap_apply_self p hA.1 D b n
  have h0 : arrayMap p A (Function.update D b 0) b n = 0 := by
    rw [arrayMap_apply, colMap_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun am ham ↦ ?_
    have hle : (am.1 : ℕ) ≤ b := (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)).trans
      (hA.1 b am.1 am.2 (Finsupp.mem_support_iff.1 ham))
    by_cases hab : am.1 = b
    · rw [hab, Function.update_self, zero_apply, mul_zero]
    · rw [Function.update_of_ne hab, ih am.1 (lt_of_le_of_ne hle fun h' ↦ hab (PrimeToPNat.ext h'))
        (le_trans hle hb) (n + am.2) (by omega), mul_zero]
  rw [h b hb n hn, h0, add_zero] at key
  exact (mul_eq_zero.1 key.symm).resolve_left
    ((frobeniusZPow κ p n).map_ne_zero_iff.2 (hA.2 b))

/-- The map that a special column array defines is injective. -/
theorem IsSpecialArray.arrayMap_injective (hA : IsSpecialArray p A) :
    Function.Injective (arrayMap p A) :=
  (injective_iff_map_eq_zero _).2 fun D hD ↦ funext fun b ↦ Finsupp.ext fun n ↦
    hA.apply_eq_zero (ρ := n) (b₀ := b) (fun b' _ n' _ ↦ by rw [hD]; rfl) b le_rfl n le_rfl

/-- If the image of `D` under the map that a special column array defines has depth below `ρ`, then
so has `D`: the inverse of that map preserves the depth filtration. -/
theorem IsSpecialArray.mem_depthLT_of_arrayMap_mem (hA : IsSpecialArray p A) {ρ : ℤ}
    {D : SpecialCoeff p κ} (h : arrayMap p A D ∈ depthLT p κ ρ) : D ∈ depthLT p κ ρ :=
  fun b n hn ↦ hA.apply_eq_zero (b₀ := b) (fun b' _ n' hn' ↦ h b' n' hn') b le_rfl n hn

/-- The map that a special column array defines is surjective: the components of a preimage are
found by recursion on their index, each from the previous ones. -/
theorem IsSpecialArray.arrayMap_surjective (hA : IsSpecialArray p A) :
    Function.Surjective (arrayMap p A) := fun Q ↦ by
  have wf : WellFounded fun a b : PrimeToPNat p ↦ (a : ℕ) < b := InvImage.wf _ Nat.lt_wfRel.wf
  let G (b : PrimeToPNat p) (r : ∀ a : PrimeToPNat p, (a : ℕ) < b → ℤ →₀ κ) : ℤ →₀ κ :=
    shiftTwist p (A b (b, 0))⁻¹ 0
      (Q b - arrayMap p A (fun a ↦ if h : (a : ℕ) < b then r a h else 0) b)
  have hE (b : PrimeToPNat p) : wf.fix G b = shiftTwist p (A b (b, 0))⁻¹ 0
      (Q b - arrayMap p A (Function.update (wf.fix G) b 0) b) := by
    rw [wf.fix_eq G b]
    refine congrArg (fun f ↦ shiftTwist p (A b (b, 0))⁻¹ 0 (Q b - f))
      (arrayMap_apply_congr p hA.1 fun a hab ↦ ?_)
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [PrimeToPNat.ext h, Function.update_self, dite_eq_right (lt_irrefl _)]
    · rw [dite_eq_left h, Function.update_of_ne (ne_of_lt (show a < b from h))]
  refine ⟨wf.fix G, funext fun b ↦ Finsupp.ext fun n ↦ ?_⟩
  rw [arrayMap_apply_self p hA.1, hE b, shiftTwist_apply, map_inv₀, Nat.cast_zero, add_zero,
    mul_inv_cancel_left₀ ((frobeniusZPow κ p n).map_ne_zero_iff.2 (hA.2 b)), sub_apply,
    sub_add_cancel]

/-- A special admissible endomorphism of the module of special coefficients is bijective. -/
theorem IsSpecialAdmissible.bijective (h : IsSpecialAdmissible p F) : Function.Bijective F := by
  rw [h.2]
  exact ⟨h.1.arrayMap_injective, h.1.arrayMap_surjective⟩

/-- A special admissible endomorphism of the module of special coefficients, as a linear
automorphism. -/
def IsSpecialAdmissible.toLinearEquiv (h : IsSpecialAdmissible p F) :
    SpecialCoeff p κ ≃ₗ[κ] SpecialCoeff p κ :=
  LinearEquiv.ofBijective F h.bijective

/-- The automorphism `h.toLinearEquiv` is the map `F`. -/
@[simp]
theorem IsSpecialAdmissible.toLinearEquiv_apply (h : IsSpecialAdmissible p F)
    (D : SpecialCoeff p κ) : h.toLinearEquiv D = F D := rfl

end Bijectivity

/-! ## The action on the classes of Laurent series -/

local notation "V°" => ArtinSchreierPolarQuotient κ⸨X⸩ p (integralPart κ)

/-- The action of a family `D` of special coefficients on the classes of `κ⸨X⸩` modulo the image of
the Artin–Schreier map and the power series: the additive map that sends the class of
`HahnSeries.single (-(a : ℤ)) x` to the sum of the `D a n * frobeniusZPow κ p n x`. It extends to
the families the description of the generators $D_{an}$ of the paper as the composites of the
coordinates of a class with the powers of the Frobenius
([Abrashkin 2010, §§1.4, 2.2][Abrashkin2010]). -/
def evalPolar (D : SpecialCoeff p κ) : V° →+ κ :=
  (Finsupp.liftAddHom fun a ↦ sigmaPoly p (D a)).comp (polarQuotientEquiv p).symm.toAddMonoidHom

/-- `evalPolar p D v` is the sum, over the indices `a`, of the values of `sigmaPoly p (D a)` at the
coordinates of `v`. -/
theorem evalPolar_apply (D : SpecialCoeff p κ) (v : V°) :
    evalPolar p D v = ((polarQuotientEquiv p).symm v).sum fun a x ↦ sigmaPoly p (D a) x :=
  Finsupp.liftAddHom_apply _ _

/-- `evalPolar p D` sends the class of `HahnSeries.single (-(b : ℤ)) x` to `sigmaPoly p (D b) x`. -/
theorem evalPolar_monomial (D : SpecialCoeff p κ) (b : PrimeToPNat p) (x : κ) :
    evalPolar p D (polarQuotientMonomial p b x) = sigmaPoly p (D b) x :=
  (congrArg (Finsupp.liftAddHom fun a ↦ sigmaPoly p (D a))
    ((polarQuotientEquiv p).symm_apply_apply (Finsupp.single b x))).trans
    (Finsupp.liftAddHom_apply_single _ b x)

/-- `evalPolar p D` sends the class of `z` to the sum, over the indices `a`, of the values of
`sigmaPoly p (D a)` at the coordinates `artinSchreierCoord p a z`. -/
theorem evalPolar_mk (D : SpecialCoeff p κ) (z : κ⸨X⸩) :
    evalPolar p D (ArtinSchreierPolarQuotient.mk p (integralPart κ) z) =
      (coordFinsupp p z).sum fun a x ↦ sigmaPoly p (D a) x :=
  Finsupp.liftAddHom_apply _ (coordFinsupp p z)

/-- `evalPolar p D v` is additive in `D`. -/
theorem evalPolar_add (D E : SpecialCoeff p κ) (v : V°) :
    evalPolar p (D + E) v = evalPolar p D v + evalPolar p E v := by
  rw [evalPolar_apply, evalPolar_apply, evalPolar_apply, ← Finsupp.sum_add]
  simp only [Pi.add_apply, sigmaPoly_add, AddMonoidHom.add_apply]

/-- `evalPolar p D v` is subtractive in `D`. -/
theorem evalPolar_sub (D E : SpecialCoeff p κ) (v : V°) :
    evalPolar p (D - E) v = evalPolar p D v - evalPolar p E v :=
  eq_sub_of_add_eq (by rw [← evalPolar_add, sub_add_cancel])

/-- `evalPolar p D v` is homogeneous in `D`. -/
theorem evalPolar_smul (r : κ) (D : SpecialCoeff p κ) (v : V°) :
    evalPolar p (r • D) v = r * evalPolar p D v := by
  rw [evalPolar_apply, evalPolar_apply, Finsupp.mul_sum]
  simp only [Pi.smul_apply, sigmaPoly_smul]

/-- Let `T` be an additive endomorphism of the classes of `κ⸨X⸩` modulo the image of the
Artin–Schreier map and the power series that sends the class of `HahnSeries.single (-(b : ℤ)) x` to
the sum, over the pairs `(a, m)`, of the classes of the
`HahnSeries.single (-(a : ℤ)) (A b (a, m) * frobeniusZPow κ p (-(m : ℤ)) x)`. Then `arrayMap p A` is
the transpose of `T`: the action of `arrayMap p A D` is the action of `D` composed with `T`. -/
theorem evalPolar_arrayMap (A : ColArray p κ) (T : V° →+ V°)
    (hT : ∀ b x, T (polarQuotientMonomial p b x) = (A b).sum fun am c ↦
      polarQuotientMonomial p am.1 (c * frobeniusZPow κ p (-(am.2 : ℤ)) x))
    (D : SpecialCoeff p κ) (v : V°) : evalPolar p (arrayMap p A D) v = evalPolar p D (T v) := by
  suffices h : (evalPolar p (arrayMap p A D)).comp (polarQuotientEquiv p).toAddMonoidHom =
      ((evalPolar p D).comp T).comp (polarQuotientEquiv p).toAddMonoidHom by
    simpa using DFunLike.congr_fun h ((polarQuotientEquiv p).symm v)
  refine Finsupp.addHom_ext fun b x ↦ ?_
  change evalPolar p (arrayMap p A D) (polarQuotientMonomial p b x) =
    evalPolar p D (T (polarQuotientMonomial p b x))
  rw [evalPolar_monomial, arrayMap_apply, sigmaPoly_colMap, hT, map_finsuppSum]
  simp only [evalPolar_monomial]

/-- Over an infinite perfect field `κ` of characteristic `p`, a family of special coefficients is
determined by its action on the classes of `κ⸨X⸩` modulo the image of the Artin–Schreier map and the
power series. -/
theorem evalPolar_injective [Infinite κ] {D D' : SpecialCoeff p κ}
    (h : ∀ v, evalPolar p D v = evalPolar p D' v) : D = D' :=
  funext fun b ↦ sub_eq_zero.1 ((sigmaPoly_eq_zero_iff p _).1 fun x ↦ by
    rw [sigmaPoly_sub, AddMonoidHom.sub_apply, ← evalPolar_monomial, ← evalPolar_monomial, h,
      sub_self])

end Arrays

end LocalFieldReconstruction
