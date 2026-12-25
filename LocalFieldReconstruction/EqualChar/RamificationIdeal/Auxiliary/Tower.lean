module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Field
public import LocalFieldReconstruction.Ramification.AdditiveArtinSchreier

/-!
# The Galois tower of the auxiliary field

Let K be a local field of characteristic `p`, with a uniformizer `π`, let `P : AuxData p` be
parameters as in `LocalFieldReconstruction.AuxData`, and write q = `P.q`, n = `P.n`, m = `P.m`, m* =
`P.mstar` and Ω = `AlgebraicClosure K`. This file builds inside Ω a tower K ⊂ K′ ⊂ K″ ⊂ M′ of finite
Galois extensions of K, and embeds Abrashkin's auxiliary field K₁ = `AuxField K π P` into its top
M′:

* K′ = `auxK' K P` is the unramified extension of degree `P.Nstar * (p - 1)`. It contains the space
  V = `auxV K P` of the roots of X ^ q - m* X, which has q elements and is stable under
  multiplication by the field with q elements, and the n-th roots of unity.
* K″ = `auxK'' π P` is K′(u0), for a root u0 = `auxU0 π P` of X ^ n - `π`. It is a Kummer extension
  of K′, totally and tamely ramified of degree n, and u0 is a uniformizer of K″.
* M′ = `auxM' π P` is K″(U), for a root U = `auxU π P` of X ^ q - m* X = u0 ^ (-m). It is an
  additive Artin–Schreier extension of K″ with Galois group isomorphic to V, totally ramified of
  degree q, and every automorphism of M′ over K″ other than the identity has lower index m + 1.
* The `K`-embedding ι₁ = `auxEmbedding π P` of K₁ into M′ sends the generator x = T ^ (-m) of K₁ to
  U ^ n. Its image E₁ is K(U ^ n), and M′ is Galois over E₁ of degree `P.Nstar * (p - 1) * n`, with
  ramification index n, so tamely ramified.

The embedding realizes K₁ inside a separable closure of K ([Abrashkin 2010, §4.3][Abrashkin2010]).
The tower is not the paper's: it is this project's own construction, which replaces the paper's
route to the ramification of K₁, and sets up the computation of the ramification filtration of M′
over K₁ from the two explicit layers K″ / K′ (Kummer) and M′ / K″ (additive Artin–Schreier).

## Main definitions

* `LocalFieldReconstruction.auxV K P`: the space V of the roots of X ^ q - m* X in Ω, and
  `LocalFieldReconstruction.auxVK'' π P`, the same space as an additive subgroup of K″.
* `LocalFieldReconstruction.auxK' K P`, `LocalFieldReconstruction.auxK'' π P`,
  `LocalFieldReconstruction.auxM' π P`: the fields K′, K″ and M′, as intermediate fields of Ω over
  K.
* `LocalFieldReconstruction.auxU0 π P`, `LocalFieldReconstruction.auxU π P`: the generators u0 and
  U.
* `LocalFieldReconstruction.auxAutEquiv π P`: the isomorphism of the Galois group of M′ over K″
  with V.
* `LocalFieldReconstruction.auxEmbedding π P`: the `K`-embedding ι₁ of K₁ into Ω, and
  `LocalFieldReconstruction.auxUniformizer π P`: the image t₁ of the uniformizer T of K₁.

## Main statements

* `LocalFieldReconstruction.card_auxV`, `LocalFieldReconstruction.additivePolynomial_auxV`,
  `LocalFieldReconstruction.smul_mem_auxV`, `LocalFieldReconstruction.auxV_pow_eq_one`,
  `LocalFieldReconstruction.AuxData.sub_one_mul_sub_one_dvd_pow_sub_one`: V has q elements, its
  additive polynomial is X ^ q - m* X, it is stable under the field with q elements, and its nonzero
  elements are roots of unity of order dividing (q - 1)(p - 1), which divides q ^ (p - 1) - 1.
* `LocalFieldReconstruction.isUnramified_auxK'`, `LocalFieldReconstruction.mem_auxK'_of_mem_auxV`,
  `LocalFieldReconstruction.mem_auxK'_of_pow_eq_one`: K′ is unramified over K, and contains V and
  the n-th roots of unity.
* `LocalFieldReconstruction.irreducible_auxU0`, `LocalFieldReconstruction.ramificationIndex_auxK''`,
  `LocalFieldReconstruction.isTamelyRamified_auxK''`, `LocalFieldReconstruction.finrank_auxK''`: u0
  is a uniformizer of K″, which has ramification index n over K, is tamely ramified over K, and has
  degree `P.Nstar * (p - 1) * n` over K.
* `LocalFieldReconstruction.isTotallyRamified_auxK''_auxK'`,
  `LocalFieldReconstruction.ramificationIndex_auxK''_auxK'`,
  `LocalFieldReconstruction.isTamelyRamified_auxK''_auxK'`: K″ is totally and tamely ramified over
  K′, with ramification index n.
* `LocalFieldReconstruction.lowerIndex_auxM'`,
  `LocalFieldReconstruction.lowerRamificationGroupReal_auxM'_eq_top`,
  `LocalFieldReconstruction.lowerRamificationGroupReal_auxM'_eq_bot`: the lower indices of M′ over
  K″ are m + 1, so its lower ramification groups are the whole Galois group up to m and trivial
  past m.
* `LocalFieldReconstruction.isTotallyRamified_auxM'`,
  `LocalFieldReconstruction.ramificationIndex_auxM'_auxK''`,
  `LocalFieldReconstruction.finrank_auxM'_auxK''`,
  `LocalFieldReconstruction.ramificationIndex_auxM'`, `LocalFieldReconstruction.finrank_auxM'`: M′
  is totally ramified of degree q over K″, and has ramification index n q and degree
  `P.Nstar * (p - 1) * n * q` over K.
* The instances `LocalFieldReconstruction.isGalois_auxK'`,
  `LocalFieldReconstruction.isGalois_auxK''`, `LocalFieldReconstruction.isGalois_auxM'`,
  `LocalFieldReconstruction.isGalois_auxM'_auxK''` and
  `LocalFieldReconstruction.isGalois_auxM'_fieldRange_auxEmbedding`: K′, K″ and M′ are Galois over
  K, and M′ is Galois over K″ and over E₁.
* `LocalFieldReconstruction.auxU0_mem_adjoin_auxU`, `LocalFieldReconstruction.auxM'_eq_sup`: u0 lies
  in K(U), so that M′ = K′(U).
* `LocalFieldReconstruction.auxEmbedding_auxGen`,
  `LocalFieldReconstruction.fieldRange_auxEmbedding`,
  `LocalFieldReconstruction.range_auxEmbedding_le`, `LocalFieldReconstruction.auxUniformizer_zpow`,
  `LocalFieldReconstruction.auxEmbedding_auxEquiv_uniformizer`: ι₁ sends x to U ^ n, its image is
  K(U ^ n) ⊆ M′, and t₁ ^ (-m) = U ^ n, where t₁ is the image of α(`π`) = T for the isomorphism α =
  `auxEquiv π P`.
* `LocalFieldReconstruction.auxEmbedding_vle_iff`: ι₁ respects the valuations.
* `LocalFieldReconstruction.finrank_fieldRange_auxEmbedding`,
  `LocalFieldReconstruction.ramificationIndex_fieldRange_auxEmbedding`: E₁ has degree and
  ramification index q over K.
* `LocalFieldReconstruction.finrank_auxM'_fieldRange_auxEmbedding`,
  `LocalFieldReconstruction.ramificationIndex_auxM'_fieldRange_auxEmbedding`,
  `LocalFieldReconstruction.isTamelyRamified_auxM'_fieldRange_auxEmbedding`: M′ has degree
  `P.Nstar * (p - 1) * n` and ramification index n over E₁, and is tamely ramified over E₁.

## Implementation notes

* Every field of the tower is an `IntermediateField K Ω`. The algebraic closure carries no
  valuation, so a finite intermediate field gets its structure of a local field from Tau Ceti, by
  `TauCeti.finiteIntermediateFieldValuativeRel`, `TauCeti.finiteIntermediateFieldTopology` and their
  companions, installed locally in a proof and never as instances. A statement about ramification
  instead takes the structure as instance arguments, any structure whose valuation extends that of
  K, so that it applies to whichever structure the user installs.
* M′ as an extension of K″ is `IntermediateField.extendScalars (auxK''_le_auxM' π P)`, identified
  with K″(U) by `LocalFieldReconstruction.extendScalars_auxM'`. The additive Artin–Schreier lemmas
  of `LocalFieldReconstruction.Ramification.AdditiveArtinSchreier` apply to it with the space
  `auxVK'' π P` and the constant u0 ^ (-m), whose valuation is that of the uniformizer u0 to the
  power -m.
* K′ has degree `P.Nstar * (p - 1)` over K so that it contains every element of Ω fixed by the power
  map y ↦ y ^ (q ^ (p - 1)). Indeed, if the residue field of K has p ^ N elements, then K′ contains
  the roots of X ^ (p ^ (N * `P.Nstar` * (p - 1))) - X, and p ^ (N * `P.Nstar` * (p - 1)) is a power
  of q ^ (p - 1). The elements of V are fixed, since v ^ q = m* v and m* ^ (p - 1) = 1, and so are
  the n-th roots of unity, since n divides q - 1.
* The Kummer layer is computed over K′ with its spectral structure: K′ is unramified over K, so `π`
  remains a uniformizer of K′ (`TauCeti.IsUnramified.irreducible_algebraMap`), and the Kummer lemmas
  `LocalFieldReconstruction.irreducible_of_pow_eq_algebraMap` and
  `LocalFieldReconstruction.finrank_eq_of_pow_eq_algebraMap` apply to u0.
* K″ and M′ are Galois over K by the normality criterion
  `IntermediateField.normal_iff_forall_map_le`: a `K`-embedding σ of Ω sends u0 to ζ u0 for an n-th
  root of unity ζ, and U to ζ ^ (-m) U + v for some v in V.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

open ValuativeRel Polynomial TauCeti IntermediateField
open scoped IntermediateField

namespace LocalFieldReconstruction

/-- A `P.n`-th root of unity is fixed by the `P.q`-th power map, as `P.n` divides `P.q - 1`. -/
theorem pow_q_eq_self_of_pow_n_eq_one {M : Type*} [Monoid M] {p : ℕ} [Fact p.Prime]
    {P : AuxData p} {x : M} (hx : x ^ P.n = 1) : x ^ P.q = x := by
  rw [P.q_eq, pow_succ, mul_comm P.d, pow_mul, hx, one_pow, one_mul]

/-- If `N` is a normal intermediate field and `σ x` lies in `N ⊔ F⟮x⟯`, then `σ` maps `N ⊔ F⟮x⟯`
into itself. -/
private theorem map_sup_adjoin_simple_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Normal F E] {N : IntermediateField F E} [Normal F N] (σ : E →ₐ[F] E) {x : E}
    (hx : σ x ∈ N ⊔ F⟮x⟯) : (N ⊔ F⟮x⟯).map σ ≤ N ⊔ F⟮x⟯ := by
  rw [IntermediateField.map_le_iff_le_comap]
  refine sup_le (fun y hy ↦ ?_) (adjoin_simple_le_iff.2 hx)
  exact le_sup_left (a := N) ((normal_iff_forall_map_le.1 ‹Normal F N› σ) ⟨y, hy, rfl⟩)

/-! ## The space V -/

section Space

variable (K : Type*) [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] (P : AuxData p)

local notation "Ω" => AlgebraicClosure K

/-- The additive subgroup V of the roots in `Ω` of X ^ `P.q` - `P.mstar` X. -/
noncomputable def auxV : AddSubgroup Ω :=
  ((iterateFrobenius Ω p P.Nstar).toAddMonoidHom + AddMonoidHom.mulLeft (-(P.mstar : Ω))).ker

variable {K P} in
/-- An element of `Ω` lies in `auxV K P` if and only if it is a root of X ^ `P.q` - `P.mstar` X. -/
theorem mem_auxV {x : Ω} : x ∈ auxV K P ↔ x ^ P.q + -(P.mstar : Ω) * x = 0 :=
  Iff.rfl

omit hp in
/-- The degree `P.q`, a power of `p`, vanishes in `Ω`. -/
theorem natCast_q_eq_zero : (P.q : Ω) = 0 :=
  (CharP.cast_eq_zero_iff Ω p _).2 (dvd_pow_self p (by have := P.one_le_Nstar; omega))

omit hp in
/-- The constant `P.mstar`, prime to `p`, does not vanish in `Ω`. -/
theorem natCast_mstar_ne_zero : (P.mstar : Ω) ≠ 0 :=
  fun h ↦ P.not_dvd_mstar ((CharP.cast_eq_zero_iff Ω p _).1 h)

private theorem natDegree_C_mul_X_lt :
    (C (-(P.mstar : Ω)) * X).natDegree < (X ^ P.q : Polynomial Ω).natDegree := by
  rw [natDegree_C_mul_X _ (neg_ne_zero.2 (natCast_mstar_ne_zero K P)), natDegree_X_pow]
  exact P.one_lt_q

/-- The polynomial X ^ `P.q` - `P.mstar` X has degree `P.q`. -/
theorem natDegree_auxVPoly : (X ^ P.q + C (-(P.mstar : Ω)) * X).natDegree = P.q := by
  rw [natDegree_add_eq_left_of_natDegree_lt (natDegree_C_mul_X_lt K P), natDegree_X_pow]

/-- The polynomial X ^ `P.q` - `P.mstar` X is monic. -/
theorem monic_auxVPoly : (X ^ P.q + C (-(P.mstar : Ω)) * X).Monic :=
  (monic_X_pow P.q).add_of_left (degree_lt_degree (natDegree_C_mul_X_lt K P))

omit hp in
/-- The polynomial X ^ `P.q` - `P.mstar` X is separable: its derivative is the nonzero constant
-`P.mstar`. -/
theorem separable_auxVPoly : (X ^ P.q + C (-(P.mstar : Ω)) * X).Separable := by
  have hr := neg_ne_zero.2 (natCast_mstar_ne_zero K P)
  refine (separable_def' _).2 ⟨0, C (-(P.mstar : Ω))⁻¹, ?_⟩
  rw [derivative_add, derivative_X_pow, derivative_C_mul_X, natCast_q_eq_zero K P, C_0, zero_mul,
    zero_add, zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hr, C_1]

private theorem mem_auxV_iff_mem_roots {x : Ω} :
    x ∈ auxV K P ↔ x ∈ (X ^ P.q + C (-(P.mstar : Ω)) * X).roots := by
  rw [mem_roots (monic_auxVPoly K P).ne_zero, IsRoot.def, mem_auxV]
  simp

/-- The space `auxV K P` is finite: it consists of roots of a nonzero polynomial. -/
instance : Finite (auxV K P) := by
  classical
  exact Set.Finite.to_subtype ((X ^ P.q + C (-(P.mstar : Ω)) * X).roots.toFinset.finite_toSet.subset
    fun _ hx ↦ Multiset.mem_toFinset.2 ((mem_auxV_iff_mem_roots K P).1 hx))

/-- The `Fintype` structure on `auxV K P` that the additive polynomial of `auxV K P` uses. -/
noncomputable instance : Fintype (auxV K P) :=
  Fintype.ofFinite _

/-- The space `auxV K P` has `P.q` elements: X ^ `P.q` - `P.mstar` X is separable of degree `P.q`
and splits in `Ω`. -/
theorem card_auxV : Fintype.card (auxV K P) = P.q := by
  classical
  refine (Fintype.card_of_subtype (p := (· ∈ auxV K P)) _ fun x ↦
    Multiset.mem_toFinset.trans (mem_auxV_iff_mem_roots K P).symm).trans ?_
  rw [Multiset.toFinset_card_of_nodup (nodup_roots (separable_auxVPoly K P)),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_auxVPoly]

/-- The additive polynomial of `auxV K P`, the product of the X - v over its elements v, is X ^
`P.q` - `P.mstar` X. -/
theorem additivePolynomial_auxV :
    (auxV K P).additivePolynomial = X ^ P.q + C (-(P.mstar : Ω)) * X := by
  refine (eq_of_monic_of_dvd_of_natDegree_le (AddSubgroup.monic_additivePolynomial _)
    (monic_auxVPoly K P) ?_ ?_).symm
  · rw [AddSubgroup.additivePolynomial_eq_prod]
    refine Finset.prod_dvd_of_coprime
      ((pairwise_coprime_X_sub_C Subtype.val_injective).set_pairwise _) fun v _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def]
    simpa using (mem_auxV.1 v.property)
  · rw [AddSubgroup.natDegree_additivePolynomial, card_auxV, natDegree_auxVPoly]

variable {K P}

/-- The space `auxV K P` is stable under multiplication by the elements `c` of the field with `P.q`
elements, those with `c ^ P.q = c`. -/
theorem smul_mem_auxV {c v : Ω} (hc : c ^ P.q = c) (hv : v ∈ auxV K P) : c * v ∈ auxV K P := by
  rw [mem_auxV] at hv ⊢
  rw [mul_pow, hc]
  linear_combination c * hv

/-- A nonzero element `v` of `auxV K P` satisfies `v ^ (P.q - 1) = P.mstar`. -/
theorem pow_q_sub_one_of_mem_auxV {v : Ω} (hv : v ∈ auxV K P) (hv0 : v ≠ 0) :
    v ^ (P.q - 1) = P.mstar := by
  rw [mem_auxV] at hv
  refine mul_right_cancel₀ hv0 ?_
  rw [← pow_succ, Nat.sub_add_cancel P.one_lt_q.le]
  linear_combination hv

/-- The constant `P.mstar`, prime to `p`, is a `(p - 1)`-th root of unity in `Ω`. -/
theorem natCast_mstar_pow_sub_one : (P.mstar : Ω) ^ (p - 1) = 1 := by
  have h : ((P.mstar : ZMod p)) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one fun h ↦ P.not_dvd_mstar ((ZMod.natCast_eq_zero_iff _ _).1 h)
  simpa using congrArg (ZMod.castHom (dvd_refl p) Ω) h

/-- A nonzero element `v` of `auxV K P` is a root of unity: `v ^ ((P.q - 1) * (p - 1)) = 1`. -/
theorem auxV_pow_eq_one {v : Ω} (hv : v ∈ auxV K P) (hv0 : v ≠ 0) :
    v ^ ((P.q - 1) * (p - 1)) = 1 := by
  rw [pow_mul, pow_q_sub_one_of_mem_auxV hv hv0, natCast_mstar_pow_sub_one]

/-- The order `(P.q - 1) * (p - 1)` of `LocalFieldReconstruction.auxV_pow_eq_one` divides
`P.q ^ (p - 1) - 1`: the quotient of `P.q ^ (p - 1) - 1` by `P.q - 1` is the sum of the `P.q ^ i`
for `i < p - 1`, which is `p - 1` modulo `P.q - 1`, a multiple of `p - 1`. -/
theorem AuxData.sub_one_mul_sub_one_dvd_pow_sub_one :
    (P.q - 1) * (p - 1) ∣ P.q ^ (p - 1) - 1 := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hpq : (p : ℤ) - 1 ∣ (P.q : ℤ) - 1 := by
    simpa [AuxData.q] using sub_dvd_pow_sub_pow (p : ℤ) 1 P.Nstar
  have hsum : (p : ℤ) - 1 ∣ ∑ i ∈ Finset.range (p - 1), (P.q : ℤ) ^ i := by
    have h : ∑ i ∈ Finset.range (p - 1), (P.q : ℤ) ^ i =
        ∑ i ∈ Finset.range (p - 1), ((P.q : ℤ) ^ i - 1) + ((p : ℤ) - 1) := by
      rw [Finset.sum_sub_distrib]
      simp [Nat.cast_sub hp1]
    rw [h]
    refine dvd_add (Finset.dvd_sum fun i _ ↦ hpq.trans ?_) dvd_rfl
    simpa using sub_dvd_pow_sub_pow (P.q : ℤ) 1 i
  rw [← Int.natCast_dvd_natCast]
  push_cast [Nat.cast_sub P.one_lt_q.le, Nat.cast_sub hp1,
    Nat.cast_sub (Nat.one_le_pow _ _ (zero_lt_one.trans P.one_lt_q))]
  rw [← geom_sum_mul]
  exact (mul_dvd_mul_left _ hsum).trans (dvd_of_eq (mul_comm _ _))

/-- An element `v` of `auxV K P` is fixed by the `P.q ^ (p - 1)`-th power map, so lies in the field
with `P.q ^ (p - 1)` elements. -/
theorem pow_pow_eq_self_of_mem_auxV {v : Ω} (hv : v ∈ auxV K P) : v ^ P.q ^ (p - 1) = v := by
  have hq : v ^ P.q = P.mstar * v := by
    rw [mem_auxV] at hv
    linear_combination hv
  have hm : (P.mstar : Ω) ^ P.q = P.mstar := by
    have h := map_natCast (iterateFrobenius Ω p P.Nstar) P.mstar
    rwa [iterateFrobenius_def] at h
  have h (k : ℕ) : v ^ P.q ^ k = (P.mstar : Ω) ^ k * v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, mul_pow, ← pow_mul, mul_comm k, pow_mul, hm, hq,
        pow_succ]; ring
  rw [h, natCast_mstar_pow_sub_one, one_mul]

end Space

/-! ## The unramified layer K′ -/

section Unramified

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] (P : AuxData p)

local notation "Ω" => AlgebraicClosure K

/-- The unramified extension K′ of `K` of degree `P.Nstar * (p - 1)` inside `Ω`. -/
noncomputable def auxK' : IntermediateField K Ω :=
  unramifiedExtension K Ω (P.Nstar * (p - 1))

/-- The degree `P.Nstar * (p - 1)` of K′ over `K` is not zero. -/
theorem auxK'_degree_ne_zero : P.Nstar * (p - 1) ≠ 0 :=
  Nat.mul_ne_zero (by have := P.one_le_Nstar; omega) (by have := hp.out.two_le; omega)

omit [CharP K p] in
/-- The field `auxK' K P` has degree `P.Nstar * (p - 1)` over `K`. -/
theorem finrank_auxK' : Module.finrank K (auxK' K P) = P.Nstar * (p - 1) :=
  finrank_unramifiedExtension (auxK'_degree_ne_zero P)

omit hp [CharP K p] in
/-- The field `auxK' K P` is unramified over `K`, for every local-field structure on it whose
valuation extends that of `K`. -/
theorem isUnramified_auxK' [ValuativeRel (auxK' K P)] [TopologicalSpace (auxK' K P)]
    [IsNonarchimedeanLocalField (auxK' K P)] [ValuativeExtension K (auxK' K P)] :
    IsUnramified K (auxK' K P) :=
  @isUnramified_unramifiedExtension _ _ _ _ _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_›

variable {K P}

/-- The field `auxK' K P` is finite over `K`. -/
instance : FiniteDimensional K (auxK' K P) :=
  finiteDimensional_unramifiedExtension K Ω _

/-- The field `auxK' K P` is Galois over `K`. -/
instance isGalois_auxK' : IsGalois K (auxK' K P) :=
  isGalois_unramifiedExtension K Ω _

/-- An element of `Ω` fixed by the `P.q ^ (p - 1)`-th power map lies in `auxK' K P`: the number of
elements of the residue field of `K`, raised to the power `P.Nstar * (p - 1)`, is a power of
`P.q ^ (p - 1)`. -/
theorem mem_auxK'_of_pow_eq_self {x : Ω} (hx : x ^ P.q ^ (p - 1) = x) : x ∈ auxK' K P := by
  let _ := Fintype.ofFinite 𝓀[K]
  obtain ⟨N, -, hN⟩ := FiniteField.card 𝓀[K] p
  have hc : Nat.card 𝓀[K] ^ (P.Nstar * (p - 1)) = (P.q ^ (p - 1)) ^ (N : ℕ) := by
    rw [Nat.card_eq_fintype_card, hN, AuxData.q, ← pow_mul, ← pow_mul, ← pow_mul]
    ring_nf
  refine rootSet_subset_unramifiedExtension K Ω _ ?_
  rw [mem_rootSet, map_sub, map_pow, aeval_X, sub_eq_zero]
  refine ⟨X_pow_sub_X_ne_zero (Nat.one_lt_pow (auxK'_degree_ne_zero P) Finite.one_lt_card), ?_⟩
  have hfix : Function.IsFixedPt (· ^ P.q ^ (p - 1)) x := hx
  have h := hfix.iterate N
  rwa [pow_iterate, Function.IsFixedPt, ← hc] at h

/-- The space `auxV K P` lies in `auxK' K P`. -/
theorem mem_auxK'_of_mem_auxV {v : Ω} (hv : v ∈ auxV K P) : v ∈ auxK' K P :=
  mem_auxK'_of_pow_eq_self (pow_pow_eq_self_of_mem_auxV hv)

/-- The `P.n`-th roots of unity in `Ω` lie in `auxK' K P`: they are fixed by the `P.q`-th power map,
as `P.n` divides `P.q - 1`. -/
theorem mem_auxK'_of_pow_eq_one {x : Ω} (hx : x ^ P.n = 1) : x ∈ auxK' K P := by
  refine mem_auxK'_of_pow_eq_self ?_
  have hfix : Function.IsFixedPt (· ^ P.q) x := pow_q_eq_self_of_pow_n_eq_one hx
  have h := hfix.iterate (p - 1)
  rwa [pow_iterate, Function.IsFixedPt] at h

end Unramified

/-! ## The tower -/

section Tower

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [hp : Fact p.Prime] (π : 𝒪[K]) (P : AuxData p)

local notation "Ω" => AlgebraicClosure K

/-- A root u0 in `Ω` of X ^ `P.n` - `π`. -/
noncomputable def auxU0 : Ω :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (π : K)) P.n_pos).choose

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The element `auxU0 π P` is a `P.n`-th root of `π`. -/
theorem auxU0_pow : auxU0 π P ^ P.n = algebraMap K Ω (π : K) :=
  (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (π : K)) P.n_pos).choose_spec

/-- The Kummer layer K″ = K′(u0) of the tower, where K′ = `auxK' K P` and u0 = `auxU0 π P`. -/
noncomputable def auxK'' : IntermediateField K Ω :=
  auxK' K P ⊔ K⟮auxU0 π P⟯

/-- The field `auxK' K P` lies in `auxK'' π P`. -/
theorem auxK'_le_auxK'' : auxK' K P ≤ auxK'' π P :=
  le_sup_left

/-- The element `auxU0 π P` lies in `auxK'' π P`. -/
theorem auxU0_mem_auxK'' : auxU0 π P ∈ auxK'' π P :=
  le_sup_right (a := auxK' K P) (mem_adjoin_simple_self K _)

/-- The field K″, as an intermediate field over K′, is K′(u0). -/
theorem extendScalars_auxK'' :
    extendScalars (auxK'_le_auxK'' π P) = (auxK' K P)⟮auxU0 π P⟯ :=
  restrictScalars_injective K (restrictScalars_adjoin_eq_sup _ _ _).symm

/-- The element `auxU0 π P` generates K″ over K′. -/
private theorem adjoin_auxU0_extendScalars :
    (auxK' K P)⟮(⟨auxU0 π P, auxU0_mem_auxK'' π P⟩ : extendScalars (auxK'_le_auxK'' π P))⟯ =
      ⊤ := by
  apply map_injective (extendScalars (auxK'_le_auxK'' π P)).val
  rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  exact (extendScalars_auxK'' π P).symm

variable [CharP K p]

/-- The space `auxV K P` lies in `auxK'' π P`. -/
theorem mem_auxK''_of_mem_auxV {v : Ω} (hv : v ∈ auxV K P) : v ∈ auxK'' π P :=
  auxK'_le_auxK'' π P (mem_auxK'_of_mem_auxV hv)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The polynomial X ^ `P.q` - `P.mstar` X - `auxU0 π P ^ (-(P.m : ℤ))` over `Ω` is not constant. -/
theorem degree_auxUPoly_ne_zero :
    (X ^ P.q + C (-(P.mstar : Ω)) * X - C (auxU0 π P ^ (-(P.m : ℤ)))).degree ≠ 0 := by
  have hm : (X ^ P.q + C (-(P.mstar : Ω)) * X - C (auxU0 π P ^ (-(P.m : ℤ)))).natDegree = P.q := by
    rw [natDegree_sub_C, natDegree_auxVPoly]
  exact (natDegree_pos_iff_degree_pos.1 (by rw [hm]; exact P.one_lt_q.trans' zero_lt_one)).ne'

/-- A root U in `Ω` of X ^ `P.q` - `P.mstar` X = u0 ^ (-`P.m`), where u0 = `auxU0 π P`. -/
noncomputable def auxU : Ω :=
  (IsAlgClosed.exists_root _ (degree_auxUPoly_ne_zero π P)).choose

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The element `auxU π P` is a root of X ^ `P.q` - `P.mstar` X - `auxU0 π P ^ (-(P.m : ℤ))`. -/
theorem auxU_spec :
    auxU π P ^ P.q + -(P.mstar : Ω) * auxU π P = auxU0 π P ^ (-(P.m : ℤ)) := by
  have h : IsRoot (X ^ P.q + C (-(P.mstar : Ω)) * X - C (auxU0 π P ^ (-(P.m : ℤ)))) (auxU π P) :=
    (IsAlgClosed.exists_root _ (degree_auxUPoly_ne_zero π P)).choose_spec
  rw [IsRoot.def] at h
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at h
  exact sub_eq_zero.1 h

/-- The additive Artin–Schreier layer M′ = K″(U) of the tower, where K″ = `auxK'' π P` and U =
`auxU π P`. -/
noncomputable def auxM' : IntermediateField K Ω :=
  auxK'' π P ⊔ K⟮auxU π P⟯

/-- The field `auxK'' π P` lies in `auxM' π P`. -/
theorem auxK''_le_auxM' : auxK'' π P ≤ auxM' π P :=
  le_sup_left

/-- The element `auxU π P` lies in `auxM' π P`. -/
theorem auxU_mem_auxM' : auxU π P ∈ auxM' π P :=
  le_sup_right (a := auxK'' π P) (mem_adjoin_simple_self K _)

omit [CharP K p] in
/-- The field `auxK'' π P` is finite over `K`. -/
instance : FiniteDimensional K (auxK'' π P) := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) (auxU0 π P))
  unfold auxK''
  infer_instance

/-- The field `auxM' π P` is finite over `K`. -/
instance : FiniteDimensional K (auxM' π P) := by
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) (auxU π P))
  unfold auxM'
  infer_instance

/-- The field M′, as an intermediate field over K″, is K″(U). -/
theorem extendScalars_auxM' : extendScalars (auxK''_le_auxM' π P) = (auxK'' π P)⟮auxU π P⟯ :=
  restrictScalars_injective K (restrictScalars_adjoin_eq_sup _ _ _).symm

/-- The field `auxM' π P` is finite over `auxK'' π P`. -/
instance : FiniteDimensional (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) := by
  rw [extendScalars_auxM']
  exact adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) (auxU π P)).tower_top

/-- The space V = `auxV K P`, as an additive subgroup of K″ = `auxK'' π P`. -/
noncomputable def auxVK'' : AddSubgroup (auxK'' π P) :=
  (auxV K P).comap (algebraMap (auxK'' π P) Ω).toAddMonoidHom

/-- The space `auxVK'' π P` is finite, as `auxV K P` is. -/
instance : Finite (auxVK'' π P) :=
  Finite.of_injective (fun x : auxVK'' π P ↦ (⟨(x : auxK'' π P), x.property⟩ : auxV K P))
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun v : auxV K P ↦ (v : Ω)) h))

/-- The `Fintype` structure on `auxVK'' π P` that the additive Artin–Schreier lemmas use. -/
noncomputable instance : Fintype (auxVK'' π P) :=
  Fintype.ofFinite _

/-- The image of `auxVK'' π P` in `Ω` is `auxV K P`, since `auxV K P` lies in `auxK'' π P`. -/
theorem map_auxVK'' :
    (auxVK'' π P).map (algebraMap (auxK'' π P) Ω).toAddMonoidHom = auxV K P := by
  rw [auxVK'', AddSubgroup.map_comap_eq, inf_eq_right]
  intro v hv
  exact ⟨⟨v, mem_auxK''_of_mem_auxV π P hv⟩, rfl⟩

/-- The additive polynomial of `auxVK'' π P`, mapped to `Ω`, is X ^ `P.q` - `P.mstar` X. -/
theorem map_additivePolynomial_auxVK'' :
    (auxVK'' π P).additivePolynomial.map (algebraMap (auxK'' π P) Ω) =
      X ^ P.q + C (-(P.mstar : Ω)) * X := by
  rw [← additivePolynomial_map _ (algebraMap (auxK'' π P) Ω).injective _ (map_auxVK'' π P),
    additivePolynomial_auxV]

/-- The space `auxVK'' π P` has `P.q` elements. -/
theorem card_auxVK'' : Fintype.card (auxVK'' π P) = P.q := by
  rw [← AddSubgroup.natDegree_additivePolynomial, ← natDegree_map (algebraMap (auxK'' π P) Ω),
    map_additivePolynomial_auxVK'', natDegree_auxVPoly]

/-- The additive polynomial of `auxVK'' π P` sends `auxU π P` to `auxU0 π P ^ (-(P.m : ℤ))`. -/
theorem aeval_auxU_additivePolynomial :
    aeval (auxU π P) (auxVK'' π P).additivePolynomial = auxU0 π P ^ (-(P.m : ℤ)) := by
  rw [aeval_def, eval₂_eq_eval_map, map_additivePolynomial_auxVK'']
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
  exact auxU_spec π P

/-- The equation of `auxU π P`, inside M′ over K″. -/
theorem aeval_auxU_extendScalars :
    aeval (⟨auxU π P, auxU_mem_auxM' π P⟩ : extendScalars (auxK''_le_auxM' π P))
        (auxVK'' π P).additivePolynomial =
      algebraMap (auxK'' π P) (extendScalars (auxK''_le_auxM' π P))
        ((⟨auxU0 π P, auxU0_mem_auxK'' π P⟩ : auxK'' π P) ^ (-(P.m : ℤ))) := by
  apply (algebraMap (extendScalars (auxK''_le_auxM' π P)) Ω).injective
  rw [← aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  exact (aeval_auxU_additivePolynomial π P).trans (map_zpow₀ (algebraMap (auxK'' π P) Ω)
    ⟨auxU0 π P, auxU0_mem_auxK'' π P⟩ _).symm

/-- The element `auxU π P` generates M′ over K″. -/
theorem adjoin_auxU_extendScalars :
    (auxK'' π P)⟮(⟨auxU π P, auxU_mem_auxM' π P⟩ : extendScalars (auxK''_le_auxM' π P))⟯ = ⊤ := by
  apply map_injective (extendScalars (auxK''_le_auxM' π P)).val
  rw [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  exact (extendScalars_auxM' π P).symm

/-- The field `auxM' π P` is Galois over `auxK'' π P`: it is generated by a root of an additive
polynomial minus a constant, whose roots differ by the elements of `auxVK'' π P`. -/
instance isGalois_auxM'_auxK'' : IsGalois (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) :=
  (auxVK'' π P).isGalois_of_aeval_additivePolynomial_eq (aeval_auxU_extendScalars π P)
    (adjoin_auxU_extendScalars π P)

/-- The element `auxU π P` is separable over `auxK'' π P`. -/
theorem isSeparable_auxU : IsSeparable (auxK'' π P) (auxU π P) := by
  refine ((auxVK'' π P).separable_additivePolynomial_sub_C
    ((⟨auxU0 π P, auxU0_mem_auxK'' π P⟩ : auxK'' π P) ^ (-(P.m : ℤ)))).of_dvd
    (minpoly.dvd _ _ ?_)
  rw [map_sub, aeval_C, aeval_auxU_additivePolynomial, map_zpow₀, sub_eq_zero]
  rfl

/-! ### The Galois property over `K` -/

section Galois

variable [Fact (Irreducible π)]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharP K p] in
/-- The element `auxU0 π P` is not zero. -/
theorem auxU0_ne_zero : auxU0 π P ≠ 0 := by
  intro h
  have h' := auxU0_pow π P
  rw [h, zero_pow P.n_pos.ne', eq_comm, map_eq_zero] at h'
  exact (Fact.out : Irreducible π).ne_zero (Subtype.ext h')

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The element `auxU0 π P` is separable over `K`: it is a root of X ^ `P.n` - `π`, separable as `p`
does not divide `P.n`. -/
theorem isSeparable_auxU0 : IsSeparable K (auxU0 π P) := by
  have hπ0 : (π : K) ≠ 0 := fun h ↦ (Fact.out : Irreducible π).ne_zero (Subtype.ext h)
  have hn : (P.n : K) ≠ 0 := fun h ↦ P.not_dvd_n ((CharP.cast_eq_zero_iff K p _).1 h)
  refine (separable_X_pow_sub_C (π : K) hn hπ0).of_dvd (minpoly.dvd K _ ?_)
  rw [map_sub, map_pow, aeval_X, aeval_C, auxU0_pow, sub_self]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The element u0 = `auxU0 π P` lies in K(U), for U = `auxU π P`: if a `P.m` + b `P.n` = 1, then u0
is the product of (U ^ `P.q` - `P.mstar` U) ^ (-a) = u0 ^ (a `P.m`) and `π` ^ b = u0 ^ (b `P.n`),
both in K(U). -/
theorem auxU0_mem_adjoin_auxU : auxU0 π P ∈ K⟮auxU π P⟯ := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 P.coprime_m_n
  have hU := mem_adjoin_simple_self K (auxU π P)
  have h1 : auxU0 π P ^ (-(P.m : ℤ)) ∈ K⟮auxU π P⟯ := by
    rw [← auxU_spec]
    exact add_mem (pow_mem hU _) (mul_mem (neg_mem (IntermediateField.natCast_mem _ _)) hU)
  have h2 : auxU0 π P ^ (P.n : ℤ) ∈ K⟮auxU π P⟯ := by
    rw [zpow_natCast, auxU0_pow]
    exact IntermediateField.algebraMap_mem _ _
  have h : auxU0 π P = (auxU0 π P ^ (-(P.m : ℤ))) ^ (-a) * (auxU0 π P ^ (P.n : ℤ)) ^ b := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ (auxU0_ne_zero π P), neg_mul_neg, mul_comm (P.m : ℤ) a,
      mul_comm (P.n : ℤ) b, hab, zpow_one]
  rw [h]
  exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)

/-- The field M′ is generated over K′ by U = `auxU π P` alone. -/
theorem auxM'_eq_sup : auxM' π P = auxK' K P ⊔ K⟮auxU π P⟯ := by
  refine le_antisymm (sup_le (sup_le le_sup_left ?_) le_sup_right) ?_
  · rw [adjoin_simple_le_iff]
    exact le_sup_right (a := auxK' K P) (auxU0_mem_adjoin_auxU π P)
  · exact sup_le ((auxK'_le_auxK'' π P).trans (auxK''_le_auxM' π P)) le_sup_right

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharP K p] in
/-- For every `K`-embedding `σ`, σ(u0) / u0 is a `P.n`-th root of unity, where u0 = `auxU0 π P`. -/
private theorem div_auxU0_pow (σ : Ω →ₐ[K] Ω) : (σ (auxU0 π P) / auxU0 π P) ^ P.n = 1 := by
  rw [div_pow, ← map_pow σ, auxU0_pow, AlgHom.commutes, div_self]
  rw [← auxU0_pow π P]
  exact pow_ne_zero _ (auxU0_ne_zero π P)

/-- The field `auxK'' π P` is Galois over `K`: every `K`-embedding sends `auxU0 π P` to its product
with a `P.n`-th root of unity, which lies in `auxK' K P`. -/
instance isGalois_auxK'' : IsGalois K (auxK'' π P) := by
  have := (isSeparable_adjoin_simple_iff_isSeparable K Ω).2 (isSeparable_auxU0 π P)
  have hsep : Algebra.IsSeparable K (auxK'' π P) := by
    unfold auxK''
    infer_instance
  refine isGalois_iff.2 ⟨hsep, normal_iff_forall_map_le.2 fun σ ↦ map_sup_adjoin_simple_le σ ?_⟩
  rw [← div_mul_cancel₀ (σ (auxU0 π P)) (auxU0_ne_zero π P)]
  exact mul_mem (le_sup_left (a := auxK' K P) (mem_auxK'_of_pow_eq_one (div_auxU0_pow π P σ)))
    (le_sup_right (a := auxK' K P) (mem_adjoin_simple_self K _))

/-- The field `auxM' π P` is Galois over `K`: a `K`-embedding σ sends U = `auxU π P` to c U + v,
with c a `P.n`-th root of unity and v in `auxV K P`, both in `auxK'' π P`. -/
instance isGalois_auxM' : IsGalois K (auxM' π P) := by
  have hU : IsSeparable K (auxU π P) :=
    IsSeparable.of_algebra_isSeparable_of_isSeparable K (isSeparable_auxU π P)
  have := (isSeparable_adjoin_simple_iff_isSeparable K Ω).2 hU
  have hsep : Algebra.IsSeparable K (auxM' π P) := by
    unfold auxM'
    infer_instance
  refine isGalois_iff.2 ⟨hsep, normal_iff_forall_map_le.2 fun σ ↦ map_sup_adjoin_simple_le σ ?_⟩
  set ζ := σ (auxU0 π P) / auxU0 π P
  have hζ : ζ ^ P.n = 1 := div_auxU0_pow π P σ
  set c := (ζ ^ P.m)⁻¹
  have hc : c ^ P.n = 1 := by rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ, one_pow, inv_one]
  have hσu0 : σ (auxU0 π P) = ζ * auxU0 π P := (div_mul_cancel₀ _ (auxU0_ne_zero π P)).symm
  have hσU : σ (auxU π P) ^ P.q + -(P.mstar : Ω) * σ (auxU π P) =
      c * (auxU π P ^ P.q + -(P.mstar : Ω) * auxU π P) := by
    have h := congrArg σ (auxU_spec π P)
    rw [map_add, map_pow, map_mul, map_neg, map_natCast, map_zpow₀, hσu0] at h
    rw [h, auxU_spec, mul_zpow, zpow_neg ζ, zpow_natCast]
  have hw : σ (auxU π P) - c * auxU π P ∈ auxV K P := by
    have hsub : (σ (auxU π P) - c * auxU π P) ^ P.q =
        σ (auxU π P) ^ P.q - (c * auxU π P) ^ P.q := sub_pow_char_pow _ _ P.Nstar
    rw [mem_auxV, hsub, mul_pow, pow_q_eq_self_of_pow_n_eq_one hc]
    linear_combination hσU
  rw [show σ (auxU π P) = (σ (auxU π P) - c * auxU π P) + c * auxU π P by ring]
  exact add_mem (le_sup_left (a := auxK'' π P) (mem_auxK''_of_mem_auxV π P hw))
    (mul_mem (le_sup_left (a := auxK'' π P) (auxK'_le_auxK'' π P (mem_auxK'_of_pow_eq_one hc)))
      (le_sup_right (a := auxK'' π P) (mem_adjoin_simple_self K _)))

/-! ### Ramification -/

section Ramification

variable [ValuativeRel (auxK'' π P)] [TopologicalSpace (auxK'' π P)]
  [IsNonarchimedeanLocalField (auxK'' π P)] [ValuativeExtension K (auxK'' π P)]

omit [CharP K p] [Fact (Irreducible π)] [TopologicalSpace (auxK'' π P)]
  [IsNonarchimedeanLocalField (auxK'' π P)] in
/-- The element `auxU0 π P` is integral in `auxK'' π P`. -/
theorem valuation_auxU0_le_one :
    valuation (auxK'' π P) ⟨auxU0 π P, auxU0_mem_auxK'' π P⟩ ≤ 1 :=
  valuation_le_one_of_pow_eq_algebraMap (F := K) (π := π) P.n_pos (Subtype.ext (auxU0_pow π P))

omit [CharP K p] in
private theorem kummer_auxK'' :
    Irreducible (⟨⟨auxU0 π P, auxU0_mem_auxK'' π P⟩, valuation_auxU0_le_one π P⟩ :
      𝒪[auxK'' π P]) ∧ Module.finrank K (auxK'' π P) = P.Nstar * (p - 1) * P.n := by
  let _ := finiteIntermediateFieldValuativeRel K Ω (auxK' K P)
  let _ := finiteIntermediateFieldTopology K Ω (auxK' K P)
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω (auxK' K P)
  have := finiteIntermediateField_valuativeExtension K Ω (auxK' K P)
  let _ : Algebra (auxK' K P) (auxK'' π P) :=
    (IntermediateField.inclusion (auxK'_le_auxK'' π P)).toRingHom.toAlgebra
  have : IsScalarTower K (auxK' K P) (auxK'' π P) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (auxK' K P) (auxK'' π P) Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension (auxK' K P) (auxK'' π P) :=
    ValuativeExtension.of_isScalarTower (K := K) (M := auxK' K P)
  have : IsUnramified K (auxK' K P) := isUnramified_auxK' K P
  have hπ := IsUnramified.irreducible_algebraMap (L := auxK' K P) (Fact.out : Irreducible π)
  set u : auxK'' π P := ⟨auxU0 π P, auxU0_mem_auxK'' π P⟩
  have hu : u ^ P.n = algebraMap (auxK' K P) (auxK'' π P) (algebraMap 𝒪[K] 𝒪[auxK' K P] π) :=
    Subtype.ext (auxU0_pow π P)
  have hgen : (auxK' K P)⟮u⟯ = ⊤ := by
    apply IntermediateField.map_injective (IsScalarTower.toAlgHom (auxK' K P) (auxK'' π P) Ω)
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map]
    ext x
    rw [AlgHom.mem_fieldRange]
    change x ∈ (adjoin (auxK' K P) {auxU0 π P}).restrictScalars K ↔ _
    rw [restrictScalars_adjoin_eq_sup]
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
  refine ⟨irreducible_of_pow_eq_algebraMap hπ P.n_pos hu hgen, ?_⟩
  rw [← Module.finrank_mul_finrank K (auxK' K P) (auxK'' π P), finrank_auxK',
    finrank_eq_of_pow_eq_algebraMap hπ P.n_pos hu hgen]

omit [CharP K p] in
/-- The element `auxU0 π P` is a uniformizer of `auxK'' π P`, by the Kummer step
`LocalFieldReconstruction.irreducible_of_pow_eq_algebraMap` over `auxK' K P`. -/
theorem irreducible_auxU0 :
    Irreducible (⟨⟨auxU0 π P, auxU0_mem_auxK'' π P⟩, valuation_auxU0_le_one π P⟩ :
      𝒪[auxK'' π P]) :=
  (kummer_auxK'' π P).1

omit [CharP K p] in
/-- The ramification index of `auxK'' π P` over `K` is `P.n`. -/
theorem ramificationIndex_auxK'' : ramificationIndex K (auxK'' π P) = P.n := by
  have hT := irreducible_auxU0 π P
  have h := valuation_algebraMap_irreducible (Fact.out : Irreducible π) hT
  have hu : algebraMap K (auxK'' π P) (π : K) =
      (⟨auxU0 π P, auxU0_mem_auxK'' π P⟩ : auxK'' π P) ^ P.n :=
    Subtype.ext (auxU0_pow π P).symm
  rw [hu, map_pow] at h
  exact (pow_right_injective₀ (Valuation.integer.v_irreducible_pos hT)
    (Valuation.integer.v_irreducible_lt_one hT).ne h).symm

/-- The field `auxK'' π P` is tamely ramified over `K`, as `p` does not divide `P.n`. -/
theorem isTamelyRamified_auxK'' : IsTamelyRamified K (auxK'' π P) := by
  rw [isTamelyRamified_iff, ramificationIndex_auxK'', ringChar.eq 𝓀[K] p]
  exact P.not_dvd_n

omit [Fact (Irreducible π)] [TopologicalSpace (auxK'' π P)]
  [IsNonarchimedeanLocalField (auxK'' π P)] [ValuativeExtension K (auxK'' π P)] in
/-- The nonzero elements of `auxVK'' π P` are units of `auxK'' π P`: they are roots of unity. -/
theorem valuation_eq_one_of_mem_auxVK'' {x : auxK'' π P} (hx : x ∈ auxVK'' π P) (hx0 : x ≠ 0) :
    valuation (auxK'' π P) x = 1 := by
  have hk : (P.q - 1) * (p - 1) ≠ 0 :=
    Nat.mul_ne_zero (by have := P.one_lt_q; omega) (by have := hp.out.two_le; omega)
  have h : x ^ ((P.q - 1) * (p - 1)) = 1 :=
    Subtype.ext (auxV_pow_eq_one hx fun h ↦ hx0 (Subtype.ext h))
  exact (pow_eq_one_iff_of_nonneg zero_le hk).1 (by rw [← map_pow, h, map_one])

section AdditiveArtinSchreier

variable [ValuativeRel (extendScalars (auxK''_le_auxM' π P))]
  [TopologicalSpace (extendScalars (auxK''_le_auxM' π P))]
  [IsNonarchimedeanLocalField (extendScalars (auxK''_le_auxM' π P))]
  [ValuativeExtension (auxK'' π P) (extendScalars (auxK''_le_auxM' π P))]

/-- Every automorphism `σ ≠ 1` of M′ over K″ has lower index `P.m + 1`, by additive Artin–Schreier
theory (`LocalFieldReconstruction.lowerIndex_eq_of_aeval_additivePolynomial_eq`). -/
theorem lowerIndex_auxM'
    (σ : extendScalars (auxK''_le_auxM' π P) ≃ₐ[auxK'' π P] extendScalars (auxK''_le_auxM' π P))
    (hσ : σ ≠ 1) :
    TauCeti.IsLocalRing.lowerIndex 𝒪[extendScalars (auxK''_le_auxM' π P)] σ = P.m + 1 := by
  have : CharP (auxK'' π P) p :=
    charP_of_injective_algebraMap (algebraMap K (auxK'' π P)).injective p
  exact lowerIndex_eq_of_aeval_additivePolynomial_eq (auxVK'' π P)
    (fun _ hx hx0 ↦ valuation_eq_one_of_mem_auxVK'' π P hx hx0) (irreducible_auxU0 π P)
    P.not_dvd_m (map_zpow₀ _ _ _) (aeval_auxU_extendScalars π P) (adjoin_auxU_extendScalars π P)
    σ hσ

/-- The field M′ is totally ramified over K″. -/
theorem isTotallyRamified_auxM' :
    IsTotallyRamified (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) := by
  have : CharP (auxK'' π P) p :=
    charP_of_injective_algebraMap (algebraMap K (auxK'' π P)).injective p
  exact isTotallyRamified_of_aeval_additivePolynomial_eq (auxVK'' π P)
    (fun _ hx hx0 ↦ valuation_eq_one_of_mem_auxVK'' π P hx hx0) (irreducible_auxU0 π P)
    P.not_dvd_m (map_zpow₀ _ _ _) (aeval_auxU_extendScalars π P) (adjoin_auxU_extendScalars π P)

/-- The ramification index of M′ over K″ is `P.q`. -/
theorem ramificationIndex_auxM'_auxK'' :
    ramificationIndex (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) = P.q := by
  have : CharP (auxK'' π P) p :=
    charP_of_injective_algebraMap (algebraMap K (auxK'' π P)).injective p
  rw [ramificationIndex_eq_card_of_aeval_additivePolynomial_eq (auxVK'' π P)
    (fun _ hx hx0 ↦ valuation_eq_one_of_mem_auxVK'' π P hx hx0) (irreducible_auxU0 π P)
    P.not_dvd_m (map_zpow₀ _ _ _) (aeval_auxU_extendScalars π P) (adjoin_auxU_extendScalars π P),
    card_auxVK'']

/-- The ramification index of M′ over `K` is `P.n * P.q`, the product of those of K″ over `K` and
of M′ over K″ (`TauCeti.ramificationIndex_tower`). -/
theorem ramificationIndex_auxM' :
    ramificationIndex K (extendScalars (auxK''_le_auxM' π P)) = P.n * P.q := by
  rw [ramificationIndex_tower (K := K) (L := auxK'' π P), ramificationIndex_auxK'',
    ramificationIndex_auxM'_auxK'']

/-- The lower ramification group of M′ over K″ at `u ≤ P.m` is the whole Galois group. -/
theorem lowerRamificationGroupReal_auxM'_eq_top {u : ℝ} (hu : u ≤ P.m) :
    LocalFieldsRamification.lowerRamificationGroupReal (auxK'' π P)
      (extendScalars (auxK''_le_auxM' π P)) u = ⊤ := by
  have : CharP (auxK'' π P) p :=
    charP_of_injective_algebraMap (algebraMap K (auxK'' π P)).injective p
  exact lowerRamificationGroupReal_eq_top_of_aeval_additivePolynomial_eq (auxVK'' π P)
    (fun _ hx hx0 ↦ valuation_eq_one_of_mem_auxVK'' π P hx hx0) (irreducible_auxU0 π P)
    P.not_dvd_m (map_zpow₀ _ _ _) (aeval_auxU_extendScalars π P) (adjoin_auxU_extendScalars π P)
    hu

/-- The lower ramification group of M′ over K″ at `u > P.m` is trivial. -/
theorem lowerRamificationGroupReal_auxM'_eq_bot {u : ℝ} (hu : (P.m : ℝ) < u) :
    LocalFieldsRamification.lowerRamificationGroupReal (auxK'' π P)
      (extendScalars (auxK''_le_auxM' π P)) u = ⊥ := by
  have : CharP (auxK'' π P) p :=
    charP_of_injective_algebraMap (algebraMap K (auxK'' π P)).injective p
  exact lowerRamificationGroupReal_eq_bot_of_aeval_additivePolynomial_eq (auxVK'' π P)
    (fun _ hx hx0 ↦ valuation_eq_one_of_mem_auxVK'' π P hx hx0) (irreducible_auxU0 π P)
    P.not_dvd_m (map_zpow₀ _ _ _) (aeval_auxU_extendScalars π P) (adjoin_auxU_extendScalars π P)
    hu

end AdditiveArtinSchreier

end Ramification

/-! ### The Kummer layer over K′ -/

section KummerLayer

omit hp [CharP K p] in
/-- The image of `π` in K′ is a uniformizer of K′, as K′ is unramified over `K`. -/
private theorem irreducible_algebraMap_auxK' [ValuativeRel (auxK' K P)]
    [TopologicalSpace (auxK' K P)] [IsNonarchimedeanLocalField (auxK' K P)]
    [ValuativeExtension K (auxK' K P)] : Irreducible (algebraMap 𝒪[K] 𝒪[auxK' K P] π) := by
  have : IsUnramified K (auxK' K P) := isUnramified_auxK' K P
  exact IsUnramified.irreducible_algebraMap (Fact.out : Irreducible π)

omit [CharP K p] [Fact (Irreducible π)] in
/-- The element `auxU0 π P` of K″ is a `P.n`-th root of the image of `π` in K′. -/
private theorem auxU0_pow_extendScalars [ValuativeRel (auxK' K P)]
    [ValuativeExtension K (auxK' K P)] :
    (⟨auxU0 π P, auxU0_mem_auxK'' π P⟩ : extendScalars (auxK'_le_auxK'' π P)) ^ P.n =
      algebraMap (auxK' K P) (extendScalars (auxK'_le_auxK'' π P))
        (algebraMap 𝒪[K] 𝒪[auxK' K P] π : auxK' K P) :=
  Subtype.ext (auxU0_pow π P)

variable [ValuativeRel (auxK' K P)] [TopologicalSpace (auxK' K P)]
  [IsNonarchimedeanLocalField (auxK' K P)] [ValuativeExtension K (auxK' K P)]
  [ValuativeRel (extendScalars (auxK'_le_auxK'' π P))]
  [TopologicalSpace (extendScalars (auxK'_le_auxK'' π P))]
  [IsNonarchimedeanLocalField (extendScalars (auxK'_le_auxK'' π P))]
  [ValuativeExtension (auxK' K P) (extendScalars (auxK'_le_auxK'' π P))]

omit [CharP K p] in
/-- The field K″ is totally ramified over K′: it is generated over K′ by the `P.n`-th root
`auxU0 π P` of the uniformizer `π` of K′
(`LocalFieldReconstruction.isTotallyRamified_of_pow_eq_algebraMap`). -/
theorem isTotallyRamified_auxK''_auxK' :
    IsTotallyRamified (auxK' K P) (extendScalars (auxK'_le_auxK'' π P)) :=
  isTotallyRamified_of_pow_eq_algebraMap (irreducible_algebraMap_auxK' π P) P.n_pos
    (auxU0_pow_extendScalars π P) (adjoin_auxU0_extendScalars π P)

omit [CharP K p] in
/-- The ramification index of K″ over K′ is `P.n`. -/
theorem ramificationIndex_auxK''_auxK' :
    ramificationIndex (auxK' K P) (extendScalars (auxK'_le_auxK'' π P)) = P.n :=
  ramificationIndex_eq_of_pow_eq_algebraMap (irreducible_algebraMap_auxK' π P) P.n_pos
    (auxU0_pow_extendScalars π P) (adjoin_auxU0_extendScalars π P)

/-- The field K″ is tamely ramified over K′, as `p` does not divide `P.n`. -/
theorem isTamelyRamified_auxK''_auxK' :
    IsTamelyRamified (auxK' K P) (extendScalars (auxK'_le_auxK'' π P)) := by
  have : CharP (auxK' K P) p :=
    charP_of_injective_algebraMap (algebraMap K (auxK' K P)).injective p
  refine isTamelyRamified_of_pow_eq_algebraMap (irreducible_algebraMap_auxK' π P) P.n_pos
    (auxU0_pow_extendScalars π P) (adjoin_auxU0_extendScalars π P) ?_
  rw [ringChar.eq 𝓀[auxK' K P] p]
  exact P.not_dvd_n

end KummerLayer

omit [CharP K p] in
/-- The field `auxK'' π P` has degree `P.Nstar * (p - 1) * P.n` over `K`. -/
theorem finrank_auxK'' : Module.finrank K (auxK'' π P) = P.Nstar * (p - 1) * P.n := by
  let _ := finiteIntermediateFieldValuativeRel K Ω (auxK'' π P)
  let _ := finiteIntermediateFieldTopology K Ω (auxK'' π P)
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω (auxK'' π P)
  have := finiteIntermediateField_valuativeExtension K Ω (auxK'' π P)
  exact (kummer_auxK'' π P).2

/-- The field M′ has degree `P.q` over K″. -/
theorem finrank_auxM'_auxK'' :
    Module.finrank (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) = P.q := by
  let _ := finiteIntermediateFieldValuativeRel K Ω (auxK'' π P)
  let _ := finiteIntermediateFieldTopology K Ω (auxK'' π P)
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω (auxK'' π P)
  have := finiteIntermediateField_valuativeExtension K Ω (auxK'' π P)
  let _ := finiteIntermediateFieldValuativeRel (auxK'' π P) Ω (extendScalars (auxK''_le_auxM' π P))
  let _ := finiteIntermediateFieldTopology (auxK'' π P) Ω (extendScalars (auxK''_le_auxM' π P))
  have := finiteIntermediateField_isNonarchimedeanLocalField (auxK'' π P) Ω
    (extendScalars (auxK''_le_auxM' π P))
  have := finiteIntermediateField_valuativeExtension (auxK'' π P) Ω
    (extendScalars (auxK''_le_auxM' π P))
  have : CharP (auxK'' π P) p :=
    charP_of_injective_algebraMap (algebraMap K (auxK'' π P)).injective p
  rw [finrank_eq_card_of_aeval_additivePolynomial_eq (auxVK'' π P)
    (fun _ hx hx0 ↦ valuation_eq_one_of_mem_auxVK'' π P hx hx0) (irreducible_auxU0 π P)
    P.not_dvd_m (map_zpow₀ _ _ _) (aeval_auxU_extendScalars π P) (adjoin_auxU_extendScalars π P),
    card_auxVK'']

/-- The Galois group of M′ over K″ is isomorphic to V = `auxVK'' π P`, by σ ↦ σ U - U for U =
`auxU π P` (`AddSubgroup.artinSchreierAutEquiv`). -/
noncomputable def auxAutEquiv :
    (extendScalars (auxK''_le_auxM' π P) ≃ₐ[auxK'' π P] extendScalars (auxK''_le_auxM' π P)) ≃*
      Multiplicative (auxVK'' π P) :=
  (auxVK'' π P).artinSchreierAutEquiv (aeval_auxU_extendScalars π P)
    (adjoin_auxU_extendScalars π P) (by rw [finrank_auxM'_auxK'', card_auxVK''])

/-- The automorphism `(auxAutEquiv π P).symm v` of M′ over K″ translates U = `auxU π P` by `v`. -/
theorem auxAutEquiv_symm_apply_auxU (v : Multiplicative (auxVK'' π P)) :
    (auxAutEquiv π P).symm v ⟨auxU π P, auxU_mem_auxM' π P⟩ =
      ⟨auxU π P, auxU_mem_auxM' π P⟩ +
        algebraMap (auxK'' π P) (extendScalars (auxK''_le_auxM' π P)) (v.toAdd : auxK'' π P) :=
  (auxVK'' π P).artinSchreierAutEquiv_symm_apply _ _ _ v

/-- The field `auxM' π P` has degree `P.Nstar * (p - 1) * P.n * P.q` over `K`. -/
theorem finrank_auxM' : Module.finrank K (auxM' π P) = P.Nstar * (p - 1) * P.n * P.q := by
  rw [← relfinrank_bot_left, ← relfinrank_mul_relfinrank bot_le (auxK''_le_auxM' π P),
    relfinrank_bot_left, relfinrank_eq_finrank_of_le (auxK''_le_auxM' π P), finrank_auxK'',
    finrank_auxM'_auxK'']

/-! ### The embedding of the auxiliary field -/

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fact (Irreducible π)] in
/-- The power U ^ `P.n` of U = `auxU π P` is a root of `auxPoly π P`: U ^ `P.n` (U ^ (`P.n` `P.d`) -
`P.mstar`) ^ `P.n` is the `P.n`-th power of U ^ `P.q` - `P.mstar` U = `auxU0 π P ^ (-(P.m : ℤ))`,
which is `π ^ (-(P.m : ℤ))`. -/
theorem aeval_auxPoly_auxU_pow : aeval (auxU π P ^ P.n) (auxPoly π P) = 0 := by
  have h : algebraMap K Ω (π : K) ^ (-(P.m : ℤ)) =
      (auxU π P ^ P.q + -(P.mstar : Ω) * auxU π P) ^ P.n := by
    rw [auxU_spec, ← auxU0_pow π P, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      mul_comm]
  rw [auxPoly, map_sub, map_mul, map_pow, map_add, map_pow, aeval_X, aeval_C, aeval_C, map_neg,
    map_natCast, map_zpow₀, h, P.q_eq, sub_eq_zero, ← mul_pow]
  congr 1
  ring

/-- The `K`-embedding ι₁ of the auxiliary field into `Ω`. It sends x = T ^ (-`P.m`) to U ^ `P.n`. -/
noncomputable def auxEmbedding : AuxField K π P →ₐ[K] Ω :=
  (auxPowerBasis π P).lift (auxU π P ^ P.n) (by
    rw [minpoly_auxPowerBasis_gen]
    exact aeval_auxPoly_auxU_pow π P)

/-- The embedding ι₁ sends x = `auxGen π P` to U ^ `P.n`. -/
theorem auxEmbedding_auxGen : auxEmbedding π P (auxGen π P) = auxU π P ^ P.n := by
  rw [← auxPowerBasis_gen, auxEmbedding, PowerBasis.lift_gen]

/-- The image E₁ of ι₁ is K(U ^ `P.n`). -/
theorem fieldRange_auxEmbedding : (auxEmbedding π P).fieldRange = K⟮auxU π P ^ P.n⟯ := by
  rw [AlgHom.fieldRange_eq_map, ← adjoin_auxGen_eq_top π P, adjoin_map, Set.image_singleton,
    auxEmbedding_auxGen]

/-- The image E₁ of ι₁ lies in `auxM' π P`. -/
theorem range_auxEmbedding_le : (auxEmbedding π P).fieldRange ≤ auxM' π P := by
  rw [fieldRange_auxEmbedding, adjoin_simple_le_iff]
  exact pow_mem (auxU_mem_auxM' π P) _

/-- The image t₁ in `Ω` of the uniformizer T of the auxiliary field under ι₁. -/
noncomputable def auxUniformizer : Ω :=
  auxEmbedding π P (auxFieldUniformizer π P : AuxField K π P)

/-- The images of T and x = T ^ (-`P.m`) satisfy `auxUniformizer π P ^ P.m * auxU π P ^ P.n = 1`. -/
theorem auxUniformizer_pow_mul_auxU_pow : auxUniformizer π P ^ P.m * auxU π P ^ P.n = 1 := by
  have h : auxGen π P * toAuxField π P (HahnSeries.single 1 1) ^ P.m = 1 := by
    rw [auxGen, ← map_pow, ← map_mul, HahnSeries.single_pow, HahnSeries.single_mul_single]
    simp
  rw [auxUniformizer, ← auxEmbedding_auxGen, ← map_pow, ← map_mul, coe_auxFieldUniformizer,
    mul_comm, h, map_one]

/-- The image t₁ of T satisfies `auxUniformizer π P ^ (-(P.m : ℤ)) = auxU π P ^ P.n`. -/
theorem auxUniformizer_zpow : auxUniformizer π P ^ (-(P.m : ℤ)) = auxU π P ^ P.n := by
  rw [zpow_neg, zpow_natCast]
  exact inv_eq_of_mul_eq_one_right (auxUniformizer_pow_mul_auxU_pow π P)

/-- The embedding ι₁ sends the image of `π` in the auxiliary field to `π`. -/
theorem auxEmbedding_algebraMap_uniformizer :
    auxEmbedding π P (algebraMap K (AuxField K π P) (π : K)) = algebraMap K Ω (π : K) :=
  (auxEmbedding π P).commutes _

/-- The embedding ι₁ sends α(`π`) = T to t₁, where α is `auxEquiv π P`. -/
theorem auxEmbedding_auxEquiv_uniformizer :
    auxEmbedding π P (auxEquiv π P (π : K)) = auxUniformizer π P := by
  rw [auxEquiv_uniformizer, auxUniformizer, coe_auxFieldUniformizer]

/-- The embedding ι₁ respects the valuations: for an intermediate field `E` containing E₁, with a
valuation extending that of `K`, ι₁ x ≤ ι₁ y in `E` if and only if x ≤ y in the auxiliary field.
Both valuations extend that of `K`, and the extension is unique
(`RingHom.map_vle_map_iff_of_vle_iff`). -/
theorem auxEmbedding_vle_iff {E : IntermediateField K Ω} [ValuativeRel E] [ValuativeExtension K E]
    (hE : (auxEmbedding π P).fieldRange ≤ E) (x y : AuxField K π P) :
    (⟨auxEmbedding π P x, hE ⟨x, rfl⟩⟩ : E) ≤ᵥ ⟨auxEmbedding π P y, hE ⟨y, rfl⟩⟩ ↔ x ≤ᵥ y := by
  let ι : AuxField K π P →ₐ[K] E :=
    (auxEmbedding π P).codRestrict E.toSubalgebra fun z ↦ hE ⟨z, rfl⟩
  exact RingHom.map_vle_map_iff_of_vle_iff ι.toRingHom (RingHom.id K) (fun _ _ ↦ Iff.rfl)
    ι.commutes x y

/-- The image E₁ of ι₁ has degree `P.q` over `K`, the degree of the minimal polynomial
`auxPoly π P` of x. -/
theorem finrank_fieldRange_auxEmbedding : Module.finrank K (auxEmbedding π P).fieldRange = P.q := by
  rw [fieldRange_auxEmbedding, adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) _),
    ← auxEmbedding_auxGen, minpoly.algHom_eq _ (auxEmbedding π P).injective, minpoly_auxGen,
    natDegree_auxPoly]

/-- The field M′ is Galois over E₁, since it is Galois over `K`. -/
instance isGalois_auxM'_fieldRange_auxEmbedding :
    IsGalois (auxEmbedding π P).fieldRange (extendScalars (range_auxEmbedding_le π P)) := by
  have : IsGalois K (extendScalars (range_auxEmbedding_le π P)) :=
    inferInstanceAs (IsGalois K (auxM' π P))
  exact IsGalois.tower_top_of_isGalois K (auxEmbedding π P).fieldRange _

/-- The field M′ has degree `P.Nstar * (p - 1) * P.n` over E₁. -/
theorem finrank_auxM'_fieldRange_auxEmbedding :
    Module.finrank (auxEmbedding π P).fieldRange (extendScalars (range_auxEmbedding_le π P)) =
      P.Nstar * (p - 1) * P.n := by
  have h := relfinrank_mul_relfinrank (bot_le (a := (auxEmbedding π P).fieldRange))
    (range_auxEmbedding_le π P)
  rw [relfinrank_bot_left, relfinrank_bot_left,
    relfinrank_eq_finrank_of_le (range_auxEmbedding_le π P), finrank_auxM',
    finrank_fieldRange_auxEmbedding] at h
  exact Nat.eq_of_mul_eq_mul_right (zero_lt_one.trans P.one_lt_q) (by rw [mul_comm, h])

/-- For intermediate fields `E ≤ N` and `F ≤ N` of `Ω`, the field `N` as an extension of `E` and
the field `N` as an extension of `F` are isomorphic over `K`. -/
def extendScalarsAlgEquiv {E F N : IntermediateField K Ω} (hE : E ≤ N) (hF : F ≤ N) :
    extendScalars hE ≃ₐ[K] extendScalars hF where
  toFun x := ⟨x, x.property⟩
  invFun x := ⟨x, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### The ramification of M′ over E₁ -/

section EmbeddingRamification

variable [ValuativeRel (auxEmbedding π P).fieldRange]
  [TopologicalSpace (auxEmbedding π P).fieldRange]
  [IsNonarchimedeanLocalField (auxEmbedding π P).fieldRange]
  [ValuativeExtension K (auxEmbedding π P).fieldRange]

/-- The field E₁ has ramification index `P.q` over `K`. It is at most the degree `P.q`, and the
ramification index `P.q` of the auxiliary field over `K`
(`LocalFieldReconstruction.ramificationIndex_auxField`) divides it, as ι₁ respects the valuations
(`AlgHom.valuativeExtension`). -/
theorem ramificationIndex_fieldRange_auxEmbedding :
    ramificationIndex K (auxEmbedding π P).fieldRange = P.q := by
  let ι : AuxField K π P →ₐ[K] (auxEmbedding π P).fieldRange :=
    (auxEmbedding π P).codRestrict (auxEmbedding π P).fieldRange.toSubalgebra fun z ↦ ⟨z, rfl⟩
  let _ := ι.toAlgebra
  have : IsScalarTower K (AuxField K π P) (auxEmbedding π P).fieldRange :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  have : ValuativeExtension (AuxField K π P) (auxEmbedding π P).fieldRange := ι.valuativeExtension
  have h := ramificationIndex_tower (K := K) (L := AuxField K π P) (auxEmbedding π P).fieldRange
  rw [ramificationIndex_auxField] at h
  have hle : ramificationIndex K (auxEmbedding π P).fieldRange ≤ P.q :=
    (Nat.le_mul_of_pos_right _ inertiaDegree_pos).trans
      ((ramificationIndex_mul_inertiaDegree K _).trans (finrank_fieldRange_auxEmbedding π P)).le
  rw [h] at hle ⊢
  exact le_antisymm hle (Nat.le_mul_of_pos_right _ ramificationIndex_pos)

variable [ValuativeRel (extendScalars (range_auxEmbedding_le π P))]
  [TopologicalSpace (extendScalars (range_auxEmbedding_le π P))]
  [IsNonarchimedeanLocalField (extendScalars (range_auxEmbedding_le π P))]
  [ValuativeExtension (auxEmbedding π P).fieldRange (extendScalars (range_auxEmbedding_le π P))]

/-- The ramification index of M′ over E₁ is `P.n`. By `TauCeti.ramificationIndex_tower`, the
ramification index of M′ over `K` is `P.q` times it, and it is also `P.n * P.q`
(`LocalFieldReconstruction.ramificationIndex_auxM'`, transported along the identity of M′ by
`TauCeti.ramificationIndex_eq_of_algEquiv`). -/
theorem ramificationIndex_auxM'_fieldRange_auxEmbedding :
    ramificationIndex (auxEmbedding π P).fieldRange (extendScalars (range_auxEmbedding_le π P)) =
      P.n := by
  have : ValuativeExtension K (extendScalars (range_auxEmbedding_le π P)) :=
    ValuativeExtension.trans K (auxEmbedding π P).fieldRange _
  let _ := finiteIntermediateFieldValuativeRel K Ω (auxK'' π P)
  let _ := finiteIntermediateFieldTopology K Ω (auxK'' π P)
  have := finiteIntermediateField_isNonarchimedeanLocalField K Ω (auxK'' π P)
  have := finiteIntermediateField_valuativeExtension K Ω (auxK'' π P)
  let _ := finiteIntermediateFieldValuativeRel (auxK'' π P) Ω (extendScalars (auxK''_le_auxM' π P))
  let _ := finiteIntermediateFieldTopology (auxK'' π P) Ω (extendScalars (auxK''_le_auxM' π P))
  have := finiteIntermediateField_isNonarchimedeanLocalField (auxK'' π P) Ω
    (extendScalars (auxK''_le_auxM' π P))
  have := finiteIntermediateField_valuativeExtension (auxK'' π P) Ω
    (extendScalars (auxK''_le_auxM' π P))
  have : ValuativeExtension K (extendScalars (auxK''_le_auxM' π P)) :=
    ValuativeExtension.trans K (auxK'' π P) _
  have hM := (ramificationIndex_eq_of_algEquiv K (extendScalars (auxK''_le_auxM' π P))
    (extendScalars (range_auxEmbedding_le π P)) (extendScalarsAlgEquiv _ _)).symm.trans
    (ramificationIndex_auxM' π P)
  have h := ramificationIndex_tower (K := K) (L := (auxEmbedding π P).fieldRange)
    (extendScalars (range_auxEmbedding_le π P))
  rw [hM, ramificationIndex_fieldRange_auxEmbedding] at h
  exact (Nat.eq_of_mul_eq_mul_left (zero_lt_one.trans P.one_lt_q) ((mul_comm _ _).trans h)).symm

/-- The field M′ is tamely ramified over E₁, as `p` does not divide `P.n`. -/
theorem isTamelyRamified_auxM'_fieldRange_auxEmbedding :
    IsTamelyRamified (auxEmbedding π P).fieldRange (extendScalars (range_auxEmbedding_le π P)) := by
  have : CharP (auxEmbedding π P).fieldRange p :=
    charP_of_injective_algebraMap (algebraMap K (auxEmbedding π P).fieldRange).injective p
  rw [isTamelyRamified_iff, ramificationIndex_auxM'_fieldRange_auxEmbedding,
    ringChar.eq 𝓀[(auxEmbedding π P).fieldRange] p]
  exact P.not_dvd_n

end EmbeddingRamification

end Galois

end Tower

end LocalFieldReconstruction
