module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.NormalForm

/-!
# Artin–Schreier theory over a finite field

Let `k` be a finite field of characteristic `p`, a vector space over `ZMod p`. This file computes
the image of the Artin–Schreier map of `k` and of `k⸨X⸩`, and the `ZMod p`-linear maps from `k` to a
field `F` containing `k`.

The image `artinSchreierRange k p` of `fun x ↦ x ^ p - x` is the kernel of the trace
`Algebra.trace (ZMod p) k`, so that the trace identifies `ArtinSchreierQuotient k p` with `ZMod p`,
and some `α₀ : k` has trace `1`.

A Laurent series `z : k⸨X⸩` is of the form `y ^ p - y` if and only if its Artin–Schreier coordinates
`artinSchreierCoord p a z` vanish and so does the trace `constantCoord p z` of its constant
coefficient. The classes of `k⸨X⸩` modulo the image of the Artin–Schreier map therefore correspond
to the pairs of a finitely supported family `g : PrimeToPNat p →₀ k` and of an element `c` of
`ZMod p`, through the class of the sum of `polarSum p g` and `C (c • α₀)`
([Abrashkin 2010, §1.3][Abrashkin2010];
[Neukirch–Schmidt–Wingberg 2008, Lem. 6.1.6][NeukirchEtAl2008]). The classes of the constants form a
line, spanned by the class of `C α₀`.

When `k` has `p ^ N0` elements and `F` is a field containing `k`, the `N0` embeddings
`frobeniusPowAlgHom p n`, for `n < N0`, which send `x` to `algebraMap k F (x ^ p ^ n)`, form a basis
`frobeniusExpansion p N0 hN` of the `F`-vector space `k →ₗ[ZMod p] F`, indexed by `Fin N0`: every
`ZMod p`-linear map `φ : k →ₗ[ZMod p] F` sends `x` to the sum of the
`frobeniusCoeff p N0 hN φ n * algebraMap k F (x ^ p ^ (n : ℕ))` over `n : Fin N0`, for unique
coefficients `frobeniusCoeff p N0 hN φ n` in `F` ([Abrashkin 2010, §2.3][Abrashkin2010]).

## Main definitions

* `LocalFieldReconstruction.artinSchreierLinearMap p`: the Artin–Schreier map of `k`, as a
  `ZMod p`-linear map.
* `LocalFieldReconstruction.artinSchreierQuotientEquivZMod p`: the isomorphism from
  `ArtinSchreierQuotient k p` onto `ZMod p` induced by the trace.
* `LocalFieldReconstruction.constantCoord p`: the trace of the constant coefficient of a Laurent
  series.
* `LocalFieldReconstruction.artinSchreierQuotientLaurentEquiv p`: the isomorphism from
  `ArtinSchreierQuotient k⸨X⸩ p` onto `(PrimeToPNat p →₀ k) × ZMod p`.
* `LocalFieldReconstruction.frobeniusPowAlgHom p n`: the embedding
  `fun x ↦ algebraMap k F (x ^ p ^ n)`.
* `LocalFieldReconstruction.frobeniusExpansion p N0 hN`,
  `LocalFieldReconstruction.frobeniusCoeff p N0 hN`: the basis of `k →ₗ[ZMod p] F` formed by the
  `frobeniusPowAlgHom p n`, and the coordinates in it.

## Main statements

* `LocalFieldReconstruction.ker_artinSchreierLinearMap`: the kernel of the Artin–Schreier map of `k`
  is the prime field.
* `LocalFieldReconstruction.artinSchreierRange_eq_ker_trace`: the image of the Artin–Schreier map of
  `k` is the kernel of the trace.
* `LocalFieldReconstruction.exists_trace_eq_one`: some element of `k` has trace `1`.
* `LocalFieldReconstruction.mem_artinSchreierRange_iff_coords`: a Laurent series is of the form
  `y ^ p - y` if and only if its coordinates vanish.
* `LocalFieldReconstruction.ArtinSchreierQuotient.mk_C_ne_zero`,
  `LocalFieldReconstruction.ArtinSchreierQuotient.map_range_C_eq_span`: the classes of the constants
  form the line spanned by the class of `C α₀`, which is not zero.
* `LocalFieldReconstruction.eq_sum_frobeniusCoeff`,
  `LocalFieldReconstruction.frobeniusCoeff_unique`: existence and uniqueness of the expansion of a
  `ZMod p`-linear map in the powers of the Frobenius.

## Implementation notes

* The `ZMod p`-algebra structure of `k` is a variable `[Algebra (ZMod p) k]`, as in Mathlib's files
  on the trace of a finite field: Mathlib has no such instance, since `ZMod.algebra` is a
  definition. Any two of them are equal (`RingHom.ext_zmod`), so a user can supply
  `ZMod.algebra k p`.
* The number of elements of `k` is `p ^ N0`, for an explicit natural number `N0` with
  `hN : Nat.card k = p ^ N0`, not `Module.finrank (ZMod p) k`, so that the bases of two fields with
  the same number of elements are indexed by the same type. The dimension of `k` over `ZMod p` is
  `N0` by a private lemma, from `Module.natCard_eq_pow_finrank`.
* The image of the Artin–Schreier map of `k` and the kernel of the trace are compared by dimension:
  both have codimension `1`, the first by rank–nullity since the kernel of the Artin–Schreier map is
  the prime field, the second since the trace is surjective (`Algebra.trace_surjective`).
* The expansion in the powers of the Frobenius is **Dedekind's independence of characters**
  (`linearIndependent_toLinearMap`), and the count of dimensions
  `Module.finrank F (k →ₗ[ZMod p] F) = Module.finrank (ZMod p) k` (`Module.finrank_linearMap_self`).
* No element of trace `1` is fixed here: the statements that need one, such as
  `artinSchreierQuotientLaurentEquiv_symm_inr`, take `α₀ : k` with a hypothesis
  `hα₀ : Algebra.trace (ZMod p) k α₀ = 1`, so that it can be the residue of a chosen Witt vector.
* Only the powers of the Frobenius of a finite field are treated: the linear independence of all the
  integer powers of the Frobenius of an infinite perfect field, which needs them to be pairwise
  distinct, is not proved here.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [NeukirchEtAl2008] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der Mathematischen Wissenschaften **323**, Springer, Berlin (2008).
-/

@[expose] public section

noncomputable section

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

/-! ## The image of the Artin–Schreier map of a finite field -/

section FiniteField

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k]

/-- The Artin–Schreier map `fun x ↦ x ^ p - x` of `k`, as a `ZMod p`-linear map. -/
def artinSchreierLinearMap : k →ₗ[ZMod p] k := (artinSchreierMap k p).toZModLinearMap p

omit [Finite k] in
/-- `artinSchreierLinearMap p` sends `x` to `x ^ p - x`. -/
@[simp]
theorem artinSchreierLinearMap_apply (x : k) : artinSchreierLinearMap p x = x ^ p - x := rfl

omit [Finite k] in
/-- The image of `artinSchreierLinearMap p` is the image `artinSchreierRange k p` of the
Artin–Schreier map. -/
theorem range_artinSchreierLinearMap :
    (LinearMap.range (artinSchreierLinearMap (k := k) p)).toAddSubgroup = artinSchreierRange k p :=
  AddSubgroup.ext fun _ ↦ Iff.rfl

omit [Finite k] in
/-- The kernel of the Artin–Schreier map of `k` is the prime field, the image of `ZMod p`. -/
theorem ker_artinSchreierLinearMap :
    LinearMap.ker (artinSchreierLinearMap (k := k) p) =
      LinearMap.range (Algebra.linearMap (ZMod p) k) := by
  have h : algebraMap (ZMod p) k = ZMod.castHom dvd_rfl k := RingHom.ext_zmod _ _
  ext x
  rw [LinearMap.mem_ker, artinSchreierLinearMap_apply, sub_eq_zero,
    ← Subfield.mem_bot_iff_pow_eq_self, ← ZMod.fieldRange_castHom_eq_bot p,
    RingHom.mem_fieldRange, LinearMap.mem_range]
  simp only [Algebra.linearMap_apply, h]

/-- The kernel of the Artin–Schreier map of `k` is a line over `ZMod p`. -/
theorem finrank_ker_artinSchreierLinearMap :
    Module.finrank (ZMod p) (LinearMap.ker (artinSchreierLinearMap (k := k) p)) = 1 := by
  rw [ker_artinSchreierLinearMap, LinearMap.finrank_range_of_inj
    (FaithfulSMul.algebraMap_injective (ZMod p) k), Module.finrank_self]

omit [CharP k p] in
/-- The trace of `x ^ p` is the trace of `x`, as `fun x ↦ x ^ p` is an automorphism of `k` over
`ZMod p`. -/
theorem trace_pow_char_eq_trace (x : k) :
    Algebra.trace (ZMod p) k (x ^ p) = Algebra.trace (ZMod p) k x := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) x
  rwa [FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card] at h

/-- The image of the Artin–Schreier map of `k` lies in the kernel of the trace. -/
theorem artinSchreierRange_le_ker_trace :
    artinSchreierRange k p ≤ (LinearMap.ker (Algebra.trace (ZMod p) k)).toAddSubgroup := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hx
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_ker, map_sub, trace_pow_char_eq_trace, sub_self]

/-- The image of the Artin–Schreier map of a finite field `k` of characteristic `p` is the kernel of
the trace to `ZMod p`. -/
theorem artinSchreierRange_eq_ker_trace :
    artinSchreierRange k p = (LinearMap.ker (Algebra.trace (ZMod p) k)).toAddSubgroup := by
  have hle : LinearMap.range (artinSchreierLinearMap (k := k) p) ≤
      LinearMap.ker (Algebra.trace (ZMod p) k) := fun x hx ↦
    artinSchreierRange_le_ker_trace p ((range_artinSchreierLinearMap p).le hx)
  have h₁ := LinearMap.finrank_range_add_finrank_ker (artinSchreierLinearMap (k := k) p)
  have h₂ := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod p) k)
  rw [finrank_ker_artinSchreierLinearMap] at h₁
  rw [LinearMap.range_eq_top.2 (Algebra.trace_surjective (ZMod p) k), finrank_top,
    Module.finrank_self] at h₂
  rw [← range_artinSchreierLinearMap p, Submodule.eq_of_le_of_finrank_eq hle (by omega)]

/-- An element of `k` is of the form `y ^ p - y` if and only if its trace vanishes. -/
theorem mem_artinSchreierRange_iff_trace_eq_zero {x : k} :
    x ∈ artinSchreierRange k p ↔ Algebra.trace (ZMod p) k x = 0 := by
  rw [artinSchreierRange_eq_ker_trace, Submodule.mem_toAddSubgroup, LinearMap.mem_ker]

omit [CharP k p] in
/-- Some element of `k` has trace `1` ([Abrashkin 2010, §1.3][Abrashkin2010]). -/
theorem exists_trace_eq_one : ∃ α₀ : k, Algebra.trace (ZMod p) k α₀ = 1 :=
  Algebra.trace_surjective (ZMod p) k 1

/-- The trace, on `ArtinSchreierQuotient k p`. -/
def traceHom : ArtinSchreierQuotient k p →+ ZMod p :=
  ArtinSchreierQuotient.lift p (Algebra.trace (ZMod p) k).toAddMonoidHom fun y ↦ by
    rw [LinearMap.toAddMonoidHom_coe, map_sub, trace_pow_char_eq_trace, sub_self]

/-- The isomorphism `ArtinSchreierQuotient k p ≃ₗ[ZMod p] ZMod p` induced by the trace: the quotient
of `k` by the image of its Artin–Schreier map is a line over `ZMod p`. -/
def artinSchreierQuotientEquivZMod : ArtinSchreierQuotient k p ≃ₗ[ZMod p] ZMod p :=
  LinearEquiv.ofBijective ((traceHom p).toZModLinearMap p) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
      exact (ArtinSchreierQuotient.mk_eq_zero_iff p).2
        ((mem_artinSchreierRange_iff_trace_eq_zero p).2 hq)
    · obtain ⟨x, hx⟩ := Algebra.trace_surjective (ZMod p) k c
      exact ⟨ArtinSchreierQuotient.mk p x, hx⟩

/-- The isomorphism `artinSchreierQuotientEquivZMod p` sends the class of `x` to its trace. -/
@[simp]
theorem artinSchreierQuotientEquivZMod_mk (x : k) :
    artinSchreierQuotientEquivZMod p (ArtinSchreierQuotient.mk p x) =
      Algebra.trace (ZMod p) k x := rfl

end FiniteField

/-! ## The image of the Artin–Schreier map of `k⸨X⸩` -/

section Laurent

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k]

/-- The trace of the constant coefficient of a Laurent series, the coordinate of its class modulo
the image of the Artin–Schreier map along the constants. -/
def constantCoord : k⸨X⸩ →+ ZMod p where
  toFun z := Algebra.trace (ZMod p) k (z.coeff 0)
  map_zero' := by rw [HahnSeries.coeff_zero, map_zero]
  map_add' z w := by rw [HahnSeries.coeff_add, map_add]

omit [Finite k] [CharP k p] in
/-- `constantCoord p z` is the trace of the constant coefficient of `z`. -/
theorem constantCoord_apply (z : k⸨X⸩) :
    constantCoord p z = Algebra.trace (ZMod p) k (z.coeff 0) := rfl

omit [Finite k] [CharP k p] in
/-- `constantCoord p (C c)` is the trace of `c`. -/
theorem constantCoord_C (c : k) : constantCoord p (C c : k⸨X⸩) = Algebra.trace (ZMod p) k c := by
  rw [constantCoord_apply, HahnSeries.C_apply, HahnSeries.coeff_single_same]

/-- `constantCoord p` vanishes on the image of the Artin–Schreier map. -/
theorem constantCoord_pow_sub_self (y : k⸨X⸩) : constantCoord p (y ^ p - y) = 0 := by
  have h0 := coeff_pow_char_mul p y 0
  rw [mul_zero] at h0
  rw [constantCoord_apply, HahnSeries.coeff_sub, h0, map_sub, trace_pow_char_eq_trace, sub_self]

omit [Finite k] [CharP k p] in
/-- `constantCoord p` vanishes on the polar parts. -/
@[simp]
theorem constantCoord_polarSum (g : PrimeToPNat p →₀ k) : constantCoord p (polarSum p g) = 0 := by
  rw [constantCoord_apply, polarSum_apply, Finsupp.sum, HahnSeries.coeff_sum,
    Finset.sum_eq_zero fun a _ ↦ HahnSeries.coeff_single_of_ne (by have := a.coe_pos; omega),
    map_zero]

omit [Algebra (ZMod p) k] in
/-- The coordinates of a constant vanish. -/
theorem coordFinsupp_C (c : k) : coordFinsupp p (C c : k⸨X⸩) = 0 := by
  rw [← HahnSeries.ofPowerSeries_C, coordFinsupp_ofPowerSeries]

omit [Algebra (ZMod p) k] in
theorem coordFinsupp_pow_sub_self (y : k⸨X⸩) : coordFinsupp p (y ^ p - y) = 0 := by
  ext a
  exact artinSchreierCoord_pow_sub_self p a y

/-- A Laurent series is of the form `y ^ p - y` if and only if its Artin–Schreier coordinates
`artinSchreierCoord p a z` vanish and so does the trace `constantCoord p z` of its constant
coefficient ([Neukirch–Schmidt–Wingberg 2008, Lem. 6.1.6][NeukirchEtAl2008]). -/
theorem mem_artinSchreierRange_iff_coords {z : k⸨X⸩} :
    z ∈ artinSchreierRange k⸨X⸩ p ↔
      (∀ a, artinSchreierCoord p a z = 0) ∧ constantCoord p z = 0 := by
  refine ⟨fun hz ↦ ?_, fun ⟨h, h0⟩ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hz
    exact ⟨fun a ↦ artinSchreierCoord_pow_sub_self p a y, constantCoord_pow_sub_self p y⟩
  have hz := (mem_sup_iff_forall_coord_eq_zero p).2 h
  rw [sup_integralPart_eq, AddSubgroup.mem_sup] at hz
  obtain ⟨w, hw, c', hc', rfl⟩ := hz
  obtain ⟨c, rfl⟩ := RingHom.mem_range.1 hc'
  obtain ⟨y, rfl⟩ := mem_artinSchreierRange.1 hw
  rw [map_add, constantCoord_pow_sub_self, zero_add, constantCoord_C] at h0
  exact add_mem hw ((C_mem_artinSchreierRange_iff p c).2
    ((mem_artinSchreierRange_iff_trace_eq_zero p).2 h0))

/-- The coordinates and the trace of the constant coefficient, on `ArtinSchreierQuotient k⸨X⸩ p`. -/
def laurentCoords : ArtinSchreierQuotient k⸨X⸩ p →+ (PrimeToPNat p →₀ k) × ZMod p :=
  ArtinSchreierQuotient.lift p ((coordFinsupp p).prod (constantCoord p)) fun y ↦
    Prod.ext (coordFinsupp_pow_sub_self p y) (constantCoord_pow_sub_self p y)

theorem bijective_laurentCoords : Function.Bijective (laurentCoords (k := k) p) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq ↦ ?_, fun ⟨g, c⟩ ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
    have h : coordFinsupp p z = 0 ∧ constantCoord p z = 0 := Prod.mk_eq_zero.1 hq
    exact (ArtinSchreierQuotient.mk_eq_zero_iff p).2 ((mem_artinSchreierRange_iff_coords p).2
      ⟨fun a ↦ DFunLike.congr_fun h.1 a, h.2⟩)
  · obtain ⟨α₀, hα₀⟩ := exists_trace_eq_one p (k := k)
    refine ⟨ArtinSchreierQuotient.mk p (polarSum p g + C (c • α₀)), Prod.ext ?_ ?_⟩
    · change coordFinsupp p (polarSum p g + C (c • α₀)) = g
      rw [map_add, coordFinsupp_polarSum, coordFinsupp_C, add_zero]
    · change constantCoord p (polarSum p g + C (c • α₀)) = c
      rw [map_add, constantCoord_polarSum, constantCoord_C, zero_add, map_smul, hα₀, smul_eq_mul,
        mul_one]

/-- The quotient of `k⸨X⸩` by the image of its Artin–Schreier map is isomorphic to
`(PrimeToPNat p →₀ k) × ZMod p`: the class of `z` corresponds to its coordinates `coordFinsupp p z`
and to the trace `constantCoord p z` of its constant coefficient
([Abrashkin 2010, §1.3][Abrashkin2010];
[Neukirch–Schmidt–Wingberg 2008, Lem. 6.1.6][NeukirchEtAl2008]). -/
def artinSchreierQuotientLaurentEquiv :
    ArtinSchreierQuotient k⸨X⸩ p ≃ₗ[ZMod p] (PrimeToPNat p →₀ k) × ZMod p :=
  LinearEquiv.ofBijective ((laurentCoords (k := k) p).toZModLinearMap p)
    (bijective_laurentCoords (k := k) p)

/-- The isomorphism `artinSchreierQuotientLaurentEquiv p` sends the class of `z` to its coordinates
and to the trace of its constant coefficient. -/
@[simp]
theorem artinSchreierQuotientLaurentEquiv_apply_mk (z : k⸨X⸩) :
    artinSchreierQuotientLaurentEquiv p (ArtinSchreierQuotient.mk p z) =
      (coordFinsupp p z, constantCoord p z) := rfl

/-- The class with the single coordinate `c` at `a` and with constant coordinate `0` is the class of
`single (-(a : ℤ)) c`. -/
theorem artinSchreierQuotientLaurentEquiv_symm_single (a : PrimeToPNat p) (c : k) :
    (artinSchreierQuotientLaurentEquiv p).symm (Finsupp.single a c, 0) =
      ArtinSchreierQuotient.mk p (single (-(a : ℤ)) c) := by
  rw [LinearEquiv.symm_apply_eq, artinSchreierQuotientLaurentEquiv_apply_mk, ← polarSum_single,
    coordFinsupp_polarSum, constantCoord_polarSum]

/-- For `α₀` of trace `1`, the class with zero coordinates and with constant coordinate `c` is the
class of `C (c • α₀)`. -/
theorem artinSchreierQuotientLaurentEquiv_symm_inr {α₀ : k}
    (hα₀ : Algebra.trace (ZMod p) k α₀ = 1) (c : ZMod p) :
    (artinSchreierQuotientLaurentEquiv p).symm (0, c) =
      ArtinSchreierQuotient.mk p (C (c • α₀)) := by
  rw [LinearEquiv.symm_apply_eq, artinSchreierQuotientLaurentEquiv_apply_mk, coordFinsupp_C,
    constantCoord_C, map_smul, hα₀, smul_eq_mul, mul_one]

namespace ArtinSchreierQuotient

omit [Finite k] in
/-- The class of `C (t • c)` is `t` times the class of `C c`. -/
theorem mk_C_smul (t : ZMod p) (c : k) :
    mk p (C (t • c) : k⸨X⸩) = t • mk p (C c : k⸨X⸩) :=
  ZMod.map_smul ((mk p).comp (C : k →+* k⸨X⸩).toAddMonoidHom) t c

/-- The class of the constant `C α₀` is not zero when `α₀` has trace `1`. -/
theorem mk_C_ne_zero {α₀ : k} (hα₀ : Algebra.trace (ZMod p) k α₀ = 1) :
    mk p (C α₀ : k⸨X⸩) ≠ 0 := by
  rw [Ne, mk_eq_zero_iff, C_mem_artinSchreierRange_iff, mem_artinSchreierRange_iff_trace_eq_zero,
    hα₀]
  exact one_ne_zero

/-- The classes of the constants form the line spanned by the class of `C α₀`, for `α₀` of trace
`1`. -/
theorem map_range_C_eq_span {α₀ : k} (hα₀ : Algebra.trace (ZMod p) k α₀ = 1) :
    (C : k →+* k⸨X⸩).range.toAddSubgroup.map (mk p) =
      (Submodule.span (ZMod p) {mk p (C α₀ : k⸨X⸩)}).toAddSubgroup := by
  ext q
  rw [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := RingHom.mem_range.1 hy
    refine ⟨Algebra.trace (ZMod p) k c, ?_⟩
    rw [← mk_C_smul, mk_eq_mk_iff, ← map_sub, C_mem_artinSchreierRange_iff,
      mem_artinSchreierRange_iff_trace_eq_zero, map_sub, map_smul, hα₀, smul_eq_mul, mul_one,
      sub_self]
  · rintro ⟨t, rfl⟩
    exact ⟨C (t • α₀), RingHom.mem_range.2 ⟨t • α₀, rfl⟩, mk_C_smul p t α₀⟩

end ArtinSchreierQuotient

end Laurent

/-! ## The expansion of a linear map in the powers of the Frobenius -/

section Expansion

variable {k : Type*} [Field k] [Finite k] (p : ℕ) [hp : Fact p.Prime] [Algebra (ZMod p) k]
  {F : Type*} [Field F] [Algebra k F] [Algebra (ZMod p) F] [IsScalarTower (ZMod p) k F] (N0 : ℕ)

/-- The dimension of `k` over `ZMod p` is `N0` when `k` has `p ^ N0` elements. -/
private theorem finrank_eq_of_natCard_eq (hN : Nat.card k = p ^ N0) :
    Module.finrank (ZMod p) k = N0 :=
  Nat.pow_right_injective hp.out.two_le (by
    rw [← hN, Module.natCard_eq_pow_finrank (K := ZMod p) (V := k), Nat.card_zmod] :
      p ^ Module.finrank (ZMod p) k = p ^ N0)

private theorem frobeniusAlgEquivOfAlgebraic_pow_apply (n : ℕ) (x : k) :
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k ^ n) x = x ^ p ^ n := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

/-- The embedding of `k` into `F` that sends `x` to `algebraMap k F (x ^ p ^ n)`, as a
`ZMod p`-algebra homomorphism: the `n`-th power of the Frobenius of `k`, followed by
`algebraMap k F`. -/
def frobeniusPowAlgHom (n : ℕ) : k →ₐ[ZMod p] F :=
  (IsScalarTower.toAlgHom (ZMod p) k F).comp
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k ^ n : k ≃ₐ[ZMod p] k).toAlgHom

/-- `frobeniusPowAlgHom p n` sends `x` to `algebraMap k F (x ^ p ^ n)`. -/
@[simp]
theorem frobeniusPowAlgHom_apply (n : ℕ) (x : k) :
    frobeniusPowAlgHom p n x = algebraMap k F (x ^ p ^ n) := by
  rw [frobeniusPowAlgHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
  exact congrArg (algebraMap k F) (frobeniusAlgEquivOfAlgebraic_pow_apply p n x)

/-- `frobeniusPowAlgHom p (n + N0)` is `frobeniusPowAlgHom p n` when `k` has `p ^ N0` elements, so
that `frobeniusPowAlgHom p n` depends only on `n` modulo `N0`. -/
theorem frobeniusPowAlgHom_add (hN : Nat.card k = p ^ N0) (n : ℕ) :
    frobeniusPowAlgHom p (k := k) (F := F) (n + N0) = frobeniusPowAlgHom p n := by
  have : Fintype k := Fintype.ofFinite k
  refine AlgHom.ext fun x ↦ ?_
  rw [frobeniusPowAlgHom_apply, frobeniusPowAlgHom_apply, _root_.pow_add, _root_.pow_mul, ← hN,
    Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- The `N0` embeddings `frobeniusPowAlgHom p n`, for `n : Fin N0`, are pairwise distinct when `k`
has `p ^ N0` elements. -/
theorem injective_frobeniusPowAlgHom (hN : Nat.card k = p ^ N0) :
    Function.Injective fun n : Fin N0 ↦ frobeniusPowAlgHom p (k := k) (F := F) n := by
  obtain rfl := finrank_eq_of_natCard_eq p N0 hN
  intro m n hmn
  refine (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) k).1
    (AlgEquiv.ext fun x ↦ ?_)
  rw [frobeniusAlgEquivOfAlgebraic_pow_apply, frobeniusAlgEquivOfAlgebraic_pow_apply]
  refine (algebraMap k F).injective ?_
  rw [← frobeniusPowAlgHom_apply, ← frobeniusPowAlgHom_apply]
  exact DFunLike.congr_fun hmn x

/-- The `N0` embeddings `frobeniusPowAlgHom p n`, for `n : Fin N0`, are linearly independent over
`F`, by Dedekind's independence of characters. -/
theorem linearIndependent_frobeniusPowAlgHom (hN : Nat.card k = p ^ N0) :
    LinearIndependent F fun n : Fin N0 ↦ (frobeniusPowAlgHom p (k := k) (F := F) n).toLinearMap :=
  (linearIndependent_toLinearMap (ZMod p) k F).comp _ (injective_frobeniusPowAlgHom p N0 hN)

omit [Algebra k F] [IsScalarTower (ZMod p) k F] in
/-- The `ZMod p`-linear maps from `k` to `F` form an `F`-vector space of dimension `N0` when `k` has
`p ^ N0` elements. -/
theorem finrank_linearMap_eq (hN : Nat.card k = p ^ N0) :
    Module.finrank F (k →ₗ[ZMod p] F) = N0 := by
  rw [Module.finrank_linearMap_self, finrank_eq_of_natCard_eq p N0 hN]

/-- The basis of the `F`-vector space `k →ₗ[ZMod p] F` formed by the `N0` embeddings
`frobeniusPowAlgHom p n`, for `n : Fin N0`, when `k` has `p ^ N0` elements
([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def frobeniusExpansion (hN : Nat.card k = p ^ N0) : Module.Basis (Fin N0) F (k →ₗ[ZMod p] F) :=
  basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_frobeniusPowAlgHom p N0 hN)
    (by rw [Fintype.card_fin, finrank_linearMap_eq p N0 hN])

/-- The vector of index `n` of `frobeniusExpansion p N0 hN` is `frobeniusPowAlgHom p n`. -/
@[simp]
theorem frobeniusExpansion_apply (hN : Nat.card k = p ^ N0) (n : Fin N0) :
    frobeniusExpansion p N0 hN n = (frobeniusPowAlgHom p (k := k) (F := F) n).toLinearMap := by
  rw [frobeniusExpansion, coe_basisOfLinearIndependentOfCardEqFinrank']

/-- The coefficient of index `n` of a `ZMod p`-linear map `φ : k →ₗ[ZMod p] F` in the basis
`frobeniusExpansion p N0 hN`: the coefficient of `fun x ↦ algebraMap k F (x ^ p ^ (n : ℕ))` in the
expansion of `φ` in the powers of the Frobenius ([Abrashkin 2010, §2.3][Abrashkin2010]). -/
def frobeniusCoeff (hN : Nat.card k = p ^ N0) (φ : k →ₗ[ZMod p] F) (n : Fin N0) : F :=
  (frobeniusExpansion p N0 hN).repr φ n

/-- Every `ZMod p`-linear map `φ : k →ₗ[ZMod p] F` sends `x` to the sum of the
`frobeniusCoeff p N0 hN φ n * algebraMap k F (x ^ p ^ (n : ℕ))` over `n : Fin N0`. -/
theorem eq_sum_frobeniusCoeff (hN : Nat.card k = p ^ N0) (φ : k →ₗ[ZMod p] F) (x : k) :
    φ x = ∑ n, frobeniusCoeff p N0 hN φ n * algebraMap k F (x ^ p ^ (n : ℕ)) := by
  have h := LinearMap.congr_fun ((frobeniusExpansion p N0 hN).sum_repr φ) x
  rw [LinearMap.sum_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [LinearMap.smul_apply, frobeniusExpansion_apply, AlgHom.toLinearMap_apply,
    frobeniusPowAlgHom_apply, smul_eq_mul]
  rfl

/-- The coefficients of the expansion of a `ZMod p`-linear map `φ : k →ₗ[ZMod p] F` in the powers of
the Frobenius are unique. -/
theorem frobeniusCoeff_unique (hN : Nat.card k = p ^ N0) {φ : k →ₗ[ZMod p] F} (c : Fin N0 → F)
    (h : ∀ x, φ x = ∑ n, c n * algebraMap k F (x ^ p ^ (n : ℕ))) :
    c = frobeniusCoeff p N0 hN φ := by
  have hφ : φ = ∑ n, c n • frobeniusExpansion p N0 hN n := by
    refine LinearMap.ext fun x ↦ ?_
    rw [h x, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [LinearMap.smul_apply, frobeniusExpansion_apply, AlgHom.toLinearMap_apply,
      frobeniusPowAlgHom_apply, smul_eq_mul]
  have := (frobeniusExpansion p N0 hN).repr_sum_self c
  rw [← hφ] at this
  exact this.symm

/-- The basis `frobeniusExpansion p N0 hN` of `k →ₗ[ZMod p] k` over `k`, formed by the powers
`fun x ↦ x ^ p ^ (n : ℕ)` of the Frobenius, for `n : Fin N0`. -/
abbrev frobeniusExpansionSelf (hN : Nat.card k = p ^ N0) :
    Module.Basis (Fin N0) k (k →ₗ[ZMod p] k) :=
  frobeniusExpansion p N0 hN

/-- Every `ZMod p`-linear map `φ : k →ₗ[ZMod p] k` sends `x` to the sum of the
`frobeniusCoeff p N0 hN φ n * x ^ p ^ (n : ℕ)` over `n : Fin N0`. -/
theorem eq_sum_frobeniusCoeff_self (hN : Nat.card k = p ^ N0) (φ : k →ₗ[ZMod p] k) (x : k) :
    φ x = ∑ n, frobeniusCoeff p N0 hN φ n * x ^ p ^ (n : ℕ) :=
  eq_sum_frobeniusCoeff p N0 hN φ x

/-- The coefficients of the expansion of a `ZMod p`-linear map `φ : k →ₗ[ZMod p] k` in the powers
`fun x ↦ x ^ p ^ (n : ℕ)` of the Frobenius are unique. -/
theorem frobeniusCoeff_unique_self (hN : Nat.card k = p ^ N0) {φ : k →ₗ[ZMod p] k}
    (c : Fin N0 → k) (h : ∀ x, φ x = ∑ n, c n * x ^ p ^ (n : ℕ)) :
    c = frobeniusCoeff p N0 hN φ :=
  frobeniusCoeff_unique p N0 hN c h

end Expansion

end LocalFieldReconstruction
