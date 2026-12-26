module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Unramified.Existence
public import TauCeti.RingTheory.HahnSeries.Map
public import LocalFieldReconstruction.LocalField.CohenStructure
public import LocalFieldReconstruction.AbsoluteGaloisGroup.MaximalPExtension

/-!
# The field of constants

The *constants* of a field `F` of characteristic `p` are its elements fixed by `x ↦ x ^ p ^ n` for
some `n > 0`, that is, the algebraic closure of the prime field in `F`. They form a perfect
subfield, `constantSubfield F p`, and the elements fixed by `x ↦ x ^ p ^ N` form a subfield
`powFixedSubfield F p N`.

For a nonarchimedean local field `L` of characteristic `p`, the constants are the Teichmüller
representatives, so `constantSubfieldEquiv L p` identifies the residue field `𝓀[L]` with
`constantSubfield L p` ([Serre 1979, Chap. II, §4, Prop. 8][Serre1979]). Hence, inside a field `Ω`
of characteristic `p`, the constants of a local subfield `M` are the roots of
`X ^ Nat.card 𝓀[M] - X`, and two local subfields whose residue fields have the same order have the
same constants. In particular, two subfields of the maximal `p`-extension whose residue fields have
the same order have the same residue field, as a subfield of the residue field of the maximal
`p`-extension ([Abrashkin 2010, §3.5, p.19][Abrashkin2010]).

A finite subextension of the maximal `p`-extension `maximalPExtension K p` has degree a power of
`p`. For a local field `E` of characteristic `p`, the unramified extension of `E` of degree `p ^ s`
lies in `maximalPExtension E p`, and the residue field of a finite subextension has
`Nat.card 𝓀[E] ^ p ^ s` elements for some `s`. The residue field of `maximalPExtension E p`
([Abrashkin 2010, §3, p.14][Abrashkin2010]) is modelled by its constants,
`maximalPExtensionConstantField E p`: the elements of `AlgebraicClosure E` fixed by
`x ↦ x ^ Nat.card 𝓀[E] ^ p ^ s` for some `s`. It is perfect and infinite. The file closes with
Laurent series under a change of coefficients, `laurentSeriesCongr`.

## Main definitions

* `LocalFieldReconstruction.constantSubfield F p`: the constants of `F`.
* `LocalFieldReconstruction.powFixedSubfield F p N`: the elements of `F` fixed by `x ↦ x ^ p ^ N`.
* `LocalFieldReconstruction.constantSubfieldEquiv L p`: the Teichmüller lift as an isomorphism
  `𝓀[L] ≃+* constantSubfield L p`.
* `LocalFieldReconstruction.maximalPExtensionConstantField E p`: the residue field of
  `maximalPExtension E p`, as a subfield of `AlgebraicClosure E`.
* `LocalFieldReconstruction.laurentSeriesCongr e`: the coefficientwise isomorphism of Laurent series
  induced by a ring isomorphism `e`.

## Main statements

* `LocalFieldReconstruction.mem_constantSubfield_iff_pow_natCard`: the constants of `L` are the
  roots of `X ^ Nat.card 𝓀[L] - X`, and there are `Nat.card 𝓀[L]` of them
  (`LocalFieldReconstruction.natCard_constantSubfield`).
* `LocalFieldReconstruction.mem_map_constantSubfield_iff`,
  `LocalFieldReconstruction.mem_inf_constantSubfield_iff`: the same for the image of the constants
  of a local field in a field `Ω`, under a ring homomorphism or as an intermediate field.
* `LocalFieldReconstruction.inf_constantSubfield_eq_of_natCard_eq`: two local intermediate fields of
  `Ω` whose residue fields have the same order have the same constants.
* `LocalFieldReconstruction.exists_finrank_eq_pow_of_le_maximalPExtension`: a finite subextension of
  `maximalPExtension K p` has degree a power of `p`.
* `LocalFieldReconstruction.mem_maximalPExtensionConstantField_iff`: the elements of
  `maximalPExtensionConstantField E p` are those fixed by `x ↦ x ^ Nat.card 𝓀[E] ^ p ^ s` for some
  `s`.

## Implementation notes

* Residue fields are modelled by constants. The residue fields of two subfields of
  `AlgebraicClosure E` are different types, while their constants are subfields of the one field
  `AlgebraicClosure E`, which is what the inclusion of each residue field in the residue field of
  the maximal `p`-extension, and the equality of two of them, need. The field
  `maximalPExtension E p` is not a local field and is given no residue field.
* The constants are defined by the power condition, with no `Algebra (ZMod p) F` and no algebraic
  closure of the prime field.
* A constant `x` of `L` is the Teichmüller lift of its residue `a`: the difference
  `x - TauCeti.teichmullerLift L a` is a constant in the maximal ideal, and a nonzero constant has
  valuation `1`. The period of `x` is unrelated to `Nat.card 𝓀[L]` until this is proved, so
  `TauCeti.eq_teichmullerLift_iff` does not apply directly.
* The statements about the constants of a local field `M` inside `Ω` take a ring homomorphism
  `M →+* Ω`, so that they serve every way `M` sits in `Ω`: `IntermediateField.val`, or `algebraMap`
  in a tower.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [MilneFT] J. S. Milne, *Fields and Galois Theory*, version 5.10, course notes (2022),
  <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
* [Serre1979] J.-P. Serre, *Local Fields*, translated by M. J. Greenberg, Graduate Texts in
  Mathematics 67, Springer, New York (1979).
-/

@[expose] public section

open ValuativeRel IsLocalRing Polynomial

namespace LocalFieldReconstruction

/-! ## The field of constants -/

/-- If `x ^ m = x`, then `x ^ m ^ k = x` for every `k`. -/
theorem pow_pow_eq_self {M : Type*} [Monoid M] {x : M} {m : ℕ} (h : x ^ m = x) (k : ℕ) :
    x ^ m ^ k = x := by
  have h' := Function.IsFixedPt.iterate (f := (· ^ m)) h k
  rwa [pow_iterate] at h'

/-- If `x ^ m ^ n = x`, then `x ^ m ^ (n * k) = x` for every `k`. -/
theorem pow_pow_mul_eq_self {M : Type*} [Monoid M] {x : M} {m n : ℕ} (h : x ^ m ^ n = x)
    (k : ℕ) : x ^ m ^ (n * k) = x := by
  rw [pow_mul]
  exact pow_pow_eq_self h k

section Constants

variable (F : Type*) [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- The constants of a field `F` of characteristic `p`: the elements fixed by `x ↦ x ^ p ^ n` for
some `n > 0`, that is, the algebraic closure of the prime field in `F`. -/
def constantSubfield : Subfield F where
  carrier := {x | ∃ n, 0 < n ∧ x ^ p ^ n = x}
  mul_mem' {x y} := by
    rintro ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    exact ⟨n * m, Nat.mul_pos hn hm, by
      rw [mul_pow, pow_pow_mul_eq_self hx, mul_comm n, pow_pow_mul_eq_self hy]⟩
  one_mem' := ⟨1, one_pos, one_pow _⟩
  add_mem' {x y} := by
    rintro ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    exact ⟨n * m, Nat.mul_pos hn hm, by
      rw [add_pow_char_pow, pow_pow_mul_eq_self hx, mul_comm n, pow_pow_mul_eq_self hy]⟩
  zero_mem' := ⟨1, one_pos, zero_pow (pow_ne_zero _ hp.out.ne_zero)⟩
  neg_mem' {x} := by
    rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [neg_pow, neg_one_pow_char_pow, hx, neg_one_mul]⟩
  inv_mem' x := by
    rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [inv_pow, hx]⟩

variable {F p} in
/-- `x` is a constant when `x ^ p ^ n = x` for some `n > 0`. -/
@[simp]
theorem mem_constantSubfield_iff {x : F} :
    x ∈ constantSubfield F p ↔ ∃ n, 0 < n ∧ x ^ p ^ n = x :=
  Iff.rfl

variable {F p} in
/-- A subfield of `F` made of constants is perfect: an element `x` with `x ^ p ^ n = x`, `0 < n`, is
the `p`-th power of `x ^ p ^ (n - 1)`. -/
theorem perfectRing_of_le_constantSubfield (S : Subfield F) (hS : S ≤ constantSubfield F p) :
    PerfectRing S p :=
  PerfectRing.ofSurjective S p fun x ↦ by
    obtain ⟨n, hn, hx⟩ := hS x.property
    refine ⟨x ^ p ^ (n - 1), Subtype.ext ?_⟩
    rw [frobenius_def, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, SubmonoidClass.coe_pow, hx]

/-- The constants form a perfect field. -/
instance perfectRing_constantSubfield : PerfectRing (constantSubfield F p) p :=
  perfectRing_of_le_constantSubfield _ le_rfl

/-- The elements of `F` fixed by `x ↦ x ^ p ^ N`, a subfield. For `0 < N` its elements are
constants, and for `N = 0` it is `F`. The constants of a local subfield of `F` whose residue field
has `p ^ N` elements form this subfield
(`LocalFieldReconstruction.inf_constantSubfield_eq_powFixedSubfield`). -/
def powFixedSubfield (N : ℕ) : Subfield F :=
  (iterateFrobenius F p N).eqLocusField (RingHom.id F)

variable {F p} in
/-- `x` lies in `powFixedSubfield F p N` when `x ^ p ^ N = x`. -/
@[simp]
theorem mem_powFixedSubfield_iff {N : ℕ} {x : F} : x ∈ powFixedSubfield F p N ↔ x ^ p ^ N = x :=
  Iff.rfl

/-- For `0 < N`, the elements fixed by `x ↦ x ^ p ^ N` are constants. -/
theorem powFixedSubfield_le_constantSubfield {N : ℕ} (hN : 0 < N) :
    powFixedSubfield F p N ≤ constantSubfield F p :=
  fun _ hx ↦ ⟨N, hN, mem_powFixedSubfield_iff.mp hx⟩

/-- `powFixedSubfield F p N` grows along divisibility of `N`. -/
theorem powFixedSubfield_mono {N N' : ℕ} (h : N ∣ N') :
    powFixedSubfield F p N ≤ powFixedSubfield F p N' := by
  obtain ⟨k, rfl⟩ := h
  exact fun _ hx ↦ mem_powFixedSubfield_iff.mpr (pow_pow_mul_eq_self
    (mem_powFixedSubfield_iff.mp hx) k)

end Constants

section Map

variable {F F' : Type*} [Field F] [Field F'] (p : ℕ) [Fact p.Prime] [CharP F p] [CharP F' p]

/-- A ring homomorphism `ι : F →+* F'` pulls the constants of `F'` back to those of `F`. -/
theorem comap_constantSubfield (ι : F →+* F') :
    (constantSubfield F' p).comap ι = constantSubfield F p := by
  ext x
  simp only [Subfield.mem_comap, mem_constantSubfield_iff, ← map_pow, ι.injective.eq_iff]

/-- A ring homomorphism `ι : F →+* F'` maps the constants of `F` onto the constants of `F'` lying in
its image. -/
theorem map_constantSubfield (ι : F →+* F') :
    (constantSubfield F p).map ι = ι.fieldRange ⊓ constantSubfield F' p := by
  rw [← comap_constantSubfield p ι, Subfield.map_comap_eq, inf_comm]

end Map

/-! ## The constants of a local field -/

section Valuation

variable {L : Type*} [Field L] [ValuativeRel L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- A nonzero constant `x` has valuation `1`: `x ^ (p ^ n - 1) = 1` for some `n > 0`, while a
positive power of an element of valuation less than, or greater than, `1` has valuation less than,
or greater than, `1`. -/
theorem valuation_eq_one_of_mem_constantSubfield {x : L} (hx : x ∈ constantSubfield L p)
    (hx0 : x ≠ 0) : valuation L x = 1 := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hq : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  have hm : p ^ n - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq
  have h1 : x ^ (p ^ n - 1) = 1 :=
    mul_right_cancel₀ hx0 (by rw [pow_sub_one_mul (by omega) x, hxn, one_mul])
  have hv : valuation L x ^ (p ^ n - 1) = 1 := by rw [← map_pow, h1, map_one]
  rcases lt_trichotomy (valuation L x) 1 with h | h | h
  · exact absurd hv (pow_lt_one₀ zero_le h hm).ne
  · exact h
  · exact absurd hv (one_lt_pow₀ h hm).ne'

/-- The constants are integral. -/
theorem valuation_le_one_of_mem_constantSubfield {x : L} (hx : x ∈ constantSubfield L p) :
    valuation L x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]
    exact zero_le
  · exact (valuation_eq_one_of_mem_constantSubfield hx hx0).le

/-- The only constant of valuation less than `1` is `0`. -/
theorem valuation_lt_one_iff_eq_zero_of_mem_constantSubfield {x : L}
    (hx : x ∈ constantSubfield L p) : valuation L x < 1 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]; exact zero_lt_one⟩
  by_contra hx0
  exact h.ne (valuation_eq_one_of_mem_constantSubfield hx hx0)

end Valuation

section LocalField

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (p : ℕ) [hp : Fact p.Prime] [CharP L p]

/-- The residue field of a local field of characteristic `p` has `p ^ N0` elements, `0 < N0`. -/
theorem exists_natCard_residueField_eq_pow : ∃ N0, 0 < N0 ∧ Nat.card 𝓀[L] = p ^ N0 := by
  classical
  let _ := Fintype.ofFinite 𝓀[L]
  obtain ⟨n, -, hn⟩ := FiniteField.card 𝓀[L] p
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

/-- The Teichmüller lifts are constants: they are fixed by `x ↦ x ^ Nat.card 𝓀[L]`, and
`Nat.card 𝓀[L]` is a power of `p`. -/
theorem teichmullerLift_mem_constantSubfield (a : 𝓀[L]) :
    ((TauCeti.teichmullerLift L a : 𝒪[L]) : L) ∈ constantSubfield L p := by
  obtain ⟨N0, hN0, hq⟩ := exists_natCard_residueField_eq_pow L p
  refine ⟨N0, hN0, ?_⟩
  rw [← hq, ← SubmonoidClass.coe_pow, TauCeti.teichmullerLift_pow_natCard]

variable {L p} in
/-- Every constant `x` of `L` is the Teichmüller lift of its residue `a`: the difference
`x - TauCeti.teichmullerLift L a` is a constant with residue `0`, hence `0`
([Serre 1979, Chap. II, §4, Prop. 8][Serre1979]). -/
theorem exists_teichmullerLift_eq_of_mem_constantSubfield {x : L}
    (hx : x ∈ constantSubfield L p) :
    ∃ a : 𝓀[L], ((TauCeti.teichmullerLift L a : 𝒪[L]) : L) = x := by
  let y : 𝒪[L] := ⟨x, valuation_le_one_of_mem_constantSubfield hx⟩
  refine ⟨residue 𝒪[L] y, ?_⟩
  set t := TauCeti.teichmullerLift L (residue 𝒪[L] y)
  have hd : x - (t : L) ∈ constantSubfield L p :=
    sub_mem hx (teichmullerLift_mem_constantSubfield L p _)
  have hm : y - t ∈ 𝓂[L] := by
    rw [← residue_eq_zero_iff, map_sub, TauCeti.residue_teichmullerLift, sub_self]
  have h0 : x - (t : L) = 0 :=
    (valuation_lt_one_iff_eq_zero_of_mem_constantSubfield hd).mp
      ((valuation L).mem_maximalIdeal_iff.mp hm)
  exact (sub_eq_zero.mp h0).symm

variable {L} in
/-- An element of `L` is a constant exactly when it is a Teichmüller lift. -/
theorem mem_constantSubfield_iff_exists_teichmullerLift {x : L} :
    x ∈ constantSubfield L p ↔ ∃ a : 𝓀[L], ((TauCeti.teichmullerLift L a : 𝒪[L]) : L) = x :=
  ⟨exists_teichmullerLift_eq_of_mem_constantSubfield, fun ⟨a, ha⟩ ↦
    ha ▸ teichmullerLift_mem_constantSubfield L p a⟩

/-- The residue field of a local field `L` of characteristic `p` is isomorphic to its constants, by
the Teichmüller lift ([Serre 1979, Chap. II, §4, Prop. 8][Serre1979]). -/
noncomputable def constantSubfieldEquiv : 𝓀[L] ≃+* constantSubfield L p :=
  RingEquiv.ofBijective
    (((𝒪[L]).subtype.comp (teichmullerRingHom L p)).codRestrict _
      (teichmullerLift_mem_constantSubfield L p))
    ⟨fun a b h ↦ by
      have h' : ((TauCeti.teichmullerLift L a : 𝒪[L]) : L) = TauCeti.teichmullerLift L b :=
        congrArg (fun z : constantSubfield L p ↦ (z : L)) h
      rw [← TauCeti.residue_teichmullerLift L a, ← TauCeti.residue_teichmullerLift L b,
        Subtype.val_injective h'],
    fun x ↦ by
      obtain ⟨a, ha⟩ := exists_teichmullerLift_eq_of_mem_constantSubfield x.property
      exact ⟨a, Subtype.ext ha⟩⟩

/-- `constantSubfieldEquiv L p` sends `a` to its Teichmüller lift. -/
@[simp]
theorem coe_constantSubfieldEquiv_apply (a : 𝓀[L]) :
    (constantSubfieldEquiv L p a : L) = TauCeti.teichmullerLift L a :=
  rfl

variable {L p} in
/-- The inverse of `constantSubfieldEquiv L p` is reduction modulo the maximal ideal. -/
theorem residue_constantSubfieldEquiv_symm (x : constantSubfield L p) :
    residue 𝒪[L] ⟨x, valuation_le_one_of_mem_constantSubfield x.property⟩ =
      (constantSubfieldEquiv L p).symm x := by
  obtain ⟨a, rfl⟩ := (constantSubfieldEquiv L p).surjective x
  rw [RingEquiv.symm_apply_apply]
  exact TauCeti.residue_teichmullerLift L a

/-- `L` has as many constants as its residue field has elements. -/
theorem natCard_constantSubfield : Nat.card (constantSubfield L p) = Nat.card 𝓀[L] :=
  (Nat.card_congr (constantSubfieldEquiv L p).toEquiv).symm

/-- A local field has finitely many constants. -/
instance finite_constantSubfield : Finite (constantSubfield L p) :=
  Finite.of_equiv _ (constantSubfieldEquiv L p).toEquiv

variable {L} in
/-- The constants of `L` are the roots of `X ^ Nat.card 𝓀[L] - X`. -/
theorem mem_constantSubfield_iff_pow_natCard {x : L} :
    x ∈ constantSubfield L p ↔ x ^ Nat.card 𝓀[L] = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := exists_teichmullerLift_eq_of_mem_constantSubfield hx
    rw [← SubmonoidClass.coe_pow, TauCeti.teichmullerLift_pow_natCard]
  · obtain ⟨N0, hN0, hq⟩ := exists_natCard_residueField_eq_pow L p
    exact ⟨N0, hN0, hq ▸ hx⟩

end LocalField

/-! ## The constants of a local subfield -/

section Roots

variable {K : Type*} [Field K] {n : ℕ}

private theorem setOf_pow_eq_self_eq_rootSet (hn : 1 < n) :
    {x : K | x ^ n = x} = (X ^ n - X : K[X]).rootSet K := by
  ext x
  simp [mem_rootSet, X_pow_sub_X_ne_zero hn, sub_eq_zero]

private theorem finite_setOf_pow_eq_self (hn : 1 < n) : {x : K | x ^ n = x}.Finite := by
  rw [setOf_pow_eq_self_eq_rootSet hn]
  exact rootSet_finite _ K

private theorem ncard_setOf_pow_eq_self_le (hn : 1 < n) : {x : K | x ^ n = x}.ncard ≤ n := by
  rw [setOf_pow_eq_self_eq_rootSet hn]
  exact (ncard_rootSet_le _ K).trans (natDegree_X_pow_sub_X hn).le

end Roots

section Ambient

variable {Ω : Type*} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

omit [CharP Ω p] in
/-- The image of the constants of a local field `M` under a ring homomorphism `ι : M →+* Ω` is the
set of roots of `X ^ Nat.card 𝓀[M] - X` in `Ω`: it consists of such roots, there are `Nat.card 𝓀[M]`
of them, and `X ^ Nat.card 𝓀[M] - X` has at most that many roots. -/
theorem mem_map_constantSubfield_iff {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [CharP M p] (ι : M →+* Ω) {x : Ω} :
    x ∈ (constantSubfield M p).map ι ↔ x ^ Nat.card 𝓀[M] = x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.mp hx
    rw [← map_pow, (mem_constantSubfield_iff_pow_natCard p).mp hc]
  have hq : 1 < Nat.card 𝓀[M] := Finite.one_lt_card
  set T : Set Ω := Set.range fun c : constantSubfield M p ↦ ι c
  have hT : T.ncard = Nat.card 𝓀[M] := by
    rw [Set.ncard_range_of_injective (f := fun c : constantSubfield M p ↦ ι c)
      (ι.injective.comp Subtype.val_injective), natCard_constantSubfield]
  have hsub : T ⊆ {y : Ω | y ^ Nat.card 𝓀[M] = y} := by
    rintro _ ⟨c, rfl⟩
    exact (map_pow ι _ _).symm.trans
      (congrArg ι ((mem_constantSubfield_iff_pow_natCard p).mp c.property))
  have hle : {y : Ω | y ^ Nat.card 𝓀[M] = y}.ncard ≤ T.ncard := by
    rw [hT]
    exact ncard_setOf_pow_eq_self_le hq
  have heq : T = {y : Ω | y ^ Nat.card 𝓀[M] = y} :=
    Set.eq_of_subset_of_ncard_le hsub hle (finite_setOf_pow_eq_self hq)
  have hxT : x ∈ T := by
    rw [heq]
    exact hx
  obtain ⟨c, rfl⟩ := hxT
  exact Subfield.mem_map.mpr ⟨c, c.property, rfl⟩

/-- `LocalFieldReconstruction.mem_map_constantSubfield_iff`, with the image of the constants written
as the constants of `Ω` lying in the image of `ι`. -/
theorem mem_map_constantSubfield_iff' {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [CharP M p] (ι : M →+* Ω) {x : Ω} :
    x ∈ ι.fieldRange ⊓ constantSubfield Ω p ↔ x ^ Nat.card 𝓀[M] = x := by
  rw [← map_constantSubfield, mem_map_constantSubfield_iff]

/-- The constants of `Ω` lying in a local intermediate field `M` are the roots of
`X ^ Nat.card 𝓀[M] - X`. -/
theorem mem_inf_constantSubfield_iff {F : Type*} [Field F] [Algebra F Ω]
    (M : IntermediateField F Ω) [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] {x : Ω} :
    x ∈ M.toSubfield ⊓ constantSubfield Ω p ↔ x ^ Nat.card 𝓀[M] = x := by
  have h : (M.val : M →+* Ω).fieldRange = M.toSubfield := by
    ext y
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  rw [← h, mem_map_constantSubfield_iff' p (M.val : M →+* Ω)]

variable {p}

/-- The image of the constants of a local field `M` whose residue field has `p ^ N` elements is
`powFixedSubfield Ω p N`. -/
theorem map_constantSubfield_eq_powFixedSubfield {M : Type*} [Field M] [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [CharP M p] (ι : M →+* Ω) {N : ℕ}
    (hN : Nat.card 𝓀[M] = p ^ N) : (constantSubfield M p).map ι = powFixedSubfield Ω p N :=
  SetLike.ext fun _ ↦ by rw [mem_map_constantSubfield_iff, mem_powFixedSubfield_iff, hN]

/-- The constants of `Ω` lying in a local intermediate field `M` whose residue field has `p ^ N`
elements form `powFixedSubfield Ω p N`. -/
theorem inf_constantSubfield_eq_powFixedSubfield {F : Type*} [Field F] [Algebra F Ω]
    (M : IntermediateField F Ω) [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] {N : ℕ} (hN : Nat.card 𝓀[M] = p ^ N) :
    M.toSubfield ⊓ constantSubfield Ω p = powFixedSubfield Ω p N :=
  SetLike.ext fun _ ↦ by rw [mem_inf_constantSubfield_iff, mem_powFixedSubfield_iff, hN]

variable (p) in
/-- Two local intermediate fields `M`, `M'` of `Ω` whose residue fields have the same order have the
same constants: two subfields of the maximal `p`-extension whose residue fields have the same order
have the same residue field, as a subfield of the residue field of the maximal `p`-extension
([Abrashkin 2010, §3.5, p.19][Abrashkin2010]). -/
theorem inf_constantSubfield_eq_of_natCard_eq {F F' : Type*} [Field F] [Field F'] [Algebra F Ω]
    [Algebra F' Ω] (M : IntermediateField F Ω) (M' : IntermediateField F' Ω) [ValuativeRel M]
    [TopologicalSpace M] [IsNonarchimedeanLocalField M] [ValuativeRel M'] [TopologicalSpace M']
    [IsNonarchimedeanLocalField M'] (h : Nat.card 𝓀[M] = Nat.card 𝓀[M']) :
    M.toSubfield ⊓ constantSubfield Ω p = M'.toSubfield ⊓ constantSubfield Ω p :=
  SetLike.ext fun _ ↦ by rw [mem_inf_constantSubfield_iff, mem_inf_constantSubfield_iff, h]

end Ambient

/-! ## Degrees in the maximal `p`-extension, and its residue field -/

/-- A finite subextension `L` of `maximalPExtension K p` has degree a power of `p`: its normal
closure lies in `maximalPExtension K p` and is Galois over `K`, so its Galois group is a `p`-group,
whose order is the degree of the normal closure, which the degree of `L` divides
([Milne 2022, Thm. 7.13, p.98][MilneFT]). -/
theorem exists_finrank_eq_pow_of_le_maximalPExtension {K : Type*} [Field K] {p : ℕ}
    [hp : Fact p.Prime] (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (hL : L ≤ maximalPExtension K p) : ∃ a, Module.finrank K L = p ^ a := by
  have : Algebra.IsSeparable K L := (le_separableClosure_iff K _ L).mp
    (hL.trans (maximalPExtension_le_separableClosure K p))
  have hN : IntermediateField.normalClosure K L (AlgebraicClosure K) ≤ maximalPExtension K p :=
    IntermediateField.normalClosure_le_iff_of_normal.mpr hL
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp ((le_maximalPExtension_iff_isPGroup p _).mp hN)
  rw [IsGalois.card_aut_eq_finrank] at hn
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp.out).mp
    (hn ▸ IntermediateField.finrank_dvd_of_le_right (IntermediateField.le_normalClosure L))
  exact ⟨a, ha⟩

section MaximalPExtension

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime]

/-- The unramified extension of `E` of degree `p ^ s` lies in `maximalPExtension E p`: it is Galois
of degree `p ^ s`, so its Galois group is a `p`-group. -/
theorem unramifiedExtension_le_maximalPExtension (s : ℕ) :
    TauCeti.unramifiedExtension E (AlgebraicClosure E) (p ^ s) ≤ maximalPExtension E p := by
  rw [le_maximalPExtension_iff_isPGroup p]
  exact IsPGroup.of_card (n := s) (by
    rw [IsGalois.card_aut_eq_finrank,
      TauCeti.finrank_unramifiedExtension (pow_ne_zero s hp.out.ne_zero)])

variable {E p}

/-- The residue degree over `E` of a local subextension of `maximalPExtension E p` is a power of
`p`, as it divides the degree. -/
theorem exists_inertiaDegree_eq_pow (L : IntermediateField E (AlgebraicClosure E)) [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension E L]
    (hL : L ≤ maximalPExtension E p) : ∃ s, TauCeti.inertiaDegree E L = p ^ s := by
  have := TauCeti.finite_of_valuativeExtension E L
  obtain ⟨a, ha⟩ := exists_finrank_eq_pow_of_le_maximalPExtension L hL
  have hdvd : TauCeti.inertiaDegree E L ∣ p ^ a := by
    rw [← ha, ← TauCeti.ramificationIndex_mul_inertiaDegree E L]
    exact dvd_mul_left _ _
  obtain ⟨s, -, hs⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  exact ⟨s, hs⟩

/-- The residue field of a local subextension of `maximalPExtension E p` has `Nat.card 𝓀[E] ^ p ^ s`
elements for some `s`. -/
theorem exists_natCard_residueField_eq_pow_pow (L : IntermediateField E (AlgebraicClosure E))
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension E L]
    (hL : L ≤ maximalPExtension E p) : ∃ s, Nat.card 𝓀[L] = Nat.card 𝓀[E] ^ p ^ s := by
  obtain ⟨s, hs⟩ := exists_inertiaDegree_eq_pow L hL
  exact ⟨s, by rw [TauCeti.natCard_residueField E L, hs]⟩

end MaximalPExtension

section ResidueField

variable (E : Type*) [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]

/-- The residue field of the maximal `p`-extension `maximalPExtension E p`
([Abrashkin 2010, §3, p.14][Abrashkin2010]), modelled by its constants. For a local field `E`, the
residue field of a finite local subextension `L` is identified with the constants of `L` by
`LocalFieldReconstruction.constantSubfieldEquiv`, and these are
`L.toSubfield ⊓ constantSubfield (AlgebraicClosure E) p` by
`LocalFieldReconstruction.mem_inf_constantSubfield_iff`. -/
noncomputable def maximalPExtensionConstantField : Subfield (AlgebraicClosure E) :=
  (maximalPExtension E p).toSubfield ⊓ constantSubfield (AlgebraicClosure E) p

variable {E p} in
/-- The constants of a subextension `L` of `maximalPExtension E p` lie in
`maximalPExtensionConstantField E p`: for a local field `L`, its residue field is a subfield of the
residue field of the maximal `p`-extension ([Abrashkin 2010, §3.5, p.19][Abrashkin2010]). -/
theorem inf_constantSubfield_le_maximalPExtensionConstantField
    {L : IntermediateField E (AlgebraicClosure E)} (hL : L ≤ maximalPExtension E p) :
    L.toSubfield ⊓ constantSubfield (AlgebraicClosure E) p ≤ maximalPExtensionConstantField E p :=
  inf_le_inf_right _ hL

/-- The residue field of the maximal `p`-extension is perfect. -/
instance perfectRing_maximalPExtensionConstantField :
    PerfectRing (maximalPExtensionConstantField E p) p :=
  perfectRing_of_le_constantSubfield _ inf_le_right

end ResidueField

section Count

/-- An algebraically closed field of characteristic `p` has exactly `n` roots of `X ^ n - X` when
`1 < n` and `p ∣ n`, the polynomial being separable. -/
theorem ncard_setOf_pow_eq_self {p : ℕ} {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharP Ω p] {n : ℕ}
    (hn : 1 < n) (hpn : p ∣ n) : {x : Ω | x ^ n = x}.ncard = n := by
  classical
  have hsplit : ((X ^ n - X : Polynomial Ω).map (algebraMap Ω Ω)).Splits := by
    rw [Algebra.algebraMap_self, Polynomial.map_id]
    exact IsAlgClosed.splits _
  have h := card_rootSet_eq_natDegree (K := Ω) (galois_poly_separable p n hpn) hsplit
  rw [natDegree_X_pow_sub_X hn] at h
  rw [setOf_pow_eq_self_eq_rootSet hn, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  convert h

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (p : ℕ) [hp : Fact p.Prime] [CharP E p]

/-- The elements of `maximalPExtensionConstantField E p` are those of `AlgebraicClosure E` fixed by
`x ↦ x ^ Nat.card 𝓀[E] ^ p ^ s` for some `s`. Such an element generates a finite subextension of
`maximalPExtension E p`, whose residue field has `Nat.card 𝓀[E] ^ p ^ s` elements for some `s`;
conversely, a root of `X ^ Nat.card 𝓀[E] ^ p ^ s - X` lies in the unramified extension of degree
`p ^ s`, and is a constant. -/
theorem mem_maximalPExtensionConstantField_iff {x : AlgebraicClosure E} :
    x ∈ maximalPExtensionConstantField E p ↔ ∃ s, x ^ Nat.card 𝓀[E] ^ p ^ s = x := by
  obtain ⟨N0, hN0, hN⟩ := exists_natCard_residueField_eq_pow E p
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · obtain ⟨hxE, hxC⟩ := Subfield.mem_inf.mp hx
    let L := IntermediateField.adjoin E {x}
    have : FiniteDimensional E L :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have hL : L ≤ maximalPExtension E p := IntermediateField.adjoin_simple_le_iff.mpr hxE
    let := TauCeti.finiteIntermediateFieldValuativeRel E (AlgebraicClosure E) L
    let := TauCeti.finiteIntermediateFieldTopology E (AlgebraicClosure E) L
    have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField E (AlgebraicClosure E) L
    have := TauCeti.finiteIntermediateField_valuativeExtension E (AlgebraicClosure E) L
    obtain ⟨s, hs⟩ := exists_natCard_residueField_eq_pow_pow L hL
    refine ⟨s, ?_⟩
    rw [← hs]
    exact (mem_inf_constantSubfield_iff p L).mp
      (Subfield.mem_inf.mpr ⟨IntermediateField.mem_adjoin_simple_self E x, hxC⟩)
  · have hn : 1 < Nat.card 𝓀[E] ^ p ^ s :=
      Nat.one_lt_pow (pow_ne_zero _ hp.out.ne_zero) Finite.one_lt_card
    have hroot : x ∈ (X ^ Nat.card 𝓀[E] ^ p ^ s - X : E[X]).rootSet (AlgebraicClosure E) := by
      rw [mem_rootSet]
      refine ⟨X_pow_sub_X_ne_zero hn, ?_⟩
      simp [hs]
    refine Subfield.mem_inf.mpr ⟨unramifiedExtension_le_maximalPExtension E p s
      (TauCeti.rootSet_subset_unramifiedExtension E _ _ hroot),
      N0 * p ^ s, Nat.mul_pos hN0 (pow_pos hp.out.pos s), ?_⟩
    rw [pow_mul, ← hN]
    exact hs

/-- The residue field of the maximal `p`-extension is infinite: it contains the
`Nat.card 𝓀[E] ^ p ^ s` roots of `X ^ Nat.card 𝓀[E] ^ p ^ s - X` for every `s`. -/
instance infinite_maximalPExtensionConstantField :
    Infinite (maximalPExtensionConstantField E p) := by
  rw [← SetLike.coe_sort_coe, Set.infinite_coe_iff]
  intro hfin
  obtain ⟨N0, hN0, hN⟩ := exists_natCard_residueField_eq_pow E p
  have hq : 1 < Nat.card 𝓀[E] := Finite.one_lt_card
  set c := (maximalPExtensionConstantField E p : Set (AlgebraicClosure E)).ncard
  have hn : 1 < Nat.card 𝓀[E] ^ p ^ c := Nat.one_lt_pow (pow_ne_zero _ hp.out.ne_zero) hq
  have hpn : p ∣ Nat.card 𝓀[E] ^ p ^ c := by
    rw [hN]
    exact dvd_pow (dvd_pow_self p hN0.ne') (pow_ne_zero _ hp.out.ne_zero)
  have hle := Set.ncard_le_ncard (s := {x : AlgebraicClosure E | x ^ Nat.card 𝓀[E] ^ p ^ c = x})
    (fun x hx ↦ (mem_maximalPExtensionConstantField_iff E p).mpr ⟨c, hx⟩) hfin
  rw [ncard_setOf_pow_eq_self hn hpn] at hle
  exact (hle.trans_lt ((Nat.lt_pow_self hp.out.one_lt).trans (Nat.lt_pow_self hq))).false

/-- For `n ≠ 0`, some element of the residue field of the maximal `p`-extension is not fixed by
`x ↦ x ^ p ^ n`, as `X ^ p ^ n - X` has finitely many roots. -/
theorem exists_pow_ne_self_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ x ∈ maximalPExtensionConstantField E p, x ^ p ^ n ≠ x := by
  have hinf : (maximalPExtensionConstantField E p : Set (AlgebraicClosure E)).Infinite :=
    Set.infinite_coe_iff.mp (SetLike.coe_sort_coe (maximalPExtensionConstantField E p) ▸
      inferInstance)
  exact hinf.exists_notMem_finite (finite_setOf_pow_eq_self (Nat.one_lt_pow hn hp.out.one_lt))

end Count

/-! ## Laurent series under a change of coefficients -/

section LaurentSeries

variable {k k' : Type*} [Semiring k] [Semiring k']

/-- The isomorphism of Laurent series induced by an isomorphism `e` of coefficient rings, applying
`e` to every coefficient. -/
noncomputable def laurentSeriesCongr (e : k ≃+* k') : LaurentSeries k ≃+* LaurentSeries k' :=
  RingEquiv.ofRingHom (HahnSeries.mapRingHom e.toRingHom) (HahnSeries.mapRingHom e.symm.toRingHom)
    (RingHom.ext fun _ ↦ HahnSeries.ext (funext fun _ ↦ by simp))
    (RingHom.ext fun _ ↦ HahnSeries.ext (funext fun _ ↦ by simp))

/-- The coefficient of index `n` of `laurentSeriesCongr e f` is `e` applied to that of `f`. -/
@[simp]
theorem coeff_laurentSeriesCongr (e : k ≃+* k') (f : LaurentSeries k) (n : ℤ) :
    (laurentSeriesCongr e f).coeff n = e (f.coeff n) :=
  HahnSeries.coeff_mapRingHom e.toRingHom f n

/-- The inverse of `laurentSeriesCongr e` is `laurentSeriesCongr e.symm`. -/
theorem laurentSeriesCongr_symm (e : k ≃+* k') :
    (laurentSeriesCongr e).symm = laurentSeriesCongr e.symm :=
  RingEquiv.ext fun _ ↦ rfl

/-- As a ring homomorphism, `laurentSeriesCongr e` is `HahnSeries.mapRingHom e.toRingHom`. -/
theorem toRingHom_laurentSeriesCongr (e : k ≃+* k') :
    (laurentSeriesCongr e : LaurentSeries k →+* LaurentSeries k') =
      HahnSeries.mapRingHom e.toRingHom :=
  RingHom.ext fun _ ↦ rfl

/-- `laurentSeriesCongr e` maps a power series to the power series with the coefficients mapped by
`e`. -/
theorem laurentSeriesCongr_ofPowerSeries (e : k ≃+* k') (g : PowerSeries k) :
    laurentSeriesCongr e (g : LaurentSeries k) =
      (PowerSeries.map e.toRingHom g : LaurentSeries k') := by
  ext n
  simp only [coeff_laurentSeriesCongr, PowerSeries.coeff_coe, PowerSeries.coeff_map]
  split_ifs <;> simp

end LaurentSeries

end LocalFieldReconstruction
