module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.Lifting.Flat

/-!
# The Witt–Artin–Schreier sequence of the liftings

Let `Ω` be a field of characteristic `p`, not necessarily perfect, and `t` a `p`-basis of a subfield
`L` of `Ω` (`IsPBasis p L t`) such that every element of `L` is `z ^ p - z` for some `z ∈ L`, as for
the maximal `p`-extension of a local field of characteristic `p`. Then the map
`fun x : 𝕎 Ω ↦ WittVector.frobenius x - x` is onto the liftings: every `j ∈ lifting p L t M` is
`WittVector.frobenius i - i` modulo `wittKer p Ω M` for some `i ∈ lifting p L t M`, and every
`j ∈ absLifting p L t` is `WittVector.frobenius i - i` for some `i ∈ absLifting p L t`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). The proof lifts a solution modulo `wittKer p Ω M` to
one modulo `wittKer p Ω (M + 1)`: the liftings' compatibility with truncation moves it to the next
level, the error then lies in `lifting p L t (M + 1)` and in `wittKer p Ω M`, so that by flatness it
is `pPowTeichmuller p (M + 1) u` for some `u ∈ L` modulo `wittKer p Ω (M + 1)`, and
`pPowTeichmuller p (M + 1) z`, for `z ^ p - z = u`, corrects it. The correction lies in
`wittKer p Ω M`, so the solutions of increasing level form a compatible sequence, whose limit in
`absLifting p L t` is an exact solution.

The ring that the paper calls the lifting of `L` modulo `p ^ M`, a subring of the Witt vectors of
length `M` over `Ω`, is `liftingQuot p L t M`: the quotient of `lifting p L t M` by the Witt vectors
in it whose first `M` coordinates vanish. The Frobenius, the inclusion of `L` in a larger subfield,
the passage to a lower level and the ring homomorphisms of the ambient fields act on it through
`liftingQuotMap`. It has characteristic `p ^ M`, and the Witt–Artin–Schreier map
`wittArtinSchreier p L t M`, the Frobenius minus the identity, has the integers as its kernel, a
copy of `ZMod (p ^ M)`, with no hypothesis on `L` or `t`. When `t` is a `p`-basis of `L` and the
Artin–Schreier map is onto `L`, the Witt–Artin–Schreier map is onto as well, so that the integers,
the Witt–Artin–Schreier map and the zero map form an exact sequence, and it stays onto after
tensoring with any abelian group.

## Main definitions

* `LocalFieldReconstruction.liftingQuot p L t M`: the lifting of `L` modulo `p ^ M`, as a ring.
* `LocalFieldReconstruction.liftingQuotMk p L t M`: the quotient map from `lifting p L t M`.
* `LocalFieldReconstruction.liftingQuotMap`: the ring homomorphism induced by a ring homomorphism of
  Witt vectors preserving the liftings and the ideals `wittKer`.
* `LocalFieldReconstruction.liftingQuotFrobenius p L t M`,
  `LocalFieldReconstruction.liftingQuotInclusion`, `LocalFieldReconstruction.liftingQuotLevel`,
  `LocalFieldReconstruction.liftingQuotRingHom`: the Frobenius, the inclusions, the truncations and
  the action of the ring homomorphisms of the ambient fields.
* `LocalFieldReconstruction.wittArtinSchreier p L t M`: the Frobenius minus the identity.
* `LocalFieldReconstruction.zmodEquivKerWittArtinSchreier p L t M`: its kernel is `ZMod (p ^ M)`.

## Main statements

* `LocalFieldReconstruction.exists_frobenius_sub_self_sub_mem_wittKer_succ`: a solution modulo
  `wittKer p Ω M` lifts to a solution modulo `wittKer p Ω (M + 1)`.
* `LocalFieldReconstruction.exists_frobenius_sub_self_sub_mem_wittKer`,
  `LocalFieldReconstruction.exists_frobenius_sub_self_eq`: the map
  `fun x : 𝕎 Ω ↦ WittVector.frobenius x - x` is onto `lifting p L t M` modulo `wittKer p Ω M`, and
  onto `absLifting p L t`.
* `LocalFieldReconstruction.instCharPLiftingQuot`: `liftingQuot p L t M` has characteristic `p ^ M`.
* `LocalFieldReconstruction.wittArtinSchreier_eq_zero_iff`,
  `LocalFieldReconstruction.exact_intCast_wittArtinSchreier`: the kernel of
  `wittArtinSchreier p L t M` consists of the integers.
* `LocalFieldReconstruction.wittArtinSchreier_surjective`,
  `LocalFieldReconstruction.lTensor_wittArtinSchreier_surjective`: it is onto, and stays onto after
  tensoring with an abelian group.

## Notation

* `𝕎 R`: the Witt vectors `WittVector p R`, as a local notation.

## Implementation notes

* The surjectivity of `fun x : 𝕎 Ω ↦ WittVector.frobenius x - x` needs only that `t` is a `p`-basis
  of `L` and that the Artin–Schreier map `fun z : Ω ↦ z ^ p - z` is onto `L`, the hypothesis `hAS`:
  no Galois theory and no field above `L`. For the maximal `p`-extension of a local field of
  characteristic `p`, `hAS` is the closure of that extension under Artin–Schreier roots. This file
  imports nothing Galois-theoretic, so that it can serve files that must not depend on Galois
  descent.
* The step `LocalFieldReconstruction.exists_frobenius_sub_self_sub_mem_wittKer_succ` also says that
  the new solution is congruent to the old one modulo `wittKer p Ω M`. This makes the solutions of
  increasing level a compatible sequence, so the absolute case needs neither the description of the
  kernel of `fun x : 𝕎 Ω ↦ WittVector.frobenius x - x` modulo `wittKer p Ω M` nor a compactness
  argument.
* `liftingQuot p L t M` is the quotient of the subring `lifting p L t M` by its intersection with
  `wittKer p Ω M`, which is the image of `lifting p L t M` in the Witt vectors of length `M`. It is
  not a tensor product, and it is not `lifting p L t M` modulo `p ^ M`, of which it is a quotient,
  in general a proper one, since the ideal generated by `p ^ M` is in general smaller than the
  intersection with `wittKer p Ω M`. It is a `def` with its own `CommRing` instance, rather than an
  `abbrev`: through an `abbrev`, instance search on it unfolds to the quotient of a subring and
  times out comparing the instance paths there. The `Ideal.Quotient` API reaches it through
  `LocalFieldReconstruction.liftingQuotMk`, `LocalFieldReconstruction.liftingQuotMk_eq_iff`,
  `LocalFieldReconstruction.liftingQuotLift` and `LocalFieldReconstruction.liftingQuot.ringHom_ext`.
* Every tensor product here is over `ℤ`, with the `ℤ`-module structure `AddMonoidHom.toIntLinearMap`
  uses. For an abelian group `N` killed by `p ^ M` it is the tensor product over `ZMod (p ^ M)`, as
  `liftingQuot p L t M` has characteristic `p ^ M`; no `Module (ZMod (p ^ M))` instance is declared,
  so as not to create a second scalar action.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open WittVector (teichmuller)
open LocalFieldReconstruction.WittVector

namespace LocalFieldReconstruction

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [CharP Ω p] {L : Subfield Ω} {t : Ω}
  {M : ℕ}

local notation "𝕎" => _root_.WittVector p

/-! ## Surjectivity of the Frobenius minus the identity -/

/-- If `t` is a `p`-basis of `L` and every element of `L` is `z ^ p - z` for some `z ∈ L`, a
solution `i ∈ lifting p L t M` of `WittVector.frobenius i - i = j` modulo `wittKer p Ω M`, for
`j ∈ lifting p L t (M + 1)`, lifts to a solution `i' ∈ lifting p L t (M + 1)` modulo
`wittKer p Ω (M + 1)` congruent to `i` modulo `wittKer p Ω M`. -/
theorem exists_frobenius_sub_self_sub_mem_wittKer_succ (hL : IsPBasis p L t)
    (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y) {i j : 𝕎 Ω} (hj : j ∈ lifting p L t (M + 1))
    (hi : i ∈ lifting p L t M) (h : WittVector.frobenius i - i - j ∈ wittKer p Ω M) :
    ∃ i' ∈ lifting p L t (M + 1), WittVector.frobenius i' - i' - j ∈ wittKer p Ω (M + 1) ∧
      i' - i ∈ wittKer p Ω M := by
  -- step 1: move `i` to the next level
  obtain ⟨i'', hi'', hii''⟩ := (mem_lifting_iff_exists_succ hL).1 hi
  -- step 2: the error lies in `lifting p L t (M + 1)` and in `wittKer p Ω M`
  have he : WittVector.frobenius i'' - i'' - j ∈ lifting p L t (M + 1) :=
    sub_mem (sub_mem (frobenius_mem_lifting hi'') hi'') hj
  have heM : WittVector.frobenius i'' - i'' - j ∈ wittKer p Ω (M + 1 - 1) := by
    have e : WittVector.frobenius i'' - i'' - j = WittVector.frobenius i - i - j -
        (WittVector.frobenius (i - i'') - (i - i'')) := by
      rw [map_sub]
      ring
    rw [e, Nat.add_sub_cancel]
    exact sub_mem h (sub_mem (frobenius_mem_wittKer hii'') hii'')
  -- step 3: by flatness, the error is `pPowTeichmuller p (M + 1) u` for some `u ∈ L`
  obtain ⟨u, ⟨hu, heu⟩, -⟩ :=
    existsUnique_sub_pPowTeichmuller_mem_wittKer hL (Nat.le_add_left 1 M) he heM
  -- step 4: an Artin–Schreier root `z` of `u` gives the correction `pPowTeichmuller p (M + 1) z`
  obtain ⟨z, hz, rfl⟩ := hAS u hu
  have hc : WittVector.frobenius (pPowTeichmuller p (M + 1) z) - pPowTeichmuller p (M + 1) z -
      pPowTeichmuller p (M + 1) (z ^ p - z) ∈ wittKer p Ω (M + 1) := by
    have h₁ := pPowTeichmuller_add_sub_mem_wittKer (p := p) (M + 1) (z ^ p - z) z
    rw [sub_add_cancel] at h₁
    rw [frobenius_pPowTeichmuller]
    convert h₁ using 1
    ring
  have hcM : pPowTeichmuller p (M + 1) z ∈ wittKer p Ω M := by
    rw [pPowTeichmuller, Nat.add_sub_cancel]
    exact Ideal.mul_mem_right _ _ (p_pow_mem_wittKer M)
  refine ⟨i'' - pPowTeichmuller p (M + 1) z, sub_mem hi'' (pPowTeichmuller_mem_lifting hz), ?_, ?_⟩
  · have e : WittVector.frobenius (i'' - pPowTeichmuller p (M + 1) z) -
        (i'' - pPowTeichmuller p (M + 1) z) - j =
        (WittVector.frobenius i'' - i'' - j - pPowTeichmuller p (M + 1) (z ^ p - z)) -
        (WittVector.frobenius (pPowTeichmuller p (M + 1) z) - pPowTeichmuller p (M + 1) z -
          pPowTeichmuller p (M + 1) (z ^ p - z)) := by
      rw [map_sub]
      ring
    rw [e]
    exact sub_mem heu hc
  · have e : i'' - pPowTeichmuller p (M + 1) z - i = -(i - i'') - pPowTeichmuller p (M + 1) z := by
      ring
    rw [e]
    exact sub_mem (neg_mem hii'') hcM

/-- If `t` is a `p`-basis of `L` and every element of `L` is `z ^ p - z` for some `z ∈ L`, then for
every `j ∈ lifting p L t M` there is `i ∈ lifting p L t M` with `WittVector.frobenius i - i = j`
modulo `wittKer p Ω M` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem exists_frobenius_sub_self_sub_mem_wittKer (hL : IsPBasis p L t)
    (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y) {j : 𝕎 Ω} (hj : j ∈ lifting p L t M) :
    ∃ i ∈ lifting p L t M, WittVector.frobenius i - i - j ∈ wittKer p Ω M := by
  induction M with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ M ih =>
    obtain ⟨i, hi, h⟩ := ih (lifting_succ_le hj)
    obtain ⟨i', hi', h', -⟩ := exists_frobenius_sub_self_sub_mem_wittKer_succ hL hAS hj hi h
    exact ⟨i', hi', h'⟩

/-- If `t` is a `p`-basis of `L` and every element of `L` is `z ^ p - z` for some `z ∈ L`, then
every `j ∈ absLifting p L t` is `WittVector.frobenius i - i` for some `i ∈ absLifting p L t`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem exists_frobenius_sub_self_eq (hPB : IsPBasis p L t)
    (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y) {j : 𝕎 Ω} (hj : j ∈ absLifting p L t) :
    ∃ i ∈ absLifting p L t, WittVector.frobenius i - i = j := by
  -- step 1: from a solution modulo `wittKer p Ω (N + 1)` to one modulo `wittKer p Ω (N + 2)`
  have step (N : ℕ) (x : {x : 𝕎 Ω // x ∈ lifting p L t (N + 1) ∧
      WittVector.frobenius x - x - j ∈ wittKer p Ω (N + 1)}) :
      ∃ y : {y : 𝕎 Ω // y ∈ lifting p L t (N + 1 + 1) ∧
        WittVector.frobenius y - y - j ∈ wittKer p Ω (N + 1 + 1)},
        (y : 𝕎 Ω) - x ∈ wittKer p Ω (N + 1) := by
    obtain ⟨y, hy, hyj, hyx⟩ := exists_frobenius_sub_self_sub_mem_wittKer_succ hPB hAS
      (mem_absLifting_iff.1 hj (N + 1)) x.property.1 x.property.2
    exact ⟨⟨y, hy, hyj⟩, hyx⟩
  choose next hnext using step
  obtain ⟨i₀, hi₀, hi₀j⟩ :=
    exists_frobenius_sub_self_sub_mem_wittKer hPB hAS (mem_absLifting_iff.1 hj 0)
  -- step 2: a compatible sequence of solutions
  obtain ⟨x, hx⟩ : ∃ x : (N : ℕ) → {x : 𝕎 Ω // x ∈ lifting p L t (N + 1) ∧
      WittVector.frobenius x - x - j ∈ wittKer p Ω (N + 1)}, ∀ N, x (N + 1) = next N (x N) :=
    ⟨fun N ↦ Nat.rec ⟨i₀, hi₀, hi₀j⟩ next N, fun _ ↦ rfl⟩
  have hxx (N : ℕ) : (x (N + 1) : 𝕎 Ω) - x N ∈ wittKer p Ω (N + 1) := by
    rw [hx]
    exact hnext N (x N)
  obtain ⟨i, hi, hix⟩ := exists_mem_absLifting_forall_sub_mem_wittKer (L := L) (t := t)
    (fun N ↦ (x N : 𝕎 Ω)) (fun N ↦ (x N).property.1) hxx
  -- step 3: its limit is an exact solution
  refine ⟨i, hi, sub_eq_zero.1 ?_⟩
  have hmem : WittVector.frobenius i - i - j ∈ ⨅ N, wittKer p Ω N := by
    refine (Submodule.mem_iInf _).2 fun N ↦ wittKer_succ_le N ?_
    have e : WittVector.frobenius i - i - j =
        WittVector.frobenius (x N : 𝕎 Ω) - (x N : 𝕎 Ω) - j +
          (WittVector.frobenius (i - (x N : 𝕎 Ω)) - (i - (x N : 𝕎 Ω))) := by
      rw [map_sub]
      ring
    rw [e]
    exact add_mem (x N).property.2 (sub_mem (frobenius_mem_wittKer (hix N)) (hix N))
  rwa [iInf_wittKer, Ideal.mem_bot] at hmem

/-! ## The lifting as a ring -/

variable (p) in
/-- The lifting of `L` modulo `p ^ M` with respect to `t`, as a ring: the quotient of
`lifting p L t M` by its elements lying in `wittKer p Ω M`. It is the image of `lifting p L t M` in
the Witt vectors of length `M`, the ring $W_M (\sigma^{M - 1} L)[t]$ of the paper, inside those over
`L` ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
def liftingQuot (L : Subfield Ω) (t : Ω) (M : ℕ) : Type _ :=
  ↥(lifting p L t M) ⧸ (wittKer p Ω M).comap (lifting p L t M).subtype

/-- The ring structure of `liftingQuot p L t M`, that of the quotient. -/
instance instCommRingLiftingQuot : CommRing (liftingQuot p L t M) :=
  inferInstanceAs (CommRing (↥(lifting p L t M) ⧸ (wittKer p Ω M).comap (lifting p L t M).subtype))

variable (p L t M) in
/-- The quotient map from `lifting p L t M` onto `liftingQuot p L t M`. -/
def liftingQuotMk : ↥(lifting p L t M) →+* liftingQuot p L t M :=
  Ideal.Quotient.mk ((wittKer p Ω M).comap (lifting p L t M).subtype)

variable (p L t M) in
/-- The quotient map from `lifting p L t M` onto `liftingQuot p L t M` is onto. -/
theorem liftingQuotMk_surjective : Function.Surjective (liftingQuotMk p L t M) :=
  Ideal.Quotient.mk_surjective

/-- Two ring homomorphisms from `liftingQuot p L t M` agree if they agree on the image of
`lifting p L t M`. -/
@[ext]
theorem liftingQuot.ringHom_ext {S : Type*} [NonAssocSemiring S]
    ⦃f g : liftingQuot p L t M →+* S⦄
    (h : f.comp (liftingQuotMk p L t M) = g.comp (liftingQuotMk p L t M)) : f = g :=
  Ideal.Quotient.ringHom_ext h

/-- Two elements of `lifting p L t M` have the same image in `liftingQuot p L t M` if and only if
they are congruent modulo `wittKer p Ω M`. -/
theorem liftingQuotMk_eq_iff {x y : ↥(lifting p L t M)} :
    liftingQuotMk p L t M x = liftingQuotMk p L t M y ↔ (x : 𝕎 Ω) - y ∈ wittKer p Ω M :=
  Ideal.Quotient.eq

/-- An element of `lifting p L t M` maps to `0` in `liftingQuot p L t M` if and only if it lies in
`wittKer p Ω M`. -/
theorem liftingQuotMk_eq_zero_iff {x : ↥(lifting p L t M)} :
    liftingQuotMk p L t M x = 0 ↔ (x : 𝕎 Ω) ∈ wittKer p Ω M :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The ring homomorphism out of `liftingQuot p L t M` induced by a ring homomorphism out of
`lifting p L t M` that vanishes on the elements lying in `wittKer p Ω M`. -/
def liftingQuotLift {S : Type*} [Semiring S] (f : ↥(lifting p L t M) →+* S)
    (hf : ∀ x : ↥(lifting p L t M), (x : 𝕎 Ω) ∈ wittKer p Ω M → f x = 0) :
    liftingQuot p L t M →+* S :=
  Ideal.Quotient.lift _ f hf

/-- `liftingQuotLift f hf` sends the class of `x` to `f x`. -/
@[simp]
theorem liftingQuotLift_mk {S : Type*} [Semiring S] (f : ↥(lifting p L t M) →+* S)
    (hf : ∀ x : ↥(lifting p L t M), (x : 𝕎 Ω) ∈ wittKer p Ω M → f x = 0)
    (x : ↥(lifting p L t M)) :
    liftingQuotLift f hf (liftingQuotMk p L t M x) = f x :=
  rfl

/-- `liftingQuot p L t M` has characteristic `p ^ M`. For `M = 0` it is the zero ring. -/
instance instCharPLiftingQuot : CharP (liftingQuot p L t M) (p ^ M) := by
  refine ⟨fun n ↦ ?_⟩
  rw [← map_natCast (liftingQuotMk p L t M) n, liftingQuotMk_eq_zero_iff]
  exact natCast_mem_wittKer_iff n

/-! ## Functoriality -/

section Map

variable {Ω' : Type*} [Field Ω'] [CharP Ω' p] {L' : Subfield Ω'} {t' : Ω'} {M' : ℕ}
  {Ω'' : Type*} [Field Ω''] [CharP Ω'' p] {L'' : Subfield Ω''} {t'' : Ω''} {M'' : ℕ}

/-- The ring homomorphism `liftingQuot p L t M →+* liftingQuot p L' t' M'` induced by a ring
homomorphism `f : 𝕎 Ω →+* 𝕎 Ω'` sending `lifting p L t M` into `lifting p L' t' M'` and
`wittKer p Ω M` into `wittKer p Ω' M'`. -/
def liftingQuotMap (f : 𝕎 Ω →+* 𝕎 Ω') (hf : ∀ x ∈ lifting p L t M, f x ∈ lifting p L' t' M')
    (hI : ∀ x ∈ wittKer p Ω M, f x ∈ wittKer p Ω' M') :
    liftingQuot p L t M →+* liftingQuot p L' t' M' :=
  Ideal.quotientMap _ (f.restrict _ _ hf) fun x hx ↦ hI x hx

/-- `liftingQuotMap f hf hI` sends the class of `x` to the class of `f x`. -/
@[simp]
theorem liftingQuotMap_mk (f : 𝕎 Ω →+* 𝕎 Ω')
    (hf : ∀ x ∈ lifting p L t M, f x ∈ lifting p L' t' M')
    (hI : ∀ x ∈ wittKer p Ω M, f x ∈ wittKer p Ω' M') (x : ↥(lifting p L t M)) :
    liftingQuotMap f hf hI (liftingQuotMk p L t M x) =
      liftingQuotMk p L' t' M' ⟨f x, hf x x.property⟩ :=
  rfl

/-- `liftingQuotMap` sends the identity to the identity. -/
theorem liftingQuotMap_id :
    liftingQuotMap (L := L) (t := t) (M := M) (L' := L) (t' := t) (M' := M) (RingHom.id (𝕎 Ω))
      (fun _ hx ↦ hx) (fun _ hx ↦ hx) = RingHom.id (liftingQuot p L t M) :=
  liftingQuot.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- `liftingQuotMap` is compatible with composition. -/
theorem liftingQuotMap_comp (g : 𝕎 Ω' →+* 𝕎 Ω'')
    (hg : ∀ x ∈ lifting p L' t' M', g x ∈ lifting p L'' t'' M'')
    (hJ : ∀ x ∈ wittKer p Ω' M', g x ∈ wittKer p Ω'' M'') (f : 𝕎 Ω →+* 𝕎 Ω')
    (hf : ∀ x ∈ lifting p L t M, f x ∈ lifting p L' t' M')
    (hI : ∀ x ∈ wittKer p Ω M, f x ∈ wittKer p Ω' M') :
    (liftingQuotMap g hg hJ).comp (liftingQuotMap f hf hI) =
      liftingQuotMap (g.comp f) (fun x hx ↦ hg _ (hf x hx)) fun x hx ↦ hJ _ (hI x hx) :=
  liftingQuot.ringHom_ext (RingHom.ext fun _ ↦ rfl)

variable (p L t M) in
/-- The Frobenius of `liftingQuot p L t M`, induced by `WittVector.frobenius`
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
def liftingQuotFrobenius : liftingQuot p L t M →+* liftingQuot p L t M :=
  liftingQuotMap WittVector.frobenius (fun _ hx ↦ frobenius_mem_lifting hx)
    fun _ hx ↦ frobenius_mem_wittKer hx

/-- `liftingQuotFrobenius p L t M` sends the class of `x` to the class of
`WittVector.frobenius x`. -/
@[simp]
theorem liftingQuotFrobenius_mk (x : ↥(lifting p L t M)) :
    liftingQuotFrobenius p L t M (liftingQuotMk p L t M x) =
      liftingQuotMk p L t M ⟨WittVector.frobenius x, frobenius_mem_lifting x.property⟩ :=
  rfl

/-- A ring homomorphism `τ : Ω →+* Ω'` with `L.map τ ≤ L'` and `τ t = t'` sends `lifting p L t M`
into `lifting p L' t' M`. -/
theorem map_mem_lifting_of_map_le {τ : Ω →+* Ω'} (hτL : L.map τ ≤ L') (ht : τ t = t')
    {x : 𝕎 Ω} (hx : x ∈ lifting p L t M) : WittVector.map τ x ∈ lifting p L' t' M := by
  subst ht
  exact lifting_mono hτL (map_lifting_le τ L t M (Subring.mem_map.2 ⟨x, hx, rfl⟩))

/-- The ring homomorphism `liftingQuot p L t M →+* liftingQuot p L' t' M` induced by a ring
homomorphism `τ : Ω →+* Ω'` with `L.map τ ≤ L'` and `τ t = t'`, through `WittVector.map τ`. -/
def liftingQuotRingHom (τ : Ω →+* Ω') (hτL : L.map τ ≤ L') (ht : τ t = t') :
    liftingQuot p L t M →+* liftingQuot p L' t' M :=
  liftingQuotMap (WittVector.map τ) (fun _ hx ↦ map_mem_lifting_of_map_le hτL ht hx)
    fun _ hx ↦ map_mem_wittKer τ hx

/-- `liftingQuotRingHom τ hτL ht` sends the class of `x` to the class of `WittVector.map τ x`. -/
@[simp]
theorem liftingQuotRingHom_mk (τ : Ω →+* Ω') (hτL : L.map τ ≤ L') (ht : τ t = t')
    (x : ↥(lifting p L t M)) :
    liftingQuotRingHom τ hτL ht (liftingQuotMk p L t M x) =
      liftingQuotMk p L' t' M ⟨WittVector.map τ x, map_mem_lifting_of_map_le hτL ht x.property⟩ :=
  rfl

/-- `liftingQuotRingHom` sends the identity to the identity. -/
theorem liftingQuotRingHom_id (hτL : L.map (RingHom.id Ω) ≤ L) (ht : RingHom.id Ω t = t) :
    liftingQuotRingHom (M := M) (RingHom.id Ω) hτL ht = RingHom.id (liftingQuot p L t M) :=
  liftingQuot.ringHom_ext (RingHom.ext fun x ↦ by
    simp only [RingHom.comp_apply, liftingQuotRingHom_mk, WittVector.map_id, RingHom.id_apply])

/-- `liftingQuotRingHom` is compatible with composition. -/
theorem liftingQuotRingHom_comp (τ' : Ω' →+* Ω'') (hτL' : L'.map τ' ≤ L'') (ht' : τ' t' = t'')
    (τ : Ω →+* Ω') (hτL : L.map τ ≤ L') (ht : τ t = t') (hτL'' : L.map (τ'.comp τ) ≤ L'')
    (ht'' : τ'.comp τ t = t'') :
    (liftingQuotRingHom (M := M) τ' hτL' ht').comp (liftingQuotRingHom τ hτL ht) =
      liftingQuotRingHom (τ'.comp τ) hτL'' ht'' :=
  liftingQuot.ringHom_ext (RingHom.ext fun _ ↦ rfl)

/-- `liftingQuotRingHom` commutes with the Frobenius. -/
theorem liftingQuotRingHom_liftingQuotFrobenius (τ : Ω →+* Ω') (hτL : L.map τ ≤ L')
    (ht : τ t = t') (x : liftingQuot p L t M) :
    liftingQuotRingHom τ hτL ht (liftingQuotFrobenius p L t M x) =
      liftingQuotFrobenius p L' t' M (liftingQuotRingHom τ hτL ht x) := by
  obtain ⟨x, rfl⟩ := liftingQuotMk_surjective p L t M x
  simp only [liftingQuotFrobenius_mk, liftingQuotRingHom_mk, map_frobenius_comm]

end Map

section Inclusion

variable {L' : Subfield Ω} {M' : ℕ}

/-- The ring homomorphism `liftingQuot p L t M →+* liftingQuot p L' t M` induced by the inclusion of
`lifting p L t M` into `lifting p L' t M`, for `L ≤ L'`. It is injective. -/
def liftingQuotInclusion (h : L ≤ L') : liftingQuot p L t M →+* liftingQuot p L' t M :=
  liftingQuotMap (RingHom.id _) (fun _ hx ↦ lifting_mono h hx) fun _ hx ↦ hx

/-- `liftingQuotInclusion h` sends the class of `x` to the class of `x`. -/
@[simp]
theorem liftingQuotInclusion_mk (h : L ≤ L') (x : ↥(lifting p L t M)) :
    liftingQuotInclusion h (liftingQuotMk p L t M x) =
      liftingQuotMk p L' t M ⟨x, lifting_mono h x.property⟩ :=
  rfl

/-- `liftingQuotInclusion` is injective: both quotients are taken modulo `wittKer p Ω M`. -/
theorem liftingQuotInclusion_injective (h : L ≤ L') :
    Function.Injective (liftingQuotInclusion (p := p) (t := t) (M := M) h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := liftingQuotMk_surjective p L t M x
  rw [liftingQuotInclusion_mk, liftingQuotMk_eq_zero_iff] at hx
  exact liftingQuotMk_eq_zero_iff.2 hx

/-- `liftingQuotInclusion` commutes with the Frobenius. -/
theorem liftingQuotInclusion_liftingQuotFrobenius (h : L ≤ L') (x : liftingQuot p L t M) :
    liftingQuotInclusion h (liftingQuotFrobenius p L t M x) =
      liftingQuotFrobenius p L' t M (liftingQuotInclusion h x) := by
  obtain ⟨x, rfl⟩ := liftingQuotMk_surjective p L t M x
  rfl

/-- The ring homomorphism `liftingQuot p L t M →+* liftingQuot p L t M'` induced by the inclusion of
`lifting p L t M` into `lifting p L t M'`, for `M' ≤ M`: the truncation to level `M'`. -/
def liftingQuotLevel (h : M' ≤ M) : liftingQuot p L t M →+* liftingQuot p L t M' :=
  liftingQuotMap (RingHom.id _) (fun _ hx ↦ lifting_antitone L t h hx)
    fun _ hx ↦ wittKer_antitone p Ω h hx

/-- `liftingQuotLevel h` sends the class of `x` to the class of `x`. -/
@[simp]
theorem liftingQuotLevel_mk (h : M' ≤ M) (x : ↥(lifting p L t M)) :
    liftingQuotLevel h (liftingQuotMk p L t M x) =
      liftingQuotMk p L t M' ⟨x, lifting_antitone L t h x.property⟩ :=
  rfl

/-- If `t` is a `p`-basis of `L`, the truncation `liftingQuotLevel` is onto. -/
theorem liftingQuotLevel_surjective (hL : IsPBasis p L t) (h : M' ≤ M) :
    Function.Surjective (liftingQuotLevel (p := p) (L := L) (t := t) h) := by
  intro y
  obtain ⟨y, rfl⟩ := liftingQuotMk_surjective p L t M' y
  obtain ⟨x, hx, hyx⟩ := (mem_lifting_iff_exists_sub_mem hL h).1 y.property
  refine ⟨liftingQuotMk p L t M ⟨x, hx⟩, ?_⟩
  rw [liftingQuotLevel_mk, liftingQuotMk_eq_iff]
  have h' := neg_mem hyx
  rwa [neg_sub] at h'

/-- `liftingQuotLevel` commutes with the Frobenius. -/
theorem liftingQuotLevel_liftingQuotFrobenius (h : M' ≤ M) (x : liftingQuot p L t M) :
    liftingQuotLevel h (liftingQuotFrobenius p L t M x) =
      liftingQuotFrobenius p L t M' (liftingQuotLevel h x) := by
  obtain ⟨x, rfl⟩ := liftingQuotMk_surjective p L t M x
  rfl

end Inclusion

/-! ## The Witt–Artin–Schreier map -/

variable (p L t M) in
/-- The Witt–Artin–Schreier map of `liftingQuot p L t M`: the Frobenius minus the identity, as an
additive map. -/
def wittArtinSchreier : liftingQuot p L t M →+ liftingQuot p L t M :=
  (liftingQuotFrobenius p L t M).toAddMonoidHom - AddMonoidHom.id _

/-- `wittArtinSchreier p L t M x` is `liftingQuotFrobenius p L t M x - x`. -/
@[simp]
theorem wittArtinSchreier_apply (x : liftingQuot p L t M) :
    wittArtinSchreier p L t M x = liftingQuotFrobenius p L t M x - x :=
  rfl

/-- The kernel of `wittArtinSchreier p L t M` consists of the integers
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem wittArtinSchreier_eq_zero_iff {x : liftingQuot p L t M} :
    wittArtinSchreier p L t M x = 0 ↔ ∃ n : ℤ, x = n := by
  obtain ⟨x, rfl⟩ := liftingQuotMk_surjective p L t M x
  rw [wittArtinSchreier_apply, liftingQuotFrobenius_mk, ← map_sub, liftingQuotMk_eq_zero_iff]
  change WittVector.frobenius (x : 𝕎 Ω) - x ∈ wittKer p Ω M ↔ _
  refine frobenius_sub_self_mem_wittKer_iff.trans (exists_congr fun n ↦ ?_)
  rw [← map_intCast (liftingQuotMk p L t M) n, liftingQuotMk_eq_iff]
  rfl

/-- The integers, through `Int.castAddHom`, and the Witt–Artin–Schreier map form an exact pair: the
kernel of `wittArtinSchreier p L t M` is the image of the integers. -/
theorem exact_intCast_wittArtinSchreier :
    Function.Exact (Int.castAddHom (liftingQuot p L t M)) (wittArtinSchreier p L t M) := by
  intro x
  rw [wittArtinSchreier_eq_zero_iff, Set.mem_range]
  exact exists_congr fun _ ↦ eq_comm

/-- The image of `ZMod (p ^ M)` in `liftingQuot p L t M` lies in the kernel of the
Witt–Artin–Schreier map. -/
theorem wittArtinSchreier_castHom (a : ZMod (p ^ M)) :
    wittArtinSchreier p L t M (ZMod.castHom (dvd_refl _) (liftingQuot p L t M) a) = 0 := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  exact wittArtinSchreier_eq_zero_iff.2 ⟨n, map_intCast _ n⟩

variable (p L t M) in
/-- The kernel of the Witt–Artin–Schreier map of `liftingQuot p L t M` is a copy of `ZMod (p ^ M)`,
the Witt vectors of length `M` over the prime field ([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
def zmodEquivKerWittArtinSchreier : ZMod (p ^ M) ≃+ (wittArtinSchreier p L t M).ker :=
  AddEquiv.ofBijective ((ZMod.castHom (dvd_refl _) (liftingQuot p L t M)).toAddMonoidHom.codRestrict
      _ fun a ↦ AddMonoidHom.mem_ker.2 (wittArtinSchreier_castHom a)) <| by
    refine ⟨fun a b h ↦ ZMod.castHom_injective (liftingQuot p L t M) (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := wittArtinSchreier_eq_zero_iff.1 (AddMonoidHom.mem_ker.1 hx)
    exact ⟨n, Subtype.ext (map_intCast (ZMod.castHom (dvd_refl _) (liftingQuot p L t M)) n)⟩

/-- `zmodEquivKerWittArtinSchreier p L t M` sends `a` to its image under `ZMod.castHom`. -/
@[simp]
theorem coe_zmodEquivKerWittArtinSchreier_apply (a : ZMod (p ^ M)) :
    (zmodEquivKerWittArtinSchreier p L t M a : liftingQuot p L t M) =
      ZMod.castHom (dvd_refl _) (liftingQuot p L t M) a :=
  rfl

section CommuteRingHom

variable {Ω' : Type*} [Field Ω'] [CharP Ω' p] {L' : Subfield Ω'} {t' : Ω'}

/-- `liftingQuotRingHom` commutes with the Witt–Artin–Schreier map. -/
theorem liftingQuotRingHom_wittArtinSchreier (τ : Ω →+* Ω') (hτL : L.map τ ≤ L')
    (ht : τ t = t') (x : liftingQuot p L t M) :
    liftingQuotRingHom τ hτL ht (wittArtinSchreier p L t M x) =
      wittArtinSchreier p L' t' M (liftingQuotRingHom τ hτL ht x) := by
  rw [wittArtinSchreier_apply, wittArtinSchreier_apply, map_sub,
    liftingQuotRingHom_liftingQuotFrobenius]

end CommuteRingHom

section CommuteInclusion

variable {L' : Subfield Ω} {M' : ℕ}

/-- `liftingQuotInclusion` commutes with the Witt–Artin–Schreier map. -/
theorem liftingQuotInclusion_wittArtinSchreier (h : L ≤ L') (x : liftingQuot p L t M) :
    liftingQuotInclusion h (wittArtinSchreier p L t M x) =
      wittArtinSchreier p L' t M (liftingQuotInclusion h x) := by
  rw [wittArtinSchreier_apply, wittArtinSchreier_apply, map_sub,
    liftingQuotInclusion_liftingQuotFrobenius]

/-- `liftingQuotLevel` commutes with the Witt–Artin–Schreier map. -/
theorem liftingQuotLevel_wittArtinSchreier (h : M' ≤ M) (x : liftingQuot p L t M) :
    liftingQuotLevel h (wittArtinSchreier p L t M x) =
      wittArtinSchreier p L t M' (liftingQuotLevel h x) := by
  rw [wittArtinSchreier_apply, wittArtinSchreier_apply, map_sub,
    liftingQuotLevel_liftingQuotFrobenius]

end CommuteInclusion

/-! ## Surjectivity of the Witt–Artin–Schreier map -/

/-- If `t` is a `p`-basis of `L` and every element of `L` is `z ^ p - z` for some `z ∈ L`, the
Witt–Artin–Schreier map of `liftingQuot p L t M` is onto
([Abrashkin 2010, §1.1, p.4][Abrashkin2010]). -/
theorem wittArtinSchreier_surjective (hL : IsPBasis p L t)
    (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y) :
    Function.Surjective (wittArtinSchreier p L t M) := by
  intro y
  obtain ⟨j, rfl⟩ := liftingQuotMk_surjective p L t M y
  obtain ⟨i, hi, h⟩ := exists_frobenius_sub_self_sub_mem_wittKer hL hAS j.property
  refine ⟨liftingQuotMk p L t M ⟨i, hi⟩, ?_⟩
  rw [wittArtinSchreier_apply, liftingQuotFrobenius_mk, ← map_sub, liftingQuotMk_eq_iff]
  exact h

/-- If `t` is a `p`-basis of `L` and every element of `L` is `z ^ p - z` for some `z ∈ L`, the
Witt–Artin–Schreier map of `liftingQuot p L t M`, tensored over `ℤ` on the left with any abelian
group `N`, is onto. -/
theorem lTensor_wittArtinSchreier_surjective (hL : IsPBasis p L t)
    (hAS : ∀ y ∈ L, ∃ z ∈ L, z ^ p - z = y) (N : Type*) [AddCommGroup N] :
    Function.Surjective ((wittArtinSchreier p L t M).toIntLinearMap.lTensor N) :=
  LinearMap.lTensor_surjective N (wittArtinSchreier_surjective hL hAS)

end LocalFieldReconstruction
