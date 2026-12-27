module

public import Mathlib
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.RepresentationTheory.PGroupInvariants
public import LocalFieldReconstruction.WordSeries.Eval

/-!
# Evaluation of word series in the completed group algebra of a pro-`p` group

Let `p` be a prime and `Γ` a compact group. This file describes the topology of the completed group
algebra `completedGroupAlgebra ℤ_[p] Γ` through its levels and, for a pro-`p` group `Γ` and a family
`τ` of elements of `Γ` tending to `1`, evaluates word series over `ℤ_[p]` in it at the elements
`of ℤ_[p] Γ (τ x) - 1`. This substitution of the `of ℤ_[p] Γ (τ x) - 1` for the letters `X x` is a
step of the proof of ([Abrashkin 2010, Prop. 1.2][Abrashkin2010]) followed in this project, not of
the paper's own proof.

* The level `completedGroupAlgebra.levelKer U M`, for an open normal subgroup `U` of `Γ` and
  `M : ℕ`, is the kernel of the reduction of `completedGroupAlgebra ℤ_[p] Γ` to the group algebra
  `MonoidAlgebra (ZMod (p ^ M)) (Γ ⧸ U.toSubgroup)`. The levels are open and closed two-sided
  ideals, and they form a basis of the neighbourhoods of `0`.
* In the group algebra of a finite `p`-group over a field of characteristic `p`, the products of
  sufficiently many elements `MonoidAlgebra.single q 1 - 1` vanish: the augmentation ideal is
  nilpotent. Over `ℤ_[p]`, the products of `n * M` such elements are then divisible by `p ^ M`.
* For a pro-`p` group `Γ` and a family `τ` tending to `1`, it follows that all but finitely many of
  the `of ℤ_[p] Γ (τ x) - 1` lie in a given level, and that so do all products of sufficiently many
  of them, uniformly in the letters. This is the condition `TauCeti.WordSeries.HasEval` under which
  word series can be evaluated, and `magnusSubst` is the evaluation.

## Main definitions

* `LocalFieldReconstruction.completedGroupAlgebra.levelKer U M`: the level `(U, M)` of
  `completedGroupAlgebra ℤ_[p] Γ`, a two-sided ideal.
* `LocalFieldReconstruction.magnusSubst hΓ hτ`: the homomorphism of `ℤ_[p]`-algebras from word
  series to `completedGroupAlgebra ℤ_[p] Γ` sending `X x` to `of ℤ_[p] Γ (τ x) - 1`.

## Main statements

* `LocalFieldReconstruction.MonoidAlgebra.prod_single_sub_one_eq_zero_of_isPGroup`: the augmentation
  ideal of the group algebra of a finite `p`-group in characteristic `p` is nilpotent.
* `LocalFieldReconstruction.MonoidAlgebra.pow_dvd_prod_single_sub_one_of_isPGroup`,
  `LocalFieldReconstruction.MonoidAlgebra.prod_single_sub_one_mem_ker_of_isPGroup`: over `ℤ_[p]`,
  the products of `n * M` elements `MonoidAlgebra.single q 1 - 1` are divisible by `p ^ M`, and so
  vanish modulo `p ^ M`.
* `LocalFieldReconstruction.completedGroupAlgebra.hasBasis_nhds_zero_levelKer`: the levels form a
  basis of the neighbourhoods of `0`; hence `completedGroupAlgebra.isLinearTopology` and
  `completedGroupAlgebra.isLinearTopology_mulOpposite`.
* `LocalFieldReconstruction.hasEval_of_sub_one`: the elements `of ℤ_[p] Γ (τ x) - 1` can be
  substituted for the letters.
* `LocalFieldReconstruction.magnusSubst_X`, `LocalFieldReconstruction.magnusSubst_one_add_X`,
  `LocalFieldReconstruction.magnusSubst_one_add_X_inv`,
  `LocalFieldReconstruction.continuous_magnusSubst`, `LocalFieldReconstruction.magnusSubst_unique`:
  the evaluation sends `X x` to `of ℤ_[p] Γ (τ x) - 1` and the unit `1 + X x` and its inverse to
  `of ℤ_[p] Γ (τ x)` and `of ℤ_[p] Γ (τ x)⁻¹`, it is continuous, and it is the only continuous
  homomorphism of `ℤ_[p]`-algebras sending `X x` to `of ℤ_[p] Γ (τ x) - 1`.

## Implementation notes

* The evaluation needs a bound on the length of the products that is uniform in the letters, since
  there may be infinitely many of them and `completedGroupAlgebra ℤ_[p] Γ` is not commutative: the
  topological nilpotence of each `of ℤ_[p] Γ (τ x) - 1` would not be enough. At a level `(U, M)` the
  bound comes from the finite `p`-group `Γ ⧸ U.toSubgroup`, through the nilpotence of the
  augmentation ideal of its group algebra.
* The nilpotence is proved by the socle filtration. Let `S n` be the subspace of the elements killed
  by all products of `n` elements `MonoidAlgebra.single q 1 - 1`. It is stable under left
  multiplication by the group, and the chain of the `S n` stabilizes, the group algebra being finite
  dimensional (`monotone_stabilizes_iff_noetherian`). It can only stabilize at the whole algebra: on
  the quotient by a proper `S n`, Tau Ceti's
  `Representation.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one` gives a nonzero fixed vector,
  which lifts to an element of `S (n + 1)` outside `S n`. The bound is not made explicit.
* Over `ℤ_[p]`, a product of `n` factors vanishes modulo `p`, hence is `p` times an element of the
  group algebra, and `p` is central, so that a product of `n * M` factors is `p ^ M` times an
  element: it vanishes in the levels with exponent `M`.
* That the levels form a basis of the neighbourhoods of `0` is proved by compactness: the levels are
  closed, any two of them contain a third, and their intersection is `{0}`, so that one of them lies
  in a given open neighbourhood of `0` (`IsCompact.elim_directed_family_closed`). The compactness of
  `completedGroupAlgebra ℤ_[p] Γ` is Tau Ceti's, from the finiteness of the quotients of the compact
  group `Γ` by its open normal subgroups.
* Instance search already finds `IsLinearTopology` on both sides and `CompleteSpace` for
  `completedGroupAlgebra ℤ_[p] Γ`, through Tau Ceti's instances for compact totally disconnected
  rings and Mathlib's `complete_of_compact`, so this file declares no instance. The theorems
  `completedGroupAlgebra.isLinearTopology` and `completedGroupAlgebra.isLinearTopology_mulOpposite`
  give the linear topologies from the levels, for use with `haveI`.
* The declarations about the levels live in the namespace
  `LocalFieldReconstruction.completedGroupAlgebra`, after Tau Ceti's
  `TauCeti.completedGroupAlgebra`, whose ring they describe. The pro-`p` hypothesis is Tau Ceti's
  `TauCeti.IsProP`, read through `TauCeti.isProP_iff`.
* The evaluation at the elements `of ℤ_[p] Γ (τ x) - 1` belongs to the proof of
  [Abrashkin 2010, Prop. 1.2][Abrashkin2010] followed in this project, which identifies
  `completedGroupAlgebra ℤ_[p] Γ` with word series without the freeness of `Γ` that the paper's
  proof uses.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

namespace LocalFieldReconstruction

open Filter Topology
open TauCeti (WordSeries completedGroupAlgebra IsProP)
open TauCeti.completedGroupAlgebra (proj of)
open TauCeti.WordSeries (X constantCoeff unitOfConstantCoeffEqOne)
open scoped TauCeti.WordSeries.WithPiTopology

/-! ## The augmentation ideal of the group algebra of a finite `p`-group -/

section PGroup

variable {p : ℕ} [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q]

/-- In the group algebra of a finite `p`-group `Q` over a field of characteristic `p`, a proper
subspace `W` stable under left multiplication by `Q` contains the images under all the
`MonoidAlgebra.single g 1 - 1` of some element outside it: a nonzero vector of the quotient by `W`
fixed by `Q`, lifted. -/
private theorem exists_notMem_forall_single_sub_one_mul_mem {k : Type*} [Field k] [CharP k p]
    (hQ : IsPGroup p Q) (W : Submodule k (MonoidAlgebra k Q))
    (hW : ∀ g : Q, ∀ x ∈ W, MonoidAlgebra.single g 1 * x ∈ W) (hne : W ≠ ⊤) :
    ∃ x ∉ W, ∀ g : Q, (MonoidAlgebra.single g 1 - 1) * x ∈ W := by
  have : Nontrivial (MonoidAlgebra k Q ⧸ W) := Submodule.Quotient.nontrivial_iff.2 hne
  let ρ : Representation k Q (MonoidAlgebra k Q ⧸ W) :=
    { toFun g := W.mapQ W (LinearMap.mulLeft k (MonoidAlgebra.single g 1)) fun x hx ↦ hW g x hx
      map_one' := by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_)
        simp [← MonoidAlgebra.one_def]
      map_mul' g h := by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_)
        change Submodule.Quotient.mk (MonoidAlgebra.single (g * h) 1 * x) =
          Submodule.Quotient.mk (MonoidAlgebra.single g (1 : k) * (MonoidAlgebra.single h 1 * x))
        rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_one] }
  obtain ⟨v, hv0, hv⟩ := ρ.exists_ne_zero_apply_eq_self_of_forall_pow_eq_one p fun g ↦ by
    obtain ⟨n, hn⟩ := hQ g
    exact ⟨n, by rw [← map_pow, hn, map_one]⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W v
  refine ⟨x, fun hx ↦ hv0 ((Submodule.Quotient.mk_eq_zero W).2 hx), fun g ↦ ?_⟩
  have h := hv g
  change Submodule.Quotient.mk (MonoidAlgebra.single g 1 * x) = Submodule.Quotient.mk x at h
  rw [sub_mul, one_mul]
  exact (Submodule.Quotient.eq W).1 h

/-- In the group algebra of a finite `p`-group `Q` over a field `k` of characteristic `p`, the
augmentation ideal is nilpotent: there is `n` such that every product of at least `n` elements
`MonoidAlgebra.single q 1 - 1` vanishes. -/
theorem MonoidAlgebra.prod_single_sub_one_eq_zero_of_isPGroup {k : Type*} [Field k] [CharP k p]
    (hQ : IsPGroup p Q) :
    ∃ n, ∀ l : List Q, n ≤ l.length →
      (l.map fun q ↦ MonoidAlgebra.single q (1 : k) - 1).prod = 0 := by
  set e : Q → MonoidAlgebra k Q := fun q ↦ MonoidAlgebra.single q 1 - 1 with he
  -- `S n`: the elements killed by every product of `n` of the `e q`
  let S : ℕ → Submodule k (MonoidAlgebra k Q) := fun n ↦
    ⨅ (l : List Q) (_ : l.length = n), LinearMap.ker (LinearMap.mulLeft k (l.map e).prod)
  have hS : ∀ n x, x ∈ S n ↔ ∀ l : List Q, l.length = n → (l.map e).prod * x = 0 := by
    intro n x
    simp [S]
  have hmono : Monotone S := monotone_nat_of_le_succ fun n x hx ↦ (hS _ x).2 fun l hl ↦ by
    obtain ⟨q, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    rw [List.map_cons, List.prod_cons, mul_assoc, (hS n x).1 hx l (by simpa using hl), mul_zero]
  -- conjugating a product of `e q` by a group element permutes its factors
  have hconj : ∀ (g : Q) (l : List Q), (l.map e).prod * MonoidAlgebra.single g 1 =
      MonoidAlgebra.single g 1 * ((l.map fun q ↦ g⁻¹ * q * g).map e).prod := by
    intro g l
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, ih, List.map_cons, List.map_cons,
        List.prod_cons, ← mul_assoc, ← mul_assoc]
      congr 1
      simp [he, sub_mul, mul_sub, MonoidAlgebra.single_mul_single, mul_assoc]
  have hstab : ∀ n (g : Q), ∀ x ∈ S n, MonoidAlgebra.single g 1 * x ∈ S n := by
    intro n g x hx
    refine (hS n _).2 fun l hl ↦ ?_
    rw [← mul_assoc, hconj, mul_assoc, (hS n x).1 hx _ (by simpa using hl), mul_zero]
  have hsucc : ∀ n x, (∀ g, e g * x ∈ S n) → x ∈ S (n + 1) := by
    intro n x hx
    refine (hS _ x).2 fun l hl ↦ ?_
    obtain ⟨l, q, rfl⟩ := (List.eq_nil_or_concat l).resolve_left (by rintro rfl; simp at hl)
    rw [List.concat_eq_append] at hl ⊢
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
    exact (hS n _).1 (hx q) l (by simpa using hl)
  -- the chain `S` stabilizes, and it can only stabilize at `⊤`
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨S, hmono⟩
  have htop : S n = ⊤ := by
    by_contra hne
    obtain ⟨x, hxS, hx⟩ := exists_notMem_forall_single_sub_one_mul_mem hQ (S n) (hstab n) hne
    have h : S n = S (n + 1) := hn (n + 1) n.le_succ
    exact hxS (h ▸ hsucc n x hx)
  refine ⟨n, fun l hl ↦ ?_⟩
  have h1 : (1 : MonoidAlgebra k Q) ∈ S l.length := hmono hl (htop ▸ Submodule.mem_top)
  simpa using (hS _ 1).1 h1 l rfl

/-- In the group algebra of a finite `p`-group `Q` over the `p`-adic integers, there is `n` such
that every product of at least `n * M` elements `MonoidAlgebra.single q 1 - 1` is divisible by
`p ^ M`: a product of `n` of them vanishes modulo `p`, by
`LocalFieldReconstruction.MonoidAlgebra.prod_single_sub_one_eq_zero_of_isPGroup`. -/
theorem MonoidAlgebra.pow_dvd_prod_single_sub_one_of_isPGroup (hQ : IsPGroup p Q) :
    ∃ n, ∀ (M : ℕ) (l : List Q), n * M ≤ l.length →
      (p : MonoidAlgebra ℤ_[p] Q) ^ M ∣
        (l.map fun q ↦ MonoidAlgebra.single q (1 : ℤ_[p]) - 1).prod := by
  obtain ⟨n, hn⟩ := MonoidAlgebra.prod_single_sub_one_eq_zero_of_isPGroup (k := ZMod p) hQ
  have hblock : ∀ l : List Q, n ≤ l.length →
      (p : MonoidAlgebra ℤ_[p] Q) ∣
        (l.map fun q ↦ MonoidAlgebra.single q (1 : ℤ_[p]) - 1).prod := by
    intro l hl
    set x := (l.map fun q ↦ MonoidAlgebra.single q (1 : ℤ_[p]) - 1).prod with hx
    have h0 : MonoidAlgebra.mapRingHom Q PadicInt.toZMod x = 0 := by
      rw [hx, map_list_prod, List.map_map, ← hn l hl]
      congr 1
      refine List.map_congr_left fun q _ ↦ ?_
      simp
    have hdvd : ∀ g, (p : ℤ_[p]) ∣ x.coeff g := fun g ↦ by
      have h := congrArg (fun y ↦ y.coeff g) h0
      simp only [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_zero,
        FunLike.coe_zero, Pi.zero_apply] at h
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
      exact h
    choose c hc using hdvd
    refine ⟨.ofCoeff (Finsupp.equivFunOnFinite.symm c), ?_⟩
    ext g
    simp [MonoidAlgebra.coeff_natCast_mul, hc g]
  refine ⟨n, fun M ↦ ?_⟩
  induction M with
  | zero => intro l _; simp
  | succ M ih =>
    intro l hl
    rw [Nat.mul_succ] at hl
    rw [← List.take_append_drop n l, List.map_append, List.prod_append, pow_succ']
    obtain ⟨u, hu⟩ := hblock (l.take n) (by rw [List.length_take]; omega)
    obtain ⟨v, hv⟩ := ih (l.drop n) (by rw [List.length_drop]; omega)
    refine ⟨u * v, ?_⟩
    rw [hu, hv, mul_assoc, ← mul_assoc u, ← ((Nat.cast_commute p u).pow_left M).eq]
    simp only [mul_assoc]

omit [Finite Q] in
/-- An element of the group algebra over the `p`-adic integers that is divisible by `p ^ M` vanishes
modulo `p ^ M`. -/
theorem MonoidAlgebra.mapRingHom_toZModPow_pow_mul (M : ℕ) (y : MonoidAlgebra ℤ_[p] Q) :
    MonoidAlgebra.mapRingHom Q (PadicInt.toZModPow M) ((p : MonoidAlgebra ℤ_[p] Q) ^ M * y) =
      0 := by
  rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, MonoidAlgebra.natCast_def, ZMod.natCast_self,
    MonoidAlgebra.single_zero, zero_mul]

/-- In the group algebra of a finite `p`-group `Q` over the `p`-adic integers, there is `n` such
that every product of at least `n * M` elements `MonoidAlgebra.single q 1 - 1` vanishes modulo
`p ^ M`. -/
theorem MonoidAlgebra.prod_single_sub_one_mem_ker_of_isPGroup (hQ : IsPGroup p Q) :
    ∃ n, ∀ (M : ℕ) (l : List Q), n * M ≤ l.length →
      (l.map fun q ↦ MonoidAlgebra.single q (1 : ℤ_[p]) - 1).prod ∈
        RingHom.ker (MonoidAlgebra.mapRingHom Q (PadicInt.toZModPow M)) := by
  obtain ⟨n, hn⟩ := MonoidAlgebra.pow_dvd_prod_single_sub_one_of_isPGroup hQ
  refine ⟨n, fun M l hl ↦ ?_⟩
  obtain ⟨c, hc⟩ := hn M l hl
  rw [RingHom.mem_ker, hc, MonoidAlgebra.mapRingHom_toZModPow_pow_mul]

end PGroup

/-! ## The levels of the completed group algebra -/

namespace completedGroupAlgebra

section Level

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- The level `(U, M)` of `completedGroupAlgebra ℤ_[p] Γ`: the kernel of its reduction to the group
algebra `MonoidAlgebra (ZMod (p ^ M)) (Γ ⧸ U.toSubgroup)`, the projection
`TauCeti.completedGroupAlgebra.proj ℤ_[p] Γ U` followed by the reduction of the coefficients modulo
`p ^ M`. -/
noncomputable def levelKer (U : OpenNormalSubgroup Γ) (M : ℕ) :
    TwoSidedIdeal (completedGroupAlgebra ℤ_[p] Γ) :=
  TwoSidedIdeal.ker ((MonoidAlgebra.mapRingHom (Γ ⧸ U.toSubgroup) (PadicInt.toZModPow M)).comp
    (proj ℤ_[p] Γ U).toRingHom)

/-- An element lies in `levelKer U M` if and only if its projection to the level `U` vanishes modulo
`p ^ M`. -/
theorem mem_levelKer {U : OpenNormalSubgroup Γ} {M : ℕ} {x : completedGroupAlgebra ℤ_[p] Γ} :
    x ∈ levelKer U M ↔
      MonoidAlgebra.mapRingHom _ (PadicInt.toZModPow M) (proj ℤ_[p] Γ U x) = 0 :=
  TwoSidedIdeal.mem_ker _

/-- An element lies in `levelKer U M` if and only if all the coefficients of its projection to the
level `U` are divisible by `p ^ M`. -/
theorem mem_levelKer_iff {U : OpenNormalSubgroup Γ} {M : ℕ} {x : completedGroupAlgebra ℤ_[p] Γ} :
    x ∈ levelKer U M ↔ ∀ g, (p : ℤ_[p]) ^ M ∣ (proj ℤ_[p] Γ U x).coeff g := by
  rw [mem_levelKer, ← MonoidAlgebra.coeff_eq_zero, Finsupp.ext_iff]
  refine forall_congr' fun g ↦ ?_
  rw [MonoidAlgebra.coeff_mapRingHom, FunLike.coe_zero, Pi.zero_apply, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- The levels decrease as the subgroup shrinks and as the exponent grows. -/
theorem levelKer_anti {U V : OpenNormalSubgroup Γ} {M N : ℕ} (hUV : U ≤ V) (hMN : M ≤ N) :
    levelKer (p := p) U N ≤ levelKer V M := by
  intro x hx
  rw [mem_levelKer] at hx ⊢
  rw [← TauCeti.completedGroupAlgebra.mapDomain_mapOfLE_proj hUV,
    ← PadicInt.zmod_cast_comp_toZModPow M N hMN, MonoidAlgebra.mapRingHom_comp, RingHom.comp_apply,
    ← MonoidAlgebra.mapDomainRingHom_apply,
    ← RingHom.comp_apply (MonoidAlgebra.mapRingHom _ (PadicInt.toZModPow N)),
    MonoidAlgebra.mapRingHom_comp_mapDomainRingHom, RingHom.comp_apply, hx, map_zero, map_zero]

/-- The level `levelKer U M`, as a set: the elements whose projection to the level `U` has all its
coefficients in the ideal generated by `p ^ M`. -/
theorem coe_levelKer (U : OpenNormalSubgroup Γ) (M : ℕ) :
    (levelKer (p := p) U M : Set (completedGroupAlgebra ℤ_[p] Γ)) =
      ⋂ g : Γ ⧸ U.toSubgroup, (fun x ↦ (proj ℤ_[p] Γ U x).coeff g) ⁻¹'
        (Ideal.span {(p : ℤ_[p]) ^ M} : Set ℤ_[p]) := by
  ext x
  simp only [SetLike.mem_coe, mem_levelKer_iff, Set.mem_iInter, Set.mem_preimage,
    Ideal.mem_span_singleton]

/-- The levels are closed. -/
theorem isClosed_levelKer (U : OpenNormalSubgroup Γ) (M : ℕ) :
    IsClosed (levelKer (p := p) U M : Set (completedGroupAlgebra ℤ_[p] Γ)) := by
  have h := (Ideal.span {(p : ℤ_[p]) ^ M}).toAddSubgroup.isClosed_of_isOpen
    ((Ideal.span {(p : ℤ_[p]) ^ M}).toAddSubgroup.isOpen_of_mem_nhds
      ((TauCeti.WordSeries.WithPiTopology.padicInt_hasBasis_nhds_zero p).mem_of_mem (i := M)
        trivial))
  rw [coe_levelKer]
  exact isClosed_iInter fun g ↦ h.preimage
    (TauCeti.completedGroupAlgebra.continuous_coeff_proj _ _ U g)

end Level

section Topology

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ]

/-- The levels are open. -/
theorem isOpen_levelKer (U : OpenNormalSubgroup Γ) (M : ℕ) :
    IsOpen (levelKer (p := p) U M : Set (completedGroupAlgebra ℤ_[p] Γ)) := by
  have h := (Ideal.span {(p : ℤ_[p]) ^ M}).toAddSubgroup.isOpen_of_mem_nhds
    ((TauCeti.WordSeries.WithPiTopology.padicInt_hasBasis_nhds_zero p).mem_of_mem (i := M) trivial)
  rw [coe_levelKer]
  exact isOpen_iInter_of_finite fun g ↦ h.preimage
    (TauCeti.completedGroupAlgebra.continuous_coeff_proj _ _ U g)

/-- The levels form a basis of the neighbourhoods of `0` in `completedGroupAlgebra ℤ_[p] Γ`. -/
theorem hasBasis_nhds_zero_levelKer :
    (𝓝 (0 : completedGroupAlgebra ℤ_[p] Γ)).HasBasis (fun _ : OpenNormalSubgroup Γ × ℕ ↦ True)
      fun UM ↦ (levelKer (p := p) UM.1 UM.2 : Set (completedGroupAlgebra ℤ_[p] Γ)) := by
  refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨UM, _, hUM⟩ ↦
    mem_of_superset ((isOpen_levelKer UM.1 UM.2).mem_nhds (zero_mem _)) hUM⟩⟩
  -- the levels are closed, directed, with intersection `{0}`, in a compact space
  have hinter : ⋂ UM : OpenNormalSubgroup Γ × ℕ,
      (levelKer (p := p) UM.1 UM.2 : Set (completedGroupAlgebra ℤ_[p] Γ)) = {0} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨Set.mem_iInter.2 fun UM ↦ zero_mem _,
      fun x hx ↦ ?_⟩
    refine TauCeti.completedGroupAlgebra.ext fun U ↦ ?_
    rw [map_zero]
    refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
    have h : (proj ℤ_[p] Γ U x).coeff g ∈
        ⋂ (M : ℕ) (_ : True), (Ideal.span {(p : ℤ_[p]) ^ M} : Set ℤ_[p]) := by
      simp only [Set.mem_iInter]
      exact fun M _ ↦ Ideal.mem_span_singleton.2
        (mem_levelKer_iff.1 (Set.mem_iInter.1 hx (U, M)) g)
    rw [biInter_basis_nhds (TauCeti.WordSeries.WithPiTopology.padicInt_hasBasis_nhds_zero p)]
      at h
    rw [MonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
    exact h
  have : Nonempty (OpenNormalSubgroup Γ × ℕ) := ⟨(⟨⊤, by simp⟩, 0)⟩
  have hdisj : Disjoint (interior t)ᶜ
      (⋂ UM : OpenNormalSubgroup Γ × ℕ,
        (levelKer (p := p) UM.1 UM.2 : Set (completedGroupAlgebra ℤ_[p] Γ))) := by
    rw [hinter, Set.disjoint_singleton_right, Set.notMem_compl_iff]
    exact mem_interior_iff_mem_nhds.2 ht
  have hdir : Directed (· ⊇ ·)
      fun UM : OpenNormalSubgroup Γ × ℕ ↦
        (levelKer (p := p) UM.1 UM.2 : Set (completedGroupAlgebra ℤ_[p] Γ)) :=
    fun UM VN ↦ ⟨(UM.1 ⊓ VN.1, max UM.2 VN.2),
      SetLike.coe_subset_coe.2 (levelKer_anti inf_le_left (le_max_left _ _)),
      SetLike.coe_subset_coe.2 (levelKer_anti inf_le_right (le_max_right _ _))⟩
  obtain ⟨UM, hUM⟩ :=
    (isOpen_interior (s := t)).isClosed_compl.isCompact.elim_directed_family_closed
    (fun UM : OpenNormalSubgroup Γ × ℕ ↦
      (levelKer (p := p) UM.1 UM.2 : Set (completedGroupAlgebra ℤ_[p] Γ)))
    (fun UM ↦ isClosed_levelKer UM.1 UM.2) hdisj hdir
  exact ⟨UM, trivial, fun x hx ↦ interior_subset (by_contra fun h ↦ Set.disjoint_left.1 hUM h hx)⟩

/-- The completed group algebra `completedGroupAlgebra ℤ_[p] Γ` of a compact group has a basis of
neighbourhoods of `0` made of left ideals, the levels. -/
theorem isLinearTopology :
    IsLinearTopology (completedGroupAlgebra ℤ_[p] Γ) (completedGroupAlgebra ℤ_[p] Γ) :=
  .mk_of_hasBasis' _ hasBasis_nhds_zero_levelKer fun I r x hx ↦ I.mul_mem_left r x hx

/-- The completed group algebra `completedGroupAlgebra ℤ_[p] Γ` of a compact group has a basis of
neighbourhoods of `0` made of right ideals, the levels. -/
theorem isLinearTopology_mulOpposite :
    IsLinearTopology (completedGroupAlgebra ℤ_[p] Γ)ᵐᵒᵖ (completedGroupAlgebra ℤ_[p] Γ) :=
  .mk_of_hasBasis' _ hasBasis_nhds_zero_levelKer fun I r x hx ↦ I.mul_mem_right x r.unop hx

end Topology

end completedGroupAlgebra

/-! ## Evaluation at the elements `of ℤ_[p] Γ (τ x) - 1` -/

section Eval

variable {p : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] {ι : Type*}

/-- For a pro-`p` group `Γ` and a family `τ` of elements of `Γ` tending to `1` along the cofinite
filter, the elements `of ℤ_[p] Γ (τ x) - 1` of `completedGroupAlgebra ℤ_[p] Γ` can be substituted
for the letters of word series: at each level, all but finitely many of them lie in the level, and
so do all products of sufficiently many of them. -/
theorem hasEval_of_sub_one (hΓ : IsProP p Γ) {τ : ι → Γ} (hτ : Tendsto τ cofinite (𝓝 1)) :
    TauCeti.WordSeries.HasEval fun x ↦ of ℤ_[p] Γ (τ x) - 1 := by
  refine TauCeti.WordSeries.HasEval.of_hasBasis completedGroupAlgebra.hasBasis_nhds_zero_levelKer
    (fun UM _ ↦ ?_) fun UM _ ↦ ?_
  · refine (eventually_cofinite.1 (hτ.eventually_mem
      (UM.1.toOpenSubgroup.isOpen.mem_nhds UM.1.one_mem))).subset fun x hx hU ↦ hx ?_
    rw [completedGroupAlgebra.mem_levelKer, map_sub, map_one,
      TauCeti.completedGroupAlgebra.proj_of, (QuotientGroup.eq_one_iff (τ x)).2 hU,
      ← MonoidAlgebra.one_def, sub_self, map_zero]
  · obtain ⟨n, hn⟩ :=
      MonoidAlgebra.pow_dvd_prod_single_sub_one_of_isPGroup (TauCeti.isProP_iff.1 hΓ UM.1)
    refine ⟨n * UM.2, fun w hw ↦ ?_⟩
    obtain ⟨c, hc⟩ := hn UM.2 (w.toList.map fun x ↦ (τ x : Γ ⧸ UM.1.toSubgroup)) (by simpa using hw)
    have h : proj ℤ_[p] Γ UM.1 (FreeMonoid.lift (fun x ↦ of ℤ_[p] Γ (τ x) - 1) w) =
        (p : MonoidAlgebra ℤ_[p] (Γ ⧸ UM.1.toSubgroup)) ^ UM.2 * c := by
      rw [← hc, FreeMonoid.lift_apply, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun x _ ↦ by simp)
    rw [completedGroupAlgebra.mem_levelKer, h, MonoidAlgebra.mapRingHom_toZModPow_pow_mul]

/-- The evaluation of word series over `ℤ_[p]` in the completed group algebra
`completedGroupAlgebra ℤ_[p] Γ` of a pro-`p` group `Γ` at the elements `of ℤ_[p] Γ (τ x) - 1`, for a
family `τ` tending to `1`: the homomorphism of `ℤ_[p]`-algebras sending the letter `X x` to
`of ℤ_[p] Γ (τ x) - 1`. It is a step of the proof of ([Abrashkin 2010, Prop. 1.2][Abrashkin2010])
followed in this project. -/
noncomputable def magnusSubst (hΓ : IsProP p Γ) {τ : ι → Γ} (hτ : Tendsto τ cofinite (𝓝 1)) :
    WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ :=
  TauCeti.WordSeries.aeval (hasEval_of_sub_one hΓ hτ)

variable (hΓ : IsProP p Γ) {τ : ι → Γ} (hτ : Tendsto τ cofinite (𝓝 1))

/-- The evaluation `magnusSubst hΓ hτ` sends the letter `X x` to `of ℤ_[p] Γ (τ x) - 1`. -/
@[simp] theorem magnusSubst_X (x : ι) :
    magnusSubst hΓ hτ (X x) = of ℤ_[p] Γ (τ x) - 1 :=
  TauCeti.WordSeries.aeval_X _ x

/-- The evaluation `magnusSubst hΓ hτ` sends `1 + X x` to the group element `of ℤ_[p] Γ (τ x)`. -/
theorem magnusSubst_one_add_X (x : ι) :
    magnusSubst hΓ hτ (1 + X x) = of ℤ_[p] Γ (τ x) := by
  rw [map_add, map_one, magnusSubst_X, add_sub_cancel]

/-- The evaluation `magnusSubst hΓ hτ` is continuous for the coefficientwise topology of word
series. -/
theorem continuous_magnusSubst : Continuous (magnusSubst hΓ hτ) :=
  TauCeti.WordSeries.WithPiTopology.continuous_aeval _

/-- The evaluation `magnusSubst hΓ hτ` sends the inverse of the unit `1 + X x` to the group element
`of ℤ_[p] Γ (τ x)⁻¹`. -/
theorem magnusSubst_one_add_X_inv (x : ι) (h : constantCoeff (1 + X x : WordSeries ι ℤ_[p]) = 1) :
    magnusSubst hΓ hτ ↑(unitOfConstantCoeffEqOne (1 + X x) h)⁻¹ = of ℤ_[p] Γ (τ x)⁻¹ := by
  set u := unitOfConstantCoeffEqOne _ h
  have hu : magnusSubst hΓ hτ ↑u = of ℤ_[p] Γ (τ x) := by
    rw [TauCeti.WordSeries.val_unitOfConstantCoeffEqOne, magnusSubst_one_add_X]
  calc magnusSubst hΓ hτ ↑u⁻¹
      = magnusSubst hΓ hτ ↑u⁻¹ * (magnusSubst hΓ hτ ↑u * of ℤ_[p] Γ (τ x)⁻¹) := by
        rw [hu, ← map_mul, mul_inv_cancel, map_one, mul_one]
    _ = of ℤ_[p] Γ (τ x)⁻¹ := by
        rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- The evaluation `magnusSubst hΓ hτ` is the only continuous homomorphism of `ℤ_[p]`-algebras from
word series to `completedGroupAlgebra ℤ_[p] Γ` sending each letter `X x` to
`of ℤ_[p] Γ (τ x) - 1`. -/
theorem magnusSubst_unique {φ : WordSeries ι ℤ_[p] →ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ}
    (hφ : Continuous φ) (hX : ∀ x, φ (X x) = of ℤ_[p] Γ (τ x) - 1) :
    φ = magnusSubst hΓ hτ :=
  TauCeti.WordSeries.WithPiTopology.aeval_unique _ hφ hX

end Eval

end LocalFieldReconstruction
