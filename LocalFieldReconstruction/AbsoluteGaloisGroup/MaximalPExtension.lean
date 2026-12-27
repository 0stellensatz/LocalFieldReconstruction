module

public import Mathlib
public import TauCeti.Topology.Algebra.Group.Profinite.MaximalProP
public import LocalFieldReconstruction.AbsoluteGaloisGroup.ArtinSchreierExtension
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Subextension

/-!
# The maximal `p`-extension of a field

The maximal `p`-extension of a field `K`, the composite of its finite Galois extensions of degree a
power of `p`, is `maximalPExtension K p`: the elements of the separable closure
`separableClosure K (AlgebraicClosure K)` fixed by the kernel `proPKernel K p` of the maximal
pro-`p` quotient of `Field.absoluteGaloisGroup K` ([Abrashkin 2010, §1, p.4][Abrashkin2010]). Its
fixing subgroup is `proPKernel K p`, which is closed; it is Galois over `K`, with Galois group
`ProPQuotient K p`; a finite Galois subextension lies in it exactly when its Galois group is a
`p`-group; and when `K` has characteristic `p` it has no Artin–Schreier extension: every element of
`maximalPExtension K p` is `x ^ p - x` for some `x` in it
([Neukirch–Schmidt–Wingberg 2008, Chap. VI, §1, p.338][NeukirchEtAl2008]).

## Main definitions

* `LocalFieldReconstruction.maximalPExtension K p`: the maximal `p`-extension of `K`, as an
  intermediate field of `AlgebraicClosure K` over `K`.
* `LocalFieldReconstruction.galEquivProPQuotient K p`: the isomorphism of topological groups from
  the Galois group of `maximalPExtension K p` over `K` onto `ProPQuotient K p`, mapping the
  restriction of `σ` to the image of `σ`
  (`LocalFieldReconstruction.galEquivProPQuotient_restrictNormalHom`).

## Main statements

* `LocalFieldReconstruction.isClosed_proPKernel`: `proPKernel K p` is closed.
* `LocalFieldReconstruction.fixingSubgroup_maximalPExtension`: the fixing subgroup of
  `maximalPExtension K p` is `proPKernel K p`.
* `LocalFieldReconstruction.mem_maximalPExtension_iff`: the elements of `maximalPExtension K p` are
  the separable elements fixed by `proPKernel K p`.
* `LocalFieldReconstruction.galoisAut_mem_maximalPExtension`,
  `LocalFieldReconstruction.isGalois_maximalPExtension`: `maximalPExtension K p` is stable under the
  absolute Galois group, and Galois over `K`.
* `LocalFieldReconstruction.exists_le_of_proPKernel_le`,
  `LocalFieldReconstruction.proPKernel_le_iff_isPGroup`: an open subgroup containing
  `proPKernel K p` contains an open normal subgroup with quotient a `p`-group, and an open normal
  subgroup contains `proPKernel K p` exactly when its quotient is a `p`-group.
* `LocalFieldReconstruction.le_maximalPExtension_iff_isPGroup`: a finite Galois subextension lies in
  `maximalPExtension K p` exactly when its Galois group over `K` is a `p`-group.
* `LocalFieldReconstruction.exists_pow_sub_self_eq_of_mem_maximalPExtension`: in characteristic `p`,
  every element of `maximalPExtension K p` is `x ^ p - x` for some `x` in it.

## Implementation notes

* `maximalPExtension K p` is taken inside the separable closure, as
  `LocalFieldReconstruction.solvableField` and `LocalFieldReconstruction.correspondingField` are. A
  fixed field contains every purely inseparable element (`TauCeti.mem_perfectClosure_iff_fixed`), so
  the fixed field of `proPKernel K p` in `AlgebraicClosure K` is the composite of the maximal
  `p`-extension with the perfect closure of `K`, a perfect field, while the maximal `p`-extension of
  an imperfect field of characteristic `p` is not perfect.
* The Artin–Schreier closure is proved in the absolute Galois group, without the field theory of the
  composite of Artin–Schreier extensions. For `c` in `maximalPExtension K p` and a root `x` of
  `X ^ p - X - c`, some open normal subgroup with quotient a `p`-group fixes `c`, and so moves each
  conjugate of `x` by an element of the prime field; hence the `p`th power of each of its elements
  fixes every conjugate of `x`. Its elements fixing every conjugate of `x` then form an open normal
  subgroup with quotient a `p`-group, which contains `proPKernel K p`.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
* [MilneFT] J. S. Milne, *Fields and Galois Theory*, version 5.10, course notes (2022),
  <https://www.jmilne.org/math/CourseNotes/FT.pdf>.
* [NeukirchEtAl2008] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Grundlehren der Mathematischen Wissenschaften **323**, Springer, Berlin (2008).
-/

@[expose] public section

namespace LocalFieldReconstruction

open IntermediateField

/-! ## The field and its fixing subgroup -/

section Definition

variable (K : Type*) [Field K] (p : ℕ)

/-- The maximal `p`-extension of `K`: the elements of the separable closure
`separableClosure K (AlgebraicClosure K)` fixed by the kernel `proPKernel K p` of the maximal
pro-`p` quotient of `Field.absoluteGaloisGroup K` ([Abrashkin 2010, §1, p.4][Abrashkin2010]). -/
noncomputable def maximalPExtension : IntermediateField K (AlgebraicClosure K) :=
  fixedField (proPKernel K p) ⊓ separableClosure K (AlgebraicClosure K)

/-- `maximalPExtension K p` lies in the separable closure. -/
theorem maximalPExtension_le_separableClosure :
    maximalPExtension K p ≤ separableClosure K (AlgebraicClosure K) :=
  inf_le_right

/-- `proPKernel K p` is closed, as an intersection of open, hence closed, subgroups. -/
instance isClosed_proPKernel : IsClosed (proPKernel K p : Set (Field.absoluteGaloisGroup K)) := by
  rw [proPKernel]
  simp only [Subgroup.coe_iInf]
  exact isClosed_iInter fun N ↦ isClosed_iInter fun _ ↦ N.toOpenSubgroup.isClosed

/-- The fixing subgroup of `maximalPExtension K p` is `proPKernel K p`, a closed subgroup, so the
fixing subgroup of its fixed field ([Milne 2022, Thm. 7.13, p.98][MilneFT]). -/
theorem fixingSubgroup_maximalPExtension :
    (maximalPExtension K p).fixingSubgroup = proPKernel K p := by
  rw [maximalPExtension, fixingSubgroup_inf_separableClosure]
  exact TauCeti.fixingSubgroup_fixedField (isClosed_proPKernel K p)

end Definition

section Galois

variable {K : Type*} [Field K] {p : ℕ}

/-- An element of `AlgebraicClosure K` lies in `maximalPExtension K p` exactly when it is separable
over `K` and fixed by every element of `proPKernel K p`. -/
theorem mem_maximalPExtension_iff {x : AlgebraicClosure K} :
    x ∈ maximalPExtension K p ↔
      x ∈ separableClosure K (AlgebraicClosure K) ∧ ∀ σ ∈ proPKernel K p, galoisAut σ x = x := by
  rw [maximalPExtension, mem_inf, and_comm]
  exact and_congr_right' (mem_fixedField_iff _ _)

/-- `galoisAut σ` maps `maximalPExtension K p` into itself, since `proPKernel K p` is normal: an
element of it fixes `galoisAut σ x` because its conjugate by `σ`, also in it, fixes `x`. -/
theorem galoisAut_mem_maximalPExtension (σ : Field.absoluteGaloisGroup K) {x : AlgebraicClosure K}
    (hx : x ∈ maximalPExtension K p) : galoisAut σ x ∈ maximalPExtension K p := by
  obtain ⟨hxs, hxf⟩ := mem_maximalPExtension_iff.mp hx
  refine mem_maximalPExtension_iff.mpr ⟨(map_mem_separableClosure_iff
    (galoisAut σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)).mpr hxs, fun τ hτ ↦ ?_⟩
  have h : (galoisAut σ).symm (galoisAut τ (galoisAut σ x)) = x :=
    hxf _ ((proPKernel_normal K p).conj_mem' τ hτ σ)
  exact (galoisAut σ).symm_apply_eq.mp h

variable (K p)

/-- `maximalPExtension K p` is normal over `K`, being stable under the absolute Galois group
(`LocalFieldReconstruction.galoisAut_mem_maximalPExtension`). -/
instance normal_maximalPExtension : Normal K (maximalPExtension K p) :=
  normal_iff_forall_map_le'.mpr fun σ _ hy ↦ by
    obtain ⟨x, hx, rfl⟩ := (mem_map _).mp hy
    exact galoisAut_mem_maximalPExtension σ hx

/-- `maximalPExtension K p` is separable over `K`, lying in the separable closure. -/
instance isSeparable_maximalPExtension : Algebra.IsSeparable K (maximalPExtension K p) :=
  (le_separableClosure_iff K (AlgebraicClosure K) _).mp (maximalPExtension_le_separableClosure K p)

/-- `maximalPExtension K p` is Galois over `K`. -/
instance isGalois_maximalPExtension : IsGalois K (maximalPExtension K p) := ⟨⟩

end Galois

/-! ## Finite subextensions -/

section Finite

variable {K : Type*} [Field K] {p : ℕ}

/-- An open subgroup `U` of `Field.absoluteGaloisGroup K` containing `proPKernel K p` contains an
open normal subgroup with quotient a `p`-group: the open normal subgroups with quotient a `p`-group
form a family closed under finite intersections whose intersection lies in the open set `U`, so one
of them does by compactness (`TauCeti.exists_openNormalSubgroup_isPGroup_subset`). -/
theorem exists_le_of_proPKernel_le {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) (hle : proPKernel K p ≤ U) :
    ∃ V : OpenNormalSubgroup (Field.absoluteGaloisGroup K),
      IsPGroup p (Field.absoluteGaloisGroup K ⧸ V.toSubgroup) ∧ V.toSubgroup ≤ U := by
  have h : TauCeti.proPKernel p (Field.absoluteGaloisGroup K) = proPKernel K p := by
    ext σ
    rw [TauCeti.mem_proPKernel_iff, proPKernel]
    simp only [Subgroup.mem_iInf]
  obtain ⟨V, hV, hVU⟩ := TauCeti.exists_openNormalSubgroup_isPGroup_subset
    hU.isClosed_compl.isCompact (h.trans_le hle)
  exact ⟨V, hV, hVU⟩

variable (p) in
/-- An open normal subgroup `U` of `Field.absoluteGaloisGroup K` contains `proPKernel K p` exactly
when the quotient by `U` is a `p`-group. -/
theorem proPKernel_le_iff_isPGroup (U : OpenNormalSubgroup (Field.absoluteGaloisGroup K)) :
    proPKernel K p ≤ U.toSubgroup ↔ IsPGroup p (Field.absoluteGaloisGroup K ⧸ U.toSubgroup) := by
  refine ⟨fun h ↦ ?_, fun h ↦ iInf_le_of_le U (iInf_le_of_le h le_rfl)⟩
  obtain ⟨V, hV, hVU⟩ := exists_le_of_proPKernel_le U.isOpen' h
  intro q
  induction q using QuotientGroup.induction_on with
  | H σ =>
    obtain ⟨k, hk⟩ := hV (QuotientGroup.mk σ)
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk ⊢
    exact hVU hk

variable (p) in
/-- An intermediate field `M` inside the separable closure lies in `maximalPExtension K p` exactly
when its fixing subgroup contains `proPKernel K p`. -/
theorem le_maximalPExtension_iff_proPKernel_le {M : IntermediateField K (AlgebraicClosure K)}
    (hM : M ≤ separableClosure K (AlgebraicClosure K)) :
    M ≤ maximalPExtension K p ↔ proPKernel K p ≤ M.fixingSubgroup := by
  refine ⟨fun h ↦ ?_, fun h x hx ↦ mem_maximalPExtension_iff.mpr
    ⟨hM hx, fun σ hσ ↦ (mem_fixingSubgroup_iff _ _).mp (h hσ) x hx⟩⟩
  rw [← fixingSubgroup_maximalPExtension K p]
  exact fixingSubgroup_le h

variable (p) in
/-- A finite Galois subextension `L` of `AlgebraicClosure K` over `K` lies in
`maximalPExtension K p` exactly when its Galois group over `K` is a `p`-group: the fixing subgroup
of `L` is an open normal subgroup, with quotient the Galois group of `L` over `K` by restriction. -/
theorem le_maximalPExtension_iff_isPGroup (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] [IsGalois K L] :
    L ≤ maximalPExtension K p ↔ IsPGroup p (L ≃ₐ[K] L) := by
  have hnormal : L.fixingSubgroup.Normal := L.restrictNormalHom_ker ▸ MonoidHom.normal_ker _
  let U : OpenNormalSubgroup (Field.absoluteGaloisGroup K) :=
    { toSubgroup := L.fixingSubgroup
      isOpen' := fixingSubgroup_isOpen L
      isNormal' := hnormal }
  have : U.toSubgroup.Normal := hnormal
  let φ : Field.absoluteGaloisGroup K →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have hker : φ.ker = U.toSubgroup := L.restrictNormalHom_ker
  let e : (Field.absoluteGaloisGroup K ⧸ U.toSubgroup) ≃* (L ≃ₐ[K] L) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ
        (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)))
  rw [le_maximalPExtension_iff_proPKernel_le p (le_separableClosure K (AlgebraicClosure K) L)]
  exact (proPKernel_le_iff_isPGroup p U).trans ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

end Finite

/-! ## The Galois group -/

section GaloisGroup

variable (K : Type*) [Field K] (p : ℕ)

/-- The Galois group of `maximalPExtension K p` over `K` is the maximal pro-`p` quotient
`ProPQuotient K p` of `Field.absoluteGaloisGroup K`, as a topological group: restriction to
`maximalPExtension K p` is continuous and onto, with kernel its fixing subgroup `proPKernel K p`, so
it induces a continuous bijection from the compact group `ProPQuotient K p` onto the Hausdorff group
of automorphisms of `maximalPExtension K p`, whose inverse is this isomorphism
([Milne 2022, Thm. 7.13, p.98][MilneFT]). -/
noncomputable def galEquivProPQuotient :
    (maximalPExtension K p ≃ₐ[K] maximalPExtension K p) ≃ₜ* ProPQuotient K p :=
  let φ : Field.absoluteGaloisGroup K →* (maximalPExtension K p ≃ₐ[K] maximalPExtension K p) :=
    AlgEquiv.restrictNormalHom (maximalPExtension K p)
  have hker : φ.ker = proPKernel K p :=
    (maximalPExtension K p).restrictNormalHom_ker.trans (fixingSubgroup_maximalPExtension K p)
  let f : ProPQuotient K p ≃* (maximalPExtension K p ≃ₐ[K] maximalPExtension K p) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ
        (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)))
  have hf : Continuous f := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (InfiniteGalois.restrictNormalHom_continuous (maximalPExtension K p))
  have : T2Space (maximalPExtension K p ≃ₐ[K] maximalPExtension K p) := krullTopology_t2
  ContinuousMulEquiv.symm
    { f with
      continuous_toFun := hf
      continuous_invFun := (hf.homeoOfEquivCompactToT2 (f := f.toEquiv)).symm.continuous }

/-- `galEquivProPQuotient K p` maps the restriction of `σ` to `maximalPExtension K p` to the image
of `σ` in `ProPQuotient K p`. -/
theorem galEquivProPQuotient_restrictNormalHom (σ : Field.absoluteGaloisGroup K) :
    galEquivProPQuotient K p (AlgEquiv.restrictNormalHom (maximalPExtension K p) σ) =
      QuotientGroup.mk σ :=
  (ContinuousMulEquiv.symm_apply_eq _).mpr rfl

end GaloisGroup

/-! ## The Artin–Schreier closure -/

section ArtinSchreier

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- If `σ` fixes `z ^ p - z`, then `σ ^ p` fixes `z`: `σ` moves `z` by a root of `X ^ p - X`, an
element of the prime field (`LocalFieldReconstruction.exists_natCast_eq_of_pow_eq_self`), which `σ`
fixes, so `σ ^ p` moves `z` `p` times as far, that is, not at all. -/
theorem galoisAut_pow_apply_eq_self_of_pow_sub_self {σ : Field.absoluteGaloisGroup K}
    {z : AlgebraicClosure K} (h : galoisAut σ (z ^ p - z) = z ^ p - z) :
    galoisAut (σ ^ p) z = z := by
  obtain ⟨m, hm⟩ := exists_natCast_eq_of_pow_eq_self p (a := galoisAut σ z - z) (by
    rw [map_sub, map_pow] at h
    rw [sub_pow_char]
    linear_combination h)
  have key (j : ℕ) : galoisAut (σ ^ j) z = z + j * m := by
    induction j with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul, add_zero]
      rfl
    | succ j ih =>
      rw [pow_succ']
      change galoisAut σ (galoisAut (σ ^ j) z) = _
      rw [ih, map_add, map_mul, map_natCast, map_natCast, eq_add_of_sub_eq hm]
      push_cast
      ring
  rw [key p, CharP.cast_eq_zero, zero_mul, add_zero]

variable {p}

/-- In characteristic `p`, every element `c` of `maximalPExtension K p` is `x ^ p - x` for some `x`
in it: the maximal `p`-extension has no Artin–Schreier extension
([Neukirch–Schmidt–Wingberg 2008, Chap. VI, §1, p.338][NeukirchEtAl2008]). A root `x` of
`X ^ p - X - c` is separable, and fixed by `proPKernel K p`: some open normal subgroup with quotient
a `p`-group fixes `c`, so the `p`th power of each of its elements fixes every conjugate of `x`
(`LocalFieldReconstruction.galoisAut_pow_apply_eq_self_of_pow_sub_self`), and its elements fixing
every conjugate of `x` form an open normal subgroup with quotient a `p`-group. -/
theorem exists_pow_sub_self_eq_of_mem_maximalPExtension {c : AlgebraicClosure K}
    (hc : c ∈ maximalPExtension K p) : ∃ x ∈ maximalPExtension K p, x ^ p - x = c := by
  obtain ⟨hcs, hcf⟩ := mem_maximalPExtension_iff.mp hc
  obtain ⟨x, hx⟩ := exists_pow_sub_eq p c
  refine ⟨x, mem_maximalPExtension_iff.mpr ⟨mem_separableClosure_of_pow_sub_self_mem p
    (by rw [hx]; exact hcs), fun σ hσ ↦ ?_⟩, hx⟩
  -- step 1: an open normal subgroup `V` fixing `c`, with quotient a `p`-group
  obtain ⟨V, hVp, hVc⟩ := exists_le_of_proPKernel_le (isOpen_galoisStabilizer c)
    fun τ hτ ↦ mem_galoisStabilizer.mpr (hcf τ hτ)
  -- step 2: the elements fixing every conjugate of `x`, an open normal subgroup, the stabilizer of
  -- `x` being open of finite index
  have hopen : IsOpen ((galoisStabilizer x).normalCore : Set (Field.absoluteGaloisGroup K)) := by
    have := Subgroup.quotient_finite_of_isOpen _ (isOpen_galoisStabilizer x)
    have : (galoisStabilizer x).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _
      (Subgroup.isClosed_of_isOpen _ (isOpen_galoisStabilizer x)))
  -- step 3: the `p`th power of every element of `V` fixes every conjugate of `x`
  have hpow (n : Field.absoluteGaloisGroup K) (hn : n ∈ V.toSubgroup) :
      n ^ p ∈ (galoisStabilizer x).normalCore := by
    intro b
    rw [← conj_pow]
    refine mem_galoisStabilizer.mpr (galoisAut_pow_apply_eq_self_of_pow_sub_self p ?_)
    rw [hx]
    exact mem_galoisStabilizer.mp (hVc (V.isNormal'.conj_mem n hn b))
  -- step 4: the elements of `V` fixing every conjugate of `x` form an open normal subgroup with
  -- quotient a `p`-group, which contains `proPKernel K p`
  have : V.toSubgroup.Normal := V.isNormal'
  let W : OpenNormalSubgroup (Field.absoluteGaloisGroup K) :=
    { toSubgroup := V.toSubgroup ⊓ (galoisStabilizer x).normalCore
      isOpen' := V.isOpen'.inter hopen
      isNormal' := inferInstance }
  have hW : IsPGroup p (Field.absoluteGaloisGroup K ⧸ W.toSubgroup) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨k, hk⟩ := hVp (QuotientGroup.mk g)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
      refine ⟨k + 1, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_succ p k, pow_mul]
      exact Subgroup.mem_inf.mpr ⟨V.toSubgroup.pow_mem hk p, hpow _ hk⟩
  exact Subgroup.normalCore_le _
    (Subgroup.mem_inf.mp ((proPKernel_le_iff_isPGroup p W).mpr hW hσ)).2

end ArtinSchreier

end LocalFieldReconstruction
