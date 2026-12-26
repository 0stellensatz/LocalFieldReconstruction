module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Pairing
public import LocalFieldReconstruction.AbsoluteGaloisGroup.Restriction

/-!
# Artin–Schreier duality for the maximal pro-`p` quotient

Let `F` be a field of characteristic `p`. A continuous character of `Field.absoluteGaloisGroup F`
with values in `Multiplicative (ZMod p)` is trivial on the kernel `proPKernel F p` of the maximal
pro-`p` quotient `ProPQuotient F p`, so it descends to that quotient, and inflation identifies the
continuous `ZMod p`-duals of the two groups. With the Artin–Schreier duality of
`LocalFieldReconstruction.EqualChar.ArtinSchreier.Pairing`, this identifies
`ArtinSchreierQuotient F p` with the continuous `ZMod p`-dual of `ProPQuotient F p`.

Read the other way, the pairing sends each element `σ` of the Galois group to a linear form on
`ArtinSchreierQuotient F p`: this is the character map `artinSchreierChar p`, and its descent
`artinSchreierProPChar p` to `ProPQuotient F p`. The image of a closed subgroup `H` under it is the
annihilator of the orthogonal `artinSchreierOrth p H` of `H`: a linear form killing every class that
`H` kills is the form of an element of `H`. In particular the character map is surjective, so the
quotient of `ProPQuotient F p` by the common kernel of its continuous `ZMod p`-valued characters is
the full dual of `ArtinSchreierQuotient F p` ([Abrashkin 2010, §2.2][Abrashkin2010]).

A continuous homomorphism `h` of maximal pro-`p` quotients has a transpose
`artinSchreierTranspose p h` between the Artin–Schreier quotients, in the opposite direction and
characterized by the pairing. It is contravariantly functorial, and for the isomorphism induced by a
field isomorphism `f` it is the map induced by `f.symm` ([Abrashkin 2010, §2.1][Abrashkin2010]).
Finally, the inclusion of the absolute Galois group of an intermediate field `L` of
`AlgebraicClosure K` induces a continuous homomorphism `proPIncl L p` of maximal pro-`p` quotients.

## Main definitions

* `LocalFieldReconstruction.proPLift`: the descent of a continuous `ZMod p`-valued character to the
  maximal pro-`p` quotient.
* `LocalFieldReconstruction.proPQuotientMk`: the projection onto the maximal pro-`p` quotient, as a
  continuous homomorphism.
* `LocalFieldReconstruction.inflationEquiv`: inflation, from the continuous `ZMod p`-dual of
  `ProPQuotient F p` to that of `Field.absoluteGaloisGroup F`.
* `LocalFieldReconstruction.artinSchreierProPCharacter`,
  `LocalFieldReconstruction.artinSchreierProPDualEquiv`: the Artin–Schreier characters on
  `ProPQuotient F p`, and the duality of `ArtinSchreierQuotient F p` with its continuous dual.
* `LocalFieldReconstruction.artinSchreierChar`, `LocalFieldReconstruction.artinSchreierProPChar`:
  the character maps to the dual of `ArtinSchreierQuotient F p`.
* `LocalFieldReconstruction.artinSchreierOrth`, `LocalFieldReconstruction.artinSchreierProPOrth`:
  the classes killed by a subgroup.
* `LocalFieldReconstruction.artinSchreierCharEquiv`: the quotient of `ProPQuotient F p` by the
  kernel of the character map is the dual of `ArtinSchreierQuotient F p`.
* `LocalFieldReconstruction.artinSchreierTranspose`,
  `LocalFieldReconstruction.artinSchreierTransposeEquiv`: the transpose of a continuous homomorphism
  of maximal pro-`p` quotients.
* `LocalFieldReconstruction.proPIncl`: the map of maximal pro-`p` quotients induced by the inclusion
  of the absolute Galois group of an intermediate field.

## Main statements

* `LocalFieldReconstruction.proPKernel_le_ker`: continuous `ZMod p`-valued characters are trivial on
  the kernel of the maximal pro-`p` quotient.
* `LocalFieldReconstruction.exists_mem_eq_of_forall_mem_orth`,
  `LocalFieldReconstruction.map_eq_dualAnnihilator`: duality for closed subgroups of a compact group
  with a homomorphism to the dual of a `ZMod p`-vector space.
* `LocalFieldReconstruction.map_artinSchreierChar_of_isClosed`,
  `LocalFieldReconstruction.map_artinSchreierProPChar_of_isClosed`: its two cases.
* `LocalFieldReconstruction.artinSchreierChar_surjective`,
  `LocalFieldReconstruction.artinSchreierProPChar_surjective`,
  `LocalFieldReconstruction.ker_artinSchreierProPChar`: the character maps are surjective, with
  kernel the common kernel of the continuous `ZMod p`-valued characters.
* `LocalFieldReconstruction.artinSchreierProPChar_transpose`,
  `LocalFieldReconstruction.eq_artinSchreierTranspose_of_forall`,
  `LocalFieldReconstruction.artinSchreierTranspose_comp`,
  `LocalFieldReconstruction.artinSchreierTranspose_id`: the transpose and its functoriality.
* `LocalFieldReconstruction.artinSchreierTranspose_of_mk_conjugate`,
  `LocalFieldReconstruction.artinSchreierChar_conjugate`: the transpose of the isomorphism induced
  by a field isomorphism.

## Implementation notes

* Duality for closed subgroups is a compactness argument, which replaces any index or Pontryagin
  duality argument. For a finite set `S` of classes, the elements of a closed subgroup `H` whose
  linear form agrees on `S` with a given form `f` killing the orthogonal of `H` make up a closed
  set. It is nonempty by linear duality in the span of `S`, which is finite-dimensional, so the sets
  for all `S` have a common point.
* `ArtinSchreierQuotient F p` is infinite-dimensional in general: only the finite-dimensional spans
  of finite sets of classes are dualized.
* The quotient of `ProPQuotient F p` by the kernel of `artinSchreierProPChar p` is dual to the whole
  of `ArtinSchreierQuotient F p`. For a local field `F`, the dual of `F` modulo the image of the
  Artin–Schreier map and the integers, which corresponds to the inertia module of
  [Abrashkin 2010, §2.2][Abrashkin2010], is not this quotient: it is the image of inertia under
  `artinSchreierChar p`, of index `p` in the whole dual.
* `proPIncl L p` takes no hypothesis on `L`: the inclusion of absolute Galois groups is continuous,
  so it maps one pro-`p` kernel into the other (`TauCeti.proPKernel_le_comap`).

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

/-! ## Characters of the maximal pro-`p` quotient -/

section Descent

variable {F : Type*} [Field F] (p : ℕ)

/-- The kernel of the maximal pro-`p` quotient lies in the kernel of every continuous character `ψ`
with values in `Multiplicative (ZMod p)`: the kernel of `ψ` is an open normal subgroup, and the
quotient by it is a `p`-group, as the `p`-th power of every value of `ψ` is trivial. -/
theorem proPKernel_le_ker (ψ : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod p)) :
    proPKernel F p ≤ (ψ : Field.absoluteGaloisGroup F →* Multiplicative (ZMod p)).ker := by
  set φ : Field.absoluteGaloisGroup F →* Multiplicative (ZMod p) := ψ.toMonoidHom
  let U : OpenNormalSubgroup (Field.absoluteGaloisGroup F) :=
    { toSubgroup := φ.ker
      isOpen' := (isOpen_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage ψ.continuous
      isNormal' := φ.normal_ker }
  have hU : IsPGroup p (Field.absoluteGaloisGroup F ⧸ U.toSubgroup) := fun g ↦ by
    induction g using QuotientGroup.induction_on with
    | H σ =>
      refine ⟨1, ?_⟩
      rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_)
      rw [map_pow, toAdd_pow, toAdd_one]
      exact ZModModule.char_nsmul_eq_zero p _
  exact iInf_le_of_le U (iInf_le_of_le hU le_rfl)

/-- The descent of a continuous character `ψ` of `Field.absoluteGaloisGroup F` with values in
`Multiplicative (ZMod p)` to the maximal pro-`p` quotient `ProPQuotient F p`. -/
def proPLift (ψ : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod p)) :
    ProPQuotient F p →ₜ* Multiplicative (ZMod p) where
  toMonoidHom := QuotientGroup.lift (proPKernel F p)
    (ψ : Field.absoluteGaloisGroup F →* Multiplicative (ZMod p)) (proPKernel_le_ker p ψ)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ψ.continuous

/-- The descent of `ψ` takes the value `ψ σ` at the class of `σ`. -/
@[simp]
theorem proPLift_mk (ψ : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod p))
    (σ : Field.absoluteGaloisGroup F) : proPLift p ψ (QuotientGroup.mk σ) = ψ σ :=
  rfl

variable (F) in
/-- The projection of `Field.absoluteGaloisGroup F` onto its maximal pro-`p` quotient
`ProPQuotient F p`, as a continuous homomorphism. -/
def proPQuotientMk : Field.absoluteGaloisGroup F →ₜ* ProPQuotient F p where
  toMonoidHom := QuotientGroup.mk' (proPKernel F p)
  continuous_toFun := by simpa using QuotientGroup.continuous_mk

/-- `proPQuotientMk F p` sends `σ` to its class. -/
@[simp]
theorem proPQuotientMk_apply (σ : Field.absoluteGaloisGroup F) :
    proPQuotientMk F p σ = QuotientGroup.mk σ :=
  rfl

variable (F) in
/-- **Inflation**: precomposition with the projection `proPQuotientMk F p` identifies the continuous
`ZMod p`-dual of `ProPQuotient F p` with that of `Field.absoluteGaloisGroup F`. The inverse is the
descent `LocalFieldReconstruction.proPLift`. -/
def inflationEquiv :
    TauCeti.continuousZModDual p (ProPQuotient F p) ≃ₗ[ZMod p]
      TauCeti.continuousZModDual p (Field.absoluteGaloisGroup F) where
  __ := (proPQuotientMk F p).continuousZModDualMap
  invFun ψ := Additive.ofMul (proPLift p (Additive.toMul ψ))
  left_inv χ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun τ ↦ by
    induction τ using QuotientGroup.induction_on with
    | H σ => exact ContinuousMonoidHom.toMul_continuousZModDualMap_apply (proPQuotientMk F p) χ σ
  right_inv ψ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦
    ContinuousMonoidHom.toMul_continuousZModDualMap_apply (proPQuotientMk F p) _ σ

/-- Inflation precomposes a character of `ProPQuotient F p` with the projection. -/
@[simp]
theorem inflationEquiv_apply (χ : TauCeti.continuousZModDual p (ProPQuotient F p))
    (σ : Field.absoluteGaloisGroup F) :
    Additive.toMul (inflationEquiv F p χ) σ = Additive.toMul χ (QuotientGroup.mk σ) :=
  ContinuousMonoidHom.toMul_continuousZModDualMap_apply (proPQuotientMk F p) χ σ

/-- The inverse of inflation is the descent `LocalFieldReconstruction.proPLift`. -/
@[simp]
theorem inflationEquiv_symm_apply (ψ : TauCeti.continuousZModDual p (Field.absoluteGaloisGroup F)) :
    (inflationEquiv F p).symm ψ = Additive.ofMul (proPLift p (Additive.toMul ψ)) :=
  rfl

end Descent

/-! ## Artin–Schreier duality for the maximal pro-`p` quotient -/

section ProPDuality

variable {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The Artin–Schreier character of `x : F`, descended to the maximal pro-`p` quotient
`ProPQuotient F p`. -/
def artinSchreierProPCharacter (x : F) : ProPQuotient F p →ₜ* Multiplicative (ZMod p) :=
  proPLift p (artinSchreierContCharacter p x)

/-- The descended Artin–Schreier character takes the value of the Artin–Schreier character at the
class of `σ`. -/
@[simp]
theorem artinSchreierProPCharacter_mk (x : F) (σ : Field.absoluteGaloisGroup F) :
    artinSchreierProPCharacter p x (QuotientGroup.mk σ) = artinSchreierCharacter p x σ :=
  rfl

/-- **Artin–Schreier duality for the maximal pro-`p` quotient**: the Artin–Schreier pairing
identifies `ArtinSchreierQuotient F p` with the continuous `ZMod p`-dual of `ProPQuotient F p`. -/
def artinSchreierProPDualEquiv :
    ArtinSchreierQuotient F p ≃ₗ[ZMod p] TauCeti.continuousZModDual p (ProPQuotient F p) :=
  (artinSchreierDualEquiv p).trans (inflationEquiv F p).symm

/-- `artinSchreierProPDualEquiv p` sends the class of `x` to the descended Artin–Schreier character
of `x`. -/
@[simp]
theorem artinSchreierProPDualEquiv_mk (x : F) :
    artinSchreierProPDualEquiv p (ArtinSchreierQuotient.mk p x) =
      Additive.ofMul (artinSchreierProPCharacter p x) := by
  rw [artinSchreierProPDualEquiv, LinearEquiv.trans_apply, artinSchreierDualEquiv_apply,
    artinSchreierDualMap_mk, inflationEquiv_symm_apply, toMul_ofMul]
  rfl

/-- The image of the class of `x` under `artinSchreierProPDualEquiv p` takes the value of the
Artin–Schreier character of `x` at the class of `σ`. -/
theorem artinSchreierProPDualEquiv_mk_apply (x : F) (σ : Field.absoluteGaloisGroup F) :
    Additive.toMul (artinSchreierProPDualEquiv p (ArtinSchreierQuotient.mk p x))
      (QuotientGroup.mk σ) = artinSchreierCharacter p x σ := by
  rw [artinSchreierProPDualEquiv_mk, toMul_ofMul, artinSchreierProPCharacter_mk]

end ProPDuality

/-! ## The character maps -/

section Character

variable {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The **Artin–Schreier character map**: `σ` goes to the linear form on `ArtinSchreierQuotient F p`
sending the class of `x` to the value at `σ` of the Artin–Schreier character of `x`. -/
def artinSchreierChar :
    Field.absoluteGaloisGroup F →* Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient F p))
    where
  toFun σ := Multiplicative.ofAdd
    (TauCeti.continuousZModDual.evalₗ σ ∘ₗ artinSchreierDualMap p)
  map_one' := Multiplicative.toAdd.injective <| LinearMap.ext fun q ↦ by simp
  map_mul' σ τ := Multiplicative.toAdd.injective <| LinearMap.ext fun q ↦ by simp

/-- The linear form `artinSchreierChar p σ` evaluates the character `artinSchreierDualMap p q` at
`σ`. -/
theorem artinSchreierChar_apply (σ : Field.absoluteGaloisGroup F) (q : ArtinSchreierQuotient F p) :
    (artinSchreierChar p σ).toAdd q =
      Multiplicative.toAdd (Additive.toMul (artinSchreierDualMap p q) σ) :=
  TauCeti.continuousZModDual.evalₗ_apply σ _

/-- The linear form `artinSchreierChar p σ` sends the class of `x` to the value at `σ` of the
Artin–Schreier character of `x`. -/
@[simp]
theorem artinSchreierChar_apply_mk (σ : Field.absoluteGaloisGroup F) (x : F) :
    (artinSchreierChar p σ).toAdd (ArtinSchreierQuotient.mk p x) =
      (artinSchreierCharacter p x σ).toAdd :=
  artinSchreierChar_apply p σ _

/-- The kernel of the maximal pro-`p` quotient lies in the kernel of the character map. -/
theorem proPKernel_le_ker_artinSchreierChar : proPKernel F p ≤ (artinSchreierChar (F := F) p).ker :=
  fun σ hσ ↦ MonoidHom.mem_ker.2 <| Multiplicative.toAdd.injective <| LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
    have h : artinSchreierCharacter p x σ = 1 :=
      MonoidHom.mem_ker.1 (proPKernel_le_ker p (artinSchreierContCharacter p x) hσ)
    rw [artinSchreierChar_apply_mk, h, toAdd_one, toAdd_one, LinearMap.zero_apply]

/-- The character map of `ProPQuotient F p`: the descent of `artinSchreierChar p`. -/
def artinSchreierProPChar :
    ProPQuotient F p →* Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient F p)) :=
  QuotientGroup.lift (proPKernel F p) (artinSchreierChar p) (proPKernel_le_ker_artinSchreierChar p)

/-- The character map of `ProPQuotient F p` takes the value of `artinSchreierChar p` at the class of
`σ`. -/
@[simp]
theorem artinSchreierProPChar_mk (σ : Field.absoluteGaloisGroup F) :
    artinSchreierProPChar p (QuotientGroup.mk σ) = artinSchreierChar p σ :=
  rfl

/-- Composed with the projection onto `ProPQuotient F p`, the character map of `ProPQuotient F p` is
`artinSchreierChar p`. -/
theorem artinSchreierProPChar_comp_mk :
    (artinSchreierProPChar p).comp (QuotientGroup.mk' (proPKernel F p)) = artinSchreierChar p :=
  MonoidHom.ext fun _ ↦ rfl

/-- The linear form `artinSchreierProPChar p τ` evaluates the character
`artinSchreierProPDualEquiv p q` at `τ`. -/
theorem artinSchreierProPChar_apply (τ : ProPQuotient F p) (q : ArtinSchreierQuotient F p) :
    (artinSchreierProPChar p τ).toAdd q =
      Multiplicative.toAdd (Additive.toMul (artinSchreierProPDualEquiv p q) τ) := by
  induction τ using QuotientGroup.induction_on with
  | H σ =>
    obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
    rw [artinSchreierProPChar_mk, artinSchreierChar_apply_mk, artinSchreierProPDualEquiv_mk_apply]

/-- The linear form `artinSchreierProPChar p τ` sends the class of `x` to the value at `τ` of the
descended Artin–Schreier character of `x`. -/
@[simp]
theorem artinSchreierProPChar_apply_mk (τ : ProPQuotient F p) (x : F) :
    (artinSchreierProPChar p τ).toAdd (ArtinSchreierQuotient.mk p x) =
      (artinSchreierProPCharacter p x τ).toAdd := by
  rw [artinSchreierProPChar_apply, artinSchreierProPDualEquiv_mk, toMul_ofMul]

/-- Each coordinate of the character map, with values in the discrete `ZMod p`, is continuous. -/
theorem continuous_artinSchreierChar_apply (q : ArtinSchreierQuotient F p) :
    Continuous fun σ : Field.absoluteGaloisGroup F ↦ (artinSchreierChar p σ).toAdd q := by
  simp_rw [artinSchreierChar_apply]
  exact continuous_toAdd.comp (Additive.toMul (artinSchreierDualMap p q)).continuous

/-- Each coordinate of the character map of `ProPQuotient F p` is continuous. -/
theorem continuous_artinSchreierProPChar_apply (q : ArtinSchreierQuotient F p) :
    Continuous fun τ : ProPQuotient F p ↦ (artinSchreierProPChar p τ).toAdd q := by
  simp_rw [artinSchreierProPChar_apply]
  exact continuous_toAdd.comp (Additive.toMul (artinSchreierProPDualEquiv p q)).continuous

/-- Two classes with the same linear forms under `artinSchreierChar p` are equal: the Artin–Schreier
pairing is nondegenerate. -/
theorem eq_of_forall_artinSchreierChar_eq {q q' : ArtinSchreierQuotient F p}
    (h : ∀ σ, (artinSchreierChar p σ).toAdd q = (artinSchreierChar p σ).toAdd q') : q = q' :=
  artinSchreierDualMap_injective p <| Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦
    Multiplicative.toAdd.injective (by simpa only [artinSchreierChar_apply] using h σ)

/-- Two classes with the same linear forms under `artinSchreierProPChar p` are equal. -/
theorem eq_of_forall_artinSchreierProPChar_eq {q q' : ArtinSchreierQuotient F p}
    (h : ∀ τ, (artinSchreierProPChar p τ).toAdd q = (artinSchreierProPChar p τ).toAdd q') :
    q = q' :=
  (artinSchreierProPDualEquiv p).injective <| Additive.toMul.injective <|
    ContinuousMonoidHom.ext fun τ ↦
      Multiplicative.toAdd.injective (by simpa only [artinSchreierProPChar_apply] using h τ)

end Character

/-! ## Orthogonals -/

section Orthogonal

variable {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The orthogonal of a subgroup `H` of `Field.absoluteGaloisGroup F`: the classes in
`ArtinSchreierQuotient F p` whose Artin–Schreier character is trivial on `H`. -/
def artinSchreierOrth (H : Subgroup (Field.absoluteGaloisGroup F)) :
    Submodule (ZMod p) (ArtinSchreierQuotient F p) :=
  ⨅ σ ∈ H, LinearMap.ker (artinSchreierChar p σ).toAdd

/-- A class lies in the orthogonal of `H` when its Artin–Schreier character is trivial on `H`. -/
theorem mem_artinSchreierOrth {H : Subgroup (Field.absoluteGaloisGroup F)}
    {q : ArtinSchreierQuotient F p} :
    q ∈ artinSchreierOrth p H ↔ ∀ σ ∈ H, (artinSchreierChar p σ).toAdd q = 0 := by
  simp only [artinSchreierOrth, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The orthogonal of a larger subgroup is smaller. -/
theorem artinSchreierOrth_antitone : Antitone (artinSchreierOrth (F := F) p) :=
  fun _ _ hH _ hq ↦ (mem_artinSchreierOrth p).2 fun σ hσ ↦ (mem_artinSchreierOrth p).1 hq σ (hH hσ)

/-- The orthogonal of the whole group is zero, by the nondegeneracy of the pairing. -/
@[simp]
theorem artinSchreierOrth_top :
    artinSchreierOrth p (⊤ : Subgroup (Field.absoluteGaloisGroup F)) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun q hq ↦ eq_of_forall_artinSchreierChar_eq p fun σ ↦ by
    rw [(mem_artinSchreierOrth p).1 hq σ (Subgroup.mem_top σ), map_zero]

/-- The orthogonal of a subgroup `H` of `ProPQuotient F p`: the classes in
`ArtinSchreierQuotient F p` whose descended Artin–Schreier character is trivial on `H`. -/
def artinSchreierProPOrth (H : Subgroup (ProPQuotient F p)) :
    Submodule (ZMod p) (ArtinSchreierQuotient F p) :=
  ⨅ τ ∈ H, LinearMap.ker (artinSchreierProPChar p τ).toAdd

/-- A class lies in the orthogonal of a subgroup `H` of `ProPQuotient F p` when its descended
Artin–Schreier character is trivial on `H`. -/
theorem mem_artinSchreierProPOrth {H : Subgroup (ProPQuotient F p)}
    {q : ArtinSchreierQuotient F p} :
    q ∈ artinSchreierProPOrth p H ↔ ∀ τ ∈ H, (artinSchreierProPChar p τ).toAdd q = 0 := by
  simp only [artinSchreierProPOrth, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The orthogonal of a larger subgroup of `ProPQuotient F p` is smaller. -/
theorem artinSchreierProPOrth_antitone : Antitone (artinSchreierProPOrth (F := F) p) :=
  fun _ _ hH _ hq ↦
    (mem_artinSchreierProPOrth p).2 fun τ hτ ↦ (mem_artinSchreierProPOrth p).1 hq τ (hH hτ)

/-- The orthogonal of the whole of `ProPQuotient F p` is zero. -/
@[simp]
theorem artinSchreierProPOrth_top : artinSchreierProPOrth p (⊤ : Subgroup (ProPQuotient F p)) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun q hq ↦ eq_of_forall_artinSchreierProPChar_eq p fun τ ↦ by
    rw [(mem_artinSchreierProPOrth p).1 hq τ (Subgroup.mem_top τ), map_zero]

/-- The orthogonal of the image of `H` in `ProPQuotient F p` is the orthogonal of `H`. -/
@[simp]
theorem artinSchreierProPOrth_map_mk (H : Subgroup (Field.absoluteGaloisGroup F)) :
    artinSchreierProPOrth p (H.map (QuotientGroup.mk' (proPKernel F p))) =
      artinSchreierOrth p H := by
  ext q
  simp only [mem_artinSchreierProPOrth, mem_artinSchreierOrth, Subgroup.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, QuotientGroup.mk'_apply,
    artinSchreierProPChar_mk]

end Orthogonal

/-! ## Duality for closed subgroups -/

section ClosedSubgroup

variable (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] {V : Type*} [AddCommGroup V]
  [Module (ZMod p) V]

/-- The finite case of `LocalFieldReconstruction.exists_mem_eq_of_forall_mem_orth`: on a finite set
`S`, a linear form `f` vanishing at every vector at which the forms that `χ` attaches to the
elements of `H` all vanish agrees with one of those forms. By duality in the finite-dimensional span
`U` of `S`: the restrictions to `U` of the forms of the elements of `H` make up a subspace `W` of
the dual of `U`, and the restriction of `f` kills the vectors of `U` that `W` kills. -/
private theorem exists_mem_forall_mem_finset (χ : G →* Multiplicative (Module.Dual (ZMod p) V))
    (H : Subgroup G) (f : Module.Dual (ZMod p) V)
    (hf : ∀ q, (∀ σ ∈ H, (χ σ).toAdd q = 0) → f q = 0) (S : Finset V) :
    ∃ σ ∈ H, ∀ q ∈ S, (χ σ).toAdd q = f q := by
  let U := Submodule.span (ZMod p) (S : Set V)
  let r : Module.Dual (ZMod p) V →ₗ[ZMod p] Module.Dual (ZMod p) U := U.subtype.dualMap
  let W : Submodule (ZMod p) (Module.Dual (ZMod p) U) :=
    AddSubgroup.toZModSubmodule p ((Subgroup.toAddSubgroup' (H.map χ)).map r.toAddMonoidHom)
  have hmem (σ : G) (hσ : σ ∈ H) : r (χ σ).toAdd ∈ W :=
    (AddSubgroup.mem_toZModSubmodule p).2 (AddSubgroup.mem_map.2
      ⟨(χ σ).toAdd, (Subgroup.mem_toAddSubgroup' _ _).2 ⟨σ, hσ, rfl⟩, rfl⟩)
  have hW : r f ∈ W := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), Submodule.mem_dualAnnihilator]
    intro u hu
    rw [Submodule.mem_dualCoannihilator] at hu
    exact hf u fun σ hσ ↦ hu _ (hmem σ hσ)
  obtain ⟨φ, hφ, hφf⟩ := AddSubgroup.mem_map.1 ((AddSubgroup.mem_toZModSubmodule p).1 hW)
  obtain ⟨σ, hσ, hσφ⟩ := Subgroup.mem_map.1 ((Subgroup.mem_toAddSubgroup' _ _).1 hφ)
  refine ⟨σ, hσ, fun q hq ↦ ?_⟩
  have h := LinearMap.congr_fun hφf ⟨q, Submodule.subset_span hq⟩
  rw [← toAdd_ofAdd φ, ← hσφ] at h
  exact h

/-- **Duality for closed subgroups**: let `χ` be a homomorphism from a compact group `G` to the dual
of a `ZMod p`-vector space `V`, with continuous coordinates, and `H` a closed subgroup. A linear
form `f` on `V` vanishing at every vector at which the forms that `χ` attaches to the elements of
`H` all vanish is the form of an element of `H`. -/
theorem exists_mem_eq_of_forall_mem_orth [TopologicalSpace G] [CompactSpace G]
    (χ : G →* Multiplicative (Module.Dual (ZMod p) V))
    (hχ : ∀ q, Continuous fun σ ↦ (χ σ).toAdd q) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (f : Module.Dual (ZMod p) V) (hf : ∀ q, (∀ σ ∈ H, (χ σ).toAdd q = 0) → f q = 0) :
    ∃ σ ∈ H, (χ σ).toAdd = f := by
  obtain ⟨σ, hσH, hσ⟩ := hH.isCompact.inter_iInter_nonempty (fun q ↦ {σ | (χ σ).toAdd q = f q})
    (fun q ↦ isClosed_eq (hχ q) continuous_const) fun S ↦ by
      obtain ⟨σ, hσ, hσS⟩ := exists_mem_forall_mem_finset p χ H f hf S
      exact ⟨σ, hσ, Set.mem_iInter₂.2 hσS⟩
  exact ⟨σ, hσH, LinearMap.ext fun q ↦ Set.mem_iInter.1 hσ q⟩

/-- **Duality for closed subgroups**, image form: the image of a closed subgroup `H` under `χ` is
the annihilator of the vectors at which the forms that `χ` attaches to the elements of `H` all
vanish. -/
theorem map_eq_dualAnnihilator [TopologicalSpace G] [CompactSpace G]
    (χ : G →* Multiplicative (Module.Dual (ZMod p) V))
    (hχ : ∀ q, Continuous fun σ ↦ (χ σ).toAdd q) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    (H.map χ : Set (Multiplicative (Module.Dual (ZMod p) V))) =
      Multiplicative.toAdd ⁻¹'
        ((⨅ σ ∈ H, LinearMap.ker (χ σ).toAdd).dualAnnihilator : Set (Module.Dual (ZMod p) V)) := by
  ext φ
  simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, Set.mem_preimage,
    Submodule.mem_dualAnnihilator, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · rintro ⟨σ, hσ, rfl⟩ q hq
    exact hq σ hσ
  · intro h
    obtain ⟨σ, hσ, hσφ⟩ := exists_mem_eq_of_forall_mem_orth p χ hχ hH (Multiplicative.toAdd φ) h
    exact ⟨σ, hσ, Multiplicative.toAdd.injective hσφ⟩

end ClosedSubgroup

/-! ## The image and the kernel of the character maps -/

section Image

variable {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The image under `artinSchreierChar p` of a closed subgroup `H` of `Field.absoluteGaloisGroup F`
is the annihilator of the orthogonal of `H`. -/
theorem map_artinSchreierChar_of_isClosed {H : Subgroup (Field.absoluteGaloisGroup F)}
    (hH : IsClosed (H : Set (Field.absoluteGaloisGroup F))) :
    (H.map (artinSchreierChar p) :
        Set (Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient F p)))) =
      Multiplicative.toAdd ⁻¹' ((artinSchreierOrth p H).dualAnnihilator :
        Set (Module.Dual (ZMod p) (ArtinSchreierQuotient F p))) :=
  map_eq_dualAnnihilator p (artinSchreierChar p) (continuous_artinSchreierChar_apply p) hH

/-- The image under `artinSchreierProPChar p` of a closed subgroup `H` of `ProPQuotient F p` is the
annihilator of the orthogonal of `H`. -/
theorem map_artinSchreierProPChar_of_isClosed {H : Subgroup (ProPQuotient F p)}
    (hH : IsClosed (H : Set (ProPQuotient F p))) :
    (H.map (artinSchreierProPChar p) :
        Set (Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient F p)))) =
      Multiplicative.toAdd ⁻¹' ((artinSchreierProPOrth p H).dualAnnihilator :
        Set (Module.Dual (ZMod p) (ArtinSchreierQuotient F p))) :=
  map_eq_dualAnnihilator p (artinSchreierProPChar p) (continuous_artinSchreierProPChar_apply p) hH

/-- The character map is surjective: every linear form on `ArtinSchreierQuotient F p` is the
Artin–Schreier pairing with an element of `Field.absoluteGaloisGroup F`. -/
theorem artinSchreierChar_surjective : Function.Surjective (artinSchreierChar (F := F) p) :=
  fun φ ↦ by
    obtain ⟨σ, -, hσ⟩ := exists_mem_eq_of_forall_mem_orth p (artinSchreierChar p)
      (continuous_artinSchreierChar_apply p) (H := ⊤) (by simp) (Multiplicative.toAdd φ)
      fun q hq ↦ by
        have hq0 : q = 0 := eq_of_forall_artinSchreierChar_eq p fun σ ↦ by
          rw [hq σ (Subgroup.mem_top σ), map_zero]
        rw [hq0, map_zero]
    exact ⟨σ, Multiplicative.toAdd.injective hσ⟩

/-- The character map of `ProPQuotient F p` is surjective. -/
theorem artinSchreierProPChar_surjective : Function.Surjective (artinSchreierProPChar (F := F) p) :=
  fun φ ↦ by
    obtain ⟨σ, hσ⟩ := artinSchreierChar_surjective p φ
    exact ⟨QuotientGroup.mk σ, hσ⟩

/-- The kernel of the character map is the common kernel of the continuous characters of
`Field.absoluteGaloisGroup F` with values in `Multiplicative (ZMod p)`: every such character is an
Artin–Schreier character. -/
theorem ker_artinSchreierChar : (artinSchreierChar (F := F) p).ker =
    ⨅ ψ : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod p),
      (ψ : Field.absoluteGaloisGroup F →* Multiplicative (ZMod p)).ker := by
  ext σ
  simp only [MonoidHom.mem_ker, Subgroup.mem_iInf]
  constructor
  · intro h ψ
    obtain ⟨x, hx⟩ := exists_artinSchreierCharacter_eq p ψ
    have h' := LinearMap.congr_fun (congrArg Multiplicative.toAdd h) (ArtinSchreierQuotient.mk p x)
    rw [artinSchreierChar_apply_mk, toAdd_one, LinearMap.zero_apply, toAdd_eq_zero] at h'
    exact (hx σ).symm.trans h'
  · intro h
    refine Multiplicative.toAdd.injective (LinearMap.ext fun q ↦ ?_)
    obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
    rw [artinSchreierChar_apply_mk, toAdd_one, LinearMap.zero_apply, toAdd_eq_zero]
    exact h (artinSchreierContCharacter p x)

/-- The kernel of the character map of `ProPQuotient F p` is the common kernel of its continuous
characters with values in `Multiplicative (ZMod p)`. -/
theorem ker_artinSchreierProPChar : (artinSchreierProPChar (F := F) p).ker =
    ⨅ ψ : ProPQuotient F p →ₜ* Multiplicative (ZMod p),
      (ψ : ProPQuotient F p →* Multiplicative (ZMod p)).ker := by
  ext τ
  simp only [MonoidHom.mem_ker, Subgroup.mem_iInf]
  constructor
  · intro h ψ
    obtain ⟨q, hq⟩ := (artinSchreierProPDualEquiv (F := F) p).surjective (Additive.ofMul ψ)
    have h' := LinearMap.congr_fun (congrArg Multiplicative.toAdd h) q
    rw [artinSchreierProPChar_apply, hq, toMul_ofMul, toAdd_one, LinearMap.zero_apply,
      toAdd_eq_zero] at h'
    exact h'
  · intro h
    refine Multiplicative.toAdd.injective (LinearMap.ext fun q ↦ ?_)
    rw [artinSchreierProPChar_apply, toAdd_one, LinearMap.zero_apply, toAdd_eq_zero]
    exact h (Additive.toMul (artinSchreierProPDualEquiv p q))

/-- The quotient of `ProPQuotient F p` by the kernel of its character map is the dual of
`ArtinSchreierQuotient F p`. That kernel is the common kernel of the continuous `ZMod p`-valued
characters (`LocalFieldReconstruction.ker_artinSchreierProPChar`), the closed subgroup generated by
the `p`-th powers and the commutators, so that this identifies the maximal abelian quotient of
exponent `p` of `ProPQuotient F p` with the dual ([Abrashkin 2010, §2.2][Abrashkin2010]). -/
def artinSchreierCharEquiv :
    ProPQuotient F p ⧸ (artinSchreierProPChar (F := F) p).ker ≃*
      Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient F p)) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (artinSchreierProPChar_surjective p)

/-- `artinSchreierCharEquiv p` sends the class of `τ` to its linear form. -/
@[simp]
theorem artinSchreierCharEquiv_mk (τ : ProPQuotient F p) :
    artinSchreierCharEquiv p (QuotientGroup.mk τ) = artinSchreierProPChar p τ :=
  rfl

end Image

/-! ## Transposes -/

section Transpose

variable {F F' F'' : Type*} [Field F] [Field F'] [Field F''] (p : ℕ) [Fact p.Prime] [CharP F p]
  [CharP F' p] [CharP F'' p]

/-- The **transpose** of a continuous homomorphism `h : ProPQuotient F p →ₜ* ProPQuotient F' p`: the
linear map `ArtinSchreierQuotient F' p → ArtinSchreierQuotient F p` that is the transpose
`h.continuousZModDualMap` read through Artin–Schreier duality. It is characterized by the pairing
(`LocalFieldReconstruction.artinSchreierProPChar_transpose`,
`LocalFieldReconstruction.eq_artinSchreierTranspose_of_forall`). -/
def artinSchreierTranspose (h : ProPQuotient F p →ₜ* ProPQuotient F' p) :
    ArtinSchreierQuotient F' p →ₗ[ZMod p] ArtinSchreierQuotient F p :=
  (artinSchreierProPDualEquiv p).symm.toLinearMap ∘ₗ h.continuousZModDualMap ∘ₗ
    (artinSchreierProPDualEquiv p).toLinearMap

/-- The pairing of `τ` with the transpose of `q` is the pairing of `h τ` with `q`. -/
theorem artinSchreierProPChar_transpose (h : ProPQuotient F p →ₜ* ProPQuotient F' p)
    (q : ArtinSchreierQuotient F' p) (τ : ProPQuotient F p) :
    (artinSchreierProPChar p τ).toAdd (artinSchreierTranspose p h q) =
      (artinSchreierProPChar p (h τ)).toAdd q := by
  rw [artinSchreierProPChar_apply, artinSchreierProPChar_apply, artinSchreierTranspose,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, ContinuousMonoidHom.toMul_continuousZModDualMap_apply]

/-- The transpose of `h` is the only linear map compatible with the pairing as in
`LocalFieldReconstruction.artinSchreierProPChar_transpose`. -/
theorem eq_artinSchreierTranspose_of_forall (h : ProPQuotient F p →ₜ* ProPQuotient F' p)
    (g : ArtinSchreierQuotient F' p →ₗ[ZMod p] ArtinSchreierQuotient F p)
    (hg : ∀ q τ,
      (artinSchreierProPChar p τ).toAdd (g q) = (artinSchreierProPChar p (h τ)).toAdd q) :
    g = artinSchreierTranspose p h :=
  LinearMap.ext fun q ↦ eq_of_forall_artinSchreierProPChar_eq p fun τ ↦
    (hg q τ).trans (artinSchreierProPChar_transpose p h q τ).symm

/-- In the dual of `ArtinSchreierQuotient F' p`, the form of `h τ` is the transpose of the form of
`τ`. -/
theorem toAdd_artinSchreierProPChar_eq_dualMap (h : ProPQuotient F p →ₜ* ProPQuotient F' p)
    (τ : ProPQuotient F p) :
    (artinSchreierProPChar p (h τ)).toAdd =
      (artinSchreierTranspose p h).dualMap (artinSchreierProPChar p τ).toAdd :=
  LinearMap.ext fun q ↦ by
    rw [LinearMap.dualMap_apply, artinSchreierProPChar_transpose]

/-- The transpose of a composite is the composite of the transposes, in the reverse order. -/
theorem artinSchreierTranspose_comp (h₂ : ProPQuotient F' p →ₜ* ProPQuotient F'' p)
    (h₁ : ProPQuotient F p →ₜ* ProPQuotient F' p) :
    artinSchreierTranspose p (h₂.comp h₁) =
      artinSchreierTranspose p h₁ ∘ₗ artinSchreierTranspose p h₂ :=
  (eq_artinSchreierTranspose_of_forall p _ _ fun q τ ↦ by
    rw [LinearMap.comp_apply, artinSchreierProPChar_transpose, artinSchreierProPChar_transpose]
    rfl).symm

/-- The transpose of the identity is the identity. -/
@[simp]
theorem artinSchreierTranspose_id :
    artinSchreierTranspose p (ContinuousMonoidHom.id (ProPQuotient F p)) = LinearMap.id :=
  (eq_artinSchreierTranspose_of_forall p _ _ fun _ _ ↦ rfl).symm

/-- The transpose of a topological group isomorphism `h : ProPQuotient F p ≃ₜ* ProPQuotient F' p`,
as a linear isomorphism, with inverse the transpose of `h.symm`. -/
def artinSchreierTransposeEquiv (h : ProPQuotient F p ≃ₜ* ProPQuotient F' p) :
    ArtinSchreierQuotient F' p ≃ₗ[ZMod p] ArtinSchreierQuotient F p :=
  LinearEquiv.ofLinearMap (artinSchreierTranspose p h.toContinuousMonoidHom)
    (artinSchreierTranspose p h.symm.toContinuousMonoidHom)
    (LinearMap.ext fun q ↦ eq_of_forall_artinSchreierProPChar_eq p fun τ ↦ by
      simp [artinSchreierProPChar_transpose])
    (LinearMap.ext fun q ↦ eq_of_forall_artinSchreierProPChar_eq p fun τ ↦ by
      simp [artinSchreierProPChar_transpose])

/-- `artinSchreierTransposeEquiv p h` is the transpose of `h`. -/
@[simp]
theorem artinSchreierTransposeEquiv_apply (h : ProPQuotient F p ≃ₜ* ProPQuotient F' p)
    (q : ArtinSchreierQuotient F' p) :
    artinSchreierTransposeEquiv p h q = artinSchreierTranspose p h.toContinuousMonoidHom q :=
  rfl

end Transpose

/-! ## The transpose of the isomorphism induced by a field isomorphism -/

section Conjugation

variable (p : ℕ) [Fact p.Prime] {K₀ K₁ : Type*} [Field K₀] [Field K₁] [CharP K₀ p]
  [CharP K₁ p] {f : K₀ ≃+* K₁} {θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁}
  (hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a))

/-- The linear form of the conjugate of `σ` by `θ` is the form of `σ` composed with the map induced
by `f.symm` ([Abrashkin 2010, §2.1][Abrashkin2010]). -/
theorem artinSchreierChar_conjugate (σ : Field.absoluteGaloisGroup K₀) :
    (artinSchreierChar p (conjugate hθ σ)).toAdd =
      (ArtinSchreierQuotient.map p f.symm.toRingHom).dualMap (artinSchreierChar p σ).toAdd := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
  have h := artinSchreierCharacter_conjugate p hθ (f.symm x) σ
  rw [RingEquiv.apply_symm_apply] at h
  rw [LinearMap.dualMap_apply, ArtinSchreierQuotient.map_mk, artinSchreierChar_apply_mk,
    artinSchreierChar_apply_mk, h]
  rfl

/-- The transpose of the homomorphism `g` of maximal pro-`p` quotients induced by the conjugation by
`θ` is the map induced by `f.symm` ([Abrashkin 2010, §2.1][Abrashkin2010]). The hypothesis `hg` has
the form of the conclusion of the pro-`p` theorem stated in `EqualChar/Reduction.lean`. -/
theorem artinSchreierTranspose_of_mk_conjugate (g : ProPQuotient K₀ p →ₜ* ProPQuotient K₁ p)
    (hg : ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ)) :
    artinSchreierTranspose p g = ArtinSchreierQuotient.map p f.symm.toRingHom :=
  (eq_artinSchreierTranspose_of_forall p g _ fun q τ ↦ by
    induction τ using QuotientGroup.induction_on with
    | H σ =>
      rw [hg, artinSchreierProPChar_mk, artinSchreierProPChar_mk, artinSchreierChar_conjugate p hθ,
        LinearMap.dualMap_apply]).symm

/-- The transpose of the isomorphism `g` of maximal pro-`p` quotients induced by the conjugation by
`θ` is the isomorphism induced by `f.symm` ([Abrashkin 2010, §2.1][Abrashkin2010]). -/
theorem artinSchreierTransposeEquiv_of_mk_conjugate (g : ProPQuotient K₀ p ≃ₜ* ProPQuotient K₁ p)
    (hg : ∀ σ, g (QuotientGroup.mk σ) = QuotientGroup.mk (conjugate hθ σ)) :
    artinSchreierTransposeEquiv p g = ArtinSchreierQuotient.mapEquiv p f.symm :=
  LinearEquiv.toLinearMap_injective
    (artinSchreierTranspose_of_mk_conjugate p hθ g.toContinuousMonoidHom hg)

end Conjugation

/-! ## The inclusion of the maximal pro-`p` quotient of an intermediate field -/

section ProPIncl

variable {K : Type*} [Field K] (L : IntermediateField K (AlgebraicClosure K)) (p : ℕ)

/-- The homomorphism `ProPQuotient L p →* ProPQuotient K p` induced by the inclusion
`absoluteGaloisGroupIncl L` of absolute Galois groups. -/
def proPIncl : ProPQuotient L p →* ProPQuotient K p :=
  QuotientGroup.map (proPKernel L p) (proPKernel K p)
    (absoluteGaloisGroupIncl L : Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K) <| by
      rw [proPKernel_eq_tauCeti, proPKernel_eq_tauCeti]
      exact TauCeti.proPKernel_le_comap _ (absoluteGaloisGroupIncl L).continuous

/-- `proPIncl L p` sends the class of `σ` to the class of `absoluteGaloisGroupIncl L σ`. -/
@[simp]
theorem proPIncl_mk (σ : Field.absoluteGaloisGroup L) :
    proPIncl L p (QuotientGroup.mk σ) = QuotientGroup.mk (absoluteGaloisGroupIncl L σ) :=
  rfl

/-- `proPIncl L p` is continuous. -/
theorem continuous_proPIncl : Continuous (proPIncl L p) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    (QuotientGroup.continuous_mk.comp (absoluteGaloisGroupIncl L).continuous)

end ProPIncl

end LocalFieldReconstruction
