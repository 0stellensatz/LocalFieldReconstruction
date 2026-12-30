module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.ArtinSchreier.Duality

/-!
# The maximal pro-`p` quotient of class two

For a topological group `G`, the kernel `classTwoKernel p G` of its maximal pro-`p` quotient of
nilpotency class at most two is the intersection of its open normal subgroups `U` such that `G ⧸ U`
is a `p`-group whose third lower central term is trivial, that is, such that `U` contains the third
term `(⊤ : Subgroup G).lowerCentralSeries 2` of the lower central series of `G`. It is closed and
normal, a continuous homomorphism maps it into the kernel of its target, and a topological
isomorphism maps it onto that kernel. A surjective open homomorphism whose kernel lies in it induces
an isomorphism of the quotients.

For a field `F`, `ClassTwoQuotient F p` is the quotient of `Field.absoluteGaloisGroup F` by this
kernel, the Galois group of the maximal `p`-extension of `F` of class at most two; for a local field
it carries the image `classTwoFiltration F p v` of the upper ramification filtration. It is a
quotient of the maximal pro-`p` quotient `ProPQuotient F p`. Every continuous character with values
in `Multiplicative (ZMod p)` factors through it, so that, in characteristic `p`, Artin–Schreier
duality identifies `ArtinSchreierQuotient F p` with its continuous `ZMod p`-dual, and a continuous
homomorphism of class-two quotients has a transpose between Artin–Schreier quotients, as for the
maximal pro-`p` quotient in `LocalFieldReconstruction.EqualChar.ArtinSchreier.Duality`.

## Main definitions

* `LocalFieldReconstruction.classTwoKernel p G`: the kernel of the maximal pro-`p` quotient of class
  at most two of a topological group.
* `LocalFieldReconstruction.classTwoQuotientEquivOfSurjective`: the isomorphism of class-two
  quotients induced by a surjective open homomorphism whose kernel lies in the class-two kernel.
* `LocalFieldReconstruction.ClassTwoQuotient F p`, `LocalFieldReconstruction.classTwoFiltration`:
  the class-two quotient of the absolute Galois group, and the image of the upper ramification
  filtration in it.
* `LocalFieldReconstruction.classTwoProj F p`: the projection from `ProPQuotient F p`.
* `LocalFieldReconstruction.classTwoDualEquiv`: Artin–Schreier duality for the class-two quotient.
* `LocalFieldReconstruction.classTwoChar`: the character map of the class-two quotient.
* `LocalFieldReconstruction.classTwoTranspose`, `LocalFieldReconstruction.classTwoTransposeEquiv`:
  the transpose of a continuous homomorphism of class-two quotients.

## Main statements

* `LocalFieldReconstruction.classTwoKernel_le_comap`, `LocalFieldReconstruction.map_classTwoKernel`:
  functoriality of the class-two kernel.
* `LocalFieldReconstruction.comap_classTwoKernel_of_surjective`: the class-two kernel of a quotient
  by a subgroup of the class-two kernel.
* `LocalFieldReconstruction.classTwoKernel_le_ker`: every continuous `ZMod p`-valued character is
  trivial on the class-two kernel.
* `LocalFieldReconstruction.classTwoChar_transpose`,
  `LocalFieldReconstruction.eq_classTwoTranspose_of_forall`,
  `LocalFieldReconstruction.classTwoTranspose_comp`,
  `LocalFieldReconstruction.classTwoTranspose_id`: the transpose and its functoriality.

## Implementation notes

* A finite `p`-group has nilpotency class at most two exactly when its third lower central term is
  trivial. The quotient `G ⧸ U` has third lower central term the image of that of `G`, so the
  condition on `U` is stated as `(⊤ : Subgroup G).lowerCentralSeries 2 ≤ U`, with no reference to
  nilpotency classes.
* The class-two kernel of the absolute Galois group contains its pro-`p` kernel `proPKernel F p`,
  so `ClassTwoQuotient F p` is also the quotient of `ProPQuotient F p` by the image of the class-two
  kernel. Defining it on the absolute Galois group makes it characteristic, as the class-two kernel
  of any topological group is: a filtered isomorphism of solvable quotients of the absolute Galois
  groups of two fields restricts to class-two quotients of open subgroups through this.
-/

@[expose] public section

noncomputable section

namespace LocalFieldReconstruction

/-! ## The class-two kernel of a topological group -/

section Kernel

variable (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G]

/-- The kernel of the maximal pro-`p` quotient of nilpotency class at most two of a topological
group `G`: the intersection of the open normal subgroups `U` of `G` with `G ⧸ U` a `p`-group and
containing the third lower central term `(⊤ : Subgroup G).lowerCentralSeries 2`. -/
def classTwoKernel : Subgroup G :=
  ⨅ (U : OpenNormalSubgroup G) (_ : IsPGroup p (G ⧸ U.toSubgroup))
    (_ : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ U.toSubgroup), U.toSubgroup

/-- `classTwoKernel p G` is normal, as an intersection of normal subgroups. -/
instance classTwoKernel_normal : (classTwoKernel p G).Normal :=
  Subgroup.normal_iInf_normal fun U ↦ Subgroup.normal_iInf_normal fun _ ↦
    Subgroup.normal_iInf_normal fun _ ↦ U.isNormal'

variable {p G}

/-- An element lies in the class-two kernel when it lies in every open normal subgroup `U` with
`G ⧸ U` a `p`-group and containing the third lower central term. -/
theorem mem_classTwoKernel {x : G} :
    x ∈ classTwoKernel p G ↔ ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup) →
      (⊤ : Subgroup G).lowerCentralSeries 2 ≤ U.toSubgroup → x ∈ U.toSubgroup := by
  simp only [classTwoKernel, Subgroup.mem_iInf]

/-- The class-two kernel lies in every open normal subgroup `U` with `G ⧸ U` a `p`-group and
containing the third lower central term. -/
theorem classTwoKernel_le {U : Subgroup G} (hU : IsOpen (U : Set G)) [U.Normal]
    (hp : IsPGroup p (G ⧸ U)) (h : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ U) :
    classTwoKernel p G ≤ U := fun _ hx ↦
  mem_classTwoKernel.1 hx ⟨⟨U, hU⟩, inferInstance⟩ hp h

/-- The third lower central term lies in the class-two kernel. -/
theorem lowerCentralSeries_two_le_classTwoKernel :
    (⊤ : Subgroup G).lowerCentralSeries 2 ≤ classTwoKernel p G := fun _ hx ↦
  mem_classTwoKernel.2 fun _ _ h ↦ h hx

/-- The class-two kernel is closed, as an intersection of open, hence closed, subgroups. -/
instance isClosed_classTwoKernel [IsTopologicalGroup G] :
    IsClosed (classTwoKernel p G : Set G) := by
  simp only [classTwoKernel, Subgroup.coe_iInf]
  exact isClosed_iInter fun U ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    OpenSubgroup.isClosed U.toOpenSubgroup

omit [TopologicalSpace G] in
/-- The third lower central term of the source of a homomorphism maps into that of its target. -/
theorem lowerCentralSeries_two_le_comap {G' : Type*} [Group G'] (f : G →* G') :
    (⊤ : Subgroup G).lowerCentralSeries 2 ≤ ((⊤ : Subgroup G').lowerCentralSeries 2).comap f := by
  rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_lowerCentralSeries]
  exact Subgroup.lowerCentralSeries_mono 2 le_top

omit [TopologicalSpace G] in
/-- The quotient by the preimage of a subgroup `U` is a `p`-group when the quotient by `U` is. -/
theorem isPGroup_quotient_comap {G' : Type*} [Group G'] (f : G →* G') {U : Subgroup G'}
    [U.Normal] (hU : IsPGroup p (G' ⧸ U)) : IsPGroup p (G ⧸ U.comap f) := by
  intro q
  induction q using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨k, hk⟩ := hU (QuotientGroup.mk (f g))
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk ⊢
  simpa using hk

/-- A continuous homomorphism maps the class-two kernel of its source into that of its target: the
preimage of an open normal subgroup with quotient a `p`-group and containing the third lower central
term is one. -/
theorem classTwoKernel_le_comap {G' : Type*} [Group G'] [TopologicalSpace G'] (f : G →ₜ* G') :
    classTwoKernel p G ≤ (classTwoKernel p G').comap f.toMonoidHom := by
  intro x hx
  rw [Subgroup.mem_comap, mem_classTwoKernel]
  intro U hU h
  have : (U.toSubgroup.comap f.toMonoidHom).Normal := Subgroup.Normal.comap inferInstance _
  exact classTwoKernel_le (U := U.toSubgroup.comap f.toMonoidHom)
    (U.isOpen.preimage f.continuous) (isPGroup_quotient_comap f.toMonoidHom hU)
    ((lowerCentralSeries_two_le_comap f.toMonoidHom).trans (Subgroup.comap_mono h)) hx

/-- A topological isomorphism maps the class-two kernel of its source onto that of its target. -/
theorem map_classTwoKernel {G' : Type*} [Group G'] [TopologicalSpace G'] (e : G ≃ₜ* G') :
    (classTwoKernel p G).map (e : G →* G') = classTwoKernel p G' := by
  refine le_antisymm ?_ fun x hx ↦ ⟨e.symm x, ?_, by simp⟩
  · rw [Subgroup.map_le_iff_le_comap]
    exact classTwoKernel_le_comap e.toContinuousMonoidHom
  · exact classTwoKernel_le_comap e.symm.toContinuousMonoidHom hx

/-- Let `q : G →ₜ* G'` be surjective and open, with kernel inside the class-two kernel of `G`. Then
the class-two kernel of `G` is the preimage of that of `G'`: an open normal subgroup `U` of `G` as
in the definition contains the kernel of `q`, and its image is an open normal subgroup of `G'` as in
the definition, with preimage `U`. -/
theorem comap_classTwoKernel_of_surjective {G' : Type*} [Group G'] [TopologicalSpace G']
    (q : G →ₜ* G') (hs : Function.Surjective q) (ho : IsOpenMap q)
    (hker : q.toMonoidHom.ker ≤ classTwoKernel p G) :
    (classTwoKernel p G').comap q.toMonoidHom = classTwoKernel p G := by
  refine le_antisymm (fun x hx ↦ mem_classTwoKernel.2 fun U hU h ↦ ?_)
    (classTwoKernel_le_comap q)
  have hnorm : (U.toSubgroup.map q.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ hs
  have hpg : IsPGroup p (G' ⧸ U.toSubgroup.map q.toMonoidHom) := by
    intro y
    induction y using QuotientGroup.induction_on with | H y => ?_
    obtain ⟨g, rfl⟩ := hs y
    obtain ⟨k, hk⟩ := hU (QuotientGroup.mk g)
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk ⊢
    exact ⟨g ^ p ^ k, hk, by simp⟩
  have h3 : (⊤ : Subgroup G').lowerCentralSeries 2 ≤ U.toSubgroup.map q.toMonoidHom := by
    rw [← Subgroup.map_top_of_surjective _ hs, ← Subgroup.map_lowerCentralSeries]
    exact Subgroup.map_mono h
  obtain ⟨u, hu, hux⟩ := classTwoKernel_le (ho _ U.isOpen) hpg h3 hx
  have hk : u⁻¹ * x ∈ classTwoKernel p G := hker <| by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hux, inv_mul_cancel]
  simpa using U.toSubgroup.mul_mem hu (mem_classTwoKernel.1 hk U hU h)

/-- The isomorphism of class-two quotients induced by a surjective open homomorphism `q : G →ₜ* G'`
with kernel inside the class-two kernel of `G`. -/
def classTwoQuotientEquivOfSurjective {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] (q : G →ₜ* G') (hs : Function.Surjective q) (ho : IsOpenMap q)
    (hker : q.toMonoidHom.ker ≤ classTwoKernel p G) :
    G ⧸ classTwoKernel p G ≃ₜ* G' ⧸ classTwoKernel p G' :=
  let φ : G →* G' ⧸ classTwoKernel p G' :=
    (QuotientGroup.mk' (classTwoKernel p G')).comp q.toMonoidHom
  have hφs : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective _).comp hs
  have hker' : φ.ker = classTwoKernel p G := by
    rw [← comap_classTwoKernel_of_surjective q hs ho hker, ← MonoidHom.comap_ker,
      QuotientGroup.ker_mk']
  let e : G ⧸ classTwoKernel p G ≃* G' ⧸ classTwoKernel p G' :=
    (QuotientGroup.quotientMulEquivOfEq hker'.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφs)
  have hφc : Continuous φ := QuotientGroup.continuous_mk.comp q.continuous
  have hφo : IsOpenMap φ := QuotientGroup.isOpenMap_coe.comp ho
  have he : ∀ g : G, e (QuotientGroup.mk g) = φ g := fun _ ↦ rfl
  have hec : Continuous e :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (by
      convert hφc using 1
      exact funext he)
  have heo : IsOpenMap e := fun W hW ↦ by
    have : e '' W = φ '' (QuotientGroup.mk ⁻¹' W) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
        exact ⟨g, hw, (he g).symm⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨_, hg, he g⟩
    rw [this]
    exact hφo _ (hW.preimage QuotientGroup.continuous_mk)
  { e with
    continuous_toFun := hec
    continuous_invFun := (e.toEquiv.toHomeomorphOfContinuousOpen hec heo).symm.continuous }

/-- `classTwoQuotientEquivOfSurjective` sends the class of `g` to the class of `q g`. -/
@[simp]
theorem classTwoQuotientEquivOfSurjective_mk {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] (q : G →ₜ* G') (hs : Function.Surjective q) (ho : IsOpenMap q)
    (hker : q.toMonoidHom.ker ≤ classTwoKernel p G) (g : G) :
    classTwoQuotientEquivOfSurjective q hs ho hker (QuotientGroup.mk g) = QuotientGroup.mk (q g) :=
  rfl

end Kernel

/-- Every continuous character `ψ` of a topological group `G` with values in
`Multiplicative (ZMod p)` is trivial on the class-two kernel: its kernel is an open normal subgroup
with quotient a `p`-group, and it contains the commutator subgroup, as the values commute. -/
theorem classTwoKernel_le_ker (p : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    (ψ : G →ₜ* Multiplicative (ZMod p)) :
    classTwoKernel p G ≤ (ψ : G →* Multiplicative (ZMod p)).ker := by
  set φ : G →* Multiplicative (ZMod p) := ψ.toMonoidHom
  refine classTwoKernel_le (U := φ.ker)
    ((isOpen_discrete ({1} : Set (Multiplicative (ZMod p)))).preimage ψ.continuous) ?_ ?_
  · intro g
    induction g using QuotientGroup.induction_on with
    | H σ =>
      refine ⟨1, ?_⟩
      rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_)
      rw [map_pow, toAdd_pow, toAdd_one]
      exact ZModModule.char_nsmul_eq_zero p _
  · refine (Subgroup.lowerCentralSeries_antitone _ (by norm_num : 1 ≤ 2)).trans ?_
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Group.Abelianization.commutator_le_ker φ

/-! ## The class-two quotient of the absolute Galois group -/

section Quotient

variable (F : Type*) [Field F] (p : ℕ)

/-- The maximal pro-`p` quotient of class at most two of `Field.absoluteGaloisGroup F`, with the
quotient topology: the Galois group of the maximal `p`-extension of `F` of class at most two. -/
abbrev ClassTwoQuotient : Type _ :=
  Field.absoluteGaloisGroup F ⧸ classTwoKernel p (Field.absoluteGaloisGroup F)

/-- The image filtration: `classTwoFiltration F p v` is the image in `ClassTwoQuotient F p` of the
upper ramification group `TauCeti.localAbsoluteUpperRamificationGroup F v`. -/
def classTwoFiltration [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    Subgroup (ClassTwoQuotient F p) :=
  (TauCeti.localAbsoluteUpperRamificationGroup F v).map
    (QuotientGroup.mk' (classTwoKernel p (Field.absoluteGaloisGroup F)))

/-- The pro-`p` kernel lies in the class-two kernel. -/
theorem proPKernel_le_classTwoKernel :
    proPKernel F p ≤ classTwoKernel p (Field.absoluteGaloisGroup F) := fun _ hx ↦
  mem_classTwoKernel.2 fun U hU _ ↦ by
    simp only [proPKernel, Subgroup.mem_iInf] at hx
    exact hx U hU

/-- The projection of the maximal pro-`p` quotient onto the class-two quotient. -/
def classTwoProj : ProPQuotient F p →ₜ* ClassTwoQuotient F p where
  toMonoidHom := QuotientGroup.map _ _ (MonoidHom.id _) (proPKernel_le_classTwoKernel F p)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 QuotientGroup.continuous_mk

variable {F p}

/-- `classTwoProj F p` sends the class of `σ` to its class. -/
@[simp]
theorem classTwoProj_mk (σ : Field.absoluteGaloisGroup F) :
    classTwoProj F p (QuotientGroup.mk σ) = QuotientGroup.mk σ :=
  rfl

/-- `classTwoProj F p` is surjective. -/
theorem classTwoProj_surjective : Function.Surjective (classTwoProj F p) := fun x ↦ by
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨QuotientGroup.mk σ, rfl⟩

/-- `classTwoProj F p` maps the filtration of `ProPQuotient F p` onto that of the class-two
quotient. -/
theorem map_proPFiltration_classTwoProj [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (v : TauCeti.LocalFieldsRamification.RamificationIndexDomain) :
    (proPFiltration F p v).map (classTwoProj F p).toMonoidHom = classTwoFiltration F p v := by
  rw [proPFiltration, classTwoFiltration, Subgroup.map_map]
  rfl

end Quotient

/-! ## Characters and Artin–Schreier duality -/

section Duality

variable {F : Type*} [Field F] (p : ℕ)

/-- The projection of `Field.absoluteGaloisGroup F` onto its class-two quotient, as a continuous
homomorphism. -/
def classTwoMk : Field.absoluteGaloisGroup F →ₜ* ClassTwoQuotient F p where
  toMonoidHom := QuotientGroup.mk' _
  continuous_toFun := QuotientGroup.continuous_mk

/-- `classTwoMk p` sends `σ` to its class. -/
@[simp]
theorem classTwoMk_apply (σ : Field.absoluteGaloisGroup F) :
    classTwoMk p σ = QuotientGroup.mk σ :=
  rfl

/-- The descent of a continuous character `ψ` of `Field.absoluteGaloisGroup F` with values in
`Multiplicative (ZMod p)` to the class-two quotient. -/
def classTwoLift (ψ : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod p)) :
    ClassTwoQuotient F p →ₜ* Multiplicative (ZMod p) where
  toMonoidHom := QuotientGroup.lift _ (ψ : Field.absoluteGaloisGroup F →* Multiplicative (ZMod p))
    (classTwoKernel_le_ker p ψ)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ψ.continuous

/-- The descent of `ψ` takes the value `ψ σ` at the class of `σ`. -/
@[simp]
theorem classTwoLift_mk (ψ : Field.absoluteGaloisGroup F →ₜ* Multiplicative (ZMod p))
    (σ : Field.absoluteGaloisGroup F) : classTwoLift p ψ (QuotientGroup.mk σ) = ψ σ :=
  rfl

variable (F) in
/-- **Inflation** for the class-two quotient: precomposition with the projection `classTwoMk p`
identifies the continuous `ZMod p`-dual of `ClassTwoQuotient F p` with that of
`Field.absoluteGaloisGroup F`. The inverse is the descent `LocalFieldReconstruction.classTwoLift`.
-/
def classTwoInflationEquiv :
    TauCeti.continuousZModDual p (ClassTwoQuotient F p) ≃ₗ[ZMod p]
      TauCeti.continuousZModDual p (Field.absoluteGaloisGroup F) where
  __ := (classTwoMk (F := F) p).continuousZModDualMap
  invFun ψ := Additive.ofMul (classTwoLift p (Additive.toMul ψ))
  left_inv χ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun τ ↦ by
    induction τ using QuotientGroup.induction_on with
    | H σ => exact ContinuousMonoidHom.toMul_continuousZModDualMap_apply (classTwoMk p) χ σ
  right_inv ψ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun σ ↦
    ContinuousMonoidHom.toMul_continuousZModDualMap_apply (classTwoMk p) _ σ

/-- Inflation precomposes a character of `ClassTwoQuotient F p` with the projection. -/
@[simp]
theorem classTwoInflationEquiv_apply (χ : TauCeti.continuousZModDual p (ClassTwoQuotient F p))
    (σ : Field.absoluteGaloisGroup F) :
    Additive.toMul (classTwoInflationEquiv F p χ) σ = Additive.toMul χ (QuotientGroup.mk σ) :=
  ContinuousMonoidHom.toMul_continuousZModDualMap_apply (classTwoMk p) χ σ

variable [Fact p.Prime] [CharP F p]

/-- **Artin–Schreier duality for the class-two quotient**: the Artin–Schreier pairing identifies
`ArtinSchreierQuotient F p` with the continuous `ZMod p`-dual of `ClassTwoQuotient F p`. -/
def classTwoDualEquiv :
    ArtinSchreierQuotient F p ≃ₗ[ZMod p] TauCeti.continuousZModDual p (ClassTwoQuotient F p) :=
  (artinSchreierDualEquiv p).trans (classTwoInflationEquiv F p).symm

/-- The image of the class of `x` under `classTwoDualEquiv p` takes the value of the Artin–Schreier
character of `x` at the class of `σ`. -/
theorem classTwoDualEquiv_mk_apply (x : F) (σ : Field.absoluteGaloisGroup F) :
    Additive.toMul (classTwoDualEquiv p (ArtinSchreierQuotient.mk p x)) (QuotientGroup.mk σ) =
      artinSchreierCharacter p x σ := by
  rw [← classTwoInflationEquiv_apply, classTwoDualEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, artinSchreierDualEquiv_mk_apply]

/-- The class-two kernel lies in the kernel of the Artin–Schreier character map. -/
theorem classTwoKernel_le_ker_artinSchreierChar :
    classTwoKernel p (Field.absoluteGaloisGroup F) ≤ (artinSchreierChar (F := F) p).ker :=
  fun σ hσ ↦ MonoidHom.mem_ker.2 <| Multiplicative.toAdd.injective <| LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
    have h : artinSchreierCharacter p x σ = 1 :=
      MonoidHom.mem_ker.1 (classTwoKernel_le_ker p (artinSchreierContCharacter p x) hσ)
    rw [artinSchreierChar_apply_mk, h, toAdd_one, toAdd_one, LinearMap.zero_apply]

/-- The character map of the class-two quotient: the descent of `artinSchreierChar p`, sending the
class of `σ` to the linear form on `ArtinSchreierQuotient F p` of the Artin–Schreier pairing with
`σ`. -/
def classTwoChar :
    ClassTwoQuotient F p →* Multiplicative (Module.Dual (ZMod p) (ArtinSchreierQuotient F p)) :=
  QuotientGroup.lift _ (artinSchreierChar p) (classTwoKernel_le_ker_artinSchreierChar p)

/-- The character map of the class-two quotient takes the value of `artinSchreierChar p` at the
class of `σ`. -/
@[simp]
theorem classTwoChar_mk (σ : Field.absoluteGaloisGroup F) :
    classTwoChar p (QuotientGroup.mk σ) = artinSchreierChar p σ :=
  rfl

/-- Through the projection from `ProPQuotient F p`, the character map of the class-two quotient is
that of the maximal pro-`p` quotient. -/
@[simp]
theorem classTwoChar_classTwoProj (τ : ProPQuotient F p) :
    classTwoChar p (classTwoProj F p τ) = artinSchreierProPChar p τ := by
  induction τ using QuotientGroup.induction_on with
  | H σ => rfl

/-- The linear form `classTwoChar p τ` evaluates the character `classTwoDualEquiv p q` at `τ`. -/
theorem classTwoChar_apply (τ : ClassTwoQuotient F p) (q : ArtinSchreierQuotient F p) :
    (classTwoChar p τ).toAdd q =
      Multiplicative.toAdd (Additive.toMul (classTwoDualEquiv p q) τ) := by
  induction τ using QuotientGroup.induction_on with
  | H σ =>
    obtain ⟨x, rfl⟩ := ArtinSchreierQuotient.mk_surjective p q
    rw [classTwoChar_mk, artinSchreierChar_apply_mk, classTwoDualEquiv_mk_apply]

/-- Two classes with the same linear forms under `classTwoChar p` are equal. -/
theorem eq_of_forall_classTwoChar_eq {q q' : ArtinSchreierQuotient F p}
    (h : ∀ τ, (classTwoChar p τ).toAdd q = (classTwoChar p τ).toAdd q') : q = q' :=
  (classTwoDualEquiv p).injective <| Additive.toMul.injective <|
    ContinuousMonoidHom.ext fun τ ↦
      Multiplicative.toAdd.injective (by simpa only [classTwoChar_apply] using h τ)

end Duality

/-! ## Transposes -/

section Transpose

variable {F F' F'' : Type*} [Field F] [Field F'] [Field F''] (p : ℕ) [Fact p.Prime] [CharP F p]
  [CharP F' p] [CharP F'' p]

/-- The **transpose** of a continuous homomorphism
`h : ClassTwoQuotient F p →ₜ* ClassTwoQuotient F' p`: the linear map
`ArtinSchreierQuotient F' p → ArtinSchreierQuotient F p` that is the transpose
`h.continuousZModDualMap` read through Artin–Schreier duality. It is characterized by the pairing
(`LocalFieldReconstruction.classTwoChar_transpose`,
`LocalFieldReconstruction.eq_classTwoTranspose_of_forall`). -/
def classTwoTranspose (h : ClassTwoQuotient F p →ₜ* ClassTwoQuotient F' p) :
    ArtinSchreierQuotient F' p →ₗ[ZMod p] ArtinSchreierQuotient F p :=
  (classTwoDualEquiv p).symm.toLinearMap ∘ₗ h.continuousZModDualMap ∘ₗ
    (classTwoDualEquiv p).toLinearMap

/-- The pairing of `τ` with the transpose of `q` is the pairing of `h τ` with `q`. -/
theorem classTwoChar_transpose (h : ClassTwoQuotient F p →ₜ* ClassTwoQuotient F' p)
    (q : ArtinSchreierQuotient F' p) (τ : ClassTwoQuotient F p) :
    (classTwoChar p τ).toAdd (classTwoTranspose p h q) = (classTwoChar p (h τ)).toAdd q := by
  rw [classTwoChar_apply, classTwoChar_apply, classTwoTranspose, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, ContinuousMonoidHom.toMul_continuousZModDualMap_apply]

/-- The transpose of `h` is the only linear map compatible with the pairing as in
`LocalFieldReconstruction.classTwoChar_transpose`. -/
theorem eq_classTwoTranspose_of_forall (h : ClassTwoQuotient F p →ₜ* ClassTwoQuotient F' p)
    (g : ArtinSchreierQuotient F' p →ₗ[ZMod p] ArtinSchreierQuotient F p)
    (hg : ∀ q τ, (classTwoChar p τ).toAdd (g q) = (classTwoChar p (h τ)).toAdd q) :
    g = classTwoTranspose p h :=
  LinearMap.ext fun q ↦ eq_of_forall_classTwoChar_eq p fun τ ↦
    (hg q τ).trans (classTwoChar_transpose p h q τ).symm

/-- The transpose of a composite is the composite of the transposes, in the reverse order. -/
theorem classTwoTranspose_comp (h₂ : ClassTwoQuotient F' p →ₜ* ClassTwoQuotient F'' p)
    (h₁ : ClassTwoQuotient F p →ₜ* ClassTwoQuotient F' p) :
    classTwoTranspose p (h₂.comp h₁) = classTwoTranspose p h₁ ∘ₗ classTwoTranspose p h₂ :=
  (eq_classTwoTranspose_of_forall p _ _ fun q τ ↦ by
    rw [LinearMap.comp_apply, classTwoChar_transpose, classTwoChar_transpose]
    rfl).symm

/-- The transpose of the identity is the identity. -/
@[simp]
theorem classTwoTranspose_id :
    classTwoTranspose p (ContinuousMonoidHom.id (ClassTwoQuotient F p)) = LinearMap.id :=
  (eq_classTwoTranspose_of_forall p _ _ fun _ _ ↦ rfl).symm

/-- The transpose of a topological group isomorphism
`h : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F' p`, as a linear isomorphism, with inverse the
transpose of `h.symm`. -/
def classTwoTransposeEquiv (h : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F' p) :
    ArtinSchreierQuotient F' p ≃ₗ[ZMod p] ArtinSchreierQuotient F p :=
  LinearEquiv.ofLinearMap (classTwoTranspose p h.toContinuousMonoidHom)
    (classTwoTranspose p h.symm.toContinuousMonoidHom)
    (LinearMap.ext fun q ↦ eq_of_forall_classTwoChar_eq p fun τ ↦ by
      simp [classTwoChar_transpose])
    (LinearMap.ext fun q ↦ eq_of_forall_classTwoChar_eq p fun τ ↦ by
      simp [classTwoChar_transpose])

/-- `classTwoTransposeEquiv p h` is the transpose of `h`. -/
@[simp]
theorem classTwoTransposeEquiv_apply (h : ClassTwoQuotient F p ≃ₜ* ClassTwoQuotient F' p)
    (q : ArtinSchreierQuotient F' p) :
    classTwoTransposeEquiv p h q = classTwoTranspose p h.toContinuousMonoidHom q :=
  rfl

end Transpose

end LocalFieldReconstruction
