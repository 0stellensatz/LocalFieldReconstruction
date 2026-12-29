module

public import Mathlib
public import LocalFieldReconstruction.Basic
public import LocalFieldReconstruction.LocalField.PadicStructure

/-!
# Descent of an equivariant automorphism of `PadicAlgCl p` to the local fields

Let `K₀` and `K₁` be finite extensions of `ℚ_[p]`, and `α` an isomorphism between their absolute
Galois groups. Through `LocalFieldReconstruction.algebraicClosurePadicEquiv`, both algebraic
closures are `PadicAlgCl p`, `K₀` and `K₁` are its subfields `padicImage K₀ p` and
`padicImage K₁ p`, and `α` is read as an isomorphism between their Galois groups in `PadicAlgCl p`.
A ring automorphism `h` of `PadicAlgCl p` that intertwines the two Galois actions along `α` and
maps `padicImage K₀ p` onto `padicImage K₁ p`, as
`LocalFieldReconstruction.MixedChar.exists_ringEquiv_of_tilt` produces, is read back as a field
isomorphism `f : K₀ ≃+* K₁` with an extension `θ` to the algebraic closures by which every `σ` is
conjugated to `α σ`.

The isomorphism `θ` is `h` read through the two identifications of the algebraic closures with
`PadicAlgCl p`, and `f` is the restriction of `h`, read through `padicImageEquiv`.

## Main statements

* `LocalFieldReconstruction.MixedChar.exists_conjugate_eq_of_padicGaloisEquiv`: the descent, for
  `h` intertwining `padicGaloisEquiv K₀ p σ` and `padicGaloisEquiv K₁ p (α σ)`.
* `LocalFieldReconstruction.MixedChar.exists_conjugate_eq_of_ringEquiv_padicAlgCl`: the same, for
  `h` intertwining the Galois groups of `PadicAlgCl p` along `α` read through `padicGaloisEquiv`,
  the form of `LocalFieldReconstruction.MixedChar.exists_ringEquiv_of_tilt`.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

variable {K₀ K₁ : Type} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀] [Field K₁] [ValuativeRel K₁] [TopologicalSpace K₁]
  [IsNonarchimedeanLocalField K₁] {p : ℕ} [Fact p.Prime] [TauCeti.FinitePadicExtension K₀ p]
  [TauCeti.FinitePadicExtension K₁ p]

/-- An element of `padicImage K p` is the image under `algebraicClosurePadicEquiv K p` of the
corresponding element of `K`. -/
theorem algebraicClosurePadicEquiv_symm_coe {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]
    (y : padicImage K p) :
    (algebraicClosurePadicEquiv K p).symm (y : PadicAlgCl p) =
      algebraMap K (AlgebraicClosure K) ((padicImageEquiv K p).symm y) := by
  rw [AlgEquiv.symm_apply_eq, ← coe_padicImageEquiv, AlgEquiv.apply_symm_apply]

/-- A ring automorphism `h` of `PadicAlgCl p` mapping `padicImage K₀ p` onto `padicImage K₁ p`
that intertwines `padicGaloisEquiv K₀ p σ` with `padicGaloisEquiv K₁ p (α σ)` for every `σ` comes
from a field isomorphism `f : K₀ ≃+* K₁` and an extension `θ` of `f` to the algebraic closures, by
which every `σ` is conjugated to `α σ`. -/
theorem exists_conjugate_eq_of_padicGaloisEquiv
    (α : Field.absoluteGaloisGroup K₀ → Field.absoluteGaloisGroup K₁)
    (h : PadicAlgCl p ≃+* PadicAlgCl p)
    (hh : ∀ σ x, h (padicGaloisEquiv K₀ p σ x) = padicGaloisEquiv K₁ p (α σ) (h x))
    (hK : ∀ x, x ∈ padicImage K₀ p ↔ h x ∈ padicImage K₁ p) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, conjugate hθ σ = α σ := by
  -- the restriction of `h` to `padicImage K₀ p → padicImage K₁ p`
  let e : padicImage K₀ p ≃+* padicImage K₁ p :=
    { toFun := fun x ↦ ⟨h x, (hK x).1 x.property⟩
      invFun := fun y ↦
        ⟨h.symm y, (hK _).2 (by rw [RingEquiv.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x ↦ Subtype.ext (h.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (h.apply_symm_apply y)
      map_mul' := fun x y ↦ Subtype.ext (map_mul h (x : PadicAlgCl p) y)
      map_add' := fun x y ↦ Subtype.ext (map_add h (x : PadicAlgCl p) y) }
  let f : K₀ ≃+* K₁ := (padicImageEquiv K₀ p).toRingEquiv.trans
    (e.trans (padicImageEquiv K₁ p).toRingEquiv.symm)
  let θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    (algebraicClosurePadicEquiv K₀ p).toRingEquiv.trans
      (h.trans (algebraicClosurePadicEquiv K₁ p).symm.toRingEquiv)
  have hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a) := fun a ↦ by
    have he : (e (padicImageEquiv K₀ p a) : PadicAlgCl p) =
        h (algebraicClosurePadicEquiv K₀ p (algebraMap K₀ (AlgebraicClosure K₀) a)) := by
      rw [← coe_padicImageEquiv]
      rfl
    simp only [θ, f, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.toRingEquiv_symm]
    rw [← algebraicClosurePadicEquiv_symm_coe, he]
  refine ⟨f, θ, hθ, fun σ ↦ AlgEquiv.ext fun y ↦ ?_⟩
  change θ (galoisAut σ (θ.symm y)) = galoisAut (α σ) y
  simp only [θ, RingEquiv.trans_apply, RingEquiv.symm_trans_apply, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.toRingEquiv_symm, AlgEquiv.apply_symm_apply,
    ← padicGaloisEquiv_apply_algebraicClosurePadicEquiv, hh, RingEquiv.apply_symm_apply]
  rw [AlgEquiv.symm_apply_eq, AlgEquiv.symm_symm,
    padicGaloisEquiv_apply_algebraicClosurePadicEquiv]

/-- Let `α` be an isomorphism between the absolute Galois groups of `K₀` and `K₁`, and `h` a ring
automorphism of `PadicAlgCl p` mapping `padicImage K₀ p` onto `padicImage K₁ p` that intertwines
each `σ` in the Galois group of `PadicAlgCl p` over `padicImage K₀ p` with its image under `α`
read through `padicGaloisEquiv`, as `LocalFieldReconstruction.MixedChar.exists_ringEquiv_of_tilt`
produces. Then `α` is conjugation by an extension `θ` to the algebraic closures of a field
isomorphism `f : K₀ ≃+* K₁`. -/
theorem exists_conjugate_eq_of_ringEquiv_padicAlgCl
    (α : Field.absoluteGaloisGroup K₀ ≃ₜ* Field.absoluteGaloisGroup K₁)
    (h : PadicAlgCl p ≃+* PadicAlgCl p)
    (hh : ∀ σ x, h (σ x) =
      ((padicGaloisEquiv K₀ p).symm.trans (α.trans (padicGaloisEquiv K₁ p))).toMulEquiv σ (h x))
    (hK : ∀ x, x ∈ padicImage K₀ p ↔ h x ∈ padicImage K₁ p) :
    ∃ f : K₀ ≃+* K₁, ∃ θ : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁,
      ∃ hθ : ∀ a : K₀, θ (algebraMap K₀ _ a) = algebraMap K₁ _ (f a),
        ∀ σ, conjugate hθ σ = α σ := by
  refine exists_conjugate_eq_of_padicGaloisEquiv α h (fun σ x ↦ ?_) hK
  have hσ : ((padicGaloisEquiv K₀ p).symm.trans (α.trans (padicGaloisEquiv K₁ p))).toMulEquiv
      (padicGaloisEquiv K₀ p σ) = padicGaloisEquiv K₁ p (α σ) := by
    simp
  rw [hh, hσ]

end LocalFieldReconstruction.MixedChar
