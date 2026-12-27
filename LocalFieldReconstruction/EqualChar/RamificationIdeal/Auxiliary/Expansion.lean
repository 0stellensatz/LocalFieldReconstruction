module

public import Mathlib
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Criterion
public import LocalFieldReconstruction.EqualChar.RamificationIdeal.Auxiliary.Parameters

/-!
# The expansion of ω in the Laurent model

Let `K` be a nonarchimedean local field of characteristic `p` with uniformizer `π`, let `P` be the
parameters of the auxiliary field K₁ = `AuxField K π P`, and let `d` be Magnus data of `K` with
uniformizer `π`. Over O′ = `auxCoeff π P M`, the element X = `auxX π P M d 1` satisfies (σ^M e)(1 +
σX) = (1 + X)(σ^(M+N*) e₁) (`LocalFieldReconstruction.auxX_equation`), where σ^M e =
`auxFrobE π P M d` and σ^(M+N*) e₁ = `auxTwistE π P M d`. This file sets up the first part of
Abrashkin's study of X ([Abrashkin 2010, §§4.4–4.5][Abrashkin2010]): the element ω = σ^M e −
σ^(M+N*) e₁, the identities (4.2) and (4.3) for X − σX, the expansion ω = Σ_s σ^(M−s) ω_s, and the
split (4.4) of each ω_s.

The computation is done in the Laurent model 𝓛: the word series in the letters `MagnusLetter p N0`
over `(WittVector p k)⸨X⸩`, for a commutative ring `k` of characteristic `p`, with the Frobenius σ_𝓛
= `WordSeries.map (laurentFrobenius p k)`. For `k` the residue field `𝓀[K]`, the ring homomorphism
Λ₁ = `WordSeries.map (auxLaurent π P M)` to the word series over O′ takes σ_𝓛 to the Frobenius of
O′, its image is fixed by Γ₁ = `auxGaloisGroup π P`, and it sends the lifts Ẽ, 1 + ẽ₁′ and ω̃ below
to σ^M e, σ^(M+N*) e₁ and ω.

## Main definitions

* `LocalFieldReconstruction.auxExpand k P`: the substitution of X ^ m* for X, where m* = `P.mstar`.
* `LocalFieldReconstruction.auxFrobEL`, `LocalFieldReconstruction.auxTwistEL`,
  `LocalFieldReconstruction.auxOmega`: the lifts Ẽ, 1 + ẽ₁′ and ω̃ = Ẽ − (1 + ẽ₁′) to 𝓛.
* `LocalFieldReconstruction.auxOmegaS P α s`, `LocalFieldReconstruction.auxOmegaPart P α Z s`: the
  series ω_s, and its terms at the letters `MagnusLetter.mk a r` with `(a, s) ∈ Z`.

## Main statements

* `LocalFieldReconstruction.sub_eq_of_mul_one_add_eq`,
  `LocalFieldReconstruction.sub_eq_of_mul_one_add_eq_of_mul_mul_eq_zero`: (4.2) and (4.3).
* `LocalFieldReconstruction.auxOmega_eq_sum`: ω̃ = Σ_s σ_𝓛^(M−s) ω_s.
* `LocalFieldReconstruction.auxOmegaS_eq_add`,
  `LocalFieldReconstruction.auxOmegaPart_inter_add_diff`,
  `LocalFieldReconstruction.exists_coeff_auxOmegaPart_eq_X_pow_mul`,
  `LocalFieldReconstruction.exists_coeff_auxOmegaS_mk_eq_pow_mul`: the split (4.4).
* `LocalFieldReconstruction.map_auxLaurent_auxOmega`,
  `LocalFieldReconstruction.map_auxLaurent_iterate_map_laurentFrobenius`,
  `LocalFieldReconstruction.map_auxAction_map_auxLaurent`: the properties of Λ₁ above.

## Implementation notes

* The computation is done neither over O′ nor in a quotient by the cube of the augmentation ideal,
  but in 𝓛, where σ_𝓛 acts on the coefficients only: the paper's shift D_{an} ↦ D_{a,n+1} is the
  Frobenius on the `WittVector p k` part of the coefficients
  (`LocalFieldReconstruction.coeffFrobenius_D`). The series of 𝓛 are defined and compared letter by
  letter (`LocalFieldReconstruction.magnusElement`, `LocalFieldReconstruction.ext_magnusLetter`): no
  infinite sum over the letters is formed. Nothing on the side of 𝓛 involves `K`: Theorem B takes
  `k = 𝓀[K]`, `α = d.α` and `α₀ = d.α₀`.
* The coefficients of 1 + ẽ₁′ at `MagnusLetter.mk a r` and at `MagnusLetter.zero` are written
  with σ^M(α_r) and σ^M(α₀), not with σ^(M+N*): the two agree when `N0` divides `P.Nstar`, which
  `LocalFieldReconstruction.map_auxLaurent_auxTwistEL` assumes. Since `auxFrobEL` uses σ^M(α₀) at
  `MagnusLetter.zero` too, the terms with a = 0 cancel in ω̃, as
  `LocalFieldReconstruction.coeff_auxOmega_zero` states ([Abrashkin 2010, §4.4][Abrashkin2010]).
* In (4.3) the augmentation ideal is replaced by an additive subgroup `𝔍` all of whose triple
  products vanish: the image of an ideal under the reduction `LocalFieldReconstruction.levelExtend`,
  which is not surjective, need not be an ideal.
* The linear coefficient of E_s(a, ·) = `P.auxEs a s` is p^s a
  (`LocalFieldReconstruction.AuxData.coeff_one_auxEs`); the paper's (2) omits the factor a
  ([Abrashkin 2010, §4.5][Abrashkin2010]).
* The terms of ω_s with p^s a < v0 are divisible by a high power of X only for `a ≤ C`: for `a > C`
  the exponent m* − a p^s q can be negative. The paper works at level `C`, where the letters with
  `a > C` vanish.

## References

* [Abrashkin2010] V. A. Abrashkin, *Modified proof of a local analogue of the Grothendieck
  conjecture*, J. Théor. Nombres Bordeaux **22** (2010), no. 1, 1–50.
-/

@[expose] public section

noncomputable section

open ValuativeRel
open scoped LaurentSeries PowerSeries

namespace LocalFieldReconstruction

open TauCeti (WordSeries)

/-! ## The identities (4.2) and (4.3) -/

section Identities

variable {R : Type*} [Ring R] {E F X Y : R}

/-- If `E * (1 + Y) = (1 + X) * F`, then `X - Y` is `E - F` plus `(E - 1) * Y` minus `X * (F - 1)`.
For E = σ^M e, F = σ^(M+N*) e₁ and Y = σX, this is the identity (4.2) of the paper, X − σX = ω +
(σ^M e − 1)σX − X(σ^(M+N*) e₁ − 1) with ω = E − F ([Abrashkin 2010, §4.4][Abrashkin2010]). -/
theorem sub_eq_of_mul_one_add_eq (h : E * (1 + Y) = (1 + X) * F) :
    X - Y = (E - F) + (E - 1) * Y - X * (F - 1) := by
  rw [← sub_eq_zero, show X - Y - ((E - F) + (E - 1) * Y - X * (F - 1)) =
    (1 + X) * F - E * (1 + Y) by noncomm_ring, h, sub_self]

/-- If `E * (1 + Y) = (1 + X) * F`, and `X`, `Y`, ω = `E - F` and e = `F - 1` lie in an additive
subgroup `𝔍` all of whose triple products vanish, then X − Y = ω + ωY − (Ye − eY) − ωe: the identity
(4.3) of the paper, modulo the cube of the augmentation ideal
([Abrashkin 2010, §4.4][Abrashkin2010]). -/
theorem sub_eq_of_mul_one_add_eq_of_mul_mul_eq_zero (h : E * (1 + Y) = (1 + X) * F)
    {𝔍 : AddSubgroup R} (h𝔍 : ∀ a ∈ 𝔍, ∀ b ∈ 𝔍, ∀ c ∈ 𝔍, a * b * c = 0) (hX : X ∈ 𝔍)
    (hY : Y ∈ 𝔍) (hω : E - F ∈ 𝔍) (he : F - 1 ∈ 𝔍) :
    X - Y = (E - F) + (E - F) * Y - (Y * (F - 1) - (F - 1) * Y) - (E - F) * (F - 1) := by
  have h42 := sub_eq_of_mul_one_add_eq h
  calc X - Y = (E - F) + (E - 1) * Y - ((X - Y) + Y) * (F - 1) := by rw [sub_add_cancel, ← h42]
    _ = (E - F) + (E - F) * Y - (Y * (F - 1) - (F - 1) * Y) - (E - F) * (F - 1) -
          ((E - F) * Y * (F - 1) + (F - 1) * Y * (F - 1) - X * (F - 1) * (F - 1)) := by
      rw [h42]
      noncomm_ring
    _ = _ := by
      rw [h𝔍 _ hω _ hY _ he, h𝔍 _ he _ hY _ he, h𝔍 _ hX _ he _ he]
      simp only [add_zero, sub_zero]

end Identities

/-! ## Word series supported on the letters -/

section Letters

/-- The word series with coefficient `f x` at the letter `x` and `0` at every other word. -/
def letterSeries {ι R : Type*} [Zero R] (f : ι → R) : WordSeries ι R :=
  WordSeries.mk fun w ↦
    match w.toList with
    | [x] => f x
    | _ => 0

variable {ι R : Type*} [Semiring R]

private theorem coeff_one_letterSeries (f : ι → R) :
    WordSeries.coeff 1 (letterSeries f) = 0 := by
  rw [letterSeries, WordSeries.coeff_mk, FreeMonoid.toList_one]

private theorem coeff_of_letterSeries (f : ι → R) (x : ι) :
    WordSeries.coeff (FreeMonoid.of x) (letterSeries f) = f x := by
  rw [letterSeries, WordSeries.coeff_mk, FreeMonoid.toList_of]

private theorem coeff_letterSeries_of_two_le (f : ι → R) {w : FreeMonoid ι}
    (hw : 2 ≤ w.toList.length) : WordSeries.coeff w (letterSeries f) = 0 := by
  rw [letterSeries, WordSeries.coeff_mk]
  split <;> simp_all

/-- The coefficients of the iterates of a coefficientwise map. -/
private theorem coeff_iterate_map (φ : R →+* R) (n : ℕ) (w : FreeMonoid ι) (f : WordSeries ι R) :
    WordSeries.coeff w ((⇑(WordSeries.map φ))^[n] f) = (⇑φ)^[n] (WordSeries.coeff w f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', WordSeries.coeff_map, ih]

variable {p N0 : ℕ}

omit [Semiring R] in
/-- Two word series in the letters `MagnusLetter p N0` are equal when their coefficients agree at
the empty word, at the letters `MagnusLetter.mk a r` and `MagnusLetter.zero`, and at the words of
length at least `2`. -/
theorem ext_magnusLetter {f g : WordSeries (MagnusLetter p N0) R}
    (h1 : WordSeries.coeff 1 f = WordSeries.coeff 1 g)
    (hmk : ∀ a r, WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) f =
      WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) g)
    (hzero : WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) f =
      WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) g)
    (h2 : ∀ w : FreeMonoid (MagnusLetter p N0), 2 ≤ w.toList.length →
      WordSeries.coeff w f = WordSeries.coeff w g) : f = g := by
  refine WordSeries.ext fun w ↦ ?_
  rcases hw : w.toList with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact (FreeMonoid.ext hw : w = 1) ▸ h1
  · rw [show w = FreeMonoid.of x from FreeMonoid.ext hw]
    rcases x with ⟨a, r⟩ | ⟨⟨⟩⟩
    · exact hmk a r
    · exact hzero
  · exact h2 w (by rw [hw]; simp)

end Letters

/-! ## The substitution of X ^ m* -/

section Expand

variable {p : ℕ} [hp : Fact p.Prime] (k : Type*) [CommRing k] [CharP k p] (P : AuxData p)

/-- The ring homomorphism from the power series over `ℤ_[p]` to the Laurent series over the Witt
vectors of `k` that substitutes X ^ m* for X, where m* = `P.mstar`, and maps the coefficients by
`algebraMap ℤ_[p] (WittVector p k)`: a series in the paper's argument Θ* = t₁^(m*)
([Abrashkin 2010, §4.4][Abrashkin2010]). -/
def auxExpand : PowerSeries ℤ_[p] →+* (WittVector p k)⸨X⸩ :=
  (HahnSeries.ofPowerSeries ℤ (WittVector p k)).comp
    ((PowerSeries.expand (R := WittVector p k) P.mstar P.mstar_pos.ne').toRingHom.comp
      (PowerSeries.map (algebraMap ℤ_[p] (WittVector p k))))

variable {k P}

/-- `auxExpand k P f` is the image of `f` in the Laurent series, with X ^ m* substituted for X. -/
theorem auxExpand_apply (f : PowerSeries ℤ_[p]) :
    auxExpand k P f = HahnSeries.ofPowerSeries ℤ (WittVector p k)
      (PowerSeries.expand P.mstar P.mstar_pos.ne'
        (PowerSeries.map (algebraMap ℤ_[p] (WittVector p k)) f)) :=
  rfl

/-- Two expansions commute. -/
private theorem expand_expand_comm {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f : PowerSeries R) :
    PowerSeries.expand a ha (PowerSeries.expand b hb f) =
      PowerSeries.expand b hb (PowerSeries.expand a ha f) := by
  rw [← PowerSeries.expand_mul, ← PowerSeries.expand_mul]
  simp only [mul_comm a b]

/-- `laurentFrobenius p k` acts on the image of `auxExpand k P` as the substitution of X ^ p for X
on the power series over `ℤ_[p]`: the Frobenius fixes the coefficients in `ℤ_[p]`. -/
theorem laurentFrobenius_auxExpand (f : PowerSeries ℤ_[p]) :
    laurentFrobenius p k (auxExpand k P f) =
      auxExpand k P (PowerSeries.expand p hp.out.ne_zero f) := by
  have hσ : (WittVector.frobenius : WittVector p k →+* WittVector p k).comp
      (algebraMap ℤ_[p] (WittVector p k)) = algebraMap ℤ_[p] (WittVector p k) :=
    RingHom.ext WittVector.frobenius_algebraMap
  rw [auxExpand_apply, auxExpand_apply, laurentFrobenius_ofPowerSeries,
    PowerSeries.expandMap_apply]
  simp only [PowerSeries.map_expand]
  rw [← RingHom.comp_apply (PowerSeries.map _) (PowerSeries.map _), ← PowerSeries.map_comp, hσ,
    expand_expand_comm (a := p) (b := P.mstar)]

/-- The `u`-th iterate of `laurentFrobenius p k` acts on the image of `auxExpand k P` as the
substitution of X ^ (p ^ u) for X on the power series over `ℤ_[p]`. -/
theorem iterate_laurentFrobenius_auxExpand (u : ℕ) (f : PowerSeries ℤ_[p]) :
    (laurentFrobenius p k)^[u] (auxExpand k P f) =
      auxExpand k P (PowerSeries.expand (p ^ u) (pow_ne_zero u hp.out.ne_zero) f) := by
  induction u with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, PowerSeries.expand_one_apply]
  | succ u ih =>
    rw [Function.iterate_succ_apply', ih, laurentFrobenius_auxExpand, ← PowerSeries.expand_mul]
    simp only [← pow_succ']

omit [CharP k p] in
/-- The iterates of `laurentFrobenius p k` on the constants. -/
private theorem iterate_laurentFrobenius_C (u : ℕ) (w : WittVector p k) :
    (laurentFrobenius p k)^[u] (HahnSeries.C w) = HahnSeries.C (WittVector.frobenius^[u] w) := by
  rw [HahnSeries.C_apply, HahnSeries.C_apply, iterate_laurentFrobenius_single, mul_zero]

end Expand

/-! ## The lifts of σ^M e, σ^(M+N*) e₁ and ω -/

section Series

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] (P : AuxData p) (M : ℕ)
  {N0 : ℕ} (α : Fin N0 → WittVector p k) (α₀ : WittVector p k)

/-- The lift Ẽ of σ^M e to the Laurent model: the word series with coefficient `1` at the empty
word, σ^M(α_r) t₁^(−a q p^M) E(a, Θ*)^(p^M) at the letter `MagnusLetter.mk a r`, σ^M(α₀) at the
letter `MagnusLetter.zero`, and `0` at the longer words, where E(a, ·) = `P.auxE a`
([Abrashkin 2010, §4.4][Abrashkin2010]). -/
def auxFrobEL : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  magnusElement (Sum.elim
    (fun ar ↦ HahnSeries.C (WittVector.frobenius^[M] (α ar.2)) *
      (HahnSeries.single (-((ar.1 * P.q * p ^ M : ℕ) : ℤ)) 1 *
        auxExpand k P (P.auxE ar.1) ^ p ^ M))
    fun _ ↦ HahnSeries.C (WittVector.frobenius^[M] α₀))

/-- The lift 1 + ẽ₁′ of σ^(M+N*) e₁ to the Laurent model: the word series with coefficient `1` at
the empty word, σ^M(α_r) t₁^(−a q p^M) at the letter `MagnusLetter.mk a r`, σ^M(α₀) at the letter
`MagnusLetter.zero`, and `0` at the longer words ([Abrashkin 2010, §4.4][Abrashkin2010]). -/
def auxTwistEL : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  magnusElement (Sum.elim
    (fun ar ↦ HahnSeries.C (WittVector.frobenius^[M] (α ar.2)) *
      HahnSeries.single (-((ar.1 * P.q * p ^ M : ℕ) : ℤ)) 1)
    fun _ ↦ HahnSeries.C (WittVector.frobenius^[M] α₀))

/-- The lift ω̃ = Ẽ − (1 + ẽ₁′) of ω = σ^M e − σ^(M+N*) e₁ to the Laurent model
([Abrashkin 2010, §4.4][Abrashkin2010]). -/
def auxOmega : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  auxFrobEL P M α α₀ - auxTwistEL P M α α₀

/-- The series ω_s of the paper: the word series with coefficient σ^s(α_r) t₁^(−a q p^s) E_s(a, Θ*)
at the letter `MagnusLetter.mk a r` and `0` at every other word, where E_s(a, ·) = `P.auxEs a s`
([Abrashkin 2010, §4.5][Abrashkin2010]). -/
def auxOmegaS (s : ℕ) : WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  letterSeries (Sum.elim
    (fun ar ↦ HahnSeries.C (WittVector.frobenius^[s] (α ar.2)) *
      (HahnSeries.single (-((ar.1 * P.q * p ^ s : ℕ) : ℤ)) 1 * auxExpand k P (P.auxEs ar.1 s)))
    fun _ ↦ 0)

open Classical in
/-- The terms of ω_s = `auxOmegaS P α s` at the letters `MagnusLetter.mk a r` with `(a, s) ∈ Z`.
When `Z` is the set of the pairs with a ≤ C and p^s a < v0, these are the terms γ_s of the split
(4.4), and `Zᶜ` gives the terms β_s: those with p^s a ≥ v0, and those whose letters have level above
C, which vanish at level C ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
def auxOmegaPart (Z : Set (PrimeToPNat p × ℕ)) (s : ℕ) :
    WordSeries (MagnusLetter p N0) (WittVector p k)⸨X⸩ :=
  letterSeries (Sum.elim
    (fun ar ↦ if (ar.1, s) ∈ Z then
      WordSeries.coeff (FreeMonoid.of (Sum.inl ar : MagnusLetter p N0)) (auxOmegaS P α s) else 0)
    fun _ ↦ 0)

/-! ### The coefficients -/

/-- Ẽ = `auxFrobEL P M α α₀` has coefficient `1` at the empty word. -/
@[simp]
theorem coeff_one_auxFrobEL : WordSeries.coeff 1 (auxFrobEL P M α α₀) = 1 :=
  coeff_one_magnusElement _

/-- The coefficient of Ẽ at `MagnusLetter.mk a r` is σ^M(α_r) t₁^(−a q p^M) E(a, Θ*)^(p^M). -/
@[simp]
theorem coeff_auxFrobEL_mk (a : PrimeToPNat p) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxFrobEL P M α α₀) =
      HahnSeries.C (WittVector.frobenius^[M] (α r)) *
        (HahnSeries.single (-((a * P.q * p ^ M : ℕ) : ℤ)) 1 * auxExpand k P (P.auxE a) ^ p ^ M) :=
  coeff_of_magnusElement _ _

/-- The coefficient of Ẽ at the letter `MagnusLetter.zero` is σ^M(α₀). -/
@[simp]
theorem coeff_auxFrobEL_zero :
    WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxFrobEL P M α α₀) =
      HahnSeries.C (WittVector.frobenius^[M] α₀) :=
  coeff_of_magnusElement _ _

/-- The coefficients of Ẽ at the words of length at least `2` are `0`. -/
theorem coeff_auxFrobEL_of_two_le {w : FreeMonoid (MagnusLetter p N0)}
    (hw : 2 ≤ w.toList.length) : WordSeries.coeff w (auxFrobEL P M α α₀) = 0 :=
  coeff_magnusElement_of_two_le _ hw

omit [CharP k p] in
/-- 1 + ẽ₁′ = `auxTwistEL P M α α₀` has coefficient `1` at the empty word. -/
@[simp]
theorem coeff_one_auxTwistEL : WordSeries.coeff 1 (auxTwistEL P M α α₀) = 1 :=
  coeff_one_magnusElement _

omit [CharP k p] in
/-- The coefficient of 1 + ẽ₁′ at `MagnusLetter.mk a r` is σ^M(α_r) t₁^(−a q p^M). -/
@[simp]
theorem coeff_auxTwistEL_mk (a : PrimeToPNat p) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxTwistEL P M α α₀) =
      HahnSeries.C (WittVector.frobenius^[M] (α r)) *
        HahnSeries.single (-((a * P.q * p ^ M : ℕ) : ℤ)) 1 :=
  coeff_of_magnusElement _ _

omit [CharP k p] in
/-- The coefficient of 1 + ẽ₁′ at the letter `MagnusLetter.zero` is σ^M(α₀). -/
@[simp]
theorem coeff_auxTwistEL_zero :
    WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxTwistEL P M α α₀) =
      HahnSeries.C (WittVector.frobenius^[M] α₀) :=
  coeff_of_magnusElement _ _

omit [CharP k p] in
/-- The coefficients of 1 + ẽ₁′ at the words of length at least `2` are `0`. -/
theorem coeff_auxTwistEL_of_two_le {w : FreeMonoid (MagnusLetter p N0)}
    (hw : 2 ≤ w.toList.length) : WordSeries.coeff w (auxTwistEL P M α α₀) = 0 :=
  coeff_magnusElement_of_two_le _ hw

/-- ω̃ = `auxOmega P M α α₀` has coefficient `0` at the empty word. -/
@[simp]
theorem coeff_one_auxOmega : WordSeries.coeff 1 (auxOmega P M α α₀) = 0 := by
  rw [auxOmega, WordSeries.coeff_sub, coeff_one_auxFrobEL, coeff_one_auxTwistEL, sub_self]

/-- The coefficient of ω̃ at `MagnusLetter.mk a r` is σ^M(α_r) t₁^(−a q p^M) (E(a, Θ*)^(p^M) − 1)
([Abrashkin 2010, §4.4][Abrashkin2010]). -/
@[simp]
theorem coeff_auxOmega_mk (a : PrimeToPNat p) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxOmega P M α α₀) =
      HahnSeries.C (WittVector.frobenius^[M] (α r)) *
        (HahnSeries.single (-((a * P.q * p ^ M : ℕ) : ℤ)) 1 *
          (auxExpand k P (P.auxE a) ^ p ^ M - 1)) := by
  rw [auxOmega, WordSeries.coeff_sub, coeff_auxFrobEL_mk, coeff_auxTwistEL_mk, mul_sub_one, mul_sub]

/-- ω̃ has no term at the letter `MagnusLetter.zero`: the terms with a = 0 of Ẽ and of 1 + ẽ₁′
cancel ([Abrashkin 2010, §4.4][Abrashkin2010]). -/
@[simp]
theorem coeff_auxOmega_zero :
    WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxOmega P M α α₀) = 0 := by
  rw [auxOmega, WordSeries.coeff_sub, coeff_auxFrobEL_zero, coeff_auxTwistEL_zero, sub_self]

/-- The coefficients of ω̃ at the words of length at least `2` are `0`. -/
theorem coeff_auxOmega_of_two_le {w : FreeMonoid (MagnusLetter p N0)}
    (hw : 2 ≤ w.toList.length) : WordSeries.coeff w (auxOmega P M α α₀) = 0 := by
  rw [auxOmega, WordSeries.coeff_sub, coeff_auxFrobEL_of_two_le P M α α₀ hw,
    coeff_auxTwistEL_of_two_le P M α α₀ hw, sub_self]

/-- ω_s = `auxOmegaS P α s` has coefficient `0` at the empty word. -/
@[simp]
theorem coeff_one_auxOmegaS (s : ℕ) : WordSeries.coeff 1 (auxOmegaS P α s) = 0 :=
  coeff_one_letterSeries _

/-- The coefficient of ω_s at `MagnusLetter.mk a r` is σ^s(α_r) t₁^(−a q p^s) E_s(a, Θ*). -/
@[simp]
theorem coeff_auxOmegaS_mk (s : ℕ) (a : PrimeToPNat p) (r : Fin N0) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxOmegaS P α s) =
      HahnSeries.C (WittVector.frobenius^[s] (α r)) *
        (HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) 1 * auxExpand k P (P.auxEs a s)) :=
  coeff_of_letterSeries _ _

/-- The coefficient of ω_s at the letter `MagnusLetter.zero` is `0`. -/
@[simp]
theorem coeff_auxOmegaS_zero (s : ℕ) :
    WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxOmegaS P α s) = 0 :=
  coeff_of_letterSeries _ _

/-- The coefficients of ω_s at the words of length at least `2` are `0`. -/
theorem coeff_auxOmegaS_of_two_le (s : ℕ) {w : FreeMonoid (MagnusLetter p N0)}
    (hw : 2 ≤ w.toList.length) : WordSeries.coeff w (auxOmegaS P α s) = 0 :=
  coeff_letterSeries_of_two_le _ hw

/-- `auxOmegaPart P α Z s` has coefficient `0` at the empty word. -/
@[simp]
theorem coeff_one_auxOmegaPart (Z : Set (PrimeToPNat p × ℕ)) (s : ℕ) :
    WordSeries.coeff 1 (auxOmegaPart P α Z s) = 0 :=
  coeff_one_letterSeries _

/-- At a letter `MagnusLetter.mk a r` with `(a, s) ∈ Z`, the coefficient of `auxOmegaPart P α Z s`
is that of ω_s. -/
theorem coeff_auxOmegaPart_mk_of_mem {Z : Set (PrimeToPNat p × ℕ)} {s : ℕ} {a : PrimeToPNat p}
    (r : Fin N0) (h : (a, s) ∈ Z) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxOmegaPart P α Z s) =
      WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxOmegaS P α s) :=
  (coeff_of_letterSeries _ _).trans (ite_eq_left h)

/-- At a letter `MagnusLetter.mk a r` with `(a, s) ∉ Z`, the coefficient of `auxOmegaPart P α Z s`
is `0`. -/
theorem coeff_auxOmegaPart_mk_of_notMem {Z : Set (PrimeToPNat p × ℕ)} {s : ℕ}
    {a : PrimeToPNat p} (r : Fin N0) (h : (a, s) ∉ Z) :
    WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxOmegaPart P α Z s) = 0 :=
  (coeff_of_letterSeries _ _).trans (ite_eq_right h)

/-- The coefficient of `auxOmegaPart P α Z s` at the letter `MagnusLetter.zero` is `0`. -/
@[simp]
theorem coeff_auxOmegaPart_zero (Z : Set (PrimeToPNat p × ℕ)) (s : ℕ) :
    WordSeries.coeff (FreeMonoid.of MagnusLetter.zero) (auxOmegaPart P α Z s) = 0 :=
  coeff_of_letterSeries _ _

/-- The coefficients of `auxOmegaPart P α Z s` at the words of length at least `2` are `0`. -/
theorem coeff_auxOmegaPart_of_two_le (Z : Set (PrimeToPNat p × ℕ)) (s : ℕ)
    {w : FreeMonoid (MagnusLetter p N0)} (hw : 2 ≤ w.toList.length) :
    WordSeries.coeff w (auxOmegaPart P α Z s) = 0 :=
  coeff_letterSeries_of_two_le _ hw

/-! ### The expansion of ω̃ -/

/-- The expansion ω̃ = Σ_s σ_𝓛^(M−s) ω_s over `s ≤ M`: at the letter `MagnusLetter.mk a r` it is the
telescoping identity `LocalFieldReconstruction.AuxData.auxE_pow_sub_one_eq_sum` for E(a, ·)^(p^M) −
1, since σ_𝓛 raises t₁ to the power `p`, acts by the Frobenius on `WittVector p k` and fixes the
coefficients in `ℤ_[p]` ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem auxOmega_eq_sum :
    auxOmega P M α α₀ = ∑ s ∈ Finset.range (M + 1),
      (⇑(WordSeries.map (laurentFrobenius p k)))^[M - s] (auxOmegaS P α s) := by
  refine ext_magnusLetter ?_ (fun a r ↦ ?_) ?_ fun w hw ↦ ?_
  · simp [WordSeries.coeff_sum, coeff_iterate_map]
  · have key : ∀ s ∈ Finset.range (M + 1),
        WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r))
          ((⇑(WordSeries.map (laurentFrobenius p k)))^[M - s] (auxOmegaS P α s)) =
        HahnSeries.C (WittVector.frobenius^[M] (α r)) *
          (HahnSeries.single (-((a * P.q * p ^ M : ℕ) : ℤ)) 1 *
            auxExpand k P (PowerSeries.expand (p ^ (M - s)) (pow_ne_zero _ hp.out.ne_zero)
              (P.auxEs a s))) := by
      intro s hs
      have hsM : s ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      have he : (p : ℤ) ^ (M - s) * -((a * P.q * p ^ s : ℕ) : ℤ) =
          -((a * P.q * p ^ M : ℕ) : ℤ) := by
        rw [show p ^ M = p ^ s * p ^ (M - s) by rw [← pow_add, Nat.add_sub_of_le hsM]]
        push_cast
        ring
      rw [coeff_iterate_map, coeff_auxOmegaS_mk, iterate_map_mul, iterate_map_mul,
        iterate_laurentFrobenius_C, iterate_laurentFrobenius_single, iterate_map_one, he,
        iterate_laurentFrobenius_auxExpand, ← Function.iterate_add_apply, Nat.sub_add_cancel hsM]
    rw [coeff_auxOmega_mk, WordSeries.coeff_sum, Finset.sum_congr rfl key, ← Finset.mul_sum,
      ← Finset.mul_sum, ← map_sum, ← P.auxE_pow_sub_one_eq_sum, map_sub, map_pow,
      map_one (auxExpand k P)]
  · simp [WordSeries.coeff_sum, coeff_iterate_map]
  · simp [WordSeries.coeff_sum, coeff_iterate_map, coeff_auxOmega_of_two_le P M α α₀ hw,
      coeff_auxOmegaS_of_two_le P α _ hw]

/-! ### The split (4.4) -/

/-- The terms of ω_s at all the letters `MagnusLetter.mk a r` make up ω_s. -/
theorem auxOmegaPart_univ (s : ℕ) : auxOmegaPart P α Set.univ s = auxOmegaS P α s := by
  refine ext_magnusLetter ?_ (fun a r ↦ ?_) ?_ fun w hw ↦ ?_
  · rw [coeff_one_auxOmegaPart, coeff_one_auxOmegaS]
  · exact coeff_auxOmegaPart_mk_of_mem P α r (Set.mem_univ _)
  · rw [coeff_auxOmegaPart_zero, coeff_auxOmegaS_zero]
  · rw [coeff_auxOmegaPart_of_two_le P α _ s hw, coeff_auxOmegaS_of_two_le P α s hw]

/-- The terms of ω_s at the letters `MagnusLetter.mk a r` with `(a, s) ∈ Z` are the sum of those
with `(a, s) ∈ Z ∩ Z'` and those with `(a, s) ∈ Z \ Z'`: the split (4.4) can be refined further. -/
theorem auxOmegaPart_inter_add_diff (Z Z' : Set (PrimeToPNat p × ℕ)) (s : ℕ) :
    auxOmegaPart P α (Z ∩ Z') s + auxOmegaPart P α (Z \ Z') s = auxOmegaPart P α Z s := by
  refine ext_magnusLetter ?_ (fun a r ↦ ?_) ?_ fun w hw ↦ ?_
  · simp only [WordSeries.coeff_add, coeff_one_auxOmegaPart, add_zero]
  · rw [WordSeries.coeff_add]
    by_cases h : (a, s) ∈ Z <;> by_cases h' : (a, s) ∈ Z' <;>
      simp [coeff_auxOmegaPart_mk_of_mem, coeff_auxOmegaPart_mk_of_notMem, h, h']
  · simp only [WordSeries.coeff_add, coeff_auxOmegaPart_zero, add_zero]
  · simp [coeff_auxOmegaPart_of_two_le P α _ s hw]

/-- ω_s is the sum of its terms at the letters `MagnusLetter.mk a r` with `(a, s) ∈ Z` and of those
with `(a, s) ∉ Z`. -/
theorem auxOmegaS_eq_add (Z : Set (PrimeToPNat p × ℕ)) (s : ℕ) :
    auxOmegaS P α s = auxOmegaPart P α Z s + auxOmegaPart P α Zᶜ s := by
  rw [← auxOmegaPart_univ, ← auxOmegaPart_inter_add_diff P α Set.univ Z, Set.univ_inter,
    Set.compl_eq_univ_sdiff]

/-- The terms γ_s of the split (4.4). For admissible parameters, if every pair `(a, s)` of `Z` has
`a ≤ C` and p^s a < v0, then every coefficient of the terms of ω_s at the letters
`MagnusLetter.mk a r` with `(a, s) ∈ Z` is a power series divisible by X ^ (C p^M + 1): its
exponents are at least m* − a p^s q, which exceeds C p^M ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem exists_coeff_auxOmegaPart_eq_X_pow_mul {C : ℕ} {v0 δ : ℝ}
    (hadm : IsAuxAdmissible P N0 C M v0 δ) {Z : Set (PrimeToPNat p × ℕ)} {s : ℕ}
    (hZ : ∀ a : PrimeToPNat p, (a, s) ∈ Z → (a : ℕ) ≤ C ∧ (p : ℝ) ^ s * ((a : ℕ) : ℝ) < v0)
    (w : FreeMonoid (MagnusLetter p N0)) :
    ∃ g : PowerSeries (WittVector p k), WordSeries.coeff w (auxOmegaPart P α Z s) =
      HahnSeries.ofPowerSeries ℤ (WittVector p k) (PowerSeries.X ^ (C * p ^ M + 1) * g) := by
  have key : ∀ (a : PrimeToPNat p) (r : Fin N0), (a, s) ∈ Z →
      ∃ g : PowerSeries (WittVector p k),
        WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxOmegaS P α s) =
          HahnSeries.ofPowerSeries ℤ (WittVector p k) (PowerSeries.X ^ (C * p ^ M + 1) * g) := by
    intro a r ha
    obtain ⟨haC, hav⟩ := hZ a ha
    have hlt := hadm.lt_exponent (a := (a : ℕ)) (s := (s : ℤ)) a.coe_pos haC
      (by rwa [zpow_natCast])
    rw [zpow_natCast] at hlt
    have hZ' : ((C * p ^ M : ℕ) : ℤ) < (P.mstar : ℤ) - ((a * P.q * p ^ s : ℕ) : ℤ) := by
      have h' : ((C * p ^ M : ℕ) : ℝ) < (P.mstar : ℝ) - ((a * P.q * p ^ s : ℕ) : ℝ) := by
        push_cast
        linear_combination hlt
      exact_mod_cast h'
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (P.mstar : ℤ) - ((a * P.q * p ^ s : ℕ) : ℤ) =
        ((C * p ^ M + 1 : ℕ) : ℤ) + n :=
      ⟨((P.mstar : ℤ) - ((a * P.q * p ^ s : ℕ) : ℤ) - ((C * p ^ M + 1 : ℕ) : ℤ)).toNat, by omega⟩
    obtain ⟨h, hh⟩ := PowerSeries.X_dvd_iff.2 (P.constantCoeff_auxEs a s)
    refine ⟨PowerSeries.C (WittVector.frobenius^[s] (α r)) * PowerSeries.X ^ n *
      PowerSeries.expand P.mstar P.mstar_pos.ne'
        (PowerSeries.map (algebraMap ℤ_[p] (WittVector p k)) h), ?_⟩
    have hX : auxExpand k P PowerSeries.X = HahnSeries.single (P.mstar : ℤ) 1 := by
      rw [auxExpand_apply, PowerSeries.map_X, PowerSeries.expand_X, HahnSeries.ofPowerSeries_X_pow]
    have hs : HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) (1 : WittVector p k) *
        HahnSeries.single (P.mstar : ℤ) 1 =
          HahnSeries.single ((C * p ^ M + 1 : ℕ) : ℤ) 1 * HahnSeries.single (n : ℤ) 1 := by
      rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single,
        show -((a * P.q * p ^ s : ℕ) : ℤ) + (P.mstar : ℤ) = ((C * p ^ M + 1 : ℕ) : ℤ) + n by
          linarith]
    rw [coeff_auxOmegaS_mk, hh]
    simp only [map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow]
    rw [hX, ← auxExpand_apply]
    calc _ = HahnSeries.C (WittVector.frobenius^[s] (α r)) *
          (HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) 1 *
            HahnSeries.single (P.mstar : ℤ) 1) * auxExpand k P h := by ring
      _ = _ := by rw [hs]; ring
  rcases hw : w.toList with _ | ⟨x, _ | ⟨y, l⟩⟩
  · exact ⟨0, by simp [show w = 1 from FreeMonoid.ext hw]⟩
  · rw [show w = FreeMonoid.of x from FreeMonoid.ext hw]
    rcases x with ⟨a, r⟩ | ⟨⟨⟩⟩
    · by_cases ha : (a, s) ∈ Z
      · rw [coeff_auxOmegaPart_mk_of_mem P α r ha]
        exact key a r ha
      · exact ⟨0, by simp [coeff_auxOmegaPart_mk_of_notMem P α r ha]⟩
    · exact ⟨0, by simp⟩
  · exact ⟨0, by simp [coeff_auxOmegaPart_of_two_le P α Z s (w := w) (by rw [hw]; simp)]⟩

/-- The terms β_s of the split (4.4): the coefficient of ω_s at the letter `MagnusLetter.mk a r` is
`p ^ s` times σ^s(α_r) t₁^(−a q p^s) g(Θ*), for a power series `g` over `ℤ_[p]` that does not depend
on `r`, since E_s(a, ·) is divisible by `p ^ s` (`LocalFieldReconstruction.AuxData.pow_dvd_auxEs`).
So, when `α` is the trace basis, for each `a` the terms of ω_s at the letters `MagnusLetter.mk a r`
are p^s D_{as} times a central Laurent series ([Abrashkin 2010, §4.5][Abrashkin2010]). -/
theorem exists_coeff_auxOmegaS_mk_eq_pow_mul (a : PrimeToPNat p) (s : ℕ) :
    ∃ g : PowerSeries ℤ_[p], ∀ r : Fin N0,
      WordSeries.coeff (FreeMonoid.of (MagnusLetter.mk a r)) (auxOmegaS P α s) =
        HahnSeries.C ((p : WittVector p k) ^ s) * (HahnSeries.C (WittVector.frobenius^[s] (α r)) *
          (HahnSeries.single (-((a * P.q * p ^ s : ℕ) : ℤ)) 1 * auxExpand k P g)) := by
  obtain ⟨g, hg⟩ := P.pow_dvd_auxEs a s
  refine ⟨g, fun r ↦ ?_⟩
  rw [coeff_auxOmegaS_mk, hg, map_mul, map_pow, map_natCast, map_pow, map_natCast]
  ring

end Series

/-! ## The image in the word series over O′ -/

section Image

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [CharP K p] (π : 𝒪[K]) [Fact (Irreducible π)] (P : AuxData p) {M : ℕ}
  {N0 : ℕ} (d : MagnusData K p N0) {ι : Type*}

/-- When the uniformizer `d.π` of the Magnus data is `π`, Λ₁ = `WordSeries.map (auxLaurent π P M)`
sends Ẽ = `auxFrobEL P M d.α d.α₀` to σ^M e = `auxFrobE π P M d`. -/
theorem map_auxLaurent_auxFrobEL (hd : d.π = π) :
    WordSeries.map (auxLaurent π P M) (auxFrobEL P M d.α d.α₀) = auxFrobE π P M d := by
  refine ext_magnusLetter ?_ (fun a r ↦ ?_) ?_ fun w hw ↦ ?_
  · rw [WordSeries.coeff_map, coeff_one_auxFrobEL, map_one, ← WordSeries.constantCoeff_apply,
      constantCoeff_auxFrobE]
  · rw [WordSeries.coeff_map, coeff_auxFrobEL_mk, map_mul, auxLaurent_C,
      coeff_auxFrobE_mk π P d hd, auxExpand_apply]
  · rw [WordSeries.coeff_map, coeff_auxFrobEL_zero, auxLaurent_C, coeff_auxFrobE_zero]
  · simp [coeff_auxFrobEL_of_two_le P M _ _ hw, coeff_auxFrobE_of_two_le π P d hw]

/-- When the uniformizer `d.π` of the Magnus data is `π` and `N0` divides `P.Nstar`, Λ₁ =
`WordSeries.map (auxLaurent π P M)` sends 1 + ẽ₁′ = `auxTwistEL P M d.α d.α₀` to σ^(M+N*) e₁ =
`auxTwistE π P M d`: the `P.Nstar`-th iterate of the Frobenius is the identity on the Witt vectors
of the residue field ([Abrashkin 2010, §4.4][Abrashkin2010]). -/
theorem map_auxLaurent_auxTwistEL (hd : d.π = π) (hNN : N0 ∣ P.Nstar) :
    WordSeries.map (auxLaurent π P M) (auxTwistEL P M d.α d.α₀) = auxTwistE π P M d := by
  have hσ (x : WittVector p 𝓀[K]) :
      WittVector.frobenius^[M + P.Nstar] x = WittVector.frobenius^[M] x := by
    rw [Function.iterate_add_apply, WittVector.iterate_frobenius_eq_id_of_dvd d.hN hNN, id]
  refine ext_magnusLetter ?_ (fun a r ↦ ?_) ?_ fun w hw ↦ ?_
  · rw [WordSeries.coeff_map, coeff_one_auxTwistEL, map_one, ← WordSeries.constantCoeff_apply,
      constantCoeff_auxTwistE]
  · rw [WordSeries.coeff_map, coeff_auxTwistEL_mk, map_mul, auxLaurent_C,
      coeff_auxTwistE_mk π P d hd, hσ]
  · rw [WordSeries.coeff_map, coeff_auxTwistEL_zero, auxLaurent_C,
      coeff_auxTwistE_zero_eq π P d hNN, coeff_auxFrobE_zero]
  · simp [coeff_auxTwistEL_of_two_le P M _ _ hw, coeff_auxTwistE_of_two_le π P d hw]

/-- When the uniformizer `d.π` of the Magnus data is `π` and `N0` divides `P.Nstar`, Λ₁ =
`WordSeries.map (auxLaurent π P M)` sends ω̃ = `auxOmega P M d.α d.α₀` to ω = σ^M e − σ^(M+N*) e₁
([Abrashkin 2010, §4.4][Abrashkin2010]). -/
theorem map_auxLaurent_auxOmega (hd : d.π = π) (hNN : N0 ∣ P.Nstar) :
    WordSeries.map (auxLaurent π P M) (auxOmega P M d.α d.α₀) =
      auxFrobE π P M d - auxTwistE π P M d := by
  rw [auxOmega, map_sub, map_auxLaurent_auxFrobEL π P d hd, map_auxLaurent_auxTwistEL π P d hd hNN]

/-- Λ₁ = `WordSeries.map (auxLaurent π P M)` takes the Frobenius σ_𝓛 of the Laurent model to the
Frobenius of O′. -/
theorem map_auxLaurent_map_laurentFrobenius (g : WordSeries ι (WittVector p 𝓀[K])⸨X⸩) :
    WordSeries.map (auxLaurent π P M) (WordSeries.map (laurentFrobenius p 𝓀[K]) g) =
      WordSeries.map (auxFrob π P M) (WordSeries.map (auxLaurent π P M) g) :=
  WordSeries.ext fun w ↦ by simp [auxFrob_auxLaurent]

/-- Λ₁ = `WordSeries.map (auxLaurent π P M)` takes the iterates of the Frobenius σ_𝓛 of the Laurent
model to those of the Frobenius of O′. -/
theorem map_auxLaurent_iterate_map_laurentFrobenius (j : ℕ)
    (g : WordSeries ι (WittVector p 𝓀[K])⸨X⸩) :
    WordSeries.map (auxLaurent π P M) ((⇑(WordSeries.map (laurentFrobenius p 𝓀[K])))^[j] g) =
      (⇑(WordSeries.map (auxFrob π P M)))^[j] (WordSeries.map (auxLaurent π P M) g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      map_auxLaurent_map_laurentFrobenius, ih]

/-- The elements of Γ₁ = `auxGaloisGroup π P` fix the image of Λ₁ =
`WordSeries.map (auxLaurent π P M)`. -/
theorem map_auxAction_map_auxLaurent {τ : Field.absoluteGaloisGroup K}
    (hτ : τ ∈ auxGaloisGroup π P) (g : WordSeries ι (WittVector p 𝓀[K])⸨X⸩) :
    WordSeries.map (auxAction π P M τ hτ) (WordSeries.map (auxLaurent π P M) g) =
      WordSeries.map (auxLaurent π P M) g :=
  WordSeries.ext fun w ↦ by simp [auxAction_auxLaurent]

end Image

end LocalFieldReconstruction
