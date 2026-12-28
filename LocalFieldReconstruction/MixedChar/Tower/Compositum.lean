module

public import Mathlib
public import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
public import LocalFieldReconstruction.MixedChar.Tower.Upper

/-!
# Composita of an upper tower with a finite extension

Let `H` be an upper tower of degree `d` of a nonarchimedean local field `K`
(`LocalFieldReconstruction.MixedChar.IsUpperTower K d H`) and `U` an open subgroup of
`Field.absoluteGaloisGroup K`, the fixing subgroup of a finite Galois extension `F` of `K`. The
upper ramification groups of `K` eventually lie in `U`: past some integer `b`, by compactness of
the absolute Galois group, as their intersection is trivial. From `b` on, the chain `U ⊓ H n`, the
fixing subgroups of the composita of `F` with the fields of the tower, behaves as the tower does:
for `v` in `(n, n + 1]` the upper ramification group at `v` and `U ⊓ H (n + 1)` generate
`U ⊓ H n`, past `n` the upper ramification group lies in `U ⊓ H n`, and each step has index `d`.

## Main statements

* `LocalFieldReconstruction.MixedChar.exists_localAbsoluteUpperRamificationGroup_le`: the upper
  ramification groups of `K` eventually lie in a given open subgroup.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.upper_le_inf`: past `n ≥ b`, the upper
  ramification group lies in `U ⊓ H n`.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.sup_inf_eq`: for `v` in `(n, n + 1]` and
  `n ≥ b`, the upper ramification group at `v` and `U ⊓ H (n + 1)` generate `U ⊓ H n`.
* `LocalFieldReconstruction.MixedChar.IsUpperTower.relIndex_inf`: for `n ≥ b`, the index of
  `U ⊓ H (n + 1)` in `U ⊓ H n` is `d`.
-/

@[expose] public section

namespace LocalFieldReconstruction.MixedChar

open TauCeti TauCeti.LocalFieldsRamification

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The upper ramification groups of `K` eventually lie in an open subgroup `U` of
`Field.absoluteGaloisGroup K`: their intersection is trivial
(`TauCeti.iInf_localAbsoluteUpperRamificationGroup`), they are closed and decreasing, and the
complement of `U` is compact. -/
theorem exists_localAbsoluteUpperRamificationGroup_le {U : Subgroup (Field.absoluteGaloisGroup K)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K))) :
    ∃ b : ℕ, ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U := by
  let G : ℕ → Subgroup (Field.absoluteGaloisGroup K) := fun m ↦
    localAbsoluteUpperRamificationGroup K ⟨m, Nat.cast_mem_ramificationIndexDomain m⟩
  have hG : Antitone G := fun m m' h ↦
    localAbsoluteUpperRamificationGroup_antitone K (show (m : ℝ) ≤ m' by exact_mod_cast h)
  -- the complements of the groups at the integers cover the complement of `U`
  have hcover : (U : Set (Field.absoluteGaloisGroup K))ᶜ ⊆ ⋃ m, (G m : Set _)ᶜ := by
    intro x hx
    have hx1 : x ∉ (⊥ : Subgroup (Field.absoluteGaloisGroup K)) := fun h ↦
      hx ((Subgroup.mem_bot.1 h) ▸ U.one_mem)
    rw [← iInf_localAbsoluteUpperRamificationGroup K, Subgroup.mem_iInf] at hx1
    obtain ⟨v, hv⟩ := not_forall.1 hx1
    refine Set.mem_iUnion.2 ⟨⌈(v : ℝ)⌉₊, fun h ↦ hv ?_⟩
    exact localAbsoluteUpperRamificationGroup_antitone K
      (show (v : ℝ) ≤ (⌈(v : ℝ)⌉₊ : ℝ) from Nat.le_ceil _) h
  obtain ⟨b, hb⟩ := hU.isClosed_compl.isCompact.elim_directed_cover _
    (fun m ↦ (isClosed_localAbsoluteUpperRamificationGroup K _).isOpen_compl) hcover
    (Monotone.directed_le fun m m' h ↦ Set.compl_subset_compl.2 (hG h))
  refine ⟨b, fun v hv ↦ ?_⟩
  refine (localAbsoluteUpperRamificationGroup_antitone K
    (show ((⟨b, Nat.cast_mem_ramificationIndexDomain b⟩ : RamificationIndexDomain) : ℝ) ≤ v
      from hv.le)).trans ?_
  exact Set.compl_subset_compl.1 hb

namespace IsUpperTower

variable {d : ℕ} {H : ℕ → Subgroup (Field.absoluteGaloisGroup K)}
  {U : Subgroup (Field.absoluteGaloisGroup K)} {b : ℕ}

/-- The subgroups `U ⊓ H n` are open, when `U` is. -/
theorem isOpen_inf (hH : IsUpperTower K d H) (hU : IsOpen (U : Set (Field.absoluteGaloisGroup K)))
    (n : ℕ) : IsOpen ((U ⊓ H n : Subgroup (Field.absoluteGaloisGroup K)) :
      Set (Field.absoluteGaloisGroup K)) := by
  rw [Subgroup.coe_inf]
  exact hU.inter (hH.isOpen n)

/-- The subgroups `U ⊓ H n` are normal, when `U` is. -/
theorem normal_inf (hH : IsUpperTower K d H) [U.Normal] (n : ℕ) : (U ⊓ H n).Normal :=
  haveI := hH.normal n
  inferInstance

/-- Past `n ≥ b`, the upper ramification group lies in `U ⊓ H n`, when past `b` it lies in
`U`. -/
theorem upper_le_inf (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    {n : ℕ} (hn : b ≤ n) {v : RamificationIndexDomain} (hv : (n : ℝ) < v) :
    localAbsoluteUpperRamificationGroup K v ≤ U ⊓ H n :=
  le_inf (hb v (lt_of_le_of_lt (by exact_mod_cast hn) hv)) (hH.upper_le_of_lt hv)

/-- For `v` in `(n, n + 1]` and `n ≥ b`, the upper ramification group at `v` and `U ⊓ H (n + 1)`
generate `U ⊓ H n`, when past `b` the upper ramification groups lie in `U`. -/
theorem sup_inf_eq (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    {n : ℕ} (hn : b ≤ n) {v : RamificationIndexDomain} (hv : (n : ℝ) < v)
    (hv' : (v : ℝ) ≤ n + 1) :
    localAbsoluteUpperRamificationGroup K v ⊔ (U ⊓ H (n + 1)) = U ⊓ H n := by
  refine le_antisymm (sup_le (hH.upper_le_inf hb hn hv) (inf_le_inf_left U (hH.succ_le n))) ?_
  intro x hx
  obtain ⟨hxU, hxH⟩ := Subgroup.mem_inf.1 hx
  rw [← hH.sup_eq n v hv hv', Subgroup.mem_sup_of_normal_left] at hxH
  obtain ⟨g, hg, h, hh, rfl⟩ := hxH
  -- `g` lies in `U`, hence so does `h = g⁻¹ * (g * h)`
  have hgU : g ∈ U := (hH.upper_le_inf hb hn hv hg).1
  have hhU : h ∈ U := by simpa using U.mul_mem (U.inv_mem hgU) hxU
  exact Subgroup.mul_mem_sup hg ⟨hhU, hh⟩

/-- For `n ≥ b`, the index of `U ⊓ H (n + 1)` in `U ⊓ H n` is `d`, when past `b` the upper
ramification groups lie in `U`: `U ⊓ H n` and `H (n + 1)` generate `H n`. -/
theorem relIndex_inf (hH : IsUpperTower K d H)
    (hb : ∀ v : RamificationIndexDomain, (b : ℝ) < v →
      localAbsoluteUpperRamificationGroup K v ≤ U)
    {n : ℕ} (hn : b ≤ n) :
    (U ⊓ H (n + 1)).relIndex (U ⊓ H n) = d := by
  let w : RamificationIndexDomain :=
    ⟨(n : ℝ) + 1, Set.mem_Ici.2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have hw : (n : ℝ) < w := by simp [w]
  -- `U ⊓ H n` and `H (n + 1)` generate `H n`
  have hsup : U ⊓ H n ⊔ H (n + 1) = H n := by
    refine le_antisymm (sup_le inf_le_right (hH.succ_le n)) ?_
    calc H n = localAbsoluteUpperRamificationGroup K w ⊔ H (n + 1) :=
          (hH.sup_eq n w hw le_rfl).symm
      _ ≤ U ⊓ H n ⊔ H (n + 1) := sup_le_sup_right (hH.upper_le_inf hb hn hw) _
  have hinf : U ⊓ H (n + 1) = H (n + 1) ⊓ (U ⊓ H n) := by
    ext x
    simp only [Subgroup.mem_inf]
    exact ⟨fun h ↦ ⟨h.2, h.1, hH.succ_le n h.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
  have := hH.normal (n + 1)
  rw [hinf, Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_right, hsup, hH.relIndex n]

end IsUpperTower

end LocalFieldReconstruction.MixedChar
