import Mathlib

/-! Width of an abstract binary forest (n-f9dbfc4c35, sec. 2).

`O d u` says the depth-`d` node `u` (a cylinder, i.e. a bit string `Fin d → Bool`) is still
BFS-open; openness is hereditary towards the root. `N` is the set of points on infinite open
paths, `RN d` the true width (depth-`d` cylinders meeting `N`) and `RB d` the BFS width. -/

namespace CollatzConjecture.WidthForestCore
open Finset

/-- A binary forest given by its open nodes. -/
structure Forest where
  O : (d : ℕ) → (Fin d → Bool) → Prop
  here : ∀ d (u : Fin (d + 1) → Bool), O (d + 1) u → O d (Fin.init u)

/-- Depth-`d` prefix of a point. -/
def pre (x : ℕ → Bool) (d : ℕ) : Fin d → Bool := fun i => x i

/-- Points on infinite open paths. -/
def N (F : Forest) : Set (ℕ → Bool) := {x | ∀ d, F.O d (pre x d)}

open Classical in
/-- True width: depth-`d` cylinders meeting `N`. -/
noncomputable def RN (F : Forest) (d : ℕ) : ℕ :=
  (univ.filter fun u : Fin d → Bool => ∃ x ∈ N F, pre x d = u).card

open Classical in
/-- BFS width: depth-`d` nodes not yet closed. -/
noncomputable def RB (F : Forest) (d : ℕ) : ℕ :=
  (univ.filter fun u : Fin d → Bool => F.O d u).card

lemma init_pre (x : ℕ → Bool) (d : ℕ) : Fin.init (pre x (d + 1)) = pre x d := rfl

/-- `R_d^BFS ≥ R_d^N`. -/
theorem RN_le_RB (F : Forest) (d : ℕ) : RN F d ≤ RB F d := by
  classical
  unfold RN RB
  apply card_le_card
  intro u hu
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  obtain ⟨x, hx, rfl⟩ := hu
  exact hx d

/-- `R_d^N` is nondecreasing. -/
theorem RN_mono (F : Forest) (d : ℕ) : RN F d ≤ RN F (d + 1) := by
  classical
  unfold RN
  apply card_le_card_of_surjOn (fun v : Fin (d + 1) → Bool => (Fin.init v : Fin d → Bool))
  intro u hu
  simp only [coe_filter, mem_univ, true_and] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  have hm : pre x (d + 1) ∈ univ.filter fun u : Fin (d + 1) → Bool => ∃ y ∈ N F, pre y (d + 1) = u :=
    mem_filter.mpr ⟨mem_univ _, x, hx, rfl⟩
  exact ⟨pre x (d + 1), hm, init_pre x d⟩

/-- Finitely many points separate at some finite depth. -/
lemma separate (S : Finset (ℕ → Bool)) : ∃ D, ∀ d ≥ D, Set.InjOn (pre · d) (S : Set _) := by
  classical
  let idx : (ℕ → Bool) × (ℕ → Bool) → ℕ := fun p =>
    if h : ∃ i, p.1 i ≠ p.2 i then h.choose + 1 else 0
  refine ⟨(S ×ˢ S).sup idx, fun d hd x hx y hy e => ?_⟩
  by_contra hne
  have h : ∃ i, x i ≠ y i := by
    by_contra h'; push Not at h'; exact hne (funext h')
  have hle : idx (x, y) ≤ d := (le_sup (f := idx) (mem_product.mpr ⟨hx, hy⟩)).trans hd
  simp only [idx, h, ↓reduceDIte] at hle
  exact h.choose_spec (congrFun e ⟨h.choose, by omega⟩)

lemma card_le_RN (F : Forest) (S : Finset (ℕ → Bool)) (hS : (S : Set _) ⊆ N F) (d : ℕ)
    (hinj : Set.InjOn (pre · d) (S : Set _)) : S.card ≤ RN F d := by
  classical
  rw [← card_image_of_injOn hinj]
  unfold RN
  apply card_le_card
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨x, hS hx, rfl⟩

/-- Finite `N`: `R_d^N ≤ |N|` always and `R_d^N = |N|` from some depth on. -/
theorem RN_finite (F : Forest) (hN : (N F).Finite) :
    (∀ d, RN F d ≤ (N F).ncard) ∧ ∃ D, ∀ d ≥ D, RN F d = (N F).ncard := by
  classical
  have up : ∀ d, RN F d ≤ (N F).ncard := by
    intro d
    rw [Set.ncard_eq_toFinset_card _ hN]
    refine le_trans ?_ (card_image_le (f := (pre · d)))
    unfold RN
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact mem_image.mpr ⟨x, by simpa using hx, rfl⟩
  obtain ⟨D, hD⟩ := separate hN.toFinset
  refine ⟨up, D, fun d hd => le_antisymm (up d) ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hN]
  exact card_le_RN F _ (by simp) d (hD d hd)

/-- Infinite `N`: `R_d^N → ∞`. -/
theorem RN_infinite (F : Forest) (hN : (N F).Infinite) :
    Filter.Tendsto (RN F) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.mpr fun k => Filter.eventually_atTop.mpr ?_
  obtain ⟨S, hS, hk⟩ := hN.exists_subset_card_eq k
  obtain ⟨D, hD⟩ := separate S
  exact ⟨D, fun d hd => hk ▸ card_le_RN F S hS d (hD d hd)⟩

/-- Infinite `N`: `R_d^BFS → ∞`. -/
theorem RB_infinite (F : Forest) (hN : (N F).Infinite) :
    Filter.Tendsto (RB F) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (RN_le_RB F) (RN_infinite F hN)

end CollatzConjecture.WidthForestCore
