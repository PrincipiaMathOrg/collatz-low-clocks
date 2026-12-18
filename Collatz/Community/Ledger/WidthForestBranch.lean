import Collatz.Community.Ledger.WidthForestCore

/-! Branching formula for the true width, and the finite-tiling criterion
(n-f9dbfc4c35, sec. 2). -/

namespace CollatzConjecture.WidthForestBranch
open Finset WidthForestCore

/-- Child `b` of the depth-`d` node `u` meets `N`. -/
def Meets (F : Forest) (d : ℕ) (u : Fin d → Bool) (b : Bool) : Prop :=
  ∃ x ∈ N F, pre x (d + 1) = Fin.snoc u b

lemma snoc_eq {d : ℕ} {u v : Fin d → Bool} {b c : Bool} :
    (Fin.snoc u b : Fin (d + 1) → Bool) = Fin.snoc v c ↔ u = v ∧ b = c := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun w : Fin (d + 1) → Bool => (Fin.init w : Fin d → Bool)) h,
      by simpa using congrFun h (Fin.last d)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma pre_succ (x : ℕ → Bool) (d : ℕ) :
    pre x (d + 1) = (Fin.snoc (pre x d) (x d) : Fin (d + 1) → Bool) := by
  rw [← Fin.snoc_init_self (pre x (d + 1))]
  rfl

open Classical in
/-- `R_(d+1)^N = R_d^N + #{depth-d cylinders meeting N in both children}`. -/
theorem branching (F : Forest) (d : ℕ) :
    RN F (d + 1) = RN F d + (univ.filter fun u => Meets F d u false ∧ Meets F d u true).card := by
  classical
  let A : Bool → Finset (Fin d → Bool) := fun b => univ.filter fun u => Meets F d u b
  have hS' : (univ.filter fun v : Fin (d + 1) → Bool => ∃ x ∈ N F, pre x (d + 1) = v) =
      (A false).image (fun u => Fin.snoc u false) ∪ (A true).image (fun u => Fin.snoc u true) := by
    ext v
    simp only [A, mem_filter, mem_univ, true_and, mem_union, mem_image]
    simp only [Meets]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [pre_succ]
      cases h : x d
      · exact Or.inl ⟨pre x d, ⟨x, hx, by simp only [pre_succ, h]⟩, rfl⟩
      · exact Or.inr ⟨pre x d, ⟨x, hx, by simp only [pre_succ, h]⟩, rfl⟩
    · rintro (⟨u, ⟨x, hx, e⟩, rfl⟩ | ⟨u, ⟨x, hx, e⟩, rfl⟩) <;> exact ⟨x, hx, e⟩
  have hS : (univ.filter fun u : Fin d → Bool => ∃ x ∈ N F, pre x d = u) = A false ∪ A true := by
    ext u
    simp only [A, mem_filter, mem_univ, true_and, mem_union]
    simp only [Meets, pre_succ, snoc_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      cases h : x d
      · exact Or.inl ⟨x, hx, rfl, h⟩
      · exact Or.inr ⟨x, hx, rfl, h⟩
    · rintro (⟨x, hx, e, -⟩ | ⟨x, hx, e, -⟩) <;> exact ⟨x, hx, e⟩
  have inj : ∀ b, Function.Injective (fun u : Fin d → Bool => (Fin.snoc u b : Fin (d + 1) → Bool)) :=
    fun b u v h => (snoc_eq.mp h).1
  have disj : (A false).image (fun u => Fin.snoc u false) ∩
      (A true).image (fun u => (Fin.snoc u true : Fin (d + 1) → Bool)) = ∅ := by
    ext v
    simp only [mem_inter, mem_image, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨u, -, rfl⟩ ⟨w, -, h⟩
    exact absurd (snoc_eq.mp h).2 (by decide)
  have h1 := card_union_add_card_inter ((A false).image (fun u => Fin.snoc u false))
    ((A true).image (fun u => (Fin.snoc u true : Fin (d + 1) → Bool)))
  have h2 := card_union_add_card_inter (A false) (A true)
  rw [disj, card_empty, card_image_of_injective _ (inj false),
    card_image_of_injective _ (inj true)] at h1
  have hI : A false ∩ A true = univ.filter fun u => Meets F d u false ∧ Meets F d u true := by
    ext u; simp only [A, mem_filter, mem_inter, mem_univ, true_and]
  have eRN : ∀ k, RN F k =
      (univ.filter fun u : Fin k → Bool => ∃ x ∈ N F, pre x k = u).card := fun k => rfl
  have e1 : RN F (d + 1) = (A false).card + (A true).card := by
    rw [eRN, hS']; omega
  have e2 : RN F d = (A false ∪ A true).card := by
    rw [eRN, hS]
  rw [e1, e2, ← hI]
  omega

/-- Finite-tiling criterion: for finite `N`, `R_d^BFS` is eventually `|N|` iff from some depth
on every open node lies on a point of `N`. -/
theorem tiling_iff (F : Forest) (hN : (N F).Finite) :
    (∃ D, ∀ d ≥ D, RB F d = (N F).ncard) ↔
      ∃ D, ∀ d ≥ D, ∀ u, F.O d u → ∃ x ∈ N F, pre x d = u := by
  classical
  obtain ⟨-, D0, hD0⟩ := RN_finite F hN
  have eRB : ∀ k, RB F k = (univ.filter fun u : Fin k → Bool => F.O k u).card := fun k => rfl
  have eRN : ∀ k, RN F k =
      (univ.filter fun u : Fin k → Bool => ∃ x ∈ N F, pre x k = u).card := fun k => rfl
  have sub : ∀ d, (univ.filter fun u : Fin d → Bool => ∃ x ∈ N F, pre x d = u) ⊆
      univ.filter fun u => F.O d u := by
    intro d u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    obtain ⟨x, hx, rfl⟩ := hu
    exact hx d
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨max D D0, fun d hd u hu => ?_⟩
    have heq := eq_of_subset_of_card_le (sub d) (by
      have h1 := hD d (le_of_max_le_left hd); have h2 := hD0 d (le_of_max_le_right hd)
      rw [eRB] at h1; rw [eRN] at h2; omega)
    have : u ∈ univ.filter fun u : Fin d → Bool => F.O d u := by simpa using hu
    rw [← heq] at this
    simpa using this
  · rintro ⟨D, hD⟩
    refine ⟨max D D0, fun d hd => ?_⟩
    have le : RB F d ≤ RN F d := by
      rw [eRB, eRN]
      apply card_le_card
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact hD d (le_of_max_le_left hd) u hu
    have := RN_le_RB F d
    have := hD0 d (le_of_max_le_right hd)
    omega

end CollatzConjecture.WidthForestBranch
