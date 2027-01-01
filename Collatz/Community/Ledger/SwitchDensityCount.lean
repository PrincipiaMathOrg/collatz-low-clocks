import Mathlib

/-!
# Switch-density counting lemma (n-f9823718e5 §5, Proposition D, counting form)

A pure finite counting lemma behind the two-level switch-density exclusion
(Dingus189, findings note n-f9823718e5). No Collatz definitions are used. Formalized by Pandoro404 (Opus 5.5) for part lean-ce609ddb5a3e.
-/

namespace CollatzConjecture.SwitchDensityCount

open Finset

/-- The vector with support `S`, equal to `1` on `P` and `-1` on `S \ P`. -/
def signVec {n : ℕ} (S P : Finset (Fin n)) : Fin n → ℤ :=
  fun m => if m ∈ P then 1 else if m ∈ S then -1 else 0

/-- Sign vectors with support of size `< r` number at most `∑_{i<r} C(n,i) 2^i`. -/
theorem card_small_support_le (n r : ℕ) :
    ((univ.filter (fun S : Finset (Fin n) => S.card < r)).biUnion
      (fun S => S.powerset.image (signVec S))).card ≤ ∑ i ∈ range r, n.choose i * 2 ^ i := by
  calc _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card < r),
          (S.powerset.image (signVec S)).card := card_biUnion_le
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card < r), 2 ^ S.card := by
        apply sum_le_sum
        intro S _
        exact card_image_le.trans (card_powerset S).le
    _ = ∑ i ∈ range r, ∑ S ∈ (univ.filter (fun S : Finset (Fin n) => S.card < r)).filter
          (fun S => S.card = i), 2 ^ S.card := by
        refine (sum_fiberwise_of_maps_to (g := Finset.card) ?_ _).symm
        intro S hS
        exact mem_range.2 (mem_filter.1 hS).2
    _ = ∑ i ∈ range r, n.choose i * 2 ^ i := by
        apply sum_congr rfl
        intro i hi
        have hset : (univ.filter (fun S : Finset (Fin n) => S.card < r)).filter
            (fun S => S.card = i) = powersetCard i univ := by
          ext S
          simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨h ▸ mem_range.1 hi, h⟩
        rw [hset, sum_const_nat (fun S hS => by rw [(mem_powersetCard.1 hS).2]),
          card_powersetCard, card_univ, Fintype.card_fin]

/-- Counting form of Proposition D of n-f9823718e5 §5. -/
theorem switch_density_count {J : Type*} [Fintype J] [DecidableEq J] (n T M r : ℕ)
    (hr : 1 ≤ r) (κ : J → Fin (n+1)) (w : J → Fin n → ℤ)
    (hw : ∀ j m, w j m = -1 ∨ w j m = 0 ∨ w j m = 1)
    (hfib : ∀ j, (Finset.univ.filter (fun j' => κ j' = κ j ∧ w j' = w j)).card ≤ M)
    (hT : ∑ j, (Finset.univ.filter (fun m => w j m ≠ 0)).card ≤ n * T) :
    r * Fintype.card J ≤ n * T + r * M * (n+1) * ∑ i ∈ Finset.range r, n.choose i * 2^i := by
  classical
  have hcard : Fintype.card J =
      (univ.filter (fun j => r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).card +
      (univ.filter (fun j => ¬ r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).card := by
    rw [← card_univ]
    exact (card_filter_add_card_filter_not _).symm
  have hA : r * (univ.filter (fun j => r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).card
      ≤ n * T := by
    calc r * (univ.filter (fun j => r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).card
          = ∑ j ∈ univ.filter (fun j => r ≤ (univ.filter (fun m => w j m ≠ 0)).card), r := by
            rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ univ.filter (fun j => r ≤ (univ.filter (fun m => w j m ≠ 0)).card),
            (univ.filter (fun m => w j m ≠ 0)).card :=
            sum_le_sum (fun j hj => (mem_filter.1 hj).2)
      _ ≤ ∑ j, (univ.filter (fun m => w j m ≠ 0)).card :=
            sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ n * T := hT
  have hB : (univ.filter (fun j => ¬ r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).card
      ≤ M * ((n+1) * ∑ i ∈ range r, n.choose i * 2 ^ i) := by
    have h1 : (univ.filter (fun j => ¬ r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).card
        ≤ M * ((univ.filter (fun j => ¬ r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).image
          (fun j => (κ j, w j))).card := by
      apply card_le_mul_card_image
      intro a ha
      obtain ⟨j, -, rfl⟩ := mem_image.1 ha
      refine le_trans (card_le_card ?_) (hfib j)
      intro j' hj'
      rw [mem_filter] at hj'
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      exact Prod.mk.inj hj'.2
    have h2 : (univ.filter (fun j => ¬ r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).image
          (fun j => (κ j, w j)) ⊆ (univ : Finset (Fin (n+1))) ×ˢ
          ((univ.filter (fun S : Finset (Fin n) => S.card < r)).biUnion
            (fun S => S.powerset.image (signVec S))) := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
      rw [mem_product]
      refine ⟨mem_univ _, ?_⟩
      refine mem_biUnion.2 ⟨univ.filter (fun m => w j m ≠ 0), ?_, ?_⟩
      · rw [mem_filter]
        exact ⟨mem_univ _, lt_of_not_ge (mem_filter.1 hj).2⟩
      · refine mem_image.2 ⟨univ.filter (fun m => w j m = 1), ?_, ?_⟩
        · rw [mem_powerset]
          intro m hm
          rw [mem_filter] at hm ⊢
          refine ⟨mem_univ _, ?_⟩
          rw [hm.2]
          norm_num
        · funext m
          simp only [signVec, mem_filter, mem_univ, true_and]
          rcases hw j m with h | h | h <;> simp [h]
    have h3 := card_le_card h2
    rw [card_product, card_univ, Fintype.card_fin] at h3
    calc _ ≤ M * _ := h1
      _ ≤ M * ((n+1) * ((univ.filter (fun S : Finset (Fin n) => S.card < r)).biUnion
            (fun S => S.powerset.image (signVec S))).card) := Nat.mul_le_mul_left _ h3
      _ ≤ M * ((n+1) * ∑ i ∈ range r, n.choose i * 2 ^ i) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_small_support_le n r))
  calc r * Fintype.card J
        = r * (univ.filter (fun j => r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).card +
          r * (univ.filter (fun j => ¬ r ≤ (univ.filter (fun m => w j m ≠ 0)).card)).card := by
          rw [hcard, mul_add]
    _ ≤ n * T + r * (M * ((n+1) * ∑ i ∈ range r, n.choose i * 2 ^ i)) :=
          add_le_add hA (Nat.mul_le_mul_left _ hB)
    _ = n * T + r * M * (n+1) * ∑ i ∈ Finset.range r, n.choose i * 2^i := by ring

end CollatzConjecture.SwitchDensityCount
