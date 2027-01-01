import Mathlib
import Collatz.Community.Ledger.NegativeShellImage
import Collatz.Community.Ledger.NegativeShellTail

/-!
# Shell visits of one simple negative trajectory (n-44e78e9066, the bound `D_t`)

Let `x_0, …, x_L` be a forward `F`-trajectory with distinct values, and `I` a set of indices
whose values lie in `[0, 6·2^t)` and are pairwise distinct mod `2^t`. Then
`#I ≤ t + 6·3^j + ∑_{j<h≤t} C(t,h)`: at most `t` indices are too late for `t` more steps,
those with `≤ j` odd steps go injectively (time shift) below `6·3^j`, and those with `> j` odd
steps are separated by their parity words.
-/

namespace CollatzConjecture.NegativeParityWord


open Finset

theorem traj_add {x : ℕ → ℤ} (hx : ∀ k, x (k + 1) = F (x k)) (k : ℕ) :
    ∀ t, x (k + t) = F^[t] (x k)
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', ← traj_add hx k t, ← add_assoc, hx]

theorem shell_count {x : ℕ → ℤ} (hx : ∀ k, x (k + 1) = F (x k)) {L t : ℕ} (j : ℕ)
    (hinj : Set.InjOn x (range (L + 1) : Finset ℕ)) {I : Finset ℕ} (hI : I ⊆ range (L + 1))
    (hpos : ∀ k ∈ I, 0 ≤ x k ∧ x k < 6 * 2 ^ t)
    (hres : Set.InjOn (fun k => x k % 2 ^ t) (I : Set ℕ)) :
    I.card ≤ t + 6 * 3 ^ j + ∑ h ∈ Ioc j t, t.choose h := by
  set late := I.filter fun k => L < k + t
  set low := I.filter fun k => k + t ≤ L ∧ oddCount t (x k) ≤ j
  set high := I.filter fun k => j < oddCount t (x k)
  have hsub : I ⊆ late ∪ low ∪ high := by
    intro k hk
    simp only [late, low, high, mem_union, mem_filter]
    by_cases h1 : L < k + t
    · exact Or.inl (Or.inl ⟨hk, h1⟩)
    · by_cases h2 : oddCount t (x k) ≤ j
      · exact Or.inl (Or.inr ⟨hk, by omega, h2⟩)
      · exact Or.inr ⟨hk, by omega⟩
  -- late indices
  have hlate : late.card ≤ t := by
    have : late ⊆ Ico (L + 1 - t) (L + 1) := by
      intro k hk
      simp only [late, mem_filter] at hk
      have := mem_range.1 (hI hk.1)
      exact mem_Ico.2 ⟨by omega, by omega⟩
    calc late.card ≤ (Ico (L + 1 - t) (L + 1)).card := card_le_card this
      _ = L + 1 - (L + 1 - t) := Nat.card_Ico _ _
      _ ≤ t := by omega
  -- few odd steps: time shift into [0, 6·3^j)
  have hlow : low.card ≤ 6 * 3 ^ j := by
    have h := card_le_card_of_injOn (fun k => x (k + t)) (t := Ico (0 : ℤ) (6 * 3 ^ j))
      (s := low) ?_ ?_
    · rw [Int.card_Ico, sub_zero] at h
      have e : ((6 : ℤ) * 3 ^ j).toNat = 6 * 3 ^ j := by
        rw [show (6 : ℤ) * 3 ^ j = ((6 * 3 ^ j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      rw [e] at h; exact h
    · intro k hk
      simp only [low, coe_filter, Set.mem_setOf_eq] at hk
      obtain ⟨hk, -, hj⟩ := hk
      obtain ⟨h0, h6⟩ := hpos k hk
      simp only [coe_Ico, Set.mem_Ico]
      rw [traj_add hx k t]
      exact ⟨iterate_nonneg t h0, iterate_lt_of_shell h0 h6 hj⟩
    · intro a ha b hb hab
      simp only [low, coe_filter, Set.mem_setOf_eq] at ha hb
      have := hinj (by simp only [coe_range, Set.mem_Iio]; omega)
        (by simp only [coe_range, Set.mem_Iio]; omega) hab
      simpa using this
  -- many odd steps: separated by parity words
  have hhigh : high.card ≤ ∑ h ∈ Ioc j t, t.choose h := by
    rw [← card_subsets_gt]
    apply card_le_card_of_injOn (fun k => oddSet t (x k))
    · intro k hk
      simp only [high, coe_filter, Set.mem_setOf_eq] at hk
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, card_oddSet]
      exact hk.2
    · intro a ha b hb hab
      simp only [high, coe_filter, Set.mem_setOf_eq] at ha hb
      exact hres ha.1 hb.1 (modEq_of_parity (parity_of_oddSet hab))
  calc I.card ≤ (late ∪ low ∪ high).card := card_le_card hsub
    _ ≤ late.card + low.card + high.card := by
        have := card_union_le (late ∪ low) high; have := card_union_le late low; omega
    _ ≤ t + 6 * 3 ^ j + ∑ h ∈ Ioc j t, t.choose h := by omega

end CollatzConjecture.NegativeParityWord
