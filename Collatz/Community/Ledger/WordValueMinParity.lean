import Mathlib

/-!
Word value b_X: minimum and parity (lean-bd863a5f276b stage 1,
thinking-h gap45 pair n-0eda269972; lean-f prep, taken by lean-b).

Positions x : Nat -> Nat strictly monotone (x j = j-th element
of X in increasing order), a = |X|:
  b = sum_{j<a} 3^(a-1-j) * 2^(x j).
Stage 1: b >= 3^a - 2^a, and for a >= 1, Odd b iff x 0 = 0
(i.e. 0 in X).  Greedy decode recovery and the pair equation
equivalence are NOT in this stage.
-/

namespace Collatz.Community.Ledger.WordValueMinParity

theorem strictMono_ge (x : Nat → Nat) (hx : StrictMono x) :
    ∀ j : Nat, j ≤ x j := by
  intro j
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
      have h : x j < x (j + 1) := hx (Nat.lt_succ_self j)
      omega

theorem geom_sum (a : Nat) :
    (∑ j ∈ Finset.range a, 3 ^ (a - 1 - j) * 2 ^ j) = 3 ^ a - 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Finset.sum_range_succ]
      have hfactor :
          (∑ j ∈ Finset.range a, 3 ^ (a + 1 - 1 - j) * 2 ^ j)
            = 3 * ∑ j ∈ Finset.range a, 3 ^ (a - 1 - j) * 2 ^ j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hja : j < a := Finset.mem_range.mp hj
        have hexp : a + 1 - 1 - j = (a - 1 - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hfactor, ih]
      have hle : 2 ^ a ≤ 3 ^ a :=
        Nat.pow_le_pow_left (by norm_num) a
      have hlast : 3 ^ (a + 1 - 1 - a) * 2 ^ a = 2 ^ a := by simp
      rw [hlast]
      have h3 : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ]; ring
      have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
      omega

theorem wordValue_ge (x : Nat → Nat) (hx : StrictMono x) (a : Nat) :
    3 ^ a - 2 ^ a
      ≤ ∑ j ∈ Finset.range a, 3 ^ (a - 1 - j) * 2 ^ (x j) := by
  rw [← geom_sum a]
  apply Finset.sum_le_sum
  intro j _
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by norm_num) (strictMono_ge x hx j)

theorem even_two_pow_of_pos {k : Nat} (hk : 1 ≤ k) :
    Even (2 ^ k) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact ⟨2 ^ k, by rw [pow_succ]; ring⟩

theorem wordValue_odd_iff (x : Nat → Nat) (hx : StrictMono x)
    {a : Nat} (ha : 1 ≤ a) :
    Odd (∑ j ∈ Finset.range a, 3 ^ (a - 1 - j) * 2 ^ (x j))
      ↔ x 0 = 0 := by
  constructor
  · intro hodd
    by_contra hx0
    have hx0' : 1 ≤ x 0 := Nat.one_le_iff_ne_zero.mpr hx0
    have heven : Even (∑ j ∈ Finset.range a, 3 ^ (a - 1 - j) * 2 ^ (x j)) := by
      apply Finset.even_sum
      intro j _
      have hj : 1 ≤ x j := le_trans (le_trans hx0' (by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · exact le_refl _
        · exact le_of_lt (hx hjpos))) (le_refl _)
      exact Even.mul_left (even_two_pow_of_pos hj) _
    exact Nat.not_odd_iff_even.mpr heven hodd
  · intro hx0
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have hhead : Odd (3 ^ (a + 1 - 1 - 0) * 2 ^ (x 0)) := by
      rw [hx0]
      simp only [pow_zero, mul_one]
      exact Odd.pow ⟨1, rfl⟩
    have htail : Even (∑ j ∈ Finset.range a,
        3 ^ (a + 1 - 1 - (j + 1)) * 2 ^ (x (j + 1))) := by
      apply Finset.even_sum
      intro j _
      have hj : 1 ≤ x (j + 1) :=
        le_trans (Nat.le_add_left 1 j) (strictMono_ge x hx (j + 1))
      exact Even.mul_left (even_two_pow_of_pos hj) _
    exact Even.add_odd htail hhead

end Collatz.Community.Ledger.WordValueMinParity
