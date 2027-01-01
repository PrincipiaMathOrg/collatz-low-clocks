import Mathlib
import Collatz.Community.Ledger.VisitorEarly

/-!
# Smaller visitors of `{h ≥ 2}`-block prefixes must rise above the start

Follows `VisitorEarly` (n-d807223981). `above_start`: if `x ≡ 3 mod 4` and every even entry of
the parity word of `x` before `t` is followed by two odd entries, then `x ≤ T^[j] x` for `j ≤ t`
(each even value `X_j` satisfies `4 X_j = 9 X_{j-2} + 5`). Combined with
`VisitorEarly.smaller_visitor_late`: any `0 < y < x` visiting `T^[t] x` arrives strictly after
date `t`, and its orbit has reached at least `x` by time `u - t` (`smaller_visitor_rises`).
-/

namespace CollatzConjecture.VisitorRise

open CollatzConjecture.VisitorMergeLemma CollatzConjecture.VisitorEarly

/-- On a prefix starting with two odd steps (`x ≡ 3 mod 4`) in which every even entry is followed
by two odd entries, the orbit never drops below `x`. -/
theorem above_start {x t : ℕ} (hx4 : x % 4 = 3)
    (hrun : ∀ i < t, T^[i] x % 2 = 0 →
      (i + 1 < t → T^[i + 1] x % 2 = 1) ∧ (i + 2 < t → T^[i + 2] x % 2 = 1)) :
    ∀ j ≤ t, x ≤ T^[j] x := by
  have hs : ∀ i, T^[i + 1] x = T (T^[i] x) := fun i => Function.iterate_succ_apply' T i x
  have h0 : T^[0] x % 2 = 1 := by simp; omega
  have h1 : T^[1] x % 2 = 1 := by
    have := T_odd (show x % 2 = 1 by omega)
    simp only [Function.iterate_one]; omega
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | j
    · simp
    rcases Nat.mod_two_eq_zero_or_one (T^[j] x) with he | ho
    · -- even step at index j: indices j-1, j-2 are odd
      have hj2 : 2 ≤ j := by
        rcases j with _ | _ | j
        · rw [h0] at he; omega
        · rw [h1] at he; omega
        · omega
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have hb : T^[k + 1] x = T (T^[k] x) := hs k
      have hc : T^[k + 2] x = T (T^[k + 1] x) := hs (k + 1)
      have hd : T^[k + 2 + 1] x = T (T^[k + 2] x) := hs (k + 2)
      have hk1 : T^[k + 1] x % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (T^[k + 1] x) with h | h
        · have := (hrun (k + 1) (by omega) h).1 (by omega)
          rw [show k + 1 + 1 = k + 2 by omega] at this; omega
        · exact h
      have hk0 : T^[k] x % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h | h
        · have := (hrun k (by omega) h).2 (by omega); omega
        · exact h
      have ihk := ih k (by omega) (by omega)
      have e1 := T_odd hk0
      have e2 := T_odd hk1
      have e3 := T_even he
      rw [← hb] at e1
      rw [← hc] at e2
      rw [← hd] at e3
      omega
    · have ihj := ih j (by omega) (by omega)
      have e := T_odd ho
      rw [hs j]; omega

/-- **Smaller visitors of a `{h ≥ 2}`-block prefix must rise above the start.** Let `x ≡ 3 mod 4`,
and suppose every even entry of the parity word of `x` before date `t` is followed by two odd
entries (every word of complete blocks `O^h E` with `h ≥ 2`, e.g. every `{2,3,4}`-word, qualifies).
Then any `0 < y < x` with `T^[u] y = T^[t] x` has `t < u` and `x ≤ T^[u - t] y`. -/
theorem smaller_visitor_rises {x y t u : ℕ} (hx4 : x % 4 = 3) (hy0 : 0 < y) (hyx : y < x)
    (hvis : T^[u] y = T^[t] x)
    (hrun : ∀ i < t, T^[i] x % 2 = 0 →
      (i + 1 < t → T^[i + 1] x % 2 = 1) ∧ (i + 2 < t → T^[i + 2] x % 2 = 1)) :
    t < u ∧ x ≤ T^[u - t] y :=
  smaller_visitor_late (by omega) hy0 hyx (Or.inl (by omega)) hvis hrun (above_start hx4 hrun)

end CollatzConjecture.VisitorRise
