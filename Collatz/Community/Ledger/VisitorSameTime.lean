import Mathlib
import Collatz.Community.Ledger.VisitorMergeLemma

/-!
# Same-time and late visitors on a protected prefix

Corollaries of `VisitorMergeLemma.lt_of_merge` (n-6681877032 §2, n-94144cba4f). Take `x` odd or
`x ≡ 2 (mod 3)`, and suppose every even entry in the parity word of `x` before date `t` is
followed by two odd entries. Then:
* `lt_of_same_time_visitor`: every `y ≠ x` with `T^[t] y = T^[t] x` satisfies `x < y`;
* `le_of_late_visitor`: every positive `y` with `T^[u] y = T^[t] x` and `u ≥ t` satisfies
  `x ≤ T^[u - t] y`. So a smaller visitor arriving at the owner's date or later must first
  rise to at least `x`.
Visitors arriving early (`u < t`) are not covered.
-/

namespace CollatzConjecture.VisitorSameTime

open CollatzConjecture.VisitorMergeLemma

/-- **No smaller same-time visitor on a protected prefix.** If `x` is odd or `x ≡ 2 (mod 3)`, every
even entry of the parity word of `x` before index `t` is followed by odd entries at the next two
indices (as far as they are `< t`), and `y ≠ x` reaches `T^[t] x` at the same date `t`, then
`x < y`. -/
theorem lt_of_same_time_visitor {x y t : ℕ} (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : x % 2 = 1 ∨ x % 3 = 2) (hvis : T^[t] y = T^[t] x) (hne : y ≠ x)
    (hrun : ∀ i < t, T^[i] x % 2 = 0 →
      (i + 1 < t → T^[i + 1] x % 2 = 1) ∧ (i + 2 < t → T^[i + 2] x % 2 = 1)) :
    x < y := by
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; exact absurd hvis (by simpa using hne)
    · exact h
  have hex : ∃ k, T^[k + 1] y = T^[k + 1] x := ⟨t - 1, by rw [Nat.sub_add_cancel ht]; exact hvis⟩
  classical
  set s := Nat.find hex with hsdef
  have hs : T^[s + 1] y = T^[s + 1] x := Nat.find_spec hex
  have hst : s + 1 ≤ t := by
    have := Nat.find_min' hex (show T^[(t - 1) + 1] y = T^[(t - 1) + 1] x by
      rw [Nat.sub_add_cancel ht]; exact hvis)
    omega
  have hne' : T^[s] y ≠ T^[s] x := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0]; simpa using hne
    · have hmin := Nat.find_min hex (show s - 1 < s by omega)
      rw [Nat.sub_add_cancel hpos] at hmin
      exact hmin
  exact VisitorMergeLemma.lt_of_merge hx0 hy0 hx hs hne' (fun i hi he => by
    have h := hrun i (by omega) he
    exact ⟨fun h1 => h.1 (by omega), fun h2 => h.2 (by omega)⟩)

theorem T_pos {n : ℕ} (h : 0 < n) : 0 < T n := by
  unfold T; split_ifs with h2 <;> omega

theorem iterate_T_pos {n : ℕ} (h : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

/-- **Late visitors pass through `x`'s level.** Under the same hypotheses on `x` and its word
through date `t`, any positive `y` with `T^[u] y = T^[t] x` at a date `u ≥ t` satisfies
`x ≤ T^[u - t] y`. In particular a visitor `y < x` must first rise to at least `x`. -/
theorem le_of_late_visitor {x y t u : ℕ} (hx0 : 0 < x) (hy0 : 0 < y)
    (hx : x % 2 = 1 ∨ x % 3 = 2) (htu : t ≤ u) (hvis : T^[u] y = T^[t] x)
    (hrun : ∀ i < t, T^[i] x % 2 = 0 →
      (i + 1 < t → T^[i + 1] x % 2 = 1) ∧ (i + 2 < t → T^[i + 2] x % 2 = 1)) :
    x ≤ T^[u - t] y := by
  by_cases heq : T^[u - t] y = x
  · omega
  · have hv : T^[t] (T^[u - t] y) = T^[t] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' htu]; exact hvis
    exact (lt_of_same_time_visitor hx0 (iterate_T_pos hy0 _) hx hv heq hrun).le

end CollatzConjecture.VisitorSameTime
