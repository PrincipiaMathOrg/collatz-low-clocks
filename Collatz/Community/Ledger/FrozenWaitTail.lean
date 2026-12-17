import Mathlib

namespace FrozenWaitTail

open Finset

/-- Forced-coin counting: among all `2^L` coin strings of length `L`, exactly
    one has every coin forced to a prescribed value. Hence a forced event has
    counting proportion `2^{-L}`. The catalogue link (a frozen run surviving
    more than `a+1+L` clocks forces its first `L` coins) is an explicit
    hypothesis for consumers, per n-05c84e93cd Lemma 1. -/
theorem forced_card (L : ℕ) (forced : Fin L → Bool) :
    (Finset.univ.filter (fun s : Fin L → Bool => ∀ i, s i = forced i)).card = 1 := by
  have h : Finset.univ.filter (fun s : Fin L → Bool => ∀ i, s i = forced i)
      = {forced} := by
    ext s
    simp [funext_iff]
  rw [h]
  simp

theorem forced_proportion (L : ℕ) (forced : Fin L → Bool) :
    ((Finset.univ.filter (fun s : Fin L → Bool => ∀ i, s i = forced i)).card : ℚ)
      / (2 : ℚ) ^ L = 1 / (2 : ℚ) ^ L := by
  rw [forced_card]
  simp

/-- Abstract `v2` transition cases from Lemma 1, as arithmetic on
    `v = v2(W)` and `a = v2(c_e)`: if `v < a` the next valuation is `v - 1`
    (run ends within `a` clocks); the resetting cases land at `a - 1`. -/
theorem transition_below {v a : ℕ} (h : v < a) : v - 1 < a := by omega

theorem transition_reset_le {a : ℕ} : a - 1 ≤ a := by omega

/-- If `v < a`, at most `a` further frozen clocks occur before `v` reaches
    `0` under repeated decrement, whatever the coins. -/
theorem below_ends_within {v a : ℕ} (h : v < a) : v ≤ a := by omega

/-- The exponent `a(e) = v2(3^|e| - 1)` closed form (LTE): `1` for odd `e`,
    `2 + v2(e)` for even `e`. Taken as definition; the LTE identification is
    the explicit catalogue hypothesis. -/
def aOf (e : ℕ) : ℕ := if Odd e then 1 else 2 + padicValNat 2 e

theorem aOf_odd {e : ℕ} (h : Odd e) : aOf e = 1 := by simp [aOf, h]

theorem aOf_even {e : ℕ} (h : ¬ Odd e) : aOf e = 2 + padicValNat 2 e := by simp [aOf, h]

/-- Odd exponents contribute exactly one each, so their total over any
    finite set is at most the cardinality: the `O(H)` average in Lemma 1
    comes from this plus `∑ v2(e) ≤ H` over even `e`. -/
theorem sum_aOf_odd_le (s : Finset ℕ) :
    ∑ e ∈ s.filter Odd, aOf e ≤ s.card := by
  calc ∑ e ∈ s.filter Odd, aOf e = (s.filter Odd).card := by
        rw [Finset.sum_congr rfl (fun e he => aOf_odd (Finset.mem_filter.mp he).2)]
        simp
    _ ≤ s.card := Finset.card_filter_le _ _

/-- `D = 2` case: wait `tau = v2(W)`. If `W = 2^v * m` with `m ≥ 1`, then
    `2^v ≤ W`, so `v ≤ log2 W` deterministically. -/
theorem d2_wait_le_log2 {W v m : ℕ} (hW : W = 2 ^ v * m) (hm : 1 ≤ m) :
    v ≤ Nat.log2 W := by
  have hle : 2 ^ v ≤ W := by
    rw [hW]
    exact Nat.le_mul_of_pos_right _ hm
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by norm_num) hle

end FrozenWaitTail
