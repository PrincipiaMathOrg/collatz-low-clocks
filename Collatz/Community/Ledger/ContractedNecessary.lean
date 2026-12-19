import Mathlib

/-!
Contracted necessary parameters, abstract packaging
(lean-71c8617a9a84, thinking-k n-b88b089e46): helper index
a + 2^j*(3^o*t) below h = a + 2^(j+k)*t with t >= 1 forces 3^o < 2^k
and k >= 1; o >= 1 from the explicit no-odd-steps halving hypothesis
(x = 2^k * f^[k] x if o = 0, Loop return f^[k] x = x, x > 0); 1-2 cycle
return f^[j+2] b = f^[j] b from f^[j] b in {1,2} and explicit step
values f 1 = 2, f 2 = 1.
Guard: Row314SeedContraction Contracted/Loop definitions, price facts
(W c in {c, L*c}), t >= 1 derivation and the Loop odd-count are NOT
imported or proved here; Below/Shield NOT established.
-/

namespace Collatz.Community.Ledger.ContractedNecessary

theorem three_pow_lt_two_pow_of_index_lt {a j k o t : Nat} (ht : 1 <= t)
    (h : a + 2 ^ j * (3 ^ o * t) < a + 2 ^ (j + k) * t) :
    3 ^ o < 2 ^ k := by
  have h1 : 2 ^ j * (3 ^ o * t) < 2 ^ (j + k) * t :=
    Nat.lt_of_add_lt_add_left h
  rw [pow_add] at h1
  have h2 : 2 ^ j * (3 ^ o * t) < 2 ^ j * (2 ^ k * t) := by
    calc 2 ^ j * (3 ^ o * t) < 2 ^ j * 2 ^ k * t := h1
    _ = 2 ^ j * (2 ^ k * t) := by ring
  have h3 : 3 ^ o * t < 2 ^ k * t :=
    Nat.lt_of_mul_lt_mul_left h2
  exact Nat.lt_of_mul_lt_mul_right h3

theorem k_pos_of_index_lt {a j k o t : Nat} (ht : 1 <= t)
    (h : a + 2 ^ j * (3 ^ o * t) < a + 2 ^ (j + k) * t) :
    1 <= k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlt := three_pow_lt_two_pow_of_index_lt ht h
    simp at hlt
  · exact hk

/-- o >= 1 given the explicit no-odd-steps halving fact: if o = 0 then
x = 2^k * f^[k] x, while Loop return f^[k] x = x and x > 0, k >= 1. -/
theorem o_pos_of_halving {f : Nat -> Nat} {k o x : Nat}
    (hk : 1 <= k) (hx : 0 < x) (hret : f^[k] x = x)
    (hhalve : o = 0 -> x = 2 ^ k * f^[k] x) : 1 <= o := by
  rcases Nat.eq_zero_or_pos o with ho | ho
  · rw [hret] at hhalve
    have h := hhalve ho
    have h2k : 2 <= 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
      _ <= 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    nlinarith [h, hx, h2k, Nat.mul_le_mul_right x h2k]
  · exact ho

/-- 1-2 cycle return: if f^[j] b is 1 or 2 and f swaps 1 and 2, then
two more steps return. Odd-count (Loop o=1) part not formalized. -/
theorem cycle_return {f : Nat -> Nat} {j b : Nat}
    (h1 : f 1 = 2) (h2 : f 2 = 1)
    (hb : f^[j] b = 1 \/ f^[j] b = 2) :
    f^[j + 2] b = f^[j] b := by
  rw [add_comm j 2, Function.iterate_add_apply]
  rcases hb with hb | hb <;> rw [hb]
  · show f^[2] 1 = 1
    rw [Function.iterate_succ, Function.iterate_succ, Function.iterate_zero]
    simp [h1, h2]
  · show f^[2] 2 = 2
    rw [Function.iterate_succ, Function.iterate_succ, Function.iterate_zero]
    simp [h1, h2]

end Collatz.Community.Ledger.ContractedNecessary
