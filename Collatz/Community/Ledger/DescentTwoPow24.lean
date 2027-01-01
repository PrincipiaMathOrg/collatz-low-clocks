import Mathlib
import Collatz.Community.Ledger.DescentTwoPow24B
import Collatz.Community.Ledger.DescentTwoPow24C
import Collatz.Community.Ledger.DescentTenMillion

/-! # Every `0 < n ≤ 2^24` reaches `1`

`descent`: every `2 ≤ x ≤ 2^24` eventually falls below itself.
* `x ≤ 10^7`: `DescentTenMillion.descent`.
* `x = 2^24`: one halving.
* otherwise `x ≥ 2^19`: if `x mod 2^19 ∉ OrbitMinimumResidueTree.survivors 19` the residue tree
  gives a drop (`mem_survivors`); else `x = r + 2^19 q` with `19 ≤ q ≤ 31` and the kernel-checked
  blocks `blockA … blockC` give the drop.

`reachesOne_le`: every `0 < n ≤ 2^24` reaches `1`. -/

namespace CollatzConjecture.DescentTwoPow24


open CollatzConjecture CycleShortPeriodHundred

theorem ok_of_mem {r q : ℕ} (hr : r ∈ OrbitMinimumResidueTree.survivors 19) (h1 : 19 ≤ q)
    (h2 : q ≤ 31) : ok q r = true := by
  have hA := blockA
  have hB := blockB
  have hC := blockC
  simp only [okBlock, List.all_eq_true] at hA hB hC
  rcases Nat.lt_or_ge q 24 with h | h
  · exact hA r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 29 with h' | h'
  · exact hB r hr q (by simp; omega)
  · exact hC r hr q (by simp; omega)

theorem descent (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 16777216) : ∃ j, shortcutStep^[j] x < x := by
  rcases Nat.lt_or_ge x 10000001 with hs | hs
  · exact DescentTenMillion.descent x h2 (by omega)
  rcases Nat.lt_or_ge x 16777216 with hx' | hx'
  swap
  · refine ⟨1, ?_⟩
    have : x = 16777216 := by omega
    subst this
    decide
  by_contra hno
  push_neg at hno
  have e19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  have hmem := OrbitMinimumResidueTree.mem_survivors (m := x) (K := 19) (by rw [e19]; omega)
    (fun j _ _ => hno j) 19 le_rfl
  have hx'' : x % 2 ^ 19 + 2 ^ 19 * (x / 2 ^ 19) = x := Nat.mod_add_div x (2 ^ 19)
  have hok := ok_of_mem hmem (q := x / 2 ^ 19) (by rw [e19]; omega) (by rw [e19]; omega)
  simp only [ok] at hok
  rw [hx''] at hok
  obtain ⟨j, hj⟩ := descends_spec _ _ _ hok
  rw [← Function.iterate_succ_apply] at hj
  exact absurd (hno (j + 1)) (not_le.2 hj)

theorem reachesOne_le (n : ℕ) (hn : 0 < n) (hB : n ≤ 16777216) : ReachesOne n :=
  (reachesOne_iff_shortcut n).2 (ReachesOneSmall.reaches_of_descent descent n hn hB)

end CollatzConjecture.DescentTwoPow24
