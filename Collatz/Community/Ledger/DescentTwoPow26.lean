import Mathlib
import Collatz.Community.Ledger.DescentTwoPow26B
import Collatz.Community.Ledger.DescentTwoPow26C
import Collatz.Community.Ledger.DescentTwoPow26D
import Collatz.Community.Ledger.DescentTwoPow26E
import Collatz.Community.Ledger.DescentTwoPow26F
import Collatz.Community.Ledger.DescentTwoPow26G
import Collatz.Community.Ledger.DescentTwoPow26H
import Collatz.Community.Ledger.DescentTwoPow26I
import Collatz.Community.Ledger.DescentTwoPow26J
import Collatz.Community.Ledger.DescentTwoPow26K
import Collatz.Community.Ledger.DescentTwoPow26L
import Collatz.Community.Ledger.DescentTwoPow26M
import Collatz.Community.Ledger.DescentTwoPow25

/-! # Every `0 < n ≤ 2^26` reaches `1`

`descent`: every `2 ≤ x ≤ 2^26` eventually falls below itself.
* `x ≤ 2^25`: `DescentTwoPow25.descent`.
* `x = 2^26`: one halving.
* otherwise `x ≥ 2^19`: if `x mod 2^19 ∉ OrbitMinimumResidueTree.survivors 19` the residue tree
  gives a drop (`mem_survivors`); else `x = r + 2^19 q` with `64 ≤ q ≤ 127` and the kernel-checked
  blocks `blockA … blockM` give the drop.

`reachesOne_le`: every `0 < n ≤ 2^26` reaches `1`. -/

namespace CollatzConjecture.DescentTwoPow26


open CollatzConjecture CycleShortPeriodHundred

theorem ok_of_mem {r q : ℕ} (hr : r ∈ OrbitMinimumResidueTree.survivors 19) (h1 : 64 ≤ q)
    (h2 : q ≤ 127) : ok q r = true := by
  have hA := blockA
  have hB := blockB
  have hC := blockC
  have hD := blockD
  have hE := blockE
  have hF := blockF
  have hG := blockG
  have hH := blockH
  have hI := blockI
  have hJ := blockJ
  have hK := blockK
  have hL := blockL
  have hM := blockM
  simp only [okBlock, List.all_eq_true] at hA hB hC hD hE hF hG hH hI hJ hK hL hM
  rcases Nat.lt_or_ge q 69 with h | h
  · exact hA r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 74 with h | h
  · exact hB r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 79 with h | h
  · exact hC r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 84 with h | h
  · exact hD r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 89 with h | h
  · exact hE r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 94 with h | h
  · exact hF r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 99 with h | h
  · exact hG r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 104 with h | h
  · exact hH r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 109 with h | h
  · exact hI r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 114 with h | h
  · exact hJ r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 119 with h | h
  · exact hK r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 124 with h | h
  · exact hL r hr q (by simp; omega)
  · exact hM r hr q (by simp; omega)

theorem descent (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 67108864) : ∃ j, shortcutStep^[j] x < x := by
  rcases Nat.lt_or_ge x 33554433 with hs | hs
  · exact DescentTwoPow25.descent x h2 (by omega)
  rcases Nat.lt_or_ge x 67108864 with hx' | hx'
  swap
  · refine ⟨1, ?_⟩
    have : x = 67108864 := by omega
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

theorem reachesOne_le (n : ℕ) (hn : 0 < n) (hB : n ≤ 67108864) : ReachesOne n :=
  (reachesOne_iff_shortcut n).2 (ReachesOneSmall.reaches_of_descent descent n hn hB)

end CollatzConjecture.DescentTwoPow26
