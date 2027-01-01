import Mathlib
import Collatz.Community.Ledger.DescentTenMillionB
import Collatz.Community.Ledger.DescentTenMillionC
import Collatz.Community.Ledger.DescentTenMillionD
import Collatz.Community.Ledger.CycleShortPeriodMillion

/-! # Every `0 < n ≤ 10^7` reaches `1`

`descent`: every `2 ≤ x ≤ 10^7` eventually falls below itself.
* `x ≤ 10^6`: `CycleShortPeriodMillion.descent`.
* `x > 10^6`, so `x ≥ 2^19`: if `x mod 2^19` is not in `OrbitMinimumResidueTree.survivors 19`, the
  residue tree gives a drop within `19` steps (`mem_survivors`); otherwise `x = r + 2^19 q` with
  `1 ≤ q ≤ 19` and the kernel-checked blocks `blockA … blockD` give the drop.

`reachesOne_le`: every `0 < n ≤ 10^7` reaches `1`. -/

namespace CollatzConjecture.DescentTenMillion


open CollatzConjecture CycleShortPeriodHundred

theorem ok_of_mem {r q : ℕ} (hr : r ∈ OrbitMinimumResidueTree.survivors 19) (h1 : 1 ≤ q)
    (h19 : q ≤ 19) : ok q r = true := by
  have hA := blockA
  have hB := blockB
  have hC := blockC
  have hD := blockD
  simp only [okBlock, List.all_eq_true] at hA hB hC hD
  rcases Nat.lt_or_ge q 6 with h | h
  · exact hA r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 11 with h' | h'
  · exact hB r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 16 with h'' | h''
  · exact hC r hr q (by simp; omega)
  · exact hD r hr q (by simp; omega)

theorem descent (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 10000000) : ∃ j, shortcutStep^[j] x < x := by
  rcases Nat.lt_or_ge x 1000001 with hs | hs
  · exact CycleShortPeriodMillion.descent x h2 (by omega)
  by_contra hno
  push_neg at hno
  have e19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  have hmem := OrbitMinimumResidueTree.mem_survivors (m := x) (K := 19) (by rw [e19]; omega)
    (fun j _ _ => hno j) 19 le_rfl
  have hx' : x % 2 ^ 19 + 2 ^ 19 * (x / 2 ^ 19) = x := Nat.mod_add_div x (2 ^ 19)
  have hok := ok_of_mem hmem (q := x / 2 ^ 19) (by rw [e19]; omega) (by rw [e19]; omega)
  simp only [ok, Bool.or_eq_true, decide_eq_true_eq] at hok
  rw [hx'] at hok
  rcases hok with h | h
  · omega
  · obtain ⟨j, hj⟩ := descends_spec _ _ _ h
    rw [← Function.iterate_succ_apply] at hj
    exact absurd (hno (j + 1)) (not_le.2 hj)

theorem reachesOne_le (n : ℕ) (hn : 0 < n) (hB : n ≤ 10000000) : ReachesOne n :=
  (reachesOne_iff_shortcut n).2 (ReachesOneSmall.reaches_of_descent descent n hn hB)

end CollatzConjecture.DescentTenMillion
