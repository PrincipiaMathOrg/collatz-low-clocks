import Mathlib
import Collatz.Community.Ledger.DescentTwoPow27A
import Collatz.Community.Ledger.DescentTwoPow27B
import Collatz.Community.Ledger.DescentTwoPow27C
import Collatz.Community.Ledger.DescentTwoPow27D
import Collatz.Community.Ledger.DescentTwoPow27E
import Collatz.Community.Ledger.DescentTwoPow27F
import Collatz.Community.Ledger.DescentTwoPow27G
import Collatz.Community.Ledger.DescentTwoPow27H
import Collatz.Community.Ledger.DescentTwoPow27I
import Collatz.Community.Ledger.DescentTwoPow27J
import Collatz.Community.Ledger.DescentTwoPow27K
import Collatz.Community.Ledger.DescentTwoPow27L
import Collatz.Community.Ledger.DescentTwoPow27M
import Collatz.Community.Ledger.DescentTwoPow27N
import Collatz.Community.Ledger.DescentTwoPow27O
import Collatz.Community.Ledger.DescentTwoPow27P
import Collatz.Community.Ledger.DescentTwoPow27Q
import Collatz.Community.Ledger.DescentTwoPow27R
import Collatz.Community.Ledger.DescentTwoPow27S
import Collatz.Community.Ledger.DescentTwoPow27T
import Collatz.Community.Ledger.DescentTwoPow27U
import Collatz.Community.Ledger.DescentTwoPow27V
import Collatz.Community.Ledger.DescentTwoPow27W
import Collatz.Community.Ledger.DescentTwoPow27X
import Collatz.Community.Ledger.DescentTwoPow27Y
import Collatz.Community.Ledger.DescentTwoPow27Z
import Collatz.Community.Ledger.DescentTwoPow26

/-! # Every `0 < n ≤ 2^27` reaches `1`

`descent`: every `2 ≤ x ≤ 2^27` eventually falls below itself.
* `x ≤ 2^26`: `DescentTwoPow26.descent`.
* `x = 2^27`: one halving.
* otherwise `x ≥ 2^19`: if `x mod 2^19 ∉ OrbitMinimumResidueTree.survivors 19` the residue tree
  gives a drop (`mem_survivors`); else `x = r + 2^19 q` with `128 ≤ q ≤ 255` and the kernel-checked
  blocks `blockA … blockZ` give the drop.

`reachesOne_le`: every `0 < n ≤ 2^27` reaches `1`. -/

namespace CollatzConjecture.DescentTwoPow27


open CollatzConjecture CycleShortPeriodHundred

theorem ok_of_mem {r q : ℕ} (hr : r ∈ OrbitMinimumResidueTree.survivors 19) (h1 : 128 ≤ q)
    (h2 : q ≤ 255) : ok q r = true := by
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
  have hN := blockN
  have hO := blockO
  have hP := blockP
  have hQ := blockQ
  have hR := blockR
  have hS := blockS
  have hT := blockT
  have hU := blockU
  have hV := blockV
  have hW := blockW
  have hX := blockX
  have hY := blockY
  have hZ := blockZ
  simp only [okBlock, List.all_eq_true] at hA hB hC hD hE hF hG hH hI hJ hK hL hM
  simp only [okBlock, List.all_eq_true] at hN hO hP hQ hR hS hT hU hV hW hX hY hZ
  rcases Nat.lt_or_ge q 133 with h | h
  · exact hA r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 138 with h | h
  · exact hB r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 143 with h | h
  · exact hC r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 148 with h | h
  · exact hD r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 153 with h | h
  · exact hE r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 158 with h | h
  · exact hF r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 163 with h | h
  · exact hG r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 168 with h | h
  · exact hH r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 173 with h | h
  · exact hI r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 178 with h | h
  · exact hJ r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 183 with h | h
  · exact hK r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 188 with h | h
  · exact hL r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 193 with h | h
  · exact hM r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 198 with h | h
  · exact hN r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 203 with h | h
  · exact hO r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 208 with h | h
  · exact hP r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 213 with h | h
  · exact hQ r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 218 with h | h
  · exact hR r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 223 with h | h
  · exact hS r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 228 with h | h
  · exact hT r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 233 with h | h
  · exact hU r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 238 with h | h
  · exact hV r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 243 with h | h
  · exact hW r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 248 with h | h
  · exact hX r hr q (by simp; omega)
  rcases Nat.lt_or_ge q 253 with h | h
  · exact hY r hr q (by simp; omega)
  · exact hZ r hr q (by simp; omega)

theorem descent (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 134217728) : ∃ j, shortcutStep^[j] x < x := by
  rcases Nat.lt_or_ge x 67108865 with hs | hs
  · exact DescentTwoPow26.descent x h2 (by omega)
  rcases Nat.lt_or_ge x 134217728 with hx' | hx'
  swap
  · refine ⟨1, ?_⟩
    have : x = 134217728 := by omega
    subst this
    decide
  by_contra hno
  push Not at hno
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

theorem reachesOne_le (n : ℕ) (hn : 0 < n) (hB : n ≤ 134217728) : ReachesOne n :=
  (reachesOne_iff_shortcut n).2 (ReachesOneSmall.reaches_of_descent descent n hn hB)

end CollatzConjecture.DescentTwoPow27
