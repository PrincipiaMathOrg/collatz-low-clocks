import Collatz.Community.Ledger.AffineCriterionBase

/-!
# Two-sided 25-step-delay transfer on the enlarged (189,712) family

For every `j`, with `B = 319369966008922 + 406239826673664 j`,
`c = 248945275234522 + 316659348799488 j` and
`M = 1077873635280111 + 1371059415023616 j`:
`0 < c < B`, `T^20 B = T^45 c`, `T^9 (9B-1) = T^34 (9c-1)`, and if `4B-1` or `M`
is live then `4c-1` is live (`live n := ∀ i ≤ size n, n ≤ T^i n`).
Paper and exact check: note n-95b9c8afc0 (@mingying). Part lean-434db4391675 (statement exactly as asked: `transfer`).
-/

namespace CollatzConjecture.DelayTransfer189

open Function

/-- A computable copy of the shortcut map (`shortcutStep = sc`, see `sc_eq`). -/
def sc (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem sc_eq : shortcutStep = sc := by
  funext x
  unfold shortcutStep sc
  by_cases h : x % 2 = 0
  · rw [if_pos (Nat.even_iff.mpr h), if_pos h]
  · rw [if_neg (by rw [Nat.even_iff]; exact h), if_neg h]

/-- Number of odd steps among the first `t` shortcut steps from `x`. -/
def oddN : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => x % 2 + oddN t (sc x)

theorem sc_lift (r q : ℕ) : sc (r + 2 * q) = sc r + 3 ^ (r % 2) * q := by
  unfold sc
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · rw [if_pos (by omega), if_pos h, h]; simp; omega
  · rw [if_neg (by omega), if_neg (by omega), h]; simp; omega

theorem iter_lift : ∀ t r q : ℕ,
    sc^[t] (r + 2 ^ t * q) = sc^[t] r + 3 ^ (oddN t r) * q ∧
      oddN t (r + 2 ^ t * q) = oddN t r
  | 0, r, q => by simp [oddN]
  | t + 1, r, q => by
    have h2 : r + 2 ^ (t + 1) * q = r + 2 * (2 ^ t * q) := by ring
    rw [h2]
    simp only [iterate_succ_apply, oddN]
    rw [sc_lift, show 3 ^ (r % 2) * (2 ^ t * q) = 2 ^ t * (3 ^ (r % 2) * q) by ring,
      (iter_lift t _ _).1, (iter_lift t _ _).2]
    refine ⟨?_, by omega⟩
    rw [pow_add]; ring

theorem iter_ge : ∀ t r : ℕ, 3 ^ (oddN t r) * r ≤ 2 ^ t * sc^[t] r
  | 0, r => by simp [oddN]
  | t + 1, r => by
    simp only [iterate_succ_apply, oddN]
    have ih := iter_ge t (sc r)
    have hs : 3 ^ (r % 2) * r ≤ 2 * sc r := by
      unfold sc
      rcases Nat.mod_two_eq_zero_or_one r with h | h
      · rw [if_pos h, h]; simp; omega
      · rw [if_neg (by omega), h]; simp; omega
    calc 3 ^ (r % 2 + oddN t (sc r)) * r = 3 ^ (oddN t (sc r)) * (3 ^ (r % 2) * r) := by
          rw [pow_add]; ring
      _ ≤ 3 ^ (oddN t (sc r)) * (2 * sc r) := Nat.mul_le_mul_left _ hs
      _ = 2 * (3 ^ (oddN t (sc r)) * sc r) := by ring
      _ ≤ 2 * (2 ^ t * sc^[t] (sc r)) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (t + 1) * sc^[t] (sc r) := by ring

theorem meet {t r q a v : ℕ} (hv : sc^[t] r = v) (ha : oddN t r = a) :
    sc^[t] (r + 2 ^ t * q) = v + 3 ^ a * q := by
  rw [(iter_lift t r q).1, hv, ha]

/-- The three families of the note. -/
def B (j : ℕ) : ℕ := 319369966008922 + 406239826673664 * j
/-- The cheaper partner `c`. -/
def c (j : ℕ) : ℕ := 248945275234522 + 316659348799488 * j
/-- The row-529 source. -/
def M (j : ℕ) : ℕ := 1077873635280111 + 1371059415023616 * j

/-- `n` is live: its shortcut orbit stays `≥ n` for `Nat.size n` steps. -/
def Live (n : ℕ) : Prop := ∀ i ≤ Nat.size n, n ≤ shortcutStep^[i] n

theorem v20B : sc^[20] 319369966008922 = 222035126897 := by decide
theorem o20B : oddN 20 319369966008922 = 6 := by decide
theorem v45c : sc^[45] 248945275234522 = 222035126897 := by decide
theorem o45c : oddN 45 248945275234522 = 22 := by decide
theorem v9B : sc^[9] 2874329694080297 = 4092551458954175 := by decide
theorem o9B : oddN 9 2874329694080297 = 6 := by decide
theorem v34c : sc^[34] 2240507477110697 = 4092551458954175 := by decide
theorem o34c : oddN 34 2240507477110697 = 22 := by decide
theorem v11N : sc^[11] 1277479864035687 = 4092551458954175 := by decide
theorem o11N : oddN 11 1277479864035687 = 8 := by decide
theorem v6M : sc^[6] 1077873635280111 = 4092551458954175 := by decide
theorem o6M : oddN 6 1077873635280111 = 5 := by decide
theorem v36n : sc^[36] 995781100938087 = 4092551458954175 := by decide
theorem o36n : oddN 36 995781100938087 = 24 := by decide

/-- On the first 36 steps from `4c-1` the odd count pays: `2^i ≤ 3^odd`. -/
theorem prefix_pays : ∀ i < 37, 2 ^ i ≤ 3 ^ oddN i 995781100938087 := by decide

theorem meet_B (j : ℕ) : sc^[20] (B j) = 222035126897 + 282429536481 * j := by
  have h : B j = 319369966008922 + 2 ^ 20 * (387420489 * j) := by unfold B; ring
  rw [h, meet v20B o20B]; ring

theorem meet_c (j : ℕ) : sc^[45] (c j) = 222035126897 + 282429536481 * j := by
  have h : c j = 248945275234522 + 2 ^ 45 * (9 * j) := by unfold c; ring
  rw [h, meet v45c o45c]; ring

/-- The common second meeting point is `4092551458954175 + 5205741216417792 j`. -/
theorem meet_9B (j : ℕ) :
    sc^[9] (9 * B j - 1) = 4092551458954175 + 5205741216417792 * j := by
  have h : 9 * B j - 1 = 2874329694080297 + 2 ^ 9 * (7140934453248 * j) := by
    unfold B; norm_num; omega
  rw [h, meet v9B o9B]; ring

theorem meet_9c (j : ℕ) :
    sc^[34] (9 * c j - 1) = 4092551458954175 + 5205741216417792 * j := by
  have h : 9 * c j - 1 = 2240507477110697 + 2 ^ 34 * (165888 * j) := by
    unfold c; norm_num; omega
  rw [h, meet v34c o34c]; ring

theorem meet_4B (j : ℕ) :
    sc^[11] (4 * B j - 1) = 4092551458954175 + 5205741216417792 * j := by
  have h : 4 * B j - 1 = 1277479864035687 + 2 ^ 11 * (793437161472 * j) := by
    unfold B; norm_num; omega
  rw [h, meet v11N o11N]; ring

theorem meet_M (j : ℕ) : sc^[6] (M j) = 4092551458954175 + 5205741216417792 * j := by
  have h : M j = 1077873635280111 + 2 ^ 6 * (21422803359744 * j) := by unfold M; ring
  rw [h, meet v6M o6M]; ring

theorem meet_4c (j : ℕ) :
    sc^[36] (4 * c j - 1) = 4092551458954175 + 5205741216417792 * j := by
  have h : 4 * c j - 1 = 995781100938087 + 2 ^ 36 * (18432 * j) := by
    unfold c; norm_num; omega
  rw [h, meet v36n o36n]; ring

/-- The first 36 steps from `4c-1` never go below `4c-1`. -/
theorem prefix_live (j i : ℕ) (hi : i ≤ 36) : 4 * c j - 1 ≤ sc^[i] (4 * c j - 1) := by
  have hn : 4 * c j - 1 = 995781100938087 + 2 ^ i * (2 ^ (47 - i) * (9 * j)) := by
    have h47 : (2:ℕ) ^ i * 2 ^ (47 - i) = 2 ^ 47 := by rw [← pow_add]; congr 1; omega
    rw [← mul_assoc, h47]; unfold c; norm_num; omega
  have hodd : oddN i (4 * c j - 1) = oddN i 995781100938087 := by
    rw [hn]; exact (iter_lift _ _ _).2
  have hge := iter_ge i (4 * c j - 1)
  rw [hodd] at hge
  have hp := prefix_pays i (by omega)
  have h3 : 2 ^ i * (4 * c j - 1) ≤ 2 ^ i * sc^[i] (4 * c j - 1) :=
    (Nat.mul_le_mul_right _ hp).trans hge
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- A live source meeting `n` at `sc^[36] n` with delay `36 - s` makes `n` live. -/
theorem live_of_source {n N s : ℕ} (hs : s ≤ 36) (hnN : n ≤ N)
    (hmeet : sc^[s] N = sc^[36] n) (hpre : ∀ i ≤ 36, n ≤ sc^[i] n)
    (hN : ∀ i ≤ Nat.size N, N ≤ sc^[i] N) : ∀ i ≤ Nat.size n, n ≤ sc^[i] n := by
  intro i hi
  by_cases h36 : i ≤ 36
  · exact hpre i h36
  · have hsz : Nat.size n ≤ Nat.size N := Nat.size_le_size hnN
    have hi' : sc^[i] n = sc^[i - 36 + s] N := by
      rw [iterate_add_apply, hmeet, ← iterate_add_apply]; congr 1; omega
    rw [hi']
    exact hnN.trans (hN _ (by omega))

/-- **The transfer.** Both meetings have delay 25 and either source pays for `4c-1`. -/
theorem transfer (j : ℕ) :
    0 < c j ∧ c j < B j ∧
    shortcutStep^[20] (B j) = shortcutStep^[45] (c j) ∧
    shortcutStep^[9] (9 * B j - 1) = shortcutStep^[34] (9 * c j - 1) ∧
    ((Live (4 * B j - 1) ∨ Live (M j)) → Live (4 * c j - 1)) := by
  unfold Live
  rw [sc_eq]
  refine ⟨by unfold c; omega, by unfold B c; omega, by rw [meet_B, meet_c],
    by rw [meet_9B, meet_9c], ?_⟩
  rintro (h | h)
  · exact live_of_source (s := 11) (by norm_num) (by unfold B c; omega)
      (by rw [meet_4B, meet_4c]) (fun i hi => prefix_live j i hi) h
  · exact live_of_source (s := 6) (by norm_num) (by unfold M c; omega)
      (by rw [meet_M, meet_4c]) (fun i hi => prefix_live j i hi) h

end CollatzConjecture.DelayTransfer189
