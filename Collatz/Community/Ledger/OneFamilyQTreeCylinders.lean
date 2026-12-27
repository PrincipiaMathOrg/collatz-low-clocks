import Mathlib

/-!
# One-family (2;1,4) Q-tree cylinders on `B = 10 + 144 k`

Exact parametric identities for the parents `B(k) = 10 + 144 k` and arms `9 B - 1` under the
shortcut map `T n = n / 2` (even), `(3 n + 1) / 2` (odd). `shortcutStep` here restates
`CollatzConjecture.shortcutStep` formula for formula; `Q`, `BelowWith` restate the one-family
comparison `P c ↔ P (9 c - 1)` and the strict-rank `Below` hypothesis.

* Unconditional 0-hop merges (`Q_zero_hop_1239_2048`): `B` and `9B - 1` meet on
  `k ≡ 1239 (mod 2^11)`, `k ≡ 2775 (mod 2^12)`, `k ≡ 218949 (mod 2^18)`.
* 2-hop Q-chain on `k ≡ 6 (mod 32)` (`Q_two_hop_mod32_6`), under `BelowWith id`.
* Pure-gate 2-hop chain on `k ≡ 3158 (mod 2^12)`, with gate admissibility of both hops.
* `cylinder_mod_2_34`: on `k ≡ 6145898264 (mod 2^34)` two 19-step transfers reach
  `c₀ = 190117 + 3^12 u` with `c₀ ≡ 1 (mod 9)` and `9·196609·c₀ < B`; hence
  `Q_cylinder_mod_2_34` for any rank `V` with `b ≤ V b ≤ 9·196609·b`.
* Tower lattice on `243 k + 17 = 2^h w`: `towerNode_Qplus_HHH` (exact three-halving step) and
  the cash frontier `r_min = 45` (`tower_lattice_frontier_j0`).

Source: n-b00156bb8d.
-/

namespace OneFamilyQTreeCylinders

/-- Core shortcut Collatz map, identical to `CollatzConjecture.shortcutStep`. -/
def shortcutStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Parent `B(k) = 10 + 144 * k` of profile `(2;1,4)`. -/
def parentB (k : ℕ) : ℕ := 10 + 144 * k

/-- Upper arm `9 * B(k) - 1 = 89 + 1296 * k`. -/
def upperY (k : ℕ) : ℕ := 9 * parentB k - 1

/-- Comparison predicate `Q_P(c) := P c ↔ P (9 * c - 1)`. -/
def Q (P : ℕ → Prop) (c : ℕ) : Prop := P c ↔ P (9 * c - 1)

/-- Strict `Below` hypothesis for an arbitrary rank `W` on `c ≡ 1 (mod 9)`. -/
def BelowWith (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → Q P c

/-- Shortcut invariance transports `P` across any iterate. -/
lemma invariant_iter {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (hP n).trans (invariant_iter hP k (shortcutStep n))

private lemma iter_even {k n m : ℕ} (h : n = 2 * m) :
    shortcutStep^[k + 1] n = shortcutStep^[k] m := by
  rw [Function.iterate_succ_apply]
  have hs : shortcutStep n = m := by unfold shortcutStep; split <;> omega
  rw [hs]

private lemma iter_odd {k n m : ℕ} (h : 3 * n + 1 = 2 * m) (ho : n % 2 = 1) :
    shortcutStep^[k + 1] n = shortcutStep^[k] m := by
  rw [Function.iterate_succ_apply]
  have hs : shortcutStep n = m := by unfold shortcutStep; split <;> omega
  rw [hs]

-- =========================================================================
-- 1. Unconditional 0-hop merges (no Below hypothesis, no S membership)
-- =========================================================================

/-- `k = 1239 + 2048 * t`: `T^[15] B = 11909 + 19683 * t` (word `010011110100100`). -/
theorem zero_hop_1239_2048_B (t : ℕ) :
    shortcutStep^[15] (parentB (1239 + 2048 * t)) = 11909 + 19683 * t := by
  have h0 : parentB (1239 + 2048 * t) = 178426 + 294912 * t := by unfold parentB; omega
  rw [h0]
  rw [iter_even (m := 89213 + 147456 * t) (by omega)]
  rw [iter_odd (m := 133820 + 221184 * t) (by omega) (by omega)]
  rw [iter_even (m := 66910 + 110592 * t) (by omega)]
  rw [iter_even (m := 33455 + 55296 * t) (by omega)]
  rw [iter_odd (m := 50183 + 82944 * t) (by omega) (by omega)]
  rw [iter_odd (m := 75275 + 124416 * t) (by omega) (by omega)]
  rw [iter_odd (m := 112913 + 186624 * t) (by omega) (by omega)]
  rw [iter_odd (m := 169370 + 279936 * t) (by omega) (by omega)]
  rw [iter_even (m := 84685 + 139968 * t) (by omega)]
  rw [iter_odd (m := 127028 + 209952 * t) (by omega) (by omega)]
  rw [iter_even (m := 63514 + 104976 * t) (by omega)]
  rw [iter_even (m := 31757 + 52488 * t) (by omega)]
  rw [iter_odd (m := 47636 + 78732 * t) (by omega) (by omega)]
  rw [iter_even (m := 23818 + 39366 * t) (by omega)]
  rw [iter_even (m := 11909 + 19683 * t) (by omega)]
  rfl

/-- `k = 1239 + 2048 * t`: `T^[15] (9*B - 1) = 11909 + 19683 * t` (word `101110000000001`). -/
theorem zero_hop_1239_2048_Y (t : ℕ) :
    shortcutStep^[15] (upperY (1239 + 2048 * t)) = 11909 + 19683 * t := by
  have h0 : upperY (1239 + 2048 * t) = 1605833 + 2654208 * t := by unfold upperY parentB; omega
  rw [h0]
  rw [iter_odd (m := 2408750 + 3981312 * t) (by omega) (by omega)]
  rw [iter_even (m := 1204375 + 1990656 * t) (by omega)]
  rw [iter_odd (m := 1806563 + 2985984 * t) (by omega) (by omega)]
  rw [iter_odd (m := 2709845 + 4478976 * t) (by omega) (by omega)]
  rw [iter_odd (m := 4064768 + 6718464 * t) (by omega) (by omega)]
  rw [iter_even (m := 2032384 + 3359232 * t) (by omega)]
  rw [iter_even (m := 1016192 + 1679616 * t) (by omega)]
  rw [iter_even (m := 508096 + 839808 * t) (by omega)]
  rw [iter_even (m := 254048 + 419904 * t) (by omega)]
  rw [iter_even (m := 127024 + 209952 * t) (by omega)]
  rw [iter_even (m := 63512 + 104976 * t) (by omega)]
  rw [iter_even (m := 31756 + 52488 * t) (by omega)]
  rw [iter_even (m := 15878 + 26244 * t) (by omega)]
  rw [iter_even (m := 7939 + 13122 * t) (by omega)]
  rw [iter_odd (m := 11909 + 19683 * t) (by omega) (by omega)]
  rfl

/-- Unconditional `Q_P(B)` for every invariant `P` on `k = 1239 + 2048 * t`. -/
theorem Q_zero_hop_1239_2048 {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    Q P (parentB (1239 + 2048 * t)) := by
  unfold Q
  have h1 := invariant_iter hP 15 (parentB (1239 + 2048 * t))
  have h2 := invariant_iter hP 15 (upperY (1239 + 2048 * t))
  rw [zero_hop_1239_2048_B] at h1
  rw [zero_hop_1239_2048_Y] at h2
  exact h1.trans h2.symm

/-- `k = 2775 + 4096 * t`: `T^[16] B = 40007 + 59049 * t`. -/
theorem zero_hop_2775_4096_B (t : ℕ) :
    shortcutStep^[16] (parentB (2775 + 4096 * t)) = 40007 + 59049 * t := by
  have h0 : parentB (2775 + 4096 * t) = 399610 + 589824 * t := by unfold parentB; omega
  rw [h0]
  rw [iter_even (m := 199805 + 294912 * t) (by omega)]
  rw [iter_odd (m := 299708 + 442368 * t) (by omega) (by omega)]
  rw [iter_even (m := 149854 + 221184 * t) (by omega)]
  rw [iter_even (m := 74927 + 110592 * t) (by omega)]
  rw [iter_odd (m := 112391 + 165888 * t) (by omega) (by omega)]
  rw [iter_odd (m := 168587 + 248832 * t) (by omega) (by omega)]
  rw [iter_odd (m := 252881 + 373248 * t) (by omega) (by omega)]
  rw [iter_odd (m := 379322 + 559872 * t) (by omega) (by omega)]
  rw [iter_even (m := 189661 + 279936 * t) (by omega)]
  rw [iter_odd (m := 284492 + 419904 * t) (by omega) (by omega)]
  rw [iter_even (m := 142246 + 209952 * t) (by omega)]
  rw [iter_even (m := 71123 + 104976 * t) (by omega)]
  rw [iter_odd (m := 106685 + 157464 * t) (by omega) (by omega)]
  rw [iter_odd (m := 160028 + 236196 * t) (by omega) (by omega)]
  rw [iter_even (m := 80014 + 118098 * t) (by omega)]
  rw [iter_even (m := 40007 + 59049 * t) (by omega)]
  rfl

/-- `k = 2775 + 4096 * t`: `T^[16] (9*B - 1) = 40007 + 59049 * t`. -/
theorem zero_hop_2775_4096_Y (t : ℕ) :
    shortcutStep^[16] (upperY (2775 + 4096 * t)) = 40007 + 59049 * t := by
  have h0 : upperY (2775 + 4096 * t) = 3596489 + 5308416 * t := by unfold upperY parentB; omega
  rw [h0]
  rw [iter_odd (m := 5394734 + 7962624 * t) (by omega) (by omega)]
  rw [iter_even (m := 2697367 + 3981312 * t) (by omega)]
  rw [iter_odd (m := 4046051 + 5971968 * t) (by omega) (by omega)]
  rw [iter_odd (m := 6069077 + 8957952 * t) (by omega) (by omega)]
  rw [iter_odd (m := 9103616 + 13436928 * t) (by omega) (by omega)]
  rw [iter_even (m := 4551808 + 6718464 * t) (by omega)]
  rw [iter_even (m := 2275904 + 3359232 * t) (by omega)]
  rw [iter_even (m := 1137952 + 1679616 * t) (by omega)]
  rw [iter_even (m := 568976 + 839808 * t) (by omega)]
  rw [iter_even (m := 284488 + 419904 * t) (by omega)]
  rw [iter_even (m := 142244 + 209952 * t) (by omega)]
  rw [iter_even (m := 71122 + 104976 * t) (by omega)]
  rw [iter_even (m := 35561 + 52488 * t) (by omega)]
  rw [iter_odd (m := 53342 + 78732 * t) (by omega) (by omega)]
  rw [iter_even (m := 26671 + 39366 * t) (by omega)]
  rw [iter_odd (m := 40007 + 59049 * t) (by omega) (by omega)]
  rfl

/-- `k = 218949 + 2^18 * t` (`v₂(243*k + 17) = 4`): `T^[22] B = 443873 + 531441 * t`. -/
theorem zero_hop_218949_262144_B (t : ℕ) :
    shortcutStep^[22] (parentB (218949 + 262144 * t)) = 443873 + 531441 * t := by
  have h0 : parentB (218949 + 262144 * t) = 31528666 + 37748736 * t := by unfold parentB; omega
  rw [h0]
  rw [iter_even (m := 15764333 + 18874368 * t) (by omega)]
  rw [iter_odd (m := 23646500 + 28311552 * t) (by omega) (by omega)]
  rw [iter_even (m := 11823250 + 14155776 * t) (by omega)]
  rw [iter_even (m := 5911625 + 7077888 * t) (by omega)]
  rw [iter_odd (m := 8867438 + 10616832 * t) (by omega) (by omega)]
  rw [iter_even (m := 4433719 + 5308416 * t) (by omega)]
  rw [iter_odd (m := 6650579 + 7962624 * t) (by omega) (by omega)]
  rw [iter_odd (m := 9975869 + 11943936 * t) (by omega) (by omega)]
  rw [iter_odd (m := 14963804 + 17915904 * t) (by omega) (by omega)]
  rw [iter_even (m := 7481902 + 8957952 * t) (by omega)]
  rw [iter_even (m := 3740951 + 4478976 * t) (by omega)]
  rw [iter_odd (m := 5611427 + 6718464 * t) (by omega) (by omega)]
  rw [iter_odd (m := 8417141 + 10077696 * t) (by omega) (by omega)]
  rw [iter_odd (m := 12625712 + 15116544 * t) (by omega) (by omega)]
  rw [iter_even (m := 6312856 + 7558272 * t) (by omega)]
  rw [iter_even (m := 3156428 + 3779136 * t) (by omega)]
  rw [iter_even (m := 1578214 + 1889568 * t) (by omega)]
  rw [iter_even (m := 789107 + 944784 * t) (by omega)]
  rw [iter_odd (m := 1183661 + 1417176 * t) (by omega) (by omega)]
  rw [iter_odd (m := 1775492 + 2125764 * t) (by omega) (by omega)]
  rw [iter_even (m := 887746 + 1062882 * t) (by omega)]
  rw [iter_even (m := 443873 + 531441 * t) (by omega)]
  rfl

/-- `k = 218949 + 2^18 * t` (`v₂(243*k + 17) = 4`): `T^[22] (9*B - 1) = 443873 + 531441 * t`. -/
theorem zero_hop_218949_262144_Y (t : ℕ) :
    shortcutStep^[22] (upperY (218949 + 262144 * t)) = 443873 + 531441 * t := by
  have h0 : upperY (218949 + 262144 * t) = 283757993 + 339738624 * t := by unfold upperY parentB; omega
  rw [h0]
  rw [iter_odd (m := 425636990 + 509607936 * t) (by omega) (by omega)]
  rw [iter_even (m := 212818495 + 254803968 * t) (by omega)]
  rw [iter_odd (m := 319227743 + 382205952 * t) (by omega) (by omega)]
  rw [iter_odd (m := 478841615 + 573308928 * t) (by omega) (by omega)]
  rw [iter_odd (m := 718262423 + 859963392 * t) (by omega) (by omega)]
  rw [iter_odd (m := 1077393635 + 1289945088 * t) (by omega) (by omega)]
  rw [iter_odd (m := 1616090453 + 1934917632 * t) (by omega) (by omega)]
  rw [iter_odd (m := 2424135680 + 2902376448 * t) (by omega) (by omega)]
  rw [iter_even (m := 1212067840 + 1451188224 * t) (by omega)]
  rw [iter_even (m := 606033920 + 725594112 * t) (by omega)]
  rw [iter_even (m := 303016960 + 362797056 * t) (by omega)]
  rw [iter_even (m := 151508480 + 181398528 * t) (by omega)]
  rw [iter_even (m := 75754240 + 90699264 * t) (by omega)]
  rw [iter_even (m := 37877120 + 45349632 * t) (by omega)]
  rw [iter_even (m := 18938560 + 22674816 * t) (by omega)]
  rw [iter_even (m := 9469280 + 11337408 * t) (by omega)]
  rw [iter_even (m := 4734640 + 5668704 * t) (by omega)]
  rw [iter_even (m := 2367320 + 2834352 * t) (by omega)]
  rw [iter_even (m := 1183660 + 1417176 * t) (by omega)]
  rw [iter_even (m := 591830 + 708588 * t) (by omega)]
  rw [iter_even (m := 295915 + 354294 * t) (by omega)]
  rw [iter_odd (m := 443873 + 531441 * t) (by omega) (by omega)]
  rfl

-- =========================================================================
-- 2. Global minimum mod-32 irreducible 2-hop Q-chain: k = 6 + 32 * t
-- =========================================================================

/-- `k = 6 + 32 * t`: `T^[5] B = c₁ = 82 + 432 * t` (word `01000`). -/
theorem two_hop_mod32_6_B (t : ℕ) :
    shortcutStep^[5] (parentB (6 + 32 * t)) = 82 + 432 * t := by
  have h0 : parentB (6 + 32 * t) = 874 + 4608 * t := by unfold parentB; omega
  rw [h0]
  rw [iter_even (m := 437 + 2304 * t) (by omega)]
  rw [iter_odd (m := 656 + 3456 * t) (by omega) (by omega)]
  rw [iter_even (m := 328 + 1728 * t) (by omega)]
  rw [iter_even (m := 164 + 864 * t) (by omega)]
  rw [iter_even (m := 82 + 432 * t) (by omega)]
  rfl

/-- `k = 6 + 32 * t`: `T^[4] (9 * c₁ - 1) = c₂ = 415 + 2187 * t` (word `1010`). -/
theorem two_hop_mod32_6_mid (t : ℕ) :
    shortcutStep^[4] (9 * (82 + 432 * t) - 1) = 415 + 2187 * t := by
  have h0 : 9 * (82 + 432 * t) - 1 = 737 + 3888 * t := by omega
  rw [h0]
  rw [iter_odd (m := 1106 + 5832 * t) (by omega) (by omega)]
  rw [iter_even (m := 553 + 2916 * t) (by omega)]
  rw [iter_odd (m := 830 + 4374 * t) (by omega) (by omega)]
  rw [iter_even (m := 415 + 2187 * t) (by omega)]
  rfl

/-- `k = 6 + 32 * t`: `T^[9] (9*B - 1) = 9 * c₂ - 1 = 3734 + 19683 * t` (word `101101001`). -/
theorem two_hop_mod32_6_Y (t : ℕ) :
    shortcutStep^[9] (upperY (6 + 32 * t)) = 3734 + 19683 * t := by
  have h0 : upperY (6 + 32 * t) = 7865 + 41472 * t := by unfold upperY parentB; omega
  rw [h0]
  rw [iter_odd (m := 11798 + 62208 * t) (by omega) (by omega)]
  rw [iter_even (m := 5899 + 31104 * t) (by omega)]
  rw [iter_odd (m := 8849 + 46656 * t) (by omega) (by omega)]
  rw [iter_odd (m := 13274 + 69984 * t) (by omega) (by omega)]
  rw [iter_even (m := 6637 + 34992 * t) (by omega)]
  rw [iter_odd (m := 9956 + 52488 * t) (by omega) (by omega)]
  rw [iter_even (m := 4978 + 26244 * t) (by omega)]
  rw [iter_even (m := 2489 + 13122 * t) (by omega)]
  rw [iter_odd (m := 3734 + 19683 * t) (by omega) (by omega)]
  rfl

/-- Under the unweighted `mod-9` rank `W = id`, `BelowWith id P B` yields `Q P B`
    for every `k = 6 + 32 * t` and every invariant `P`. -/
theorem Q_two_hop_mod32_6 {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (hB : BelowWith id P (parentB (6 + 32 * t))) :
    Q P (parentB (6 + 32 * t)) := by
  have qc1 : Q P (82 + 432 * t) := hB _ (by omega) (by omega) (by simp only [id, parentB]; omega)
  have qc2 : Q P (415 + 2187 * t) := hB _ (by omega) (by omega) (by simp only [id, parentB]; omega)
  have e1 := invariant_iter hP 5 (parentB (6 + 32 * t))
  rw [two_hop_mod32_6_B] at e1
  have e2 := invariant_iter hP 4 (9 * (82 + 432 * t) - 1)
  rw [two_hop_mod32_6_mid] at e2
  have e3 := invariant_iter hP 9 (upperY (6 + 32 * t))
  have hy : 3734 + 19683 * t = 9 * (415 + 2187 * t) - 1 := by omega
  rw [two_hop_mod32_6_Y, hy] at e3
  exact (((e1.trans qc1).trans e2).trans qc2).trans e3.symm

-- =========================================================================
-- 3. Pure (2;1,4)-gate irreducible 2-hop Q-chain: k = 3158 + 4096 * t
-- =========================================================================

/-- `k = 3158 + 4096 * t`: `T^[5] B = c₁ = 42634 + 55296 * t` (word `01000`). -/
theorem two_hop_214_3158_4096_B (t : ℕ) :
    shortcutStep^[5] (parentB (3158 + 4096 * t)) = 42634 + 55296 * t := by
  have h0 : parentB (3158 + 4096 * t) = 454762 + 589824 * t := by unfold parentB; omega
  rw [h0]
  rw [iter_even (m := 227381 + 294912 * t) (by omega)]
  rw [iter_odd (m := 341072 + 442368 * t) (by omega) (by omega)]
  rw [iter_even (m := 170536 + 221184 * t) (by omega)]
  rw [iter_even (m := 85268 + 110592 * t) (by omega)]
  rw [iter_even (m := 42634 + 55296 * t) (by omega)]
  rfl

/-- `k = 3158 + 4096 * t`: `T^[7] (9 * c₁ - 1) = c₂ = 80938 + 104976 * t` (word `1011000`). -/
theorem two_hop_214_3158_4096_mid (t : ℕ) :
    shortcutStep^[7] (9 * (42634 + 55296 * t) - 1) = 80938 + 104976 * t := by
  have h0 : 9 * (42634 + 55296 * t) - 1 = 383705 + 497664 * t := by omega
  rw [h0]
  rw [iter_odd (m := 575558 + 746496 * t) (by omega) (by omega)]
  rw [iter_even (m := 287779 + 373248 * t) (by omega)]
  rw [iter_odd (m := 431669 + 559872 * t) (by omega) (by omega)]
  rw [iter_odd (m := 647504 + 839808 * t) (by omega) (by omega)]
  rw [iter_even (m := 323752 + 419904 * t) (by omega)]
  rw [iter_even (m := 161876 + 209952 * t) (by omega)]
  rw [iter_even (m := 80938 + 104976 * t) (by omega)]
  rfl

/-- `k = 3158 + 4096 * t`: `T^[4] (9 * c₂ - 1) = 1229246 + 1594323 * t` (word `1011`). -/
theorem two_hop_214_3158_4096_end (t : ℕ) :
    shortcutStep^[4] (9 * (80938 + 104976 * t) - 1) = 1229246 + 1594323 * t := by
  have h0 : 9 * (80938 + 104976 * t) - 1 = 728441 + 944784 * t := by omega
  rw [h0]
  rw [iter_odd (m := 1092662 + 1417176 * t) (by omega) (by omega)]
  rw [iter_even (m := 546331 + 708588 * t) (by omega)]
  rw [iter_odd (m := 819497 + 1062882 * t) (by omega) (by omega)]
  rw [iter_odd (m := 1229246 + 1594323 * t) (by omega) (by omega)]
  rfl

/-- `k = 3158 + 4096 * t`: `T^[16] (9*B - 1) = 1229246 + 1594323 * t`. -/
theorem two_hop_214_3158_4096_Y (t : ℕ) :
    shortcutStep^[16] (upperY (3158 + 4096 * t)) = 1229246 + 1594323 * t := by
  have h0 : upperY (3158 + 4096 * t) = 4092857 + 5308416 * t := by unfold upperY parentB; omega
  rw [h0]
  rw [iter_odd (m := 6139286 + 7962624 * t) (by omega) (by omega)]
  rw [iter_even (m := 3069643 + 3981312 * t) (by omega)]
  rw [iter_odd (m := 4604465 + 5971968 * t) (by omega) (by omega)]
  rw [iter_odd (m := 6906698 + 8957952 * t) (by omega) (by omega)]
  rw [iter_even (m := 3453349 + 4478976 * t) (by omega)]
  rw [iter_odd (m := 5180024 + 6718464 * t) (by omega) (by omega)]
  rw [iter_even (m := 2590012 + 3359232 * t) (by omega)]
  rw [iter_even (m := 1295006 + 1679616 * t) (by omega)]
  rw [iter_even (m := 647503 + 839808 * t) (by omega)]
  rw [iter_odd (m := 971255 + 1259712 * t) (by omega) (by omega)]
  rw [iter_odd (m := 1456883 + 1889568 * t) (by omega) (by omega)]
  rw [iter_odd (m := 2185325 + 2834352 * t) (by omega) (by omega)]
  rw [iter_odd (m := 3277988 + 4251528 * t) (by omega) (by omega)]
  rw [iter_even (m := 1638994 + 2125764 * t) (by omega)]
  rw [iter_even (m := 819497 + 1062882 * t) (by omega)]
  rw [iter_odd (m := 1229246 + 1594323 * t) (by omega) (by omega)]
  rfl

/-- Gate admissibility (`cᵢ ≡ 10 mod 144`, `cᵢ < B`) for `k = 3158 + 4096 * t`. -/
theorem two_hop_214_3158_4096_gates (t : ℕ) :
    let B := parentB (3158 + 4096 * t)
    (42634 + 55296 * t) % 144 = 10 ∧ 42634 + 55296 * t < B ∧
    (80938 + 104976 * t) % 144 = 10 ∧ 80938 + 104976 * t < B := by
  unfold parentB; omega

-- =========================================================================
-- 4. Unconditional V-admissible exclusion cylinder mod 2^34 (9*K*c₀ < B₂)
-- =========================================================================

/-- Single 19-step lower transfer on `k = 30488 + 32768 * t` (word `0100010001000011000`). -/
theorem step19_30488_32768_B (t : ℕ) :
    shortcutStep^[19] (parentB (30488 + 32768 * t)) = 2035 + 2187 * t := by
  have h0 : parentB (30488 + 32768 * t) = 4390282 + 4718592 * t := by unfold parentB; omega
  rw [h0]
  rw [iter_even (m := 2195141 + 2359296 * t) (by omega)]
  rw [iter_odd (m := 3292712 + 3538944 * t) (by omega) (by omega)]
  rw [iter_even (m := 1646356 + 1769472 * t) (by omega)]
  rw [iter_even (m := 823178 + 884736 * t) (by omega)]
  rw [iter_even (m := 411589 + 442368 * t) (by omega)]
  rw [iter_odd (m := 617384 + 663552 * t) (by omega) (by omega)]
  rw [iter_even (m := 308692 + 331776 * t) (by omega)]
  rw [iter_even (m := 154346 + 165888 * t) (by omega)]
  rw [iter_even (m := 77173 + 82944 * t) (by omega)]
  rw [iter_odd (m := 115760 + 124416 * t) (by omega) (by omega)]
  rw [iter_even (m := 57880 + 62208 * t) (by omega)]
  rw [iter_even (m := 28940 + 31104 * t) (by omega)]
  rw [iter_even (m := 14470 + 15552 * t) (by omega)]
  rw [iter_even (m := 7235 + 7776 * t) (by omega)]
  rw [iter_odd (m := 10853 + 11664 * t) (by omega) (by omega)]
  rw [iter_odd (m := 16280 + 17496 * t) (by omega) (by omega)]
  rw [iter_even (m := 8140 + 8748 * t) (by omega)]
  rw [iter_even (m := 4070 + 4374 * t) (by omega)]
  rw [iter_even (m := 2035 + 2187 * t) (by omega)]
  rfl

/-- Single 19-step upper transfer on `k = 30488 + 32768 * t` (word `1011000001000000001`). -/
theorem step19_30488_32768_Y (t : ℕ) :
    shortcutStep^[19] (upperY (30488 + 32768 * t)) = 18314 + 19683 * t := by
  have h0 : upperY (30488 + 32768 * t) = 39512537 + 42467328 * t := by unfold upperY parentB; omega
  rw [h0]
  rw [iter_odd (m := 59268806 + 63700992 * t) (by omega) (by omega)]
  rw [iter_even (m := 29634403 + 31850496 * t) (by omega)]
  rw [iter_odd (m := 44451605 + 47775744 * t) (by omega) (by omega)]
  rw [iter_odd (m := 66677408 + 71663616 * t) (by omega) (by omega)]
  rw [iter_even (m := 33338704 + 35831808 * t) (by omega)]
  rw [iter_even (m := 16669352 + 17915904 * t) (by omega)]
  rw [iter_even (m := 8334676 + 8957952 * t) (by omega)]
  rw [iter_even (m := 4167338 + 4478976 * t) (by omega)]
  rw [iter_even (m := 2083669 + 2239488 * t) (by omega)]
  rw [iter_odd (m := 3125504 + 3359232 * t) (by omega) (by omega)]
  rw [iter_even (m := 1562752 + 1679616 * t) (by omega)]
  rw [iter_even (m := 781376 + 839808 * t) (by omega)]
  rw [iter_even (m := 390688 + 419904 * t) (by omega)]
  rw [iter_even (m := 195344 + 209952 * t) (by omega)]
  rw [iter_even (m := 97672 + 104976 * t) (by omega)]
  rw [iter_even (m := 48836 + 52488 * t) (by omega)]
  rw [iter_even (m := 24418 + 26244 * t) (by omega)]
  rw [iter_even (m := 12209 + 13122 * t) (by omega)]
  rw [iter_odd (m := 18314 + 19683 * t) (by omega) (by omega)]
  rfl

/-- **Unconditional `V`-admissible exclusion cylinder `mod 2^34`.**
    For every `u : ℕ`, `k₂ = 6145898264 + 2^34 * u` maps in 38 steps to
    `c₀ = 190117 + 531441 * u` with `c₀ % 9 = 1` and `9 * 196609 * c₀ < B₂`,
    requiring NO `S`-membership assumption at `c₀`. -/
theorem cylinder_mod_2_34 (u : ℕ) :
    let B₂ := parentB (6145898264 + 17179869184 * u)
    let B₁ := parentB (30488 + 32768 * (86 + 243 * u))
    let c₀ := 190117 + 531441 * u
    0 < c₀ ∧ c₀ % 9 = 1 ∧ 9 * 196609 * c₀ < B₂ ∧
    shortcutStep^[19] B₂ = B₁ ∧
    shortcutStep^[19] B₁ = c₀ ∧
    shortcutStep^[19] (upperY (6145898264 + 17179869184 * u)) = 9 * B₁ - 1 ∧
    shortcutStep^[19] (9 * B₁ - 1) = 9 * c₀ - 1 := by
  have hB2_eq : 6145898264 + 17179869184 * u = 30488 + 32768 * (187557 + 524288 * u) := by
    omega
  refine ⟨by omega, by omega, by unfold parentB; omega, ?_, ?_, ?_, ?_⟩
  · rw [hB2_eq, step19_30488_32768_B (187557 + 524288 * u)]
    unfold parentB; omega
  · rw [step19_30488_32768_B (86 + 243 * u)]; omega
  · rw [hB2_eq, step19_30488_32768_Y (187557 + 524288 * u)]
    unfold parentB; omega
  · have h := step19_30488_32768_Y (86 + 243 * u)
    unfold upperY at h; rw [h]; omega

/-- Corollary: for any rank `V` with `V c ≤ 9 * 196609 * c` and `b ≤ V b`,
    `BelowWith V P B₂` implies `Q P B₂` for every invariant `P` and `u : ℕ`. -/
theorem Q_cylinder_mod_2_34 {V : ℕ → ℕ}
    (hV_hi : ∀ c, V c ≤ 9 * 196609 * c)
    (hV_lo : ∀ b, b ≤ V b)
    {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))
    (u : ℕ) (hB : BelowWith V P (parentB (6145898264 + 17179869184 * u))) :
    Q P (parentB (6145898264 + 17179869184 * u)) := by
  obtain ⟨hc0p, hc0m, hlt, hb1, hc0, hy1, hy0⟩ := cylinder_mod_2_34 u
  have hvlt : V (190117 + 531441 * u) < V (parentB (6145898264 + 17179869184 * u)) :=
    lt_of_le_of_lt (hV_hi _) (lt_of_lt_of_le hlt (hV_lo _))
  have qc0 : Q P (190117 + 531441 * u) := hB _ hc0p hc0m hvlt
  have e1 := invariant_iter hP 19 (parentB (6145898264 + 17179869184 * u))
  rw [hb1] at e1
  have e2 := invariant_iter hP 19 (parentB (30488 + 32768 * (86 + 243 * u)))
  rw [hc0] at e2
  have e3 := invariant_iter hP 19 (upperY (6145898264 + 17179869184 * u))
  rw [hy1] at e3
  have e4 := invariant_iter hP 19 (9 * parentB (30488 + 32768 * (86 + 243 * u)) - 1)
  rw [hy0] at e4
  exact (((e1.trans e2).trans qc0).trans e4.symm).trans e3.symm

-- =========================================================================
-- 5. Exact 2D Q+-lattice step and cash frontier on 243*k + 17 = 2^h * w
-- =========================================================================

/-- Node `c_{r,j} = 3^(r+2j) * 2^(h-3-2r-3j) * w + 1` of the tower `Q+HHH` lattice. -/
def towerNode (r j a w : ℕ) : ℕ := 3 ^ (r + 2 * j) * 2 ^ a * w + 1

/-- Every node with `r ≥ 2` satisfies `c ≡ 1 (mod 9)`. -/
theorem towerNode_mod9 (r j a w : ℕ) (hr : 2 ≤ r) :
    towerNode r j a w % 9 = 1 := by
  unfold towerNode
  have h9 : (9 : ℕ) ∣ 3 ^ (r + 2 * j) := by
    have h2 : 2 ≤ r + 2 * j := by omega
    exact (by decide : (9 : ℕ) = 3 ^ 2) ▸ Nat.pow_dvd_pow 3 h2
  have h9' : (9 : ℕ) ∣ 3 ^ (r + 2 * j) * 2 ^ a * w :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h9 _) _
  omega

/-- Exact `Q+ HHH` step: `T^[3] (9 * c_{r,j} - 1) = c_{r, j+1}` whenever `a ≥ 3`. -/
theorem towerNode_Qplus_HHH (r j a w : ℕ) :
    shortcutStep^[3] (9 * towerNode r j (a + 3) w - 1) = towerNode r (j + 1) a w := by
  unfold towerNode
  have h0 : 9 * (3 ^ (r + 2 * j) * 2 ^ (a + 3) * w + 1) - 1 =
      2 * (4 * (3 ^ (r + 2 * j + 2) * 2 ^ a * w) + 4) := by
    have h2 : 2 ^ (a + 3) = 2 ^ a * 8 := by ring
    have h3 : 3 ^ (r + 2 * j + 2) = 3 ^ (r + 2 * j) * 9 := by ring
    rw [h2, h3]
    set X := 3 ^ (r + 2 * j) * 2 ^ a * w
    have hL : 3 ^ (r + 2 * j) * (2 ^ a * 8) * w = 8 * X := by dsimp [X]; ring
    have hR : 3 ^ (r + 2 * j) * 9 * 2 ^ a * w = 9 * X := by dsimp [X]; ring
    rw [hL, hR]; omega
  rw [h0]
  rw [iter_even (m := 4 * (3 ^ (r + 2 * j + 2) * 2 ^ a * w) + 4) rfl]
  rw [iter_even (m := 2 * (3 ^ (r + 2 * j + 2) * 2 ^ a * w) + 2) (by omega)]
  rw [iter_even (m := 3 ^ (r + 2 * j + 2) * 2 ^ a * w + 1) (by omega)]
  simp only [Function.iterate_zero_apply]
  have heq : r + 2 * (j + 1) = r + 2 * j + 2 := by omega
  rw [heq]

/-- Exact integer cash frontier at `j = 0`: `r_min = 45` (`h_min = 93`). -/
theorem tower_lattice_frontier_j0 :
    128 * 4 ^ 44 ≤ 243 * 196609 * 3 ^ 44 ∧
    243 * 196609 * 3 ^ 45 < 128 * 4 ^ 45 := by
  constructor <;> norm_num

end OneFamilyQTreeCylinders
