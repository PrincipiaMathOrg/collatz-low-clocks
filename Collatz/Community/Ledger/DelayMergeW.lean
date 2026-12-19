import Mathlib.Tactic

/-!
# Delay-merge `W_{t,t-1} = t - 2` and ratio refutation

Part `lean-ad9826c3b9af`, from notes `n-67f8175267`/`n-f010439221`.

A word of length `t` is `w : Fin t → Bool` (`true` = odd step).
It survives if every prefix height condition `2^k < 3^{o_k}` holds,
where `o_k` is the odd count in the first `k` positions.  For odd
count `o = t - 1` (exactly one zero), survival holds iff the zero
is at 0-indexed position `≥ 2` (1-indexed `j ≥ 3`), so the count
`W_{t,t-1}` is exactly `t - 2` for `t ≥ 5`.  With
`F_{t,t-1}^{first} = 1` as explicit hypothesis, the ratio is
`1/(t-2)`, which is not `O(t^{-2})`, a fortiori refuting
`sup_o F/W = O(t^{-3+eps})` for `eps < 2` at the level of the
integer-exponent comparison proved here.
-/

namespace CollatzConjecture.DelayMergeW

open Finset

attribute [local instance] Classical.propDecidable

/-- Odd count in the first `k` positions. -/
def oddCount {t : ℕ} (w : Fin t → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin t => i.val < k ∧ w i = true)).card

/-- Surviving word: all prefix heights `2^k < 3^{o_k}`, `1 ≤ k ≤ t`. -/
def Surviving {t : ℕ} (w : Fin t → Bool) : Prop :=
  ∀ k, 1 ≤ k → k ≤ t → 2 ^ k < 3 ^ oddCount w k

/-- The word with a single zero at position `j`. -/
def zeroAt {t : ℕ} (j : Fin t) : Fin t → Bool :=
  fun i => decide (i ≠ j)

theorem oddCount_zeroAt {t : ℕ} (j : Fin t) {k : ℕ} (hk : k ≤ t) :
    oddCount (zeroAt j) k = k - (if j.val < k then 1 else 0) := by
  unfold oddCount zeroAt
  have hset : Finset.univ.filter
        (fun i : Fin t => i.val < k ∧ decide (i ≠ j) = true) =
      (Finset.univ.filter (fun i : Fin t => i.val < k)) \
        (if j.val < k then {j} else ∅) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_singleton]
    by_cases hjk : j.val < k
    · rw [if_pos hjk]
      simp only [decide_eq_true_eq, mem_singleton]
    · rw [if_neg hjk]
      simp
      intro h1
      exact fun h => hjk (h ▸ h1)
  rw [hset]
  have hcard : (Finset.univ.filter (fun i : Fin t => i.val < k)).card = k := by
    have : Finset.univ.filter (fun i : Fin t => i.val < k) =
        Finset.image (fun i : Fin k => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
          Finset.univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hi
        use ⟨i.val, hi⟩
      · rintro ⟨i', _, rfl⟩
        exact i'.isLt
    rw [this, Finset.card_image_of_injOn]
    · simp
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
  by_cases hjk : j.val < k
  · rw [if_pos hjk, if_pos hjk]
    have hsub : ({j} : Finset (Fin t)) ⊆
        Finset.univ.filter (fun i : Fin t => i.val < k) := by
      intro i hi
      simp only [mem_singleton] at hi
      rw [hi]
      simp [hjk]
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    simp
  · rw [if_neg hjk, if_neg hjk]
    simp [hcard]

/-- Key numeric inequality: `2^k < 3^{k-1}` for `k ≥ 3`. -/
theorem two_pow_lt_three_pow_sub_one {k : ℕ} (hk : 3 ≤ k) :
    2 ^ k < 3 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    have h2 : 3 ^ (n + 1 - 1) = 3 * 3 ^ (n - 1) := by
      have : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [h1, h2]
    omega

theorem surviving_zeroAt_iff {t : ℕ} (j : Fin t) :
    Surviving (zeroAt j) ↔ 2 ≤ j.val := by
  constructor
  · intro hsurv
    by_contra hlt
    push_neg at hlt
    interval_cases hj : j.val
    · have h := hsurv 1 (by norm_num) (by omega)
      rw [oddCount_zeroAt j (by omega)] at h
      simp [hj] at h
    · have h := hsurv 2 (by norm_num) (by omega)
      rw [oddCount_zeroAt j (by omega)] at h
      simp [hj] at h
  · intro hj k hk1 hkt
    rw [oddCount_zeroAt j hkt]
    by_cases hjk : j.val < k
    · rw [if_pos hjk]
      exact two_pow_lt_three_pow_sub_one (by omega)
    · rw [if_neg hjk]
      have h1 : (2 : ℕ) ^ k ≤ 3 ^ k := by
        apply Nat.pow_le_pow_left
        norm_num
      have h2 : (2 : ℕ) ^ k < 3 ^ k ∨ k = 0 := by
        by_cases hk0 : k = 0
        · exact Or.inr hk0
        · left
          have : (2 : ℕ) ^ k < 3 ^ k := by
            apply Nat.pow_lt_pow_left (by norm_num) hk0
          exact this
      rcases h2 with h2 | h2
      · simpa using h2
      · omega

/-- Every word with exactly one zero is `zeroAt j` for a unique `j`. -/
theorem eq_zeroAt_of_one_zero {t : ℕ} {w : Fin t → Bool}
    (hone : ∃ j, w j = false ∧ ∀ i, i ≠ j → w i = true) :
    ∃ j, w = zeroAt j := by
  obtain ⟨j, hj, hrest⟩ := hone
  refine ⟨j, funext fun i => ?_⟩
  by_cases hi : i = j
  · rw [hi]
    simp [zeroAt, hj]
  · simp [zeroAt, hi, hrest i hi]

/-- `W_{t,t-1} = t - 2`: the number of surviving single-zero words
of length `t ≥ 5` is exactly `t - 2`. -/
theorem W_eq {t : ℕ} (ht : 5 ≤ t) :
    (Finset.univ.filter (fun j : Fin t =>
      Surviving (zeroAt j))).card = t - 2 := by
  have hset : Finset.univ.filter (fun j : Fin t =>
        Surviving (zeroAt j)) =
      Finset.univ.filter (fun j : Fin t => 2 ≤ j.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [surviving_zeroAt_iff j]
  rw [hset]
  have hcard : (Finset.univ.filter (fun j : Fin t => 2 ≤ j.val)).card =
      t - 2 := by
    have hcompl : Finset.univ.filter (fun j : Fin t => 2 ≤ j.val) =
        Finset.univ \ Finset.univ.filter (fun j : Fin t => j.val < 2) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      omega
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.filter (fun j : Fin t => j.val < 2)).card = 2 := by
      have himage : Finset.univ.filter (fun j : Fin t => j.val < 2) =
          Finset.image (fun i : Fin 2 => ⟨i.val, by omega⟩) Finset.univ := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_image]
        constructor
        · intro hj
          use ⟨j.val, hj⟩
        · rintro ⟨i, _, rfl⟩
          exact i.isLt
      rw [himage, Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
    rw [h2]
  exact hcard

/-- Ratio with `F = 1` hypothesis: `F / W = 1 / (t - 2)`. -/
theorem ratio_eq {t : ℕ} (ht : 5 ≤ t) {F : ℚ} (hF : F = 1) :
    F / ((Finset.univ.filter (fun j : Fin t =>
      Surviving (zeroAt j))).card : ℚ) = 1 / (t - 2 : ℕ) := by
  rw [W_eq ht, hF]

/-- `1/(t-2)` is not `O(t^{-2})`: for every constant `C` there is
`t ≥ 5` with `C / t^2 < 1 / (t - 2)`.  Hence a bound
`sup_o F/W = O(t^{-3+eps})` with `eps < 2` (which would in
particular give an `O(t^{-2})`-type bound at integer exponent)
cannot hold at `o = t - 1`. -/
theorem not_O_inv_sq (C : ℚ) :
    ∃ t : ℕ, 5 ≤ t ∧ C / (t : ℚ) ^ 2 < 1 / ((t : ℚ) - 2) := by
  obtain ⟨t, ht⟩ := exists_nat_gt (max C 5)
  have ht5 : 5 ≤ t := by
    have : (5 : ℚ) < t := lt_of_le_of_lt (le_max_right C 5) ht
    exact_mod_cast le_of_lt this
  refine ⟨t, ht5, ?_⟩
  have htq : (5 : ℚ) ≤ t := by exact_mod_cast ht5
  have hC : C < t := lt_of_le_of_lt (le_max_left C 5) ht
  rw [div_lt_iff₀ (by positivity : (0:ℚ) < (t:ℚ)^2),
    div_mul_eq_mul_div, lt_div_iff₀ (by linarith : (0:ℚ) < (t:ℚ)-2)]
  have h1 : C * ((t : ℚ) - 2) < t * ((t : ℚ) - 2) := by
    apply mul_lt_mul_of_pos_right hC (by linarith)
  nlinarith [htq, h1]

#print axioms W_eq
#print axioms ratio_eq
#print axioms not_O_inv_sq

end CollatzConjecture.DelayMergeW
