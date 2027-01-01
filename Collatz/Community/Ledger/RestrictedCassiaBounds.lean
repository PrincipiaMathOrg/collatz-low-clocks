import Mathlib

/-!
# Counting constrained parity words: no `00`, blocks `{10, 110, 1110}`, no `0^{Z+1}`

All counts are over the list `allWords M` of the `2^M` binary words of length `M`
(`true` = odd step), via transfer automata whose states record the recent letters.

* `avoid Z k w`: the word `w`, read after a run of `k` zeros, never has `Z + 1`
  consecutive zeros; `avoid Z 0 w` says that `w` avoids `0^{Z+1}`.
* **No `00` (`Z = 1`).** `no00_card_eq`: the number of length-`M` words with `J` ones and
  no `00` is `choose (J + 1) (M - J)` for `J ≤ M` (and `0` for `J > M`);
  `no00_total_eq_fib`: the total is `fib (M + 2)`, and `no00_total_le`:
  `fib (M + 2) ≤ φ^(M+1)`, so the harmonic ratio of the no-`00` shift is `φ/2`
  (`no00_harmonic_le`: `∑_{M<N} fib(M+2)/2^M ≤ φ/(1 - φ/2)`).
* **Blocks `{10, 110, 1110}`.** `blockWord w` says `w` is a concatenation of those blocks.
  `block_count_rec`: their number `b M` satisfies `b (M+4) = b (M+2) + b (M+1) + b M`
  with `b 0..3 = 1, 0, 1, 1`. `x^4 - x^2 - x - 1 = (x + 1)(x^3 - x^2 - 1)`
  (`block_char_factor`); every positive root `λ` of `x^3 = x^2 + 1` (Narayana's constant,
  `narayana_exists`, `narayana_bounds`: `1.4655 < λ < 1.4656`) gives `b M ≤ λ^M` for all
  `M` (`block_count_le`) and `∑_{M<N} b M / 2^M ≤ 1/(1 - λ/2)` (`block_harmonic_le`).
  Hand checks: `b 10 = 17` (6 with at least 7 ones), `b 11 = 24` (19 with at least 7 ones).
* **No `0^{Z+1}`.** `avoid_count_rec`: the count `c M` of words avoiding `0^{Z+1}` obeys
  `c (N + Z + 1) = ∑_{i ≤ Z} c (N + i)`, the `(Z+1)`-step Fibonacci recurrence.
-/

namespace CollatzConjecture.RestrictedCassiaBounds

/-- All binary words of length `M`. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | M + 1 => (allWords M).map (List.cons true) ++ (allWords M).map (List.cons false)

theorem mem_allWords : ∀ {M : ℕ} {w : List Bool}, w ∈ allWords M → w.length = M
  | 0, w, h => by simp [allWords] at h; simp [h]
  | M + 1, w, h => by
    simp only [allWords, List.mem_append, List.mem_map] at h
    rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [mem_allWords hv]

theorem countP_allWords_succ (p : List Bool → Bool) (M : ℕ) :
    (allWords (M + 1)).countP p =
      (allWords M).countP (fun w => p (true :: w)) +
        (allWords M).countP (fun w => p (false :: w)) := by
  simp only [allWords, List.countP_append, List.countP_map]
  rfl

/-- `avoid Z k w`: reading `w` after a zero run of length `k`, no run of `Z + 1` zeros. -/
def avoid (Z : ℕ) : ℕ → List Bool → Bool
  | _, [] => true
  | _, true :: w => avoid Z 0 w
  | k, false :: w => decide (k < Z) && avoid Z (k + 1) w

/-- Number of length-`M` words avoiding `0^{Z+1}` after an initial zero run of `k`. -/
def avoidCount (Z k M : ℕ) : ℕ := (allWords M).countP (avoid Z k)

theorem avoidCount_succ (Z k M : ℕ) :
    avoidCount Z k (M + 1) = avoidCount Z 0 M + if k < Z then avoidCount Z (k + 1) M else 0 := by
  unfold avoidCount
  rw [countP_allWords_succ]
  congr 1
  split_ifs with h
  · simp [avoid, h]
  · simp [avoid, h]

theorem avoidCount_unroll (Z N : ℕ) : ∀ j k, k + j = Z →
    avoidCount Z k (N + j + 1) = ∑ i ∈ Finset.range (j + 1), avoidCount Z 0 (N + i)
  | 0, k, h => by
    rw [avoidCount_succ, ite_eq_right (by omega)]
    simp
  | j + 1, k, h => by
    rw [show N + (j + 1) + 1 = (N + j + 1) + 1 by ring, avoidCount_succ, ite_eq_left (by omega),
      avoidCount_unroll Z N j (k + 1) (by omega), Finset.sum_range_succ _ (j + 1),
      show N + (j + 1) = N + j + 1 by ring]
    ring

/-- **`(Z+1)`-step Fibonacci recurrence** for words avoiding `0^{Z+1}`. -/
theorem avoid_count_rec (Z N : ℕ) :
    avoidCount Z 0 (N + Z + 1) = ∑ i ∈ Finset.range (Z + 1), avoidCount Z 0 (N + i) :=
  avoidCount_unroll Z N Z 0 (by omega)

/-! ### No `00` -/

theorem no00_total_rec (M : ℕ) :
    avoidCount 1 0 (M + 2) = avoidCount 1 0 (M + 1) + avoidCount 1 0 M := by
  have := avoid_count_rec 1 M
  rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero] at this
  rw [show M + 2 = M + 1 + 1 by ring, this]; ring

/-- **Total no-`00` count is Fibonacci.** -/
theorem no00_total_eq_fib : ∀ M, avoidCount 1 0 M = Nat.fib (M + 2)
  | 0 => by decide
  | 1 => by decide
  | M + 2 => by
    rw [no00_total_rec, no00_total_eq_fib (M + 1), no00_total_eq_fib M,
      Nat.fib_add_two (n := M + 2)]
    ring_nf

/-- Number of length-`M` no-`00` words with exactly `J` ones (`k` = initial zero run). -/
def no00Count (k M J : ℕ) : ℕ :=
  (allWords M).countP (fun w => avoid 1 k w && w.count true == J)

theorem countP_congr' {l : List (List Bool)} {f g : List Bool → Bool} (h : ∀ w, f w = g w) :
    l.countP f = l.countP g := by
  congr 1; funext w; exact h w

theorem shift_eq (a J : ℕ) :
    (a + 1 == J) = (if J = 0 then false else (a == J - 1)) := by
  rcases J with _ | J <;> simp

theorem countP_allWords_succ' (p f g : List Bool → Bool) (M : ℕ)
    (hf : ∀ w, p (true :: w) = f w) (hg : ∀ w, p (false :: w) = g w) :
    (allWords (M + 1)).countP p = (allWords M).countP f + (allWords M).countP g := by
  rw [countP_allWords_succ]
  congr 1
  · exact countP_congr' hf
  · exact countP_congr' hg

theorem countP_shift (M J : ℕ) (hJ : J ≠ 0) :
    (allWords M).countP (fun w => avoid 1 0 w && (w.count true + 1 == J)) =
      (allWords M).countP (fun w => avoid 1 0 w && (w.count true == J - 1)) :=
  countP_congr' (fun w => by rw [shift_eq, ite_eq_right hJ])

theorem countP_shift_zero (M : ℕ) :
    (allWords M).countP (fun w => avoid 1 0 w && (w.count true + 1 == 0)) = 0 := by
  apply List.countP_eq_zero.mpr
  intro a _
  simp

theorem no00Count_succ_one (M J : ℕ) :
    no00Count 1 (M + 1) J = if J = 0 then 0 else no00Count 0 M (J - 1) := by
  unfold no00Count
  rw [countP_allWords_succ' _ (fun w => avoid 1 0 w && (w.count true + 1 == J)) (fun _ => false) M
    (fun w => by simp [avoid]) (fun w => by simp [avoid])]
  rw [show (allWords M).countP (fun _ => false) = 0 from List.countP_eq_zero.mpr (by simp),
    add_zero]
  split_ifs with hJ
  · subst hJ; exact countP_shift_zero M
  · exact countP_shift M J hJ

theorem no00Count_succ_zero (M J : ℕ) :
    no00Count 0 (M + 1) J =
      (if J = 0 then 0 else no00Count 0 M (J - 1)) + no00Count 1 M J := by
  unfold no00Count
  rw [countP_allWords_succ' _ (fun w => avoid 1 0 w && (w.count true + 1 == J))
    (fun w => avoid 1 1 w && (w.count true == J)) M
    (fun w => by simp [avoid]) (fun w => by simp [avoid])]
  congr 1
  split_ifs with hJ
  · subst hJ; exact countP_shift_zero M
  · exact countP_shift M J hJ

theorem no00Count_rec (M J : ℕ) :
    no00Count 0 (M + 2) (J + 1) = no00Count 0 (M + 1) J + no00Count 0 M J := by
  rw [no00Count_succ_zero, no00Count_succ_one]
  simp

theorem no00Count_zero_J (M : ℕ) : no00Count 0 (M + 2) 0 = 0 := by
  rw [no00Count_succ_zero, no00Count_succ_one]; simp

/-- The closed form `choose (J + 1) (M - J)` on `J ≤ M`, `0` above. -/
def no00Formula (M J : ℕ) : ℕ := if J ≤ M then Nat.choose (J + 1) (M - J) else 0

/-- **No-`00` words with `J` ones.** -/
theorem no00_card_eq : ∀ M J, no00Count 0 M J = no00Formula M J
  | 0, J => by
    rcases J with _ | J
    · decide
    · simp [no00Count, allWords, no00Formula]
  | 1, J => by
    rcases J with _ | _ | J
    · decide
    · decide
    · simp [no00Count, allWords, avoid, no00Formula]
  | M + 2, 0 => by
    rw [no00Count_zero_J]; simp [no00Formula, Nat.choose_eq_zero_of_lt (by omega : 1 < M + 2)]
  | M + 2, J + 1 => by
    rw [no00Count_rec, no00_card_eq (M + 1) J, no00_card_eq M J]
    unfold no00Formula
    by_cases h1 : J ≤ M
    · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega),
        show M + 2 - (J + 1) = (M - J) + 1 by omega, show M + 1 - J = (M - J) + 1 by omega,
        Nat.choose_succ_succ (J + 1) (M - J)]
      ring
    · rw [ite_eq_right h1]
      by_cases h2 : J = M + 1
      · subst h2; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- `fib (M + 2) ≤ φ^(M+1)`. -/
theorem fib_le_gold : ∀ M : ℕ, (Nat.fib (M + 2) : ℝ) ≤ Real.goldenRatio ^ (M + 1)
  | 0 => by simp [Real.one_lt_goldenRatio.le]
  | 1 => by
    have := Real.goldenRatio_sq
    have := Real.one_lt_goldenRatio
    norm_num [Nat.fib_add_two]; nlinarith
  | M + 2 => by
    have h1 := fib_le_gold M
    have h2 := fib_le_gold (M + 1)
    rw [show M + 2 + 2 = (M + 2) + 2 from rfl, Nat.fib_add_two]
    push_cast
    have e : Real.goldenRatio ^ (M + 2 + 1) =
        Real.goldenRatio ^ (M + 1 + 1) + Real.goldenRatio ^ (M + 1) := by
      rw [show M + 2 + 1 = (M + 1) + 2 by ring, pow_add, Real.goldenRatio_sq]; ring
    rw [e]
    linarith

theorem no00_total_le (M : ℕ) : (avoidCount 1 0 M : ℝ) ≤ Real.goldenRatio ^ (M + 1) := by
  rw [no00_total_eq_fib]; exact fib_le_gold M

theorem geom_partial_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ M ∈ Finset.range N, r ^ M ≤ 1 / (1 - r) := by
  have e : ∀ N, (∑ M ∈ Finset.range N, r ^ M) * (1 - r) = 1 - r ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (by linarith), e]
  have : 0 ≤ r ^ N := pow_nonneg h0 N
  linarith

/-- **No-`00` harmonic sum:** `∑_{M<N} fib(M+2)/2^M ≤ φ / (1 - φ/2)`. -/
theorem no00_harmonic_le (N : ℕ) :
    ∑ M ∈ Finset.range N, (avoidCount 1 0 M : ℝ) / 2 ^ M ≤
      Real.goldenRatio / (1 - Real.goldenRatio / 2) := by
  have hφ := Real.one_lt_goldenRatio
  have hφ2 : Real.goldenRatio < 2 := by
    have := Real.goldenRatio_sq; nlinarith
  calc ∑ M ∈ Finset.range N, (avoidCount 1 0 M : ℝ) / 2 ^ M
      ≤ ∑ M ∈ Finset.range N, Real.goldenRatio * (Real.goldenRatio / 2) ^ M := by
        apply Finset.sum_le_sum
        intro M _
        rw [div_pow, ← mul_div_assoc, ← pow_succ']
        exact div_le_div_of_nonneg_right (no00_total_le M) (by positivity)
    _ = Real.goldenRatio * ∑ M ∈ Finset.range N, (Real.goldenRatio / 2) ^ M := by
        rw [Finset.mul_sum]
    _ ≤ Real.goldenRatio * (1 / (1 - Real.goldenRatio / 2)) :=
        mul_le_mul_of_nonneg_left (geom_partial_le (by positivity) (by linarith) N)
          (by positivity)
    _ = _ := by ring

/-! ### Blocks `{10, 110, 1110}` -/

/-- The word is a concatenation of the blocks `10`, `110`, `1110`. -/
def blockWord : List Bool → Bool
  | [] => true
  | true :: false :: w => blockWord w
  | true :: true :: false :: w => blockWord w
  | true :: true :: true :: false :: w => blockWord w
  | _ => false

theorem blockWord_append_10 (w : List Bool) : blockWord ([true, false] ++ w) = blockWord w := by
  simp [blockWord]

/-- Count of block words of length `M` after a prefix of `k ∈ {0,1,2,3}` ones. -/
def blockCount (k M : ℕ) : ℕ := (allWords M).countP (fun w => blockWord (List.replicate k true ++ w))

theorem blockCount_succ0 (M : ℕ) : blockCount 0 (M + 1) = blockCount 1 M := by
  unfold blockCount; rw [countP_allWords_succ]
  have : (allWords M).countP (fun w => blockWord (List.replicate 0 true ++ false :: w)) = 0 := by
    simp [blockWord]
  rw [this, add_zero]; rfl

theorem blockCount_succ1 (M : ℕ) : blockCount 1 (M + 1) = blockCount 2 M + blockCount 0 M := by
  unfold blockCount; rw [countP_allWords_succ]
  congr 1

theorem blockCount_succ2 (M : ℕ) : blockCount 2 (M + 1) = blockCount 3 M + blockCount 0 M := by
  unfold blockCount; rw [countP_allWords_succ]
  congr 1

theorem blockCount_succ3 (M : ℕ) : blockCount 3 (M + 1) = blockCount 0 M := by
  unfold blockCount; rw [countP_allWords_succ]
  have : (allWords M).countP (fun w => blockWord (List.replicate 3 true ++ true :: w)) = 0 := by
    simp [blockWord]
  rw [this, zero_add]
  exact countP_congr' (fun w => by simp [blockWord])

/-- `b M`: the number of length-`M` concatenations of `10`, `110`, `1110`. -/
def b (M : ℕ) : ℕ := blockCount 0 M

/-- **Block recurrence** `b (M+4) = b (M+2) + b (M+1) + b M`. -/
theorem block_count_rec (M : ℕ) : b (M + 4) = b (M + 2) + b (M + 1) + b M := by
  unfold b
  rw [blockCount_succ0, blockCount_succ1, blockCount_succ2, blockCount_succ3,
    blockCount_succ0 (M + 1)]
  ring

theorem block_count_init : b 0 = 1 ∧ b 1 = 0 ∧ b 2 = 1 ∧ b 3 = 1 := by decide

/-- Hand checks: `b 10 = 17` and `b 11 = 24`, with `6` resp. `19` of those words having at
least `7` ones. -/
theorem block_count_checks : b 10 = 17 ∧ b 11 = 24 ∧
    (allWords 10).countP (fun w => blockWord w && decide (7 ≤ w.count true)) = 6 ∧
    (allWords 11).countP (fun w => blockWord w && decide (7 ≤ w.count true)) = 19 := by
  decide +kernel

theorem block_char_factor (x : ℝ) : x ^ 4 - x ^ 2 - x - 1 = (x + 1) * (x ^ 3 - x ^ 2 - 1) := by
  ring

theorem one_lt_of_narayana {l : ℝ} (hl : l ^ 3 = l ^ 2 + 1) (h0 : 0 < l) : 1 < l := by
  by_contra h
  push Not at h
  have : l ^ 3 ≤ l ^ 2 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) h
  linarith

/-- **`b M ≤ λ^M`** for every positive root `λ` of `x^3 = x^2 + 1`. -/
theorem block_count_le {l : ℝ} (hl : l ^ 3 = l ^ 2 + 1) (h0 : 0 < l) :
    ∀ M, (b M : ℝ) ≤ l ^ M
  | 0 => by rw [block_count_init.1]; simp
  | 1 => by rw [block_count_init.2.1, Nat.cast_zero, pow_one]; exact h0.le
  | 2 => by
    rw [block_count_init.2.2.1, Nat.cast_one]
    have := one_lt_of_narayana hl h0; nlinarith
  | 3 => by
    rw [block_count_init.2.2.2, Nat.cast_one, hl]
    have := one_lt_of_narayana hl h0; nlinarith
  | M + 4 => by
    rw [block_count_rec]
    push_cast
    have h1 := block_count_le hl h0 (M + 2)
    have h2 := block_count_le hl h0 (M + 1)
    have h3 := block_count_le hl h0 M
    have e : l ^ (M + 4) = l ^ (M + 2) + l ^ (M + 1) + l ^ M := by
      have e4 : l ^ 4 = l ^ 2 + l + 1 := by nlinarith
      calc l ^ (M + 4) = l ^ M * l ^ 4 := by ring
        _ = l ^ M * (l ^ 2 + l + 1) := by rw [e4]
        _ = _ := by ring
    rw [e]; linarith

theorem narayana_exists : ∃ l : ℝ, l ^ 3 = l ^ 2 + 1 ∧ 1.4655 < l ∧ l < 1.4656 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x ^ 2 - 1) (Set.Icc 1.4655 1.4656) := by
    fun_prop
  have := intermediate_value_Ioo (by norm_num : (1.4655 : ℝ) ≤ 1.4656) hc
  have h0 : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) 1.4655)
      ((fun x : ℝ => x ^ 3 - x ^ 2 - 1) 1.4656) := by
    simp only [Set.mem_Ioo]; norm_num
  obtain ⟨l, ⟨hl1, hl2⟩, hl⟩ := this h0
  exact ⟨l, by simp only at hl; linarith, hl1, hl2⟩

/-- Every positive root of `x^3 = x^2 + 1` lies in `(1.4655, 1.4656)`. -/
theorem narayana_bounds {l : ℝ} (hl : l ^ 3 = l ^ 2 + 1) (h0 : 0 < l) :
    1.4655 < l ∧ l < 1.4656 := by
  have h1 := one_lt_of_narayana hl h0
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1.le)) h0.le]
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1.le)) h0.le]

/-- **Block harmonic sum:** `∑_{M<N} b M / 2^M ≤ 1 / (1 - λ/2)`. -/
theorem block_harmonic_le {l : ℝ} (hl : l ^ 3 = l ^ 2 + 1) (h0 : 0 < l) (N : ℕ) :
    ∑ M ∈ Finset.range N, (b M : ℝ) / 2 ^ M ≤ 1 / (1 - l / 2) := by
  have hb := narayana_bounds hl h0
  calc ∑ M ∈ Finset.range N, (b M : ℝ) / 2 ^ M
      ≤ ∑ M ∈ Finset.range N, (l / 2) ^ M := by
        apply Finset.sum_le_sum
        intro M _
        rw [div_pow]
        exact div_le_div_of_nonneg_right (block_count_le hl h0 M) (by positivity)
    _ ≤ 1 / (1 - l / 2) := geom_partial_le (by positivity) (by linarith) N

end CollatzConjecture.RestrictedCassiaBounds
