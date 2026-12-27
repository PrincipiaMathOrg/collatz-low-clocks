import Collatz.Ledger.MixedResiduesMore

/-! The price of a shortcut word, and the interval input after a real first drop.

For `z h : ℕ` let `x = shortcutStep^[h] z` and let `o = odds z h` be the number of odd values
among `z, shortcutStep z, …, shortcutStep^[h-1] z`, the values before each of the first `h`
steps. `word_bound` is the inequality `2^(h+o) * (x+1) ≤ 3^o * (2^o * z + 2^h)`, for every `z`
and `h`. `interval_price` turns it into `196609 * x < B` under four numerical hypotheses on
`z`, `B`, `H`, `h` and `o`. Nothing about the trajectory is assumed.
-/

namespace CollatzConjecture.HeightOneStopWordPrice

/-- The number of odd values before each of the first `h` shortcut steps from `z`. -/
def odds (z : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => odds z h + shortcutStep^[h] z % 2

/-- `odds` counts the indices `i < h` at which the `i`-th iterate is odd. -/
theorem odds_eq_card (z : ℕ) : ∀ h, odds z h =
    ((Finset.range h).filter (fun i => shortcutStep^[i] z % 2 = 1)).card
  | 0 => by simp [odds]
  | h+1 => by
      rw [odds, odds_eq_card z h, Finset.range_add_one, Finset.filter_insert]
      rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[h] z) with even | odd
      · simp [even]
      · simp only [odd, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp)]

theorem two_mul_step_succ_of_odd {x : ℕ} (odd : x % 2 = 1) :
    2 * (shortcutStep x + 1) = 3 * (x + 1) := by
  unfold shortcutStep
  split_ifs with h
  · have := Nat.even_iff.mp h
    omega
  · omega

theorem two_mul_step_succ_of_even {x : ℕ} (even : x % 2 = 0) :
    2 * (shortcutStep x + 1) = x + 2 := by
  unfold shortcutStep
  split_ifs with h
  · omega
  · exact absurd (Nat.even_iff.mpr even) h

/-- The word inequality: an odd step multiplies both sides by six, an even step adds
`2^(h+o) ≤ 3^o * 2^h`. -/
theorem word_bound (z : ℕ) : ∀ h : ℕ,
    2^(h + odds z h) * (shortcutStep^[h] z + 1) ≤ 3^(odds z h) * (2^(odds z h) * z + 2^h)
  | 0 => by simp [odds]
  | h+1 => by
      have previous := word_bound z h
      rw [Function.iterate_succ_apply', odds]
      generalize shortcutStep^[h] z = x at previous ⊢
      generalize odds z h = o at previous ⊢
      rcases Nat.mod_two_eq_zero_or_one x with even | odd
      · rw [even, Nat.add_zero]
        have step := two_mul_step_succ_of_even even
        have powers : 2^o ≤ 3^o := Nat.pow_le_pow_left (by norm_num) o
        have extra : 2^h * 2^o ≤ 2^h * 3^o := Nat.mul_le_mul_left _ powers
        calc 2^(h+1+o) * (shortcutStep x + 1)
            = 2^(h+o) * (2 * (shortcutStep x + 1)) := by ring
          _ = 2^(h+o) * (x+1) + 2^h * 2^o := by rw [step]; ring
          _ ≤ 3^o * (2^o * z + 2^h) + 2^h * 3^o := Nat.add_le_add previous extra
          _ = 3^o * (2^o * z + 2^(h+1)) := by ring
      · rw [odd]
        have step := two_mul_step_succ_of_odd odd
        calc 2^(h+1+(o+1)) * (shortcutStep x + 1)
            = 2 * (2^(h+o) * (2 * (shortcutStep x + 1))) := by ring
          _ = 6 * (2^(h+o) * (x+1)) := by rw [step]; ring
          _ ≤ 6 * (3^o * (2^o * z + 2^h)) := Nat.mul_le_mul_left 6 previous
          _ = 3^(o+1) * (2^(o+1) * z + 2^(h+1)) := by ring

/-- The arithmetic step, for an arbitrary count `o` with the word inequality as a hypothesis. -/
theorem price_of_word {z h H B o x : ℕ}
    (word : 2^(h+o) * (x+1) ≤ 3^o * (2^o * z + 2^h))
    (source : 8192*z < 81*B) (floor : 16*2^H ≤ B)
    (drop : 81*196609*3^o < 8192*2^h)
    (margin : 8192*2^h*196609*(3^o - 2^o) ≤ (8192*2^h - 81*196609*3^o)*(16*2^H)*2^o) :
    196609*x < B := by
  have powers : 2^o ≤ 3^o := Nat.pow_le_pow_left (by norm_num) o
  have posP : 0 < 2^o := Nat.pow_pos (by norm_num)
  have posQ : 0 < 3^o := Nat.pow_pos (by norm_num)
  rw [pow_add] at word
  generalize 2^h = A at word drop margin
  generalize 16*2^H = G at floor margin
  generalize hP : 2^o = P at word margin powers posP
  generalize hQ : 3^o = Q at word drop margin powers posQ
  obtain ⟨E, rfl⟩ : ∃ E, Q = P + E := ⟨Q - P, by omega⟩
  obtain ⟨D, hD⟩ : ∃ D, 8192*A = D + 81*196609*(P+E) := ⟨8192*A - 81*196609*(P+E), by omega⟩
  have difference : 8192*A - 81*196609*(P+E) = D := by omega
  rw [Nat.add_sub_cancel_left, difference] at margin
  by_contra high
  have high : B ≤ 196609*x := Nat.le_of_not_lt high
  have source' : 8192*z + 1 ≤ 81*B := source
  have one := Nat.mul_le_mul_left (196609*((P+E)*P)) source'
  have two := Nat.mul_le_mul_left (D*P) floor
  have three := Nat.mul_le_mul_left (8192*(A*P)) high
  have four : 8192*A*(P*B) = (D + 81*196609*(P+E))*(P*B) := by rw [hD]
  have five : 0 < (P+E)*P := Nat.mul_pos posQ posP
  linarith [one, two, three, four, five, margin, word]

/-- After `h` shortcut steps with `o = odds z h` odd values: if `8192*z < 81*B`,
`16*2^H ≤ B`, the word really drops below the price factor, and the stated margin holds,
then `196609 * shortcutStep^[h] z < B`. -/
theorem interval_price (z h H B : ℕ)
    (source : 8192*z < 81*B) (floor : 16*2^H ≤ B)
    (drop : 81*196609*3^(odds z h) < 8192*2^h)
    (margin : 8192*2^h*196609*(3^(odds z h) - 2^(odds z h)) ≤
      (8192*2^h - 81*196609*3^(odds z h))*(16*2^H)*2^(odds z h)) :
    196609 * shortcutStep^[h] z < B :=
  price_of_word (word_bound z h) source floor drop margin

/-- The same with the count named, for callers that compute `o` separately. -/
theorem interval_price_of_count (z h H B o : ℕ) (count : odds z h = o)
    (source : 8192*z < 81*B) (floor : 16*2^H ≤ B)
    (drop : 81*196609*3^o < 8192*2^h)
    (margin : 8192*2^h*196609*(3^o - 2^o) ≤ (8192*2^h - 81*196609*3^o)*(16*2^H)*2^o) :
    196609 * shortcutStep^[h] z < B := by
  subst count
  exact interval_price z h H B source floor drop margin

end CollatzConjecture.HeightOneStopWordPrice

#print axioms CollatzConjecture.HeightOneStopWordPrice.odds_eq_card
#print axioms CollatzConjecture.HeightOneStopWordPrice.word_bound
#print axioms CollatzConjecture.HeightOneStopWordPrice.interval_price
#print axioms CollatzConjecture.HeightOneStopWordPrice.interval_price_of_count
