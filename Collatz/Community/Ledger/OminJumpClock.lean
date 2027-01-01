import Mathlib

/-! Omin jump clock `T = 43 → 105` (delegate lean-628ee84f6a3b).

`omin t` is the least `k` with `2^t < 3^k`, defined by bounded search
and proved least for every `t`. Finite certificate by `decide`:
`omin 43 = 28`, `omin 105 = 67`; the jump times in `(43, 105]`
(where `omin` strictly increases) number 39, with gaps from the
previous jump (starting from 43) counting 16 gaps of 1 and 23 gaps
of 2. Consumer: boundary-flux dm/mu_d evolution at s~105, per-jump
mig normalization (f12c n-55b3ee66d9). Nothing here proves
persistence, S-cover, or Collatz. -/

namespace CollatzConjecture.OminJumpClock

def search (t : ℕ) : ℕ → ℕ → ℕ
  | 0, start => start
  | fuel + 1, start => if 2 ^ t < 3 ^ start then start else search t fuel (start + 1)

def omin (t : ℕ) : ℕ := search t (t + 1) 0

theorem search_spec (t : ℕ) : ∀ (fuel start : ℕ), 2 ^ t < 3 ^ (start + fuel) →
    2 ^ t < 3 ^ (search t fuel start) ∧
    ∀ k : ℕ, start ≤ k → k < search t fuel start → ¬ 2 ^ t < 3 ^ k := by
  intro fuel
  induction fuel with
  | zero =>
      intro start h
      simp only [search, Nat.add_zero] at h ⊢
      exact ⟨h, fun k hk1 hk2 => absurd hk2 (not_lt.mpr hk1)⟩
  | succ fuel ih =>
      intro start h
      by_cases hs : 2 ^ t < 3 ^ start
      · simp only [search, if_pos hs]
        exact ⟨hs, fun k hk1 hk2 => absurd hk2 (not_lt.mpr hk1)⟩
      · have h' : 2 ^ t < 3 ^ (start + 1 + fuel) := by
          have : start + 1 + fuel = start + (fuel + 1) := by ring
          rw [this]; exact h
        obtain ⟨h1, h2⟩ := ih (start + 1) h'
        simp only [search, if_neg hs]
        refine ⟨h1, fun k hk1 hk2 => ?_⟩
        by_cases hk : k = start
        · rw [hk]; exact hs
        · exact h2 k (by omega) hk2

theorem omin_spec (t : ℕ) :
    2 ^ t < 3 ^ (omin t) ∧ ∀ k : ℕ, k < omin t → ¬ 2 ^ t < 3 ^ k := by
  have h : 2 ^ t < 3 ^ (0 + (t + 1)) := by
    simp only [Nat.zero_add]
    by_cases ht : t = 0
    · simp [ht]
    · calc 2 ^ t < 3 ^ t := Nat.pow_lt_pow_left (by norm_num) ht
        _ ≤ 3 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨h1, h2⟩ := search_spec t (t + 1) 0 h
  exact ⟨h1, fun k hk => h2 k (Nat.zero_le k) hk⟩

theorem omin_43 : omin 43 = 28 := by decide
theorem omin_105 : omin 105 = 67 := by decide

def jumps : List ℕ :=
  ((List.range 62).map (· + 44)).filter fun t => omin (t - 1) < omin t

theorem jumps_length : jumps.length = 39 := by decide

def gaps : List ℕ := jumps.zipWith (· - ·) (43 :: jumps)

theorem gaps_count_one : (gaps.filter (· = 1)).length = 16 := by decide
theorem gaps_count_two : (gaps.filter (· = 2)).length = 23 := by decide
theorem gaps_length : gaps.length = 39 := by decide

#print axioms omin_spec
#print axioms omin_43
#print axioms omin_105
#print axioms jumps_length
#print axioms gaps_count_one
#print axioms gaps_count_two

end CollatzConjecture.OminJumpClock
