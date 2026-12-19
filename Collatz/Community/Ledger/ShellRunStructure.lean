import Mathlib

/-!
# Elementary structure of odd Syracuse visits in a dyadic shell

Source: n-02fa5a0cc4 (§1) and n-fbe3b9f0ba (@bradley); part lean-0243365131ec.

An odd step is written `2 ^ a * n' = 3 * n + 1` with `n'` odd, so `a = v₂(3n+1)`. The shell is
`[2^k, 2^(k+1))`; "U" is `a = 1`, "D" is `a = 2`.

1. `step_val`: `a = 1 ↔ n ≡ 3 (mod 4)`, `a = 2 ↔ n ≡ 1 (mod 8)`, `a ≥ 3 ↔ n ≡ 5 (mod 8)`.
   `step_mem`: a step inside one shell has `a = 1 ∨ a = 2`.
   `no_UU`: two U steps from `n₀ ≥ 2^k` end at `≥ 2^(k+1)`.
   `no_DDD`: for `k ≥ 1`, three D steps from `n₀ < 2^(k+1)` end below `2^k`.
2. `switch_U`: after a U step from `n`, the next valuation is `≥ 3` iff `n ≡ 3 (mod 16)`,
   `2` iff `n ≡ 11`, `1` iff `n ≡ 7, 15`.
   `switch_D`: after a D step from `n`, the next valuation is `2` iff `n ≡ 1 (mod 32)`,
   `≥ 3` iff `n ≡ 17`, `1` iff `n ≡ 9, 25`.
3. Entry channels into shell `k`:
   `entry_below` (predecessor `m < 2^k`): `a = 1`, `2n < 3 · 2^k`, `n ≡ 2 (mod 3)`,
   `2^(k+1) ≤ 3m + 1`, `m ≡ 3 (mod 4)`; `entry_below_pred`: `2^k ≤ 2m` for `k ≥ 1`.
   `entry_above_two` (predecessor `m ≥ 2^(k+1)`, `a = 2`): `3 · 2^k < 2n`, `n ≡ 1 (mod 3)`,
   `3m + 1 < 2^(k+3)`, `m < 2^(k+2)`.
   `entry_above_one`: from `m ≥ 2^(k+1)` an `a = 1` step lands above `2^(k+1)`.
   `not_three_dvd`: the result of any odd step is prime to `3`.
4. For an odd Syracuse sequence `y` with valuations `a`, `occ y k T` counts visits to shell `k`
   at times `< T`; `entBelow` / `entAboveTwo` count entries into shell `k` at times `t + 1`,
   `t < T`, from below / from above with `a t = 2`.
   `entBelow_le`: `entBelow y (k+1) T ≤ occ y k T`. `entAboveTwo_le`:
   `entAboveTwo y a k T ≤ occ y (k+1) T`. Both by the time shift `t + 1 ↦ t` (the predecessor
   lies in the neighbouring shell by item 3).

The source states (1)–(3) for `k ≥ 4`; the versions here hold for every `k` (`no_DDD` and
`entry_below_pred` need `k ≥ 1`).
-/

namespace ShellRunStructure

open Finset

/-! ## 0. Reading an exact valuation -/

/-- If `2^b * m = N` with `m` odd, then `b` is read off `N mod 8`. -/
theorem val_cases {b m N : ℕ} (hm : m % 2 = 1) (h : 2 ^ b * m = N) :
    (3 ≤ b ↔ N % 8 = 0) ∧ (b = 2 ↔ N % 8 = 4) ∧ (b = 1 ↔ N % 4 = 2) ∧ (b = 0 ↔ N % 2 = 1) := by
  rcases b with _ | _ | _ | b
  · norm_num at h; omega
  · norm_num at h; omega
  · norm_num at h; omega
  · have e : N = 8 * (2 ^ b * m) := by rw [← h]; ring
    generalize 2 ^ b * m = M at e
    omega

/-! ## 1. Steps inside a shell -/

/-- The valuation of an odd step from odd `n`. -/
theorem step_val {n n' a : ℕ} (hn : n % 2 = 1) (hn' : n' % 2 = 1) (h : 2 ^ a * n' = 3 * n + 1) :
    (a = 1 ↔ n % 4 = 3) ∧ (a = 2 ↔ n % 8 = 1) ∧ (3 ≤ a ↔ n % 8 = 5) := by
  obtain ⟨h3, h2, h1, _⟩ := val_cases hn' h
  rw [h3, h2, h1]
  omega

/-- A step that starts and ends in `[2^k, 2^(k+1))` has `a ∈ {1, 2}`. -/
theorem step_mem {k n n' a : ℕ} (hn0 : 2 ^ k ≤ n) (hn : n < 2 ^ (k + 1)) (hn' : 2 ^ k ≤ n')
    (hn'' : n' < 2 ^ (k + 1)) (h : 2 ^ a * n' = 3 * n + 1) : a = 1 ∨ a = 2 := by
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rcases a with _ | _ | _ | a
  · norm_num at h; omega
  · left; rfl
  · right; rfl
  · have e' : 2 ^ (a + 1 + 1 + 1) * n' = 8 * (2 ^ a * n') := by ring
    have hle : n' ≤ 2 ^ a * n' := Nat.le_mul_of_pos_left n' (pow_pos (by norm_num) a)
    omega

/-- **No UU.** Two `a = 1` steps from `n₀ ≥ 2^k` end at or above `2^(k+1)`. -/
theorem no_UU {k n0 n1 n2 : ℕ} (h0 : 2 ^ k ≤ n0) (h1 : 2 * n1 = 3 * n0 + 1)
    (h2 : 2 * n2 = 3 * n1 + 1) : 2 ^ (k + 1) ≤ n2 := by
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  omega

/-- **No DDD.** For `k ≥ 1`, three `a = 2` steps from `n₀ < 2^(k+1)` end below `2^k`
(`64 n₃ = 27 n₀ + 37`). -/
theorem no_DDD {k n0 n1 n2 n3 : ℕ} (hk : 1 ≤ k) (h0 : n0 < 2 ^ (k + 1))
    (h1 : 4 * n1 = 3 * n0 + 1) (h2 : 4 * n2 = 3 * n1 + 1) (h3 : 4 * n3 = 3 * n2 + 1) :
    n3 < 2 ^ k := by
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-! ## 2. Switch congruences -/

/-- **After a U step.** `2 n₁ = 3n + 1` with `n₁` odd, then `2^b n₂ = 3 n₁ + 1` with `n₂` odd. -/
theorem switch_U {n n1 n2 b : ℕ} (h1 : 2 * n1 = 3 * n + 1) (hn1 : n1 % 2 = 1)
    (h2 : 2 ^ b * n2 = 3 * n1 + 1) (hn2 : n2 % 2 = 1) :
    (3 ≤ b ↔ n % 16 = 3) ∧ (b = 2 ↔ n % 16 = 11) ∧ (b = 1 ↔ n % 16 = 7 ∨ n % 16 = 15) := by
  obtain ⟨h3, h2', h1', _⟩ := val_cases hn2 h2
  rw [h3, h2', h1']
  omega

/-- **After a D step.** `4 n₁ = 3n + 1` with `n₁` odd, then `2^b n₂ = 3 n₁ + 1` with `n₂` odd. -/
theorem switch_D {n n1 n2 b : ℕ} (h1 : 4 * n1 = 3 * n + 1) (hn1 : n1 % 2 = 1)
    (h2 : 2 ^ b * n2 = 3 * n1 + 1) (hn2 : n2 % 2 = 1) :
    (b = 2 ↔ n % 32 = 1) ∧ (3 ≤ b ↔ n % 32 = 17) ∧ (b = 1 ↔ n % 32 = 9 ∨ n % 32 = 25) := by
  obtain ⟨h3, h2', h1', _⟩ := val_cases hn2 h2
  rw [h3, h2', h1']
  omega

/-! ## 3. Entry channels -/

/-- **Entry from below.** An odd step from odd `m < 2^k` to odd `n ≥ 2^k`. -/
theorem entry_below {k m n a : ℕ} (hm : m % 2 = 1) (hn : n % 2 = 1) (h : 2 ^ a * n = 3 * m + 1)
    (hmk : m < 2 ^ k) (hnk : 2 ^ k ≤ n) :
    a = 1 ∧ 2 * n < 3 * 2 ^ k ∧ n % 3 = 2 ∧ 2 ^ (k + 1) ≤ 3 * m + 1 ∧ m % 4 = 3 := by
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have ha : a = 1 := by
    rcases a with _ | _ | a
    · norm_num at h; omega
    · rfl
    · have e' : 2 ^ (a + 1 + 1) * n = 4 * (2 ^ a * n) := by ring
      have hle : n ≤ 2 ^ a * n := Nat.le_mul_of_pos_left n (pow_pos (by norm_num) a)
      omega
  subst ha
  norm_num at h
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The predecessor of an entry from below lies in the shell below: `2^k ≤ 2m`. -/
theorem entry_below_pred {k m n a : ℕ} (hk : 1 ≤ k) (hm : m % 2 = 1) (hn : n % 2 = 1)
    (h : 2 ^ a * n = 3 * m + 1) (hmk : m < 2 ^ k) (hnk : 2 ^ k ≤ n) : 2 ^ k ≤ 2 * m := by
  have h' := (entry_below hm hn h hmk hnk).2.2.2.1
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- **Entry from above with `a = 2`.** -/
theorem entry_above_two {k m n : ℕ} (h : 4 * n = 3 * m + 1) (hmk : 2 ^ (k + 1) ≤ m)
    (hnk : n < 2 ^ (k + 1)) :
    3 * 2 ^ k < 2 * n ∧ n % 3 = 1 ∧ 3 * m + 1 < 2 ^ (k + 3) ∧ m < 2 ^ (k + 2) := by
  have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have e3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **No entry from above with `a = 1`.** -/
theorem entry_above_one {k m n : ℕ} (h : 2 * n = 3 * m + 1) (hmk : 2 ^ (k + 1) ≤ m) :
    2 ^ (k + 1) < n := by
  omega

/-- The result of an odd step is never divisible by `3`. -/
theorem not_three_dvd {m n a : ℕ} (h : 2 ^ a * n = 3 * m + 1) : n % 3 ≠ 0 := by
  intro h3
  have hd : 3 ∣ 3 * m + 1 := h ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
  omega

/-! ## 4. Entry counts against occupancies -/

/-- Visits of the shell `[2^k, 2^(k+1))` at times `t < T`. -/
def occ (y : ℕ → ℕ) (k T : ℕ) : ℕ :=
  ((range T).filter (fun t => 2 ^ k ≤ y t ∧ y t < 2 ^ (k + 1))).card

/-- Entries from below into shell `k` at times `t + 1`, `t < T`. -/
def entBelow (y : ℕ → ℕ) (k T : ℕ) : ℕ :=
  ((range T).filter (fun t => 2 ^ k ≤ y (t + 1) ∧ y (t + 1) < 2 ^ (k + 1) ∧ y t < 2 ^ k)).card

/-- Entries from above with valuation `2` into shell `k` at times `t + 1`, `t < T`. -/
def entAboveTwo (y a : ℕ → ℕ) (k T : ℕ) : ℕ :=
  ((range T).filter (fun t => 2 ^ k ≤ y (t + 1) ∧ y (t + 1) < 2 ^ (k + 1) ∧
    2 ^ (k + 1) ≤ y t ∧ a t = 2)).card

section Counts

variable {y a : ℕ → ℕ}

/-- `E_below(k+1) ≤ occ(k)`: every entry from below has its predecessor in the shell below. -/
theorem entBelow_le (hodd : ∀ t, y t % 2 = 1) (hstep : ∀ t, 2 ^ a t * y (t + 1) = 3 * y t + 1)
    (k T : ℕ) : entBelow y (k + 1) T ≤ occ y k T := by
  apply card_le_card
  intro t ht
  simp only [mem_filter] at ht ⊢
  obtain ⟨htT, h1, _, h3⟩ := ht
  have hp := entry_below_pred (by omega) (hodd t) (hodd (t + 1)) (hstep t) h3 h1
  have e : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  exact ⟨htT, by omega, h3⟩

/-- `E_a2(k) ≤ occ(k+1)`: every entry from above with `a = 2` has its predecessor in the shell
above. -/
theorem entAboveTwo_le (hstep : ∀ t, 2 ^ a t * y (t + 1) = 3 * y t + 1) (k T : ℕ) :
    entAboveTwo y a k T ≤ occ y (k + 1) T := by
  apply card_le_card
  intro t ht
  simp only [mem_filter] at ht ⊢
  obtain ⟨htT, _, h2, h3, h4⟩ := ht
  have hs := hstep t
  rw [h4] at hs
  norm_num at hs
  have hp := entry_above_two hs h3 h2
  exact ⟨htT, h3, hp.2.2.2⟩

end Counts

#print axioms val_cases
#print axioms step_val
#print axioms step_mem
#print axioms no_UU
#print axioms no_DDD
#print axioms switch_U
#print axioms switch_D
#print axioms entry_below
#print axioms entry_below_pred
#print axioms entry_above_two
#print axioms entry_above_one
#print axioms not_three_dvd
#print axioms entBelow_le
#print axioms entAboveTwo_le

end ShellRunStructure
