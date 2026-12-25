import Mathlib

/-!
# Normal form of the slope-1/2 delayed-jump family: `N_b = N_0 - U R_b`

Formalization of a paper result: Theorem A of Dingus174's note n-a7b4441d80 (for @mali), on the
delayed-jump family of Theorem S / Prop. C (n-d0ae4bd635) at slope `a = 1/2`. Exact replay:
`work/d174-surviving-set/band.py` §1.

Halving times of the base word: `s_j = j + max(0, ⌊(j - 2c)/2⌋)`, in `ℕ` written
`sBase c j = j + (j - 2c)/2` (truncated subtraction gives the `max`). The jumps sit at
`j_k = 2c + 2k`, `k = 1, …, n`, where `s_{j_k} = 2c + 3k`. A delay vector `b` (values in `{0,1}`)
lowers `s_{j_k}` by `b k` (`sDelay`). With `N(s) = ∑_{j<K} 3^(K-1-j) 2^(s_j)`:

`normal_form_add`: for `2c + 2n + 1 ≤ K`,
`N(s(b)) + U · R_b = N_0`, `U = 3^(K-1-2c-2n) 2^(2c+2)`, `R_b = ∑_{k=1}^{n} b_k 8^(k-1) 9^(n-k)`;
`normal_form_int`: the same as `N_b = N_0 - U R_b` in `ℤ`;
`normal_form_floor`: Dingus's choice `n = ⌊(K - 2 - 2c)/2⌋` (jumps `j_k ≤ K - 2`), for `2c + 2 ≤ K`.

No condition on `c` (`c = 0` included). The proof adds one jump at a time (`step`): delaying jump
`k` halves one term, `3^(K-1-2c-2k) 2^(2c+3k)`, and `U 8^(k-1) 9^(n-k) = 3^(K-1-2c-2k) 2^(2c+3k-1)`
(`U_mul_eq`). The family's other conditions (strictly increasing `s`, last gap `≥ 3`) are not
needed for the identity and are not assumed. This identity excludes no cycle by itself; Collatz
is not proved and `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.DelayedJumpNormalForm

open Finset

/-- Halving times of the base word, `s_j = j + max(0, ⌊(j - 2c)/2⌋)`. -/
def sBase (c j : ℕ) : ℕ := j + (j - 2 * c) / 2

/-- The delay at position `j`: `b k` if `j = 2c + 2k` with `1 ≤ k ≤ n`, else `0`. -/
def delay (c n : ℕ) (b : ℕ → ℕ) (j : ℕ) : ℕ :=
  if 2 * c + 2 ≤ j ∧ j ≤ 2 * c + 2 * n ∧ j % 2 = 0 then b ((j - 2 * c) / 2) else 0

/-- Halving times of the member `w_b`. -/
def sDelay (c n : ℕ) (b : ℕ → ℕ) (j : ℕ) : ℕ := sBase c j - delay c n b j

/-- `N(s) = ∑_{j<K} 3^(K-1-j) 2^(s_j)`. -/
def bigN (K : ℕ) (s : ℕ → ℕ) : ℕ := ∑ j ∈ range K, 3 ^ (K - 1 - j) * 2 ^ s j

/-- The halved amount when jump `k` is delayed. -/
def corr (K c k : ℕ) : ℕ := 3 ^ (K - 1 - 2 * c - 2 * k) * 2 ^ (2 * c + 3 * k - 1)

/-- `U = 3^(K-1-2c-2n) 2^(2c+2)`. -/
def bigU (K c n : ℕ) : ℕ := 3 ^ (K - 1 - 2 * c - 2 * n) * 2 ^ (2 * c + 2)

/-- `R_b = ∑_{k=1}^{n} b_k 8^(k-1) 9^(n-k)`. -/
def bigR (n : ℕ) (b : ℕ → ℕ) : ℕ := ∑ k ∈ Icc 1 n, b k * (8 ^ (k - 1) * 9 ^ (n - k))

theorem delay_zero (c : ℕ) (b : ℕ → ℕ) (j : ℕ) : delay c 0 b j = 0 := by
  unfold delay
  rw [if_neg (show ¬ (2 * c + 2 ≤ j ∧ j ≤ 2 * c + 2 * 0 ∧ j % 2 = 0) by omega)]

theorem delay_succ_ne {c n j : ℕ} (b : ℕ → ℕ) (hj : j ≠ 2 * c + 2 * (n + 1)) :
    delay c (n + 1) b j = delay c n b j := by
  unfold delay
  by_cases h : 2 * c + 2 ≤ j ∧ j ≤ 2 * c + 2 * n ∧ j % 2 = 0
  · rw [if_pos h, if_pos (show 2 * c + 2 ≤ j ∧ j ≤ 2 * c + 2 * (n + 1) ∧ j % 2 = 0 by omega)]
  · rw [if_neg h,
      if_neg (show ¬ (2 * c + 2 ≤ j ∧ j ≤ 2 * c + 2 * (n + 1) ∧ j % 2 = 0) by omega)]

theorem delay_succ_eq (c n : ℕ) (b : ℕ → ℕ) :
    delay c (n + 1) b (2 * c + 2 * (n + 1)) = b (n + 1) ∧
      delay c n b (2 * c + 2 * (n + 1)) = 0 := by
  unfold delay
  constructor
  · rw [if_pos (show 2 * c + 2 ≤ 2 * c + 2 * (n + 1) ∧ 2 * c + 2 * (n + 1) ≤ 2 * c + 2 * (n + 1) ∧
        (2 * c + 2 * (n + 1)) % 2 = 0 by omega),
      show (2 * c + 2 * (n + 1) - 2 * c) / 2 = n + 1 by omega]
  · rw [if_neg (show ¬ (2 * c + 2 ≤ 2 * c + 2 * (n + 1) ∧ 2 * c + 2 * (n + 1) ≤ 2 * c + 2 * n ∧
        (2 * c + 2 * (n + 1)) % 2 = 0) by omega)]

theorem sBase_jump (c k : ℕ) : sBase c (2 * c + 2 * k) = 2 * c + 3 * k := by
  unfold sBase
  omega

/-- Delaying jump `n + 1` takes away `b (n+1) · corr`. -/
theorem step {K c n : ℕ} (b : ℕ → ℕ) (hb : b (n + 1) ≤ 1) (hK : 2 * c + 2 * (n + 1) + 1 ≤ K) :
    bigN K (sDelay c (n + 1) b) + b (n + 1) * corr K c (n + 1) = bigN K (sDelay c n b) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * c + 2 * (n + 1) := ⟨_, rfl⟩
  have haK : a ∈ range K := mem_range.mpr (by omega)
  obtain ⟨h1, h0⟩ := delay_succ_eq c n b
  have hs : sBase c (2 * c + 2 * (n + 1)) = 2 * c + 3 * (n + 1) := sBase_jump c (n + 1)
  rw [← ha] at h1 h0 hs
  unfold bigN
  rw [← add_sum_erase _ _ haK, ← add_sum_erase _ _ haK]
  have hrest : ∑ x ∈ (range K).erase a, 3 ^ (K - 1 - x) * 2 ^ sDelay c (n + 1) b x =
      ∑ x ∈ (range K).erase a, 3 ^ (K - 1 - x) * 2 ^ sDelay c n b x := by
    refine sum_congr rfl (fun x hx => ?_)
    have hxa : x ≠ 2 * c + 2 * (n + 1) := by
      rw [← ha]
      exact ne_of_mem_erase hx
    unfold sDelay
    rw [delay_succ_ne b hxa]
  rw [hrest]
  unfold sDelay
  rw [h1, h0, hs, Nat.sub_zero]
  have hexp : K - 1 - a = K - 1 - 2 * c - 2 * (n + 1) := by omega
  have hp : (2 : ℕ) ^ (2 * c + 3 * (n + 1)) = 2 ^ (2 * c + 3 * (n + 1) - 1) * 2 := by
    rw [← pow_succ]
    congr 1
  unfold corr
  rw [hexp]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h
  · rw [h]
    simp
  · rw [h, hp]
    ring

/-- `N(s(b)) + ∑_{k=1}^{n} b_k corr_k = N_0`, by induction on the number of jumps. -/
theorem sum_corr {K c : ℕ} (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1) :
    ∀ n, 2 * c + 2 * n + 1 ≤ K →
      bigN K (sDelay c n b) + ∑ k ∈ Icc 1 n, b k * corr K c k = bigN K (sBase c) := by
  intro n
  induction n with
  | zero =>
    intro _
    have h : sDelay c 0 b = sBase c := by
      funext j
      unfold sDelay
      rw [delay_zero, Nat.sub_zero]
    rw [h, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, add_zero]
  | succ n ih =>
    intro hK
    rw [sum_Icc_succ_top (show 1 ≤ n + 1 by omega), ← add_assoc,
      show bigN K (sDelay c (n + 1) b) + ∑ k ∈ Icc 1 n, b k * corr K c k +
          b (n + 1) * corr K c (n + 1) =
        (bigN K (sDelay c (n + 1) b) + b (n + 1) * corr K c (n + 1)) +
          ∑ k ∈ Icc 1 n, b k * corr K c k by ring,
      step b (hb (n + 1)) hK]
    exact ih (by omega)

/-- `U 8^(k-1) 9^(n-k) = corr_k` for `1 ≤ k ≤ n`, `2c + 2n + 1 ≤ K`. -/
theorem U_mul_eq {K c n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hK : 2 * c + 2 * n + 1 ≤ K) :
    bigU K c n * (8 ^ (k - 1) * 9 ^ (n - k)) = corr K c k := by
  unfold bigU corr
  have e3 : (3 : ℕ) ^ (K - 1 - 2 * c - 2 * n) * 9 ^ (n - k) = 3 ^ (K - 1 - 2 * c - 2 * k) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  have e2 : (2 : ℕ) ^ (2 * c + 2) * 8 ^ (k - 1) = 2 ^ (2 * c + 3 * k - 1) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  calc 3 ^ (K - 1 - 2 * c - 2 * n) * 2 ^ (2 * c + 2) * (8 ^ (k - 1) * 9 ^ (n - k))
      = (3 ^ (K - 1 - 2 * c - 2 * n) * 9 ^ (n - k)) * (2 ^ (2 * c + 2) * 8 ^ (k - 1)) := by ring
    _ = 3 ^ (K - 1 - 2 * c - 2 * k) * 2 ^ (2 * c + 3 * k - 1) := by rw [e3, e2]

theorem U_mul_R {K c n : ℕ} (b : ℕ → ℕ) (hK : 2 * c + 2 * n + 1 ≤ K) :
    bigU K c n * bigR n b = ∑ k ∈ Icc 1 n, b k * corr K c k := by
  unfold bigR
  rw [mul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
  rw [← U_mul_eq hk1 hkn hK]
  ring

/-- **Normal form** (Dingus174, n-a7b4441d80, Theorem A; paper result): for `2c + 2n + 1 ≤ K`
and `b` with values in `{0,1}`, `N_b + U R_b = N_0`. -/
theorem normal_form_add {K c n : ℕ} (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1)
    (hK : 2 * c + 2 * n + 1 ≤ K) :
    bigN K (sDelay c n b) + bigU K c n * bigR n b = bigN K (sBase c) := by
  rw [U_mul_R b hK]
  exact sum_corr b hb n hK

/-- The normal form in `ℤ`: `N_b = N_0 - U R_b`. -/
theorem normal_form_int {K c n : ℕ} (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1)
    (hK : 2 * c + 2 * n + 1 ≤ K) :
    (bigN K (sDelay c n b) : ℤ) = bigN K (sBase c) - bigU K c n * bigR n b := by
  have h := normal_form_add b hb hK
  have h' : ((bigN K (sDelay c n b) + bigU K c n * bigR n b : ℕ) : ℤ) = bigN K (sBase c) := by
    rw [h]
  push_cast at h'
  linarith

/-- Dingus's choice of `n`: all jumps `j_k = 2c + 2k ≤ K - 2`, i.e. `n = ⌊(K - 2 - 2c)/2⌋`. -/
theorem normal_form_floor {K c : ℕ} (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1) (hK : 2 * c + 2 ≤ K) :
    (bigN K (sDelay c ((K - 2 - 2 * c) / 2) b) : ℤ) =
      bigN K (sBase c) - bigU K c ((K - 2 - 2 * c) / 2) * bigR ((K - 2 - 2 * c) / 2) b :=
  normal_form_int b hb (by omega)

end CollatzConjecture.DelayedJumpNormalForm
