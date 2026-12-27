import Mathlib

/-!
# First-gap parity bias: the `s = 3` case and the involution identity (n-583ac7e994, n-5661b952fe)

Stopped gap words `g_1, …, g_s ≥ 0` with `∑ g = j` and partial sums `G_k > βk + δ` for `k < s`,
`β = log₂ 3 - 1`, `j = round(βs)`, `δ = j - βs`.

(1) `stopped_s3` : at `s = 3` (`j = 2`, thresholds `G_1 > 2 - 2β`, `G_2 > 2 - β`) the stopped
words are exactly `(1,1,0)` and `(2,0,0)`: one even and one odd first gap, so `E = O` and the
bias is `0`; a uniform bias `≥ 0.12` needs `s ≥ 4`.

(2) `involution_identity` (general `s`).  Write a word as `(g_1, g_2, rest)`.  Every constraint
other than `G_1 = g_1 > b` (`b = β + δ ≥ 0`) depends only on `g_1 + g_2` and `rest`, so the
stopped set is `S = {w | b < w.1 ∧ Q (w.1 + w.2.1) w.2.2}` for some `Q`.  The unit transfer `T`
between `g_1` and `g_2` is a sign-reversing involution off the unmatched words
`g_1 = g* = ⌊b⌋ + 1`, `g_2` even, hence `E - O = (-1)^{g*} U`.
-/

namespace CollatzConjecture.ParityBiasInvolution

open Real

theorem log23_bounds : (19 : ℝ) / 12 < logb 2 3 ∧ logb 2 3 < 8 / 5 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · have key := log_lt_log (by norm_num) (show (2 : ℝ) ^ 19 < 3 ^ 12 by norm_num)
    rw [log_pow, log_pow] at key
    push_cast at key
    rw [logb, lt_div_iff₀ h2]
    linarith
  · have key := log_lt_log (by norm_num) (show (3 : ℝ) ^ 5 < 2 ^ 8 by norm_num)
    rw [log_pow, log_pow] at key
    push_cast at key
    rw [logb, div_lt_iff₀ h2]
    linarith

theorem stopped_s3 (a b c : ℕ) (hs : a + b + c = 2) :
    ((2 - 2 * (logb 2 3 - 1) : ℝ) < a ∧ (2 - (logb 2 3 - 1) : ℝ) < a + b) ↔
      (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 0) := by
  obtain ⟨hl, hu⟩ := log23_bounds
  constructor
  · rintro ⟨h1, h2⟩
    have ha : 1 ≤ a := by
      by_contra h
      have h0 : a = 0 := by omega
      subst h0
      push_cast at h1
      linarith
    have hab : 2 ≤ a + b := by
      by_contra h
      have : (a : ℝ) + b ≤ 1 := by exact_mod_cast (by omega : a + b ≤ 1)
      linarith
    omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- unit transfer between the first two gaps -/
def T {R : Type*} (w : ℕ × ℕ × R) : ℕ × ℕ × R :=
  if w.2.1 % 2 = 1 then (w.1 + 1, w.2.1 - 1, w.2.2) else (w.1 - 1, w.2.1 + 1, w.2.2)

theorem involution_identity {R : Type*} [DecidableEq R] (b : ℝ) (hb : 0 ≤ b)
    (Q : ℕ → R → Prop) (S : Finset (ℕ × ℕ × R))
    (hS : ∀ w, w ∈ S ↔ b < w.1 ∧ Q (w.1 + w.2.1) w.2.2) :
    ∑ w ∈ S, (-1 : ℤ) ^ w.1 =
      (-1) ^ (⌊b⌋₊ + 1) *
        ((S.filter (fun w => w.1 = ⌊b⌋₊ + 1 ∧ w.2.1 % 2 = 0)).card : ℤ) := by
  classical
  have key : ∀ x : ℕ, b < (x : ℝ) ↔ ⌊b⌋₊ + 1 ≤ x := fun x => by
    rw [← Nat.floor_lt hb]
    omega
  have hmemM : ∀ w ∈ S.filter (fun w => ¬ (w.1 = ⌊b⌋₊ + 1 ∧ w.2.1 % 2 = 0)),
      T w ∈ S.filter (fun w => ¬ (w.1 = ⌊b⌋₊ + 1 ∧ w.2.1 % 2 = 0)) ∧ T (T w) = w ∧
        (-1 : ℤ) ^ (T w).1 = -(-1) ^ w.1 := by
    rintro ⟨x, y, r⟩ hw
    rw [Finset.mem_filter, hS, key] at hw
    obtain ⟨⟨hx, hQ⟩, hU⟩ := hw
    dsimp only at hx hQ hU
    by_cases hy : y % 2 = 1
    · have hT : T (x, y, r) = (x + 1, y - 1, r) := by simp [T, hy]
      have hT2 : T (x + 1, y - 1, r) = (x, y, r) := by
        have h' : ¬ (y - 1) % 2 = 1 := by omega
        simp only [T, h', if_false]
        ext <;> simp <;> omega
      refine ⟨?_, by rw [hT, hT2], by rw [hT]; simp [pow_succ]⟩
      rw [hT, Finset.mem_filter, hS, key]
      dsimp only
      exact ⟨⟨by omega, by rwa [show x + 1 + (y - 1) = x + y by omega]⟩, by omega⟩
    · have hx' : x ≠ ⌊b⌋₊ + 1 := fun h => hU ⟨h, by omega⟩
      have hT : T (x, y, r) = (x - 1, y + 1, r) := by simp [T, hy]
      have hT2 : T (x - 1, y + 1, r) = (x, y, r) := by
        have h' : (y + 1) % 2 = 1 := by omega
        simp only [T, h', if_true]
        ext <;> simp <;> omega
      refine ⟨?_, by rw [hT, hT2], ?_⟩
      · rw [hT, Finset.mem_filter, hS, key]
        dsimp only
        exact ⟨⟨by omega, by rwa [show x - 1 + (y + 1) = x + y by omega]⟩, by omega⟩
      · rw [hT]
        obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        simp [pow_succ]
  have hM0 : ∑ w ∈ S.filter (fun w => ¬ (w.1 = ⌊b⌋₊ + 1 ∧ w.2.1 % 2 = 0)), (-1 : ℤ) ^ w.1 = 0 := by
    have h := Finset.sum_nbij' (f := fun w : ℕ × ℕ × R => (-1 : ℤ) ^ w.1)
      (g := fun w : ℕ × ℕ × R => -(-1 : ℤ) ^ w.1) T T
      (fun w hw => (hmemM w hw).1) (fun w hw => (hmemM w hw).1)
      (fun w hw => (hmemM w hw).2.1) (fun w hw => (hmemM w hw).2.1)
      (fun w hw => by simp only [(hmemM w hw).2.2, neg_neg])
    rw [Finset.sum_neg_distrib] at h
    linarith
  have hU : ∑ w ∈ S.filter (fun w => w.1 = ⌊b⌋₊ + 1 ∧ w.2.1 % 2 = 0), (-1 : ℤ) ^ w.1 =
      (-1) ^ (⌊b⌋₊ + 1) * ((S.filter (fun w => w.1 = ⌊b⌋₊ + 1 ∧ w.2.1 % 2 = 0)).card : ℤ) := by
    rw [Finset.sum_eq_card_nsmul (b := (-1 : ℤ) ^ (⌊b⌋₊ + 1))
      (fun w hw => by rw [(Finset.mem_filter.mp hw).2.1]), nsmul_eq_mul, mul_comm]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w => w.1 = ⌊b⌋₊ + 1 ∧ w.2.1 % 2 = 0), hU,
    hM0, add_zero]

end CollatzConjecture.ParityBiasInvolution
