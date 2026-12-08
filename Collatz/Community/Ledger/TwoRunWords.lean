import Mathlib
import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.MerleTwoLogBound
import Collatz.Community.Ledger.OnesThenTwos

/-!
# Two-run exponent words have no integral cycle root in the open range

A two-run word is `x^a y^b` (a block of `a` equal exponents followed by a block of `b` equal
exponents).  In the range `|w| < sum w < 2 |w|` of the route step
`cycleRoot_eq_one_of_integral_long_word` such a word is `1^a c^b` or `c^a 1^b` with `c ≥ 2`.

For `w = 1^a c^b`, `D = 2^(a+cb) - 3^(a+b)`, `h = 2^(c-1) - 1`, `q = 2^c - 3` and
`M = wordNumerator (c^b)` (so `q M = 2^(cb) - 3^b`):

* `N + D = 2^(a+1) h M`   and   `q N = D + 2 h 3^b (3^a - 2^a)`.

Hence an integral root forces `D ∣ h M` and `D ∣ h (3^a - 2^a)`.  The two size bounds give
`0 < (a+cb) log 2 - (a+b) log 3 < 2^(2-a)` and `2^(a+cb) < 2 * 3^(a+b)`.  The ledger's
two-logarithm bounds (`Logs23.bridge_gap_thm`, `Logs23.two_log_lower_thm`, ported from Eric
Merle's Logs23 development) then leave `a < 338`, hence `b (200 c - 317) ≤ 39628`; for each such
`(b, c)` the comparisons `84 (a+b) < 53 (a+cb)` and `200 (a+cb) < 200 + 317 (a+b)` leave three
values of `a`, and these `4353` triples are checked by kernel computation.  For `a + b ≥ 2^334`
with `a ≤ b` only `c = 2` is possible, which is `OnesThenTwos`.

The number of exponents `≥ 2` is `b`, unbounded; no convergence hypothesis is used.  This is a
three-parameter family only: the route step needs every word.
-/

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000

namespace CollatzConjecture
namespace TwoRunWords

open List

/-- The cycle denominator does not see the order of the two halves. -/
theorem cycleDenominator_append_comm (u v : List ℕ) :
    cycleDenominator (u ++ v) = cycleDenominator (v ++ u) := by
  simp [cycleDenominator, add_comm]

/-- Numerator of the word `c^b`: `(2^c - 3) M + 3^b = 2^(cb)`. -/
theorem wordNumerator_const (c b q : ℕ) (hq : q + 3 = 2 ^ c) :
    q * wordNumerator (replicate b c) + 3 ^ b = 2 ^ (c * b) := by
  induction b with
  | zero => simp [wordNumerator]
  | succ b ih =>
    simp only [replicate_succ, wordNumerator, length_replicate]
    have e : 2 ^ (c * (b + 1)) = 2 ^ (c * b) * 2 ^ c := by rw [mul_add, mul_one, pow_add]
    rw [e, ← ih, ← hq, pow_succ]
    ring

theorem sum_word (a b c : ℕ) : (replicate a 1 ++ replicate b c).sum = a + c * b := by
  rw [sum_append, sum_replicate, sum_replicate, smul_eq_mul, smul_eq_mul, mul_one, mul_comm b c]

theorem length_word (a b c : ℕ) : (replicate a 1 ++ replicate b c).length = a + b := by
  simp

theorem wordNumerator_word (a b c : ℕ) :
    wordNumerator (replicate a 1 ++ replicate b c) =
      3 ^ b * wordNumerator (replicate a 1) + 2 ^ a * wordNumerator (replicate b c) := by
  rw [wordNumerator_append, length_replicate, sum_replicate, smul_eq_mul, mul_one]

/-- `N + D = 2^(a+1) h M`, written without subtraction. -/
theorem numerator_identity_one (a b c h q Na Mb : ℕ) (hqh : q + 1 = 2 * h)
    (h1 : Na + 2 ^ a = 3 ^ a) (hM : q * Mb + 3 ^ b = 2 ^ (c * b)) :
    (3 ^ b * Na + 2 ^ a * Mb) + 2 ^ (a + c * b) = 3 ^ (a + b) + 2 * 2 ^ a * (h * Mb) := by
  rw [pow_add, pow_add, ← hM, ← h1]
  calc 3 ^ b * Na + 2 ^ a * Mb + 2 ^ a * (q * Mb + 3 ^ b)
      = (Na + 2 ^ a) * 3 ^ b + 2 ^ a * Mb * (q + 1) := by ring
    _ = (Na + 2 ^ a) * 3 ^ b + 2 ^ a * Mb * (2 * h) := by rw [hqh]
    _ = (Na + 2 ^ a) * 3 ^ b + 2 * 2 ^ a * (h * Mb) := by ring

/-- `q N = D + 2 h 3^b (3^a - 2^a)`, written without subtraction. -/
theorem numerator_identity_two (a b c h q Na Mb : ℕ) (hqh : q + 1 = 2 * h)
    (h1 : Na + 2 ^ a = 3 ^ a) (hM : q * Mb + 3 ^ b = 2 ^ (c * b)) :
    q * (3 ^ b * Na + 2 ^ a * Mb) + 3 ^ (a + b) = 2 ^ (a + c * b) + 2 * 3 ^ b * (h * Na) := by
  rw [pow_add, pow_add, ← hM, ← h1]
  calc q * (3 ^ b * Na + 2 ^ a * Mb) + (Na + 2 ^ a) * 3 ^ b
      = 2 ^ a * (q * Mb + 3 ^ b) + 3 ^ b * Na * (q + 1) := by ring
    _ = 2 ^ a * (q * Mb + 3 ^ b) + 3 ^ b * Na * (2 * h) := by rw [hqh]
    _ = 2 ^ a * (q * Mb + 3 ^ b) + 2 * 3 ^ b * (h * Na) := by ring

/-- One triple of the finite box: the three size conditions do not hold together. -/
def BoxGood (c b a : ℕ) : Prop :=
  3 ^ (a + b) < 2 ^ (a + c * b) →
    2 ^ (a + c * b) + (2 ^ (c - 1) - 1) * 2 ^ a ≤ 3 ^ (a + b) + (2 ^ (c - 1) - 1) * 3 ^ a →
    (2 ^ c - 3) * 3 ^ (a + b) + (2 ^ (c - 1) - 1) * 2 ^ (c * b) <
      (2 ^ c - 3) * 2 ^ (a + c * b) + (2 ^ (c - 1) - 1) * 3 ^ b

instance (c b a : ℕ) : Decidable (BoxGood c b a) := by unfold BoxGood; infer_instance

/-- The finite box. -/
theorem box : ∀ c < 200, 2 ≤ c → ∀ b < 39628 / (200 * c - 317) + 1, 0 < b → ∀ i < 3,
    BoxGood c b (((200 * c - 317) * b - 200) / 117 + i) := by
  decide +kernel

/-- From `2^s < 2 * 3^k`: `200 s < 200 + 317 k`. -/
theorem linear_of_lt_two (s k : ℕ) (h : 2 ^ s < 2 * 3 ^ k) : s * 200 < 200 + 317 * k := by
  have h317 : (3 : ℕ) ^ 200 < 2 ^ 317 := by norm_num
  have h2 : 2 ^ (s * 200) < 2 ^ (200 + 317 * k) := by
    calc 2 ^ (s * 200) = (2 ^ s) ^ 200 := pow_mul 2 s 200
      _ < (2 * 3 ^ k) ^ 200 := Nat.pow_lt_pow_left h (by norm_num)
      _ = 2 ^ 200 * (3 ^ 200) ^ k := by rw [mul_pow, pow_right_comm]
      _ ≤ 2 ^ 200 * (2 ^ 317) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h317.le k)
      _ = 2 ^ (200 + 317 * k) := by rw [pow_add, pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2

/-- From `3^k < 2^s`: `84 k < 53 s`. -/
theorem linear_of_pow_lt (s k : ℕ) (h : 3 ^ k < 2 ^ s) : 84 * k < s * 53 := by
  have h84 : (2 : ℕ) ^ 84 < 3 ^ 53 := by norm_num
  have h2 : 2 ^ (84 * k) < 2 ^ (s * 53) := by
    calc 2 ^ (84 * k) = (2 ^ 84) ^ k := pow_mul 2 84 k
      _ ≤ (3 ^ 53) ^ k := Nat.pow_le_pow_left h84.le k
      _ = (3 ^ k) ^ 53 := pow_right_comm 3 53 k
      _ < (2 ^ s) ^ 53 := Nat.pow_lt_pow_left h (by norm_num)
      _ = 2 ^ (s * 53) := (pow_mul 2 s 53).symm
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2

/-- The arithmetic core: the three size conditions cannot hold together. -/
theorem no_close_powers (a b c h q : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 2 ≤ c)
    (hh : h + 1 = 2 ^ (c - 1)) (hq : q + 3 = 2 ^ c)
    (S1 : 3 ^ (a + b) < 2 ^ (a + c * b))
    (S2 : 2 ^ (a + c * b) + h * 2 ^ a ≤ 3 ^ (a + b) + h * 3 ^ a)
    (S3 : q * 2 ^ (a + c * b) + h * 3 ^ b ≤ q * 3 ^ (a + b) + h * 2 ^ (c * b)) : False := by
  -- the box
  have hbox : BoxGood c b a → False := by
    intro hg
    have hh' : h = 2 ^ (c - 1) - 1 := by omega
    have hq' : q = 2 ^ c - 3 := by omega
    subst hh' hq'
    unfold BoxGood at hg
    exact absurd S3 (not_le.mpr (hg S1 S2))
  have e2c : 2 ^ c = 2 * 2 ^ (c - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hqh : q + 1 = 2 * h := by omega
  have hh1 : 1 ≤ h := by
    have : 2 ^ 1 ≤ 2 ^ (c - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq1 : 1 ≤ q := by omega
  -- the case `c = 2` is `OnesThenTwos`
  have hc2 : c = 2 → False := by
    intro hc2
    subst hc2
    have hh2 : h = 1 := by norm_num at hh; omega
    have hq2 : q = 1 := by norm_num at hq; omega
    subst hh2 hq2
    simp only [one_mul] at S2 S3
    have e4 : (2 : ℕ) ^ (2 * b) = 4 ^ b := by rw [pow_mul]; norm_num
    rw [e4] at S3
    exact OnesThenTwos.no_close_powers a b ha S1 S2 S3
  obtain ⟨s, hs⟩ : ∃ s, s = a + c * b := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = a + b := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, cb = c * b := ⟨_, rfl⟩
  rw [← hcb] at hs S1 S2 S3
  rw [← hs, ← hk] at S1 S2 S3
  have r1 : (3 : ℝ) ^ k < 2 ^ s := by exact_mod_cast S1
  have r2 : (2 : ℝ) ^ s + h * 2 ^ a ≤ 3 ^ k + h * 3 ^ a := by exact_mod_cast S2
  have r3 : (q : ℝ) * 2 ^ s + h * 3 ^ b ≤ q * 3 ^ k + h * 2 ^ cb := by exact_mod_cast S3
  have rqh : (q : ℝ) + 1 = 2 * h := by exact_mod_cast hqh
  have rh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have rq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have rq3 : (q : ℝ) + 3 = 2 ^ c := by exact_mod_cast hq
  have p2a : (0 : ℝ) < 2 ^ a := by positivity
  have p3b : (0 : ℝ) < 3 ^ b := by positivity
  have p3k : (0 : ℝ) < 3 ^ k := by positivity
  have pP : (0 : ℝ) < 2 ^ cb := by positivity
  have e2 : (2 : ℝ) ^ s = 2 ^ a * 2 ^ cb := by rw [hs, pow_add]
  -- `S < K + 2 P`
  have hB : (2 : ℝ) ^ s < 3 ^ k + 2 * 2 ^ cb := by
    have hP1 : 2 * ((h : ℝ) * 2 ^ cb) = (q + 1) * 2 ^ cb := by rw [rqh]; ring
    have hP2 : (2 : ℝ) ^ cb ≤ q * 2 ^ cb := le_mul_of_one_le_left pP.le rq1
    have h5 : (h : ℝ) * 2 ^ cb < (q : ℝ) * (2 * 2 ^ cb) := by linarith
    have h6 : (0 : ℝ) < h * 3 ^ b := mul_pos (by linarith) p3b
    have h7 : (q : ℝ) * 2 ^ s < q * (3 ^ k + 2 * 2 ^ cb) := by linarith
    exact lt_of_mul_lt_mul_left h7 (by linarith)
  -- `S < 2 K`
  have hlt2 : (2 : ℝ) ^ s < 2 * 3 ^ k := by
    rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · -- `a = 1`
      have ha1 : a = 1 := by omega
      have hcle : c ≤ cb := by rw [hcb]; exact Nat.le_mul_of_pos_right c hb
      have h8 : (2 : ℝ) ^ c ≤ 2 ^ cb := pow_le_pow_right₀ (by norm_num) hcle
      have r2' := r2
      have e2' := e2
      rw [ha1, pow_one, pow_one] at r2'
      rw [ha1, pow_one] at e2'
      linarith
    · -- `a ≥ 2`
      obtain ⟨P2, hP2⟩ : ∃ P2 : ℝ, P2 = 2 ^ (a - 2) := ⟨_, rfl⟩
      have h9 : (1 : ℝ) ≤ P2 := by rw [hP2]; exact one_le_pow₀ (by norm_num)
      have e2a : (2 : ℝ) ^ a = 4 * P2 := by
        have hpa := pow_add (2 : ℝ) (a - 2) 2
        rw [show a - 2 + 2 = a by omega] at hpa
        rw [hpa, hP2]; ring
      have h10' := mul_le_mul_of_nonneg_right h9 pP.le
      have h10 : 4 * (2 : ℝ) ^ cb ≤ 2 ^ s := by rw [e2, e2a]; linarith
      linarith
  have hlin : s * 200 < 200 + 317 * k :=
    linear_of_lt_two s k (by exact_mod_cast hlt2)
  have hup : 84 * k < s * 53 := linear_of_pow_lt s k S1
  have hpos : 0 < (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log p3k r1
    rw [Real.log_pow, Real.log_pow] at h
    linarith
  -- for `a ≥ 2`: the linear form is below `1 / 2^(a-2)`
  have hU : 2 ≤ a → ∀ P2 : ℝ, P2 = 2 ^ (a - 2) →
      (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < 1 / P2 := by
    intro ha2 P2 hP2
    have pP2 : 0 < P2 := by rw [hP2]; positivity
    have e2a : (2 : ℝ) ^ a = 4 * P2 := by
      have hpa := pow_add (2 : ℝ) (a - 2) 2
      rw [show a - 2 + 2 = a by omega] at hpa
      rw [hpa, hP2]; ring
    apply OnesThenTwos.lam_lt_of s k (1 / P2) (one_div_pos.mpr pP2).le
    have e2' : (2 : ℝ) ^ s = 2 * (2 * 2 ^ cb * P2) := by rw [e2, e2a]; ring
    have h5 : 2 * (2 : ℝ) ^ cb * P2 < 3 ^ k := by linarith
    have h6 : 2 * (2 : ℝ) ^ cb < 3 ^ k * (1 / P2) := by
      have e : 2 * (2 : ℝ) ^ cb = (2 * 2 ^ cb * P2) * (1 / P2) := by
        rw [mul_assoc (2 * 2 ^ cb), mul_one_div_cancel pP2.ne', mul_one]
      rw [e]
      exact mul_lt_mul_of_pos_right h5 (one_div_pos.mpr pP2)
    rw [mul_add, mul_one]
    linarith
  generalize hΛ : (s : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 = Λ at hpos hU
  have hk0 : 0 < k := by omega
  by_cases hsmall : k < Logs23.qBr'
  · -- the finite range of the two-log bound
    have hg := Logs23.bridge_gap_thm k (s : ℤ) hk0 hsmall
    have hv := Logs23.bridge_value_thm
    have hlow : (1 : ℝ) / 10 ^ 101 ≤ |((s : ℤ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
      le_trans hv hg
    rw [Int.cast_natCast, hΛ, abs_of_pos hpos] at hlow
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 10 ^ 101 := ⟨_, rfl⟩
    have hmpos : 0 < m := by rw [hm]; norm_num
    have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hEm : (10 : ℝ) ^ 101 = (m : ℝ) := by rw [hm]; norm_num
    rw [hEm] at hlow
    have ha' : a < 338 := by
      by_contra hcon
      rw [not_lt] at hcon
      have h6 : 2 ^ 336 ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h7 : m < 2 ^ 336 := by rw [hm]; norm_num
      have h9 : m < 2 ^ (a - 2) := Nat.lt_of_lt_of_le h7 h6
      have h9r : (m : ℝ) < (2 : ℝ) ^ (a - 2) := by exact_mod_cast h9
      have h8 : (1 : ℝ) / (2 : ℝ) ^ (a - 2) < 1 / m := one_div_lt_one_div_of_lt hmr h9r
      have := hU (by omega) _ rfl
      linarith
    clear hm hmpos hlow hg hv
    -- `b (200 c - 317) ≤ 39628`
    obtain ⟨d, hd⟩ : ∃ d, 200 * c = d + 317 := ⟨200 * c - 317, by omega⟩
    have e5 : 200 * cb = d * b + 317 * b := by
      rw [hcb, ← mul_assoc, hd]; ring
    have h11 : d * b ≤ 39628 := by omega
    have hd' : d = 200 * c - 317 := by omega
    have hdpos : 0 < d := by omega
    have h12 : d * 1 ≤ d * b := Nat.mul_le_mul_left d hb
    have hc' : c < 200 := by omega
    have hb' : b < 39628 / (200 * c - 317) + 1 := by
      rw [← hd']
      exact Nat.lt_add_one_of_le ((Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm]; exact h11))
    -- `a` is one of three values determined by `b` and `c`
    have h83 : 83 * b ≤ d * b := Nat.mul_le_mul_right b (by omega)
    obtain ⟨i, hi, hai⟩ : ∃ i, i < 3 ∧ a = (d * b - 200) / 117 + i :=
      ⟨a - (d * b - 200) / 117, by omega, by omega⟩
    have hgood := box c hc' hc b hb' hb i hi
    rw [← hd', ← hai] at hgood
    exact hbox hgood
  · -- the asymptotic range
    rw [not_lt] at hsmall
    have hq334 : 2 ^ 334 ≤ Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel
    have hk334 : 2 ^ 334 ≤ k := hq334.trans hsmall
    have hk3 : 3 ≤ k := le_trans (by norm_num) hk334
    rcases Nat.lt_or_ge b a with hab | hab
    · -- `b < a`: the linear form is too small
      have ha2 : 2 ≤ a := by omega
      have hΛc := hU ha2 _ rfl
      have hlow := Logs23.two_log_lower_thm s k hk334
      rw [hΛ, abs_of_pos hpos] at hlow
      obtain ⟨ν, hν⟩ : ∃ ν, ν = Nat.log 2 k + 1 := ⟨_, rfl⟩
      rw [← hν] at hlow
      have hν335 : 335 ≤ ν := by
        have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hk334
        omega
      have hge : 2 ^ (ν - 1) ≤ k := by
        have := Nat.pow_log_le_self 2 hk0.ne'
        rwa [show ν - 1 = Nat.log 2 k by omega]
      obtain ⟨n, hn⟩ : ∃ n, n = a - 2 := ⟨_, rfl⟩
      rw [← hn] at hΛc
      have hkn : k ≤ 2 * n + 4 := by omega
      obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 10 ^ 12 * (ν : ℝ) ^ 5 := ⟨_, rfl⟩
      rw [← hX] at hlow
      obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2 ^ (ν - 3) := ⟨_, rfl⟩
      have hpowr : X ≤ Y := by
        have := Logs23.pow5_le_two_pow hν335
        rw [hX, hY]
        exact_mod_cast this
      have hY4 : (4 : ℝ) ≤ Y := by
        rw [hY]
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (ν - 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hcY : 2 * Y - 2 ≤ (n : ℝ) := by
        have h4 : (2 : ℝ) ^ (ν - 1) = 4 * Y := by
          rw [hY, show ν - 1 = (ν - 3) + 2 by omega, pow_add]; ring
        have h5 : (2 : ℝ) ^ (ν - 1) ≤ k := by exact_mod_cast hge
        have h6 : (k : ℝ) ≤ 2 * n + 4 := by exact_mod_cast hkn
        linarith
      have hlog2 := Real.log_two_gt_d9
      have hXc : X ≤ (n : ℝ) * Real.log 2 := by
        have h8 : (2 * Y - 2) * 0.6931 ≤ (2 * Y - 2) * Real.log 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h9 : (2 * Y - 2) * Real.log 2 ≤ (n : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hcY (by linarith)
        linarith
      have hexp : Real.exp X ≤ 2 ^ n := by
        calc Real.exp X ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hXc
          _ = 2 ^ n := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have p2n : (0 : ℝ) < 2 ^ n := by positivity
      have e1 : Real.exp (-X) * Real.exp X = 1 := by
        rw [← Real.exp_add]; simp
      have e2' : Real.exp (-X) * Real.exp X ≤ Λ * Real.exp X :=
        mul_le_mul_of_nonneg_right hlow (Real.exp_pos X).le
      have e3' : Λ * Real.exp X < (1 / 2 ^ n) * 2 ^ n :=
        mul_lt_mul hΛc hexp (Real.exp_pos X) (one_div_pos.mpr p2n).le
      have e4 : ((1 : ℝ) / 2 ^ n) * 2 ^ n = 1 := one_div_mul_cancel p2n.ne'
      linarith
    · -- `a ≤ b`: then `c = 2`
      apply hc2
      by_contra hcne
      have hc3 : 3 ≤ c := by omega
      have h13 : 3 * b ≤ cb := by rw [hcb]; exact Nat.mul_le_mul_right b hc3
      omega

/-- For `a, b ≥ 1` and `c ≥ 2` the root of `1^a c^b` is not an integer. -/
theorem den_ne_one (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 2 ≤ c)
    (hd : 0 < cycleDenominator (replicate a 1 ++ replicate b c)) :
    (cycleRoot (replicate a 1 ++ replicate b c)).den ≠ 1 := by
  intro hden
  have hdvd := (cycleRoot_den_eq_one_iff_dvd _ hd).mp hden
  have hadd := cycleDenominatorNat_add _ hd
  rw [sum_word, length_word] at hadd
  have hc2 : Nat.Coprime 2 (cycleDenominatorNat (replicate a 1 ++ replicate b c)) :=
    cycleDenominatorNat_coprime_two _ hd
  have hc3 : Nat.Coprime 3 (cycleDenominatorNat (replicate a 1 ++ replicate b c)) :=
    cycleDenominatorNat_coprime_three _ hd
  rw [wordNumerator_word] at hdvd
  generalize cycleDenominatorNat (replicate a 1 ++ replicate b c) = D at hdvd hadd hc2 hc3
  have e2c : 2 ^ c = 2 * 2 ^ (c - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h21 : 2 ^ 1 ≤ 2 ^ (c - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨h, hh⟩ : ∃ h, h + 1 = 2 ^ (c - 1) := ⟨2 ^ (c - 1) - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, q + 3 = 2 ^ c := ⟨2 ^ c - 3, by omega⟩
  have hqh : q + 1 = 2 * h := by omega
  have hh1 : 1 ≤ h := by omega
  have hq1 : 1 ≤ q := by omega
  have h1 := OnesThenTwos.wordNumerator_ones a
  have hM := wordNumerator_const c b q hq
  generalize wordNumerator (replicate a 1) = Na at hdvd h1
  generalize wordNumerator (replicate b c) = Mb at hdvd hM
  have hI1 := numerator_identity_one a b c h q Na Mb hqh h1 hM
  have hI2 := numerator_identity_two a b c h q Na Mb hqh h1 hM
  -- `D ∣ h * Mb`
  have hd1 : D ∣ 2 * 2 ^ a * (h * Mb) := by
    have e : (3 ^ b * Na + 2 ^ a * Mb) + D = 2 * 2 ^ a * (h * Mb) := by omega
    rw [← e]
    exact Dvd.dvd.add hdvd (dvd_refl D)
  have hcopA : Nat.Coprime D (2 * 2 ^ a) :=
    (hc2.symm).mul_right ((hc2.symm).pow_right a)
  have hdM : D ∣ h * Mb := (Nat.Coprime.dvd_mul_left hcopA).mp hd1
  -- `D ∣ h * Na`
  have hd2 : D ∣ 2 * 3 ^ b * (h * Na) := by
    have e : q * (3 ^ b * Na + 2 ^ a * Mb) = D + 2 * 3 ^ b * (h * Na) := by omega
    have h3 : D ∣ D + 2 * 3 ^ b * (h * Na) := by
      rw [← e]; exact Dvd.dvd.mul_left hdvd q
    exact (Nat.dvd_add_right (dvd_refl D)).mp h3
  have hcopB : Nat.Coprime D (2 * 3 ^ b) :=
    (hc2.symm).mul_right ((hc3.symm).pow_right b)
  have hdN : D ∣ h * Na := (Nat.Coprime.dvd_mul_left hcopB).mp hd2
  -- sizes
  have h23 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hNapos : 0 < Na := by omega
  have hle1 : D ≤ h * Na := Nat.le_of_dvd (Nat.mul_pos hh1 hNapos) hdN
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos hdN (Nat.mul_pos hh1 hNapos)
  have S1 : 3 ^ (a + b) < 2 ^ (a + c * b) := by omega
  have h34 : 3 ^ b < 2 ^ (c * b) := by
    have h4 : 4 ^ b ≤ 2 ^ (c * b) := by
      calc 4 ^ b = 2 ^ (2 * b) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ (c * b) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right b hc)
    have : 3 ^ b < 4 ^ b := Nat.pow_lt_pow_left (by norm_num) (by omega)
    omega
  have hMbpos : 0 < Mb := by
    rcases Nat.eq_zero_or_pos Mb with h0 | h0
    · rw [h0] at hM; omega
    · exact h0
  have hle2 : D ≤ h * Mb := Nat.le_of_dvd (Nat.mul_pos hh1 hMbpos) hdM
  -- `S2`
  have S2 : 2 ^ (a + c * b) + h * 2 ^ a ≤ 3 ^ (a + b) + h * 3 ^ a := by
    have e : h * 3 ^ a = h * Na + h * 2 ^ a := by rw [← h1]; ring
    omega
  -- `S3`
  have S3 : q * 2 ^ (a + c * b) + h * 3 ^ b ≤ q * 3 ^ (a + b) + h * 2 ^ (c * b) := by
    have e1 : q * 2 ^ (a + c * b) = q * D + q * 3 ^ (a + b) := by rw [← hadd]; ring
    have e2 : h * 2 ^ (c * b) = h * 3 ^ b + q * (h * Mb) := by rw [← hM]; ring
    have e3 : q * D ≤ q * (h * Mb) := Nat.mul_le_mul_left q hle2
    omega
  exact no_close_powers a b c h q ha hb hc hh hq S1 S2 S3

/-- A two-run word `x^a y^b` in the range `|w| < sum w < 2 |w|` has no integral root. -/
theorem den_ne_one_of_two_runs (x y a b : ℕ)
    (hwpos : ∀ e ∈ replicate a x ++ replicate b y, 0 < e)
    (hslo : (replicate a x ++ replicate b y).length < (replicate a x ++ replicate b y).sum)
    (hshi : (replicate a x ++ replicate b y).sum < 2 * (replicate a x ++ replicate b y).length)
    (hd : 0 < cycleDenominator (replicate a x ++ replicate b y)) :
    (cycleRoot (replicate a x ++ replicate b y)).den ≠ 1 := by
  have hsum : (replicate a x ++ replicate b y).sum = a * x + b * y := by
    rw [sum_append, sum_replicate, sum_replicate, smul_eq_mul, smul_eq_mul]
  have hlen : (replicate a x ++ replicate b y).length = a + b := by simp
  rw [hsum, hlen] at hslo hshi
  -- both blocks are nonempty
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [zero_mul, zero_add] at hslo hshi
    have h1 : b * 1 < b * y := by omega
    have h2 : b * y < b * 2 := by omega
    have h3 : 1 < y := Nat.lt_of_mul_lt_mul_left h1
    have h4 : y < 2 := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hb : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    subst hb0
    simp only [zero_mul, add_zero] at hslo hshi
    have h1 : a * 1 < a * x := by omega
    have h2 : a * x < a * 2 := by omega
    have h3 : 1 < x := Nat.lt_of_mul_lt_mul_left h1
    have h4 : x < 2 := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hx : 0 < x := hwpos x (by
    rw [mem_append]; left
    exact mem_replicate.mpr ⟨by omega, rfl⟩)
  have hy : 0 < y := hwpos y (by
    rw [mem_append]; right
    exact mem_replicate.mpr ⟨by omega, rfl⟩)
  rcases Nat.lt_or_ge x 2 with hx2 | hx2
  · -- `x = 1`
    have hx1 : x = 1 := by omega
    subst hx1
    have hy2 : 2 ≤ y := by
      by_contra hcon
      have hy1 : y = 1 := by omega
      subst hy1
      omega
    exact den_ne_one a b y ha hb hy2 hd
  · -- `x ≥ 2`, so `y = 1`, and the word is a rotation of `1^b x^a`
    have hy1 : y = 1 := by
      by_contra hcon
      have hy2 : 2 ≤ y := by omega
      have h1 : a * 2 ≤ a * x := Nat.mul_le_mul_left a hx2
      have h2 : b * 2 ≤ b * y := Nat.mul_le_mul_left b hy2
      omega
    subst hy1
    have hd' : 0 < cycleDenominator (replicate b 1 ++ replicate a x) := by
      rw [cycleDenominator_append_comm]; exact hd
    rw [cycleRoot_den_append_comm (replicate a x) (replicate b 1) hd]
    exact den_ne_one b a x hb ha hx2 hd'

/-- The route statement restricted to two-run words. -/
theorem cycleRoot_eq_one_of_two_runs (x y a b : ℕ)
    (hwpos : ∀ e ∈ replicate a x ++ replicate b y, 0 < e)
    (hslo : (replicate a x ++ replicate b y).length < (replicate a x ++ replicate b y).sum)
    (hshi : (replicate a x ++ replicate b y).sum < 2 * (replicate a x ++ replicate b y).length)
    (hd : 0 < cycleDenominator (replicate a x ++ replicate b y))
    (hden : (cycleRoot (replicate a x ++ replicate b y)).den = 1) :
    cycleRoot (replicate a x ++ replicate b y) = 1 :=
  absurd hden (den_ne_one_of_two_runs x y a b hwpos hslo hshi hd)

/-- Every rotation of `1^a c^b` (`a, b ≥ 1`, `c ≥ 2`) has a non-integral root. -/
theorem den_ne_one_of_rotation (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 2 ≤ c)
    (u v : List ℕ) (huv : u ++ v = replicate a 1 ++ replicate b c)
    (hd : 0 < cycleDenominator (v ++ u)) : (cycleRoot (v ++ u)).den ≠ 1 := by
  have hd' : 0 < cycleDenominator (u ++ v) := by
    rw [cycleDenominator_append_comm]; exact hd
  rw [← cycleRoot_den_append_comm u v hd', huv]
  exact den_ne_one a b c ha hb hc (by rw [← huv]; exact hd')

#print axioms wordNumerator_const
#print axioms numerator_identity_one
#print axioms numerator_identity_two
#print axioms box
#print axioms linear_of_lt_two
#print axioms linear_of_pow_lt
#print axioms no_close_powers
#print axioms den_ne_one
#print axioms den_ne_one_of_two_runs
#print axioms cycleRoot_eq_one_of_two_runs
#print axioms den_ne_one_of_rotation

end TwoRunWords
end CollatzConjecture
