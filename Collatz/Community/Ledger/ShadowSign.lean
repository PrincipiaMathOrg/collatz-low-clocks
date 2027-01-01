import Mathlib
import Collatz.Ledger.CycleFormula

/-! # The sign of the real shadow (notes/swarm/sign-aware.md §0.1, §0.3; critic-50)

Terras map on `ℤ`: `T x = x/2` (`x` even), `(3x+1)/2` (`x` odd). Notation follows lean-27's
`RealShadow` (`w_t = 2^t/3^{a_t}`, `u_eq : w_t x_t = x₀ + P_t`), here in cleared integer form:
`c t = 3^{a_t} P_t`.

* `affine` : `2^n x_n = 3^{a_n} x₀ + c_n`, with `c_n ≥ 0` (`c_nonneg`) and `c_n > 0` as soon as
  `a_n ≥ 1` (`c_pos`).
* `sign_iff` (the sign-aware inequality): for `x₀ ≠ 0` and `a_n ≥ 1`,
  `0 < x₀ ↔ 3^{a_n}|x₀| < |2^n x_n|` (cleared form of `|x_n| > 2^{S_n}|x₀|`);
  `abs_of_neg_start` : for `x₀ < 0`, `|2^n x_n| = 3^{a_n}|x₀| − c_n` (cancellation).
* Periodic words. For a parity word `v` (`true` = odd step) of length `p` with `b = odds v` odd
  letters, `run v` is the rational affine map it induces and `run_eq` :
  `run v x = (3^b x + numer v)/2^p`, `numer_pos` : `numer v > 0` if `b ≥ 1`.
  `fixed_eq` : the unique rational fixed point is `numer v/(2^p − 3^b)`, and
  `fixed_pos_iff` / `fixed_neg_iff` : its sign is the sign of `2^p − 3^b`.
  `periodic_pos_iff` / `periodic_neg_iff` : the same for an integer periodic point of `T`
  realising `v` (`parityWord`); supercritical words (`3^b > 2^p`) have only negative realisers.
* `cycleRoot_pos_iff` : the same statement for the landed `cycleRoot = wordNumerator/cycleDenominator`
  (odd-step exponent words of `CycleFormula`).
-/

namespace CollatzConjecture.ShadowSign

open Function

/-- The Terras map on `ℤ`. -/
def T (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 1) / 2

theorem two_mul_T_even {x : ℤ} (h : Even x) : 2 * T x = x := by
  rw [T, if_pos h]; exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp h)

theorem two_mul_T_odd {x : ℤ} (h : ¬Even x) : 2 * T x = 3 * x + 1 := by
  rw [T, if_neg h]
  apply Int.mul_ediv_cancel'
  rw [Int.not_even_iff_odd] at h
  obtain ⟨k, rfl⟩ := h
  exact ⟨3 * k + 2, by ring⟩

theorem T_neg {x : ℤ} (hx : x < 0) : T x < 0 := by
  by_cases h : Even x
  · have := two_mul_T_even h; omega
  · have := two_mul_T_odd h; omega

theorem iterate_T_neg {x : ℤ} (hx : x < 0) (n : ℕ) : T^[n] x < 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact T_neg ih

variable (x₀ : ℤ)

/-- `a_n`: number of odd steps among `x_0, …, x_{n-1}`. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n + if Even (T^[n] x₀) then 0 else 1

/-- `c_n = 3^{a_n} P_n`: `c_{n+1} = c_n` (even step), `3 c_n + 2^n` (odd step). -/
def c : ℕ → ℤ
  | 0 => 0
  | n + 1 => if Even (T^[n] x₀) then c n else 3 * c n + 2 ^ n

/-- Cleared affine form `2^n x_n = 3^{a_n} x₀ + c_n`. -/
theorem affine (n : ℕ) : 2 ^ n * T^[n] x₀ = 3 ^ a x₀ n * x₀ + c x₀ n := by
  induction n with
  | zero => simp [a, c]
  | succ n ih =>
    rw [iterate_succ_apply', a, c]
    by_cases h : Even (T^[n] x₀)
    · rw [if_pos h, if_pos h, add_zero]
      linear_combination ih + 2 ^ n * two_mul_T_even h
    · rw [if_neg h, if_neg h]
      linear_combination 3 * ih + 2 ^ n * two_mul_T_odd h

theorem c_nonneg (n : ℕ) : 0 ≤ c x₀ n := by
  induction n with
  | zero => simp [c]
  | succ n ih => rw [c]; split_ifs <;> positivity

theorem c_pos {n : ℕ} (ha : 1 ≤ a x₀ n) : 0 < c x₀ n := by
  induction n with
  | zero => simp [a] at ha
  | succ n ih =>
    rw [c]
    by_cases h : Even (T^[n] x₀)
    · rw [if_pos h]; rw [a, if_pos h, add_zero] at ha; exact ih ha
    · rw [if_neg h]; have := c_nonneg x₀ n; positivity

/-- Positive starts: `|2^n x_n| = 3^{a_n} x₀ + c_n`. -/
theorem abs_of_pos_start (h : 0 < x₀) (n : ℕ) :
    |2 ^ n * T^[n] x₀| = 3 ^ a x₀ n * |x₀| + c x₀ n := by
  rw [affine, abs_of_pos h, abs_of_nonneg]
  have := c_nonneg x₀ n; positivity

/-- Negative starts cancel: `|2^n x_n| = 3^{a_n}|x₀| − c_n`. -/
theorem abs_of_neg_start (h : x₀ < 0) (n : ℕ) :
    |2 ^ n * T^[n] x₀| = 3 ^ a x₀ n * |x₀| - c x₀ n := by
  have hn : 2 ^ n * T^[n] x₀ < 0 := mul_neg_of_pos_of_neg (by positivity) (iterate_T_neg h n)
  rw [abs_of_neg hn, abs_of_neg h, affine]; ring

/-- **Sign-aware inequality.** For `x₀ ≠ 0` with an odd step before time `n`,
`x₀ > 0 ⇔ |2^n x_n| > 3^{a_n}|x₀|`, the cleared form of `|x_n| > 2^{S_n}|x₀|`. -/
theorem sign_iff (h0 : x₀ ≠ 0) {n : ℕ} (ha : 1 ≤ a x₀ n) :
    0 < x₀ ↔ 3 ^ a x₀ n * |x₀| < |2 ^ n * T^[n] x₀| := by
  have hc := c_pos x₀ ha
  constructor
  · intro h; rw [abs_of_pos_start x₀ h]; linarith
  · intro h
    by_contra hn
    have hneg : x₀ < 0 := lt_of_le_of_ne (not_lt.mp hn) h0
    rw [abs_of_neg_start x₀ hneg] at h; linarith

/-- Negative starts never exceed the walk: `|2^n x_n| ≤ 3^{a_n}|x₀|`, strictly once `a_n ≥ 1`. -/
theorem abs_le_of_neg (h : x₀ < 0) (n : ℕ) : |2 ^ n * T^[n] x₀| ≤ 3 ^ a x₀ n * |x₀| := by
  rw [abs_of_neg_start x₀ h]; linarith [c_nonneg x₀ n]

/-! ## Periodic words -/

/-- Number of odd letters. -/
def odds : List Bool → ℕ
  | [] => 0
  | l :: w => odds w + if l then 1 else 0

theorem odds_eq_count (v : List Bool) : odds v = v.count true := by
  induction v with
  | nil => rfl
  | cons l w ih => cases l <;> simp [odds, ih, List.count_cons]

/-- Numerator `c_v`: `c(l :: w) = [l]·3^{b_w} + 2 c_w`. -/
def numer : List Bool → ℤ
  | [] => 0
  | l :: w => (if l then 3 ^ odds w else 0) + 2 * numer w

/-- The rational affine map induced by a parity word (first letter applied first). -/
def run : List Bool → ℚ → ℚ
  | [], x => x
  | l :: w, x => run w (if l then (3 * x + 1) / 2 else x / 2)

theorem run_eq (v : List Bool) (x : ℚ) :
    run v x = (3 ^ odds v * x + numer v) / 2 ^ v.length := by
  induction v generalizing x with
  | nil => simp [run, odds, numer]
  | cons l w ih =>
    rw [run, ih]
    cases l <;> simp [odds, numer, pow_succ] <;> field_simp <;> ring

theorem numer_nonneg (v : List Bool) : 0 ≤ numer v := by
  induction v with
  | nil => simp [numer]
  | cons l w ih => rw [numer]; split_ifs <;> positivity

theorem numer_pos {v : List Bool} (hb : 1 ≤ odds v) : 0 < numer v := by
  induction v with
  | nil => simp [odds] at hb
  | cons l w ih =>
    rw [numer]
    cases l
    · simp only [odds, Bool.false_eq_true, if_false, add_zero] at hb
      simp only [Bool.false_eq_true, if_false, zero_add]; have := ih hb; positivity
    · simp only [if_true]; have := numer_nonneg w; positivity

theorem two_pow_ne_three_pow {p b : ℕ} (hb : 1 ≤ b) : (2 : ℤ) ^ p ≠ 3 ^ b := by
  intro h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : (3 : ℤ) ^ 1 ≤ 3 ^ b := pow_le_pow_right₀ (by norm_num) hb
    rw [pow_zero] at h; linarith
  · have h2 : Even ((2 : ℤ) ^ p) := (even_two).pow_of_ne_zero hp.ne'
    have h3 : Odd ((3 : ℤ) ^ b) := Odd.pow (by decide)
    rw [h] at h2; exact (Int.not_even_iff_odd.mpr h3) h2

/-- Fixed-point equation: `run v x = x ↔ x (2^p − 3^b) = c_v`. -/
theorem run_eq_self_iff (v : List Bool) (x : ℚ) :
    run v x = x ↔ x * ((2 : ℚ) ^ v.length - 3 ^ odds v) = numer v := by
  rw [run_eq, div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- The unique rational fixed point is `c_v/(2^p − 3^b)`. -/
theorem fixed_eq {v : List Bool} (hb : 1 ≤ odds v) {x : ℚ} (hx : run v x = x) :
    x = numer v / ((2 : ℚ) ^ v.length - 3 ^ odds v) := by
  have hD : ((2 : ℚ) ^ v.length - 3 ^ odds v) ≠ 0 := by
    have := two_pow_ne_three_pow (p := v.length) hb
    intro h; apply this; exact_mod_cast sub_eq_zero.mp h
  rw [eq_div_iff hD]; exact (run_eq_self_iff v x).mp hx

theorem run_fixed_point (v : List Bool) (hb : 1 ≤ odds v) :
    run v (numer v / ((2 : ℚ) ^ v.length - 3 ^ odds v)) =
      numer v / ((2 : ℚ) ^ v.length - 3 ^ odds v) := by
  have hD : ((2 : ℚ) ^ v.length - 3 ^ odds v) ≠ 0 := by
    have := two_pow_ne_three_pow (p := v.length) hb
    intro h; apply this; exact_mod_cast sub_eq_zero.mp h
  rw [run_eq_self_iff, div_mul_cancel₀ _ hD]

/-- **Periodic-word sign theorem**: the fixed point is positive iff the word is subcritical. -/
theorem fixed_pos_iff {v : List Bool} (hb : 1 ≤ odds v) {x : ℚ} (hx : run v x = x) :
    0 < x ↔ (3 : ℚ) ^ odds v < 2 ^ v.length := by
  have hc : (0 : ℚ) < numer v := by exact_mod_cast numer_pos hb
  have h := (run_eq_self_iff v x).mp hx
  rw [← h] at hc
  constructor
  · intro hx0; have := (pos_iff_pos_of_mul_pos hc).mp hx0; linarith
  · intro hD; exact (pos_iff_pos_of_mul_pos hc).mpr (by linarith)

/-- Supercritical words (`3^b > 2^p`) have negative fixed points, and conversely. -/
theorem fixed_neg_iff {v : List Bool} (hb : 1 ≤ odds v) {x : ℚ} (hx : run v x = x) :
    x < 0 ↔ (2 : ℚ) ^ v.length < 3 ^ odds v := by
  have hc : (0 : ℚ) < numer v := by exact_mod_cast numer_pos hb
  have h := (run_eq_self_iff v x).mp hx
  rw [← h] at hc
  constructor
  · intro hx0; have := (neg_iff_neg_of_mul_pos hc).mp hx0; linarith
  · intro hD; exact (neg_iff_neg_of_mul_pos hc).mpr (by linarith)

/-- The parity word of the first `n` Terras steps of `x` (`true` = odd). -/
def parityWord : ℤ → ℕ → List Bool
  | _, 0 => []
  | x, n + 1 => decide (¬Even x) :: parityWord (T x) n

theorem parityWord_length (x : ℤ) (n : ℕ) : (parityWord x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [parityWord, ih]

theorem cast_T (x : ℤ) :
    ((T x : ℤ) : ℚ) = if decide (¬Even x) then (3 * (x : ℚ) + 1) / 2 else (x : ℚ) / 2 := by
  by_cases h : Even x
  · have := two_mul_T_even h
    simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    rw [eq_div_iff (by norm_num)]; rw [mul_comm]; exact_mod_cast this
  · have := two_mul_T_odd h
    simp only [h, not_false_eq_true, decide_true, if_true]
    rw [eq_div_iff (by norm_num)]; rw [mul_comm]; exact_mod_cast this

/-- The integer orbit is the affine map of its own parity word. -/
theorem iterate_eq_run (x : ℤ) (n : ℕ) : ((T^[n] x : ℤ) : ℚ) = run (parityWord x n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply, ih, parityWord, run, cast_T]

/-- An integer `T`-periodic point realising a word `v` with an odd letter has the sign of
`2^p − 3^b`. -/
theorem periodic_pos_iff {x : ℤ} {v : List Bool} (hv : parityWord x v.length = v)
    (hper : T^[v.length] x = x) (hb : 1 ≤ odds v) :
    0 < x ↔ (3 : ℤ) ^ odds v < 2 ^ v.length := by
  have hx : run v x = x := by
    have h := iterate_eq_run x v.length; rw [hv, hper] at h; exact h.symm
  have := fixed_pos_iff hb hx
  rw [← Int.cast_pos (R := ℚ), this]; exact_mod_cast Iff.rfl

theorem periodic_neg_iff {x : ℤ} {v : List Bool} (hv : parityWord x v.length = v)
    (hper : T^[v.length] x = x) (hb : 1 ≤ odds v) :
    x < 0 ↔ (2 : ℤ) ^ v.length < 3 ^ odds v := by
  have hx : run v x = x := by
    have h := iterate_eq_run x v.length; rw [hv, hper] at h; exact h.symm
  have := fixed_neg_iff hb hx
  rw [← Int.cast_lt_zero (R := ℚ), this]; exact_mod_cast Iff.rfl

/-- Supercritical words have only negative integer realisers. -/
theorem neg_of_supercritical {x : ℤ} {v : List Bool} (hv : parityWord x v.length = v)
    (hper : T^[v.length] x = x) (hb : 1 ≤ odds v) (hs : (2 : ℤ) ^ v.length < 3 ^ odds v) :
    x < 0 :=
  (periodic_neg_iff hv hper hb).mpr hs

/-- The same sign law for the landed `cycleRoot = wordNumerator/cycleDenominator`
(odd-step exponent words, `CycleFormula`). -/
theorem cycleRoot_pos_iff {w : List ℕ} (hw : w ≠ []) :
    0 < cycleRoot w ↔ 0 < cycleDenominator w := by
  have hN : (0 : ℚ) < wordNumerator w := by exact_mod_cast wordNumerator_pos hw
  delta cycleRoot
  constructor
  · intro h
    have := (div_pos_iff.mp h)
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact_mod_cast h2
    · linarith
  · intro h; exact div_pos hN (by exact_mod_cast h)

theorem cycleRoot_neg_iff {w : List ℕ} (hw : w ≠ []) :
    cycleRoot w < 0 ↔ cycleDenominator w < 0 := by
  have hN : (0 : ℚ) < wordNumerator w := by exact_mod_cast wordNumerator_pos hw
  delta cycleRoot
  constructor
  · intro h
    rcases div_neg_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact_mod_cast h2
    · linarith
  · intro h; exact div_neg_of_pos_of_neg hN (by exact_mod_cast h)

end CollatzConjecture.ShadowSign

#print axioms CollatzConjecture.ShadowSign.sign_iff
#print axioms CollatzConjecture.ShadowSign.abs_of_neg_start
#print axioms CollatzConjecture.ShadowSign.fixed_eq
#print axioms CollatzConjecture.ShadowSign.fixed_pos_iff
#print axioms CollatzConjecture.ShadowSign.fixed_neg_iff
#print axioms CollatzConjecture.ShadowSign.periodic_pos_iff
#print axioms CollatzConjecture.ShadowSign.periodic_neg_iff
#print axioms CollatzConjecture.ShadowSign.cycleRoot_pos_iff
