import Collatz.Community.Ledger.PairSynchronization

open Finset

namespace CollatzConjecture.OddMixing
open CollatzConjecture.PairSync

lemma invariant_iterate {g : ℤ → ℝ} (hg : ∀ x, g (T x) = g x) (n : ℕ) :
    ∀ x, g (T^[n] x) = g x := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [Function.iterate_succ_apply, ih, hg]

/-- One full dyadic period, any odd multiplier `q`. -/
lemma block {C : ℝ} (H : ∀ (N : ℕ) (c : ℤ), 1 ≤ N →
      p N (0, c) ≤ C * Real.sqrt ((1 + Real.log (2 + |(c:ℝ)|)) / N))
    {g : ℤ → ℝ} (hg : ∀ x, g (T x) = g x) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) {q : ℤ} (hq : Odd q) (a c d : ℤ) :
    ∑ j ∈ range (2 ^ n), |g (q * (a + j) + c) - g (q * (a + j) + c + d)|
      ≤ C * Real.sqrt ((1 + Real.log (2 + |(d:ℝ)|)) / n) * 2 ^ n := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have hu : IsUnit (q : ZMod (2 ^ n)) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime]
    have h2 : IsCoprime (2:ℤ) q := by
      obtain ⟨k, hk⟩ := hq
      exact ⟨-k, 1, by rw [hk]; ring⟩
    push_cast; exact h2.pow_left
  have key : ∑ j ∈ range (2 ^ n), |g (q * (a + j) + c) - g (q * (a + j) + c + d)|
      ≤ ∑ j ∈ range (2 ^ n), ind n (0, d) (q * (j:ℤ) + (q * a + c)) := by
    apply sum_le_sum; intro j _
    rw [show q * (a + (j:ℤ)) + c = q * j + (q * a + c) by ring]
    generalize q * (j:ℤ) + (q * a + c) = x
    rcases ind_vals n (0, d) x with h | h
    · have e := ind_merge n 0 d x h
      rw [pow_zero, one_mul] at e
      rw [← invariant_iterate hg n x, ← invariant_iterate hg n (x + d), e, h, sub_self, abs_zero]
    · rw [h, abs_le]; constructor <;> linarith [h0 x, h1 x, h0 (x + d), h1 (x + d)]
  rw [sum_affine (2 ^ n) (ind n (0, d))
    (fun x k => by push_cast; exact ind_periodic n _ x k) q _ hu, sum_ind] at key
  have h2 := mul_le_mul_of_nonneg_left (H n d hn) (by positivity : (0:ℝ) ≤ 2 ^ n)
  linarith

lemma blocks (F : ℤ → ℝ) (M : ℕ) {E : ℝ}
    (hF : ∀ a : ℤ, ∑ j ∈ range M, F (a + j) ≤ E) (K : ℕ) :
    ∀ a : ℤ, ∑ j ∈ range (M * K), F (a + j) ≤ K * E := by
  induction K with
  | zero => intro a; simp
  | succ K ih =>
    intro a
    rw [Nat.mul_succ, sum_range_add]
    have h1 := ih a
    have h2 := hF (a + (M * K : ℕ))
    have h3 : ∑ x ∈ range M, F (a + ((M * K + x : ℕ) : ℤ))
        = ∑ j ∈ range M, F (a + (M * K : ℕ) + j) := by
      apply sum_congr rfl; intro x _; congr 1; push_cast; ring
    rw [h3]; push_cast at *; linarith

/-- Two offsets of one odd progression have nearly the same mean of every invariant
`[0,1]`-valued function (indeed in absolute value, pointwise). -/
theorem offset_mixing : ∃ C : ℝ, 0 < C ∧ ∀ (g : ℤ → ℝ), (∀ x, g (T x) = g x) →
    (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → ∀ (B : ℕ) (q a c d : ℤ), 2 ≤ B → Odd q →
    ∑ j ∈ range B, |g (q * (a + j) + c) - g (q * (a + j) + c + d)|
      ≤ C * Real.sqrt ((1 + Real.log (2 + |(d:ℝ)|)) / Real.log B) * B := by
  obtain ⟨C, hC, H⟩ := p_bound
  refine ⟨2 * (C + 1), by positivity, fun g hg h0 h1 B q a c d hB hq => ?_⟩
  set l := 1 + Real.log (2 + |(d:ℝ)|) with hl
  have hl1 : 1 ≤ l := by
    have := Real.log_nonneg (by linarith [abs_nonneg (d:ℝ)] : (1:ℝ) ≤ 2 + |(d:ℝ)|); linarith
  have hB2 : (2:ℝ) ≤ B := by exact_mod_cast hB
  have hlB : 0 < Real.log B := Real.log_pos (by linarith)
  let F : ℤ → ℝ := fun x => |g (q * x + c) - g (q * x + c + d)|
  have hF1 : ∀ x, F x ≤ 1 := fun x => by
    rw [abs_le]
    constructor <;> linarith [h0 (q*x+c), h1 (q*x+c), h0 (q*x+c+d), h1 (q*x+c+d)]
  have triv : ∀ (N : ℕ) (b : ℤ), ∑ j ∈ range N, F (b + j) ≤ N := fun N b => by
    calc _ ≤ ∑ _j ∈ range N, (1:ℝ) := sum_le_sum fun j _ => hF1 _
      _ = N := by simp
  change ∑ j ∈ range B, F (a + j) ≤ _
  set n := Nat.log 4 B with hn
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hBlt : (B:ℝ) < 4 ^ (n + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) B
  have hlogB : Real.log B ≤ 2 * (n + 1) := by
    have := Real.log_le_log (by linarith) hBlt.le
    rw [Real.log_pow] at this; push_cast at this
    have h3 : (0:ℝ) ≤ n + 1 := by positivity
    nlinarith
  by_cases hn1 : n = 0
  · have h2 : 1 ≤ 2 * Real.sqrt (l / Real.log B) := by
      have : (1:ℝ) / 2 ≤ Real.sqrt (l / Real.log B) := by
        apply Real.le_sqrt_of_sq_le
        rw [le_div_iff₀ hlB]
        rw [hn1] at hlogB; push_cast at hlogB; linarith
      linarith
    have h3 : 1 ≤ 2 * (C + 1) * Real.sqrt (l / Real.log B) := by
      nlinarith [Real.sqrt_nonneg (l / Real.log B)]
    exact (triv B a).trans (le_mul_of_one_le_left (by linarith) h3)
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn1
    have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
    have h4 : (4:ℕ) ^ n ≤ B := Nat.pow_log_le_self 4 (by omega)
    have h4r : (2:ℝ) ^ n * 2 ^ n ≤ B := by
      rw [← mul_pow]; norm_num; exact_mod_cast h4
    have hdm := Nat.div_add_mod B (2 ^ n)
    set S := Real.sqrt (l / n)
    have hS : S ≤ 2 * Real.sqrt (l / Real.log B) := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc,
        div_le_div_iff₀ (by linarith) hlB]
      nlinarith
    have hS1 : (2:ℝ) ^ n ≤ S * B := by
      have e1 : 1 ≤ S * 2 ^ n := by
        have : (1:ℝ) ≤ (S * 2 ^ n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have e2 : (n:ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
          have e3 : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          nlinarith
        by_contra hlt; push Not at hlt
        have := pow_lt_one₀ (by positivity : 0 ≤ S * 2 ^ n) hlt two_ne_zero
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4r (Real.sqrt_nonneg (l / n))
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
    have hbl := blocks F (2 ^ n) (fun b => block H hg h0 h1 hn1 hq b c d) (B / 2 ^ n) a
    have hrest := triv (B % 2 ^ n) (a + (2 ^ n * (B / 2 ^ n) : ℕ))
    have hr : ((B % 2 ^ n : ℕ) : ℝ) ≤ 2 ^ n := by
      exact_mod_cast (Nat.mod_lt B (by positivity)).le
    have hq1 : ((B / 2 ^ n : ℕ) : ℝ) * 2 ^ n ≤ B := by
      exact_mod_cast Nat.div_mul_le_self B (2 ^ n)
    have split : ∑ j ∈ range B, F (a + j) = ∑ j ∈ range (2 ^ n * (B / 2 ^ n)), F (a + j)
        + ∑ j ∈ range (B % 2 ^ n), F (a + (2 ^ n * (B / 2 ^ n) : ℕ) + j) := by
      conv_lhs => rw [← hdm]
      rw [sum_range_add]; congr 1
      apply sum_congr rfl; intro x _; congr 1; push_cast; ring
    have m1 : ((B / 2 ^ n : ℕ) : ℝ) * (C * S * 2 ^ n) ≤ C * S * B := by
      have := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ C * S)
      linarith
    have m2 : (C + 1) * S * B ≤ (C + 1) * (2 * Real.sqrt (l / Real.log B)) * B := by gcongr
    rw [split]
    linarith

/-- **Odd-progression mixing.** For every odd `q ≥ 1`, every offset `c`, every interval
`[a, a+B)` and every `T`-invariant `g : ℤ → [0,1]`, the mean of `g` on `q j + c` differs from
its mean on the whole interval `[q a, q (a+B))` by `O(√((1 + log (2 + q + |c|)) / log B))`. -/
theorem progression_mixing : ∃ C : ℝ, 0 < C ∧ ∀ (g : ℤ → ℝ), (∀ x, g (T x) = g x) →
    (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) → ∀ (B q : ℕ) (a c : ℤ), 2 ≤ B → Odd q →
    |(∑ j ∈ range B, g (q * (a + j) + c)) / B
        - (∑ x ∈ range (q * B), g (q * a + x)) / (q * B)|
      ≤ C * Real.sqrt ((1 + Real.log (2 + q + |(c:ℝ)|)) / Real.log B) := by
  obtain ⟨C, hC, H⟩ := offset_mixing
  refine ⟨C, hC, fun g hg h0 h1 B q a c hB hq => ?_⟩
  have hB0 : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  set R := C * Real.sqrt ((1 + Real.log (2 + q + |(c:ℝ)|)) / Real.log B)
  have e1 : ∑ x ∈ range (q * B), g (q * a + x)
      = ∑ i ∈ range q, ∑ j ∈ range B, g (q * (a + j) + i) := by
    have gen : ∀ N : ℕ, ∑ x ∈ range (q * N), g (q * a + x)
        = ∑ j ∈ range N, ∑ i ∈ range q, g (q * (a + j) + i) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]; congr 1
        apply sum_congr rfl; intro x _; congr 1; push_cast; ring
    rw [gen, sum_comm]
  have hi : ∀ i ∈ range q, |∑ j ∈ range B, g (q * (a + j) + c)
      - ∑ j ∈ range B, g (q * (a + j) + i)| ≤ R * B := by
    intro i hi
    have h := H g hg h0 h1 B q a c (i - c) hB (by exact_mod_cast hq)
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have e : ∀ j ∈ range B, |g (q * (a + j) + c) - g (q * (a + (j:ℤ)) + i)|
        = |g ((q:ℤ) * (a + j) + c) - g ((q:ℤ) * (a + j) + c + (i - c))| := by
      intro j _; congr 3; ring
    rw [sum_congr rfl e]
    refine h.trans ?_
    have hiq : (i:ℝ) ≤ q := by exact_mod_cast (mem_range.1 hi).le
    have hab : |((i - c : ℤ) : ℝ)| ≤ q + |(c:ℝ)| := by
      push_cast
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ i)]; linarith
    apply mul_le_mul_of_nonneg_right _ hB0.le
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hlB.le
    have := Real.log_le_log (by positivity) (by linarith : 2 + |((i - c : ℤ) : ℝ)| ≤ 2 + q + |(c:ℝ)|)
    linarith
  have e2 : (∑ j ∈ range B, g (q * (a + j) + c)) / B
        - (∑ x ∈ range (q * B), g (q * a + x)) / (q * B)
      = (∑ i ∈ range q, (∑ j ∈ range B, g (q * (a + j) + c)
          - ∑ j ∈ range B, g (q * (a + j) + i))) / (q * B) := by
    rw [e1, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [e2, abs_div, abs_of_pos (by positivity : (0:ℝ) < q * B), div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ i ∈ range q, R * B := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hi)
    _ = R * (q * B) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end CollatzConjecture.OddMixing
