import Mathlib

/-!
# The iid `no-000` super-atom baseline: the height law and its `6/n` tail

Under the iid model of `CLAUDE_SPEC_3`, §4a, each `no-000` super-atom `{y, 2y, 4y}` has residue
`0, 1, 2 (mod 3)` with probability `1/3` each:

* residue `0`: no child, so the subtree has depth `2`;
* residue `1`: one child `(4y-1)/3`, hanging below `2y` (depth offset `2`);
* residue `2`: two children, `(2y-1)/3` below `y` (offset `1`) and `(8y-1)/3` below `4y`
  (offset `3`).

Hence `q n = Pr(depth ≤ n)` satisfies `q 0 = q 1 = 0`, `q 2 = 1/3`, and for `n ≥ 3`
`q n = (1 + q (n-2) + q (n-1) * q (n-3)) / 3`.

For `s n = 1 - q n = Pr(depth > n)` we prove the following:

* the closed-form upper bound `s n ≤ 6 / (n + 5)` for `n ≥ 1`;
* a family of lower bounds `c / (n + 18/(6-c)) ≤ s n` for every `0 < c < 6`;
* hence `n · s n → 6`, the tail `Pr(depth > n) ∼ 6/n`.

The barrier identity `barrier` drives both bounds. Its numerator
`(c-6) m² + (4c-14) m + (3c-6)` is nonnegative for every `m ≥ 0` when `c = 6`. For `c < 6` it
is nonpositive once `m ≥ 18/(6-c)`.
-/

namespace CollatzConjecture.No000IidDepth

open Filter Topology

/-- `q n = Pr(depth ≤ n)` for the iid `no-000` super-atom tree. -/
def q : ℕ → ℚ
  | 0 => 0
  | 1 => 0
  | 2 => 1 / 3
  | n + 3 => (1 + q (n + 1) + q (n + 2) * q n) / 3

/-- The recursion `q n = (1 + q (n-2) + q (n-1) q (n-3)) / 3` for `n ≥ 3`. -/
theorem q_rec (n : ℕ) (hn : 3 ≤ n) :
    q n = (1 + q (n - 2) + q (n - 1) * q (n - 3)) / 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  show q (k + 3) = _
  rw [q]
  congr 2

theorem q_table : q 3 = 1 / 3 ∧ q 4 = 4 / 9 ∧ q 5 = 40 / 81 ∧ q 6 = 391 / 729 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [q]

/-- `s n = Pr(depth > n) = 1 - q n`, as a real sequence. -/
noncomputable def s : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 2 / 3
  | n + 3 => (s n + s (n + 1) + s (n + 2) - s n * s (n + 2)) / 3

theorem s_succ3 (n : ℕ) :
    s (n + 3) = (s n + s (n + 1) + s (n + 2) - s n * s (n + 2)) / 3 := by
  rw [s]

theorem s_eq : ∀ n, s n = 1 - (q n : ℝ)
  | 0 => by norm_num [s, q]
  | 1 => by norm_num [s, q]
  | 2 => by norm_num [s, q]
  | n + 3 => by
    rw [s_succ3, s_eq n, s_eq (n + 1), s_eq (n + 2), q]
    push_cast
    ring

theorem s_bounds : ∀ n, 0 < s n ∧ s n ≤ 1
  | 0 => by norm_num [s]
  | 1 => by norm_num [s]
  | 2 => by norm_num [s]
  | n + 3 => by
    obtain ⟨a0, a1⟩ := s_bounds n
    obtain ⟨b0, b1⟩ := s_bounds (n + 1)
    obtain ⟨c0, c1⟩ := s_bounds (n + 2)
    rw [s_succ3]
    constructor
    · nlinarith [mul_nonneg a0.le (sub_nonneg.2 c1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 c1)]

theorem s_pos (n : ℕ) : 0 < s n := (s_bounds n).1

theorem s_le_one (n : ℕ) : s n ≤ 1 := (s_bounds n).2

/-- The step map `G(a,b,e) = (a + b + e - a e)/3` is monotone on `[0,1]³`. -/
theorem step_mono {a b e a' b' e' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e')
    (ha1 : a' ≤ 1) (he1 : e' ≤ 1) :
    (a + b + e - a * e) / 3 ≤ (a' + b' + e' - a' * e') / 3 := by
  have h := mul_le_mul (sub_le_sub_left ha 1) (sub_le_sub_left he 1)
    (sub_nonneg.2 he1) (by linarith)
  nlinarith [h]

/-- **Barrier identity.** -/
theorem barrier (c m : ℝ) (hm : 0 < m) :
    c / (m + 3) - (c / m + c / (m + 1) + c / (m + 2) - c / m * (c / (m + 2))) / 3 =
      c * ((c - 6) * m ^ 2 + (4 * c - 14) * m + (3 * c - 6)) /
        (3 * (m * (m + 1) * (m + 2) * (m + 3))) := by
  have h1 : m + 1 ≠ 0 := by positivity
  have h2 : m + 2 ≠ 0 := by positivity
  have h3 : m + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem s_le_aux : ∀ n : ℕ, s (n + 1) ≤ 6 / ((n : ℝ) + 6)
  | 0 => by norm_num [s]
  | 1 => by norm_num [s]
  | 2 => by norm_num [s_succ3, s]
  | n + 3 => by
    have h0 := s_le_aux n
    have h1 := s_le_aux (n + 1)
    have h2 := s_le_aux (n + 2)
    push_cast at h0 h1 h2 ⊢
    set m : ℝ := (n : ℝ) + 6 with hmdef
    have hm : 6 ≤ m := by simp [hmdef]
    have hm0 : 0 < m := by linarith
    have e1 : (n : ℝ) + 1 + 6 = m + 1 := by rw [hmdef]; ring
    have e2 : (n : ℝ) + 2 + 6 = m + 2 := by rw [hmdef]; ring
    have e3 : (n : ℝ) + 3 + 6 = m + 3 := by rw [hmdef]; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [e3]
    have hφ0 : 6 / m ≤ 1 := by rw [div_le_one hm0]; exact hm
    have hφ2 : 6 / (m + 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hstep : s (n + 3 + 1) ≤
        (6 / m + 6 / (m + 1) + 6 / (m + 2) - 6 / m * (6 / (m + 2))) / 3 := by
      rw [show n + 3 + 1 = (n + 1) + 3 by ring, s_succ3]
      exact step_mono h0 h1 h2 hφ0 hφ2
    have hb := barrier 6 m hm0
    have hpos : 0 ≤ 6 * ((6 - 6) * m ^ 2 + (4 * 6 - 14) * m + (3 * 6 - 6)) /
        (3 * (m * (m + 1) * (m + 2) * (m + 3))) := by
      apply div_nonneg _ (by positivity)
      nlinarith
    linarith

/-- **Upper bound.** `Pr(depth > n) ≤ 6/(n+5)` for every `n ≥ 1`. -/
theorem s_le (n : ℕ) (hn : 1 ≤ n) : s n ≤ 6 / ((n : ℝ) + 5) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := s_le_aux k
  push_cast
  have e : (k : ℝ) + 1 + 5 = k + 6 := by ring
  rw [e]
  exact this

/-- **Lower bounds.** For every `0 < c < 6` and every `n`, `c / (n + 18/(6-c)) ≤ Pr(depth > n)`. -/
theorem le_s (c : ℝ) (hc0 : 0 < c) (hc6 : c < 6) :
    ∀ n : ℕ, c / ((n : ℝ) + 18 / (6 - c)) ≤ s n := by
  set d : ℝ := 18 / (6 - c) with hd
  have h6c : 0 < 6 - c := by linarith
  have hd3 : 3 ≤ d := by
    rw [hd, le_div_iff₀ h6c]; linarith
  have hcd : c / d ≤ 1 / 2 := by
    rw [hd, div_div_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 18)]
    nlinarith [sq_nonneg (c - 3)]
  have hψ : ∀ k : ℕ, c / ((k : ℝ) + d) ≤ 1 / 2 := by
    intro k
    calc c / ((k : ℝ) + d) ≤ c / d :=
          div_le_div_of_nonneg_left hc0.le (by linarith) (by linarith [k.cast_nonneg (α := ℝ)])
      _ ≤ 1 / 2 := hcd
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => have := hψ 0; norm_num [s] at this ⊢; linarith
    | 1, _ => have := hψ 1; norm_num [s] at this ⊢; linarith
    | 2, _ => have := hψ 2; norm_num [s] at this ⊢; linarith
    | k + 3, ih =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      set m : ℝ := (k : ℝ) + d with hmdef
      have hm : d ≤ m := by simp [hmdef]
      have hm0 : 0 < m := by linarith
      have e1 : ((k + 1 : ℕ) : ℝ) + d = m + 1 := by push_cast; rw [hmdef]; ring
      have e2 : ((k + 2 : ℕ) : ℝ) + d = m + 2 := by push_cast; rw [hmdef]; ring
      have e3 : ((k + 3 : ℕ) : ℝ) + d = m + 3 := by push_cast; rw [hmdef]; ring
      rw [e1] at h1
      rw [e2] at h2
      rw [e3, s_succ3]
      have hstep : (c / m + c / (m + 1) + c / (m + 2) - c / m * (c / (m + 2))) / 3 ≤
          (s k + s (k + 1) + s (k + 2) - s k * s (k + 2)) / 3 :=
        step_mono h0 h1 h2 (s_le_one k) (s_le_one (k + 2))
      have hb := barrier c m hm0
      have hneg : c * ((c - 6) * m ^ 2 + (4 * c - 14) * m + (3 * c - 6)) /
          (3 * (m * (m + 1) * (m + 2) * (m + 3))) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        apply mul_nonpos_of_nonneg_of_nonpos hc0.le
        have hdm : 18 ≤ (6 - c) * m := by
          have : (6 - c) * d = 18 := by rw [hd]; field_simp
          nlinarith
        nlinarith
      linarith

/-- **Tail asymptotic.** `n · Pr(depth > n) → 6`, that is `Pr(depth > n) ∼ 6/n`. -/
theorem n_mul_s_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * s n) atTop (𝓝 6) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun n =>
        lt_of_lt_of_le ha0 (mul_nonneg n.cast_nonneg (s_pos n).le)
    push Not at ha0
    set c := (a + 6) / 2 with hc
    have hc0 : 0 < c := by rw [hc]; linarith
    have hc6 : c < 6 := by rw [hc]; linarith
    have hac : a < c := by rw [hc]; linarith
    have ht : Tendsto (fun n : ℕ => c * ((n : ℝ) / (n + 18 / (6 - c)))) atTop (𝓝 (c * 1)) :=
      (tendsto_natCast_div_add_atTop (18 / (6 - c))).const_mul c
    rw [mul_one] at ht
    filter_upwards [ht.eventually (lt_mem_nhds hac)] with n hn
    refine lt_of_lt_of_le hn ?_
    have hl := le_s c hc0 hc6 n
    have hpos : (0 : ℝ) < (n : ℝ) + 18 / (6 - c) := by
      have : 0 < 18 / (6 - c) := by apply div_pos <;> linarith
      linarith [n.cast_nonneg (α := ℝ)]
    calc c * ((n : ℝ) / (n + 18 / (6 - c))) = (n : ℝ) * (c / (n + 18 / (6 - c))) := by
          field_simp
      _ ≤ (n : ℝ) * s n := mul_le_mul_of_nonneg_left hl n.cast_nonneg
  · intro b hb
    refine Eventually.of_forall fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; linarith
    · have := s_le n hn
      have h5 : (0 : ℝ) < n + 5 := by positivity
      calc (n : ℝ) * s n ≤ n * (6 / (n + 5)) := mul_le_mul_of_nonneg_left this n.cast_nonneg
        _ < 6 := by rw [mul_div_assoc', div_lt_iff₀ h5]; nlinarith
        _ < b := hb

end CollatzConjecture.No000IidDepth
