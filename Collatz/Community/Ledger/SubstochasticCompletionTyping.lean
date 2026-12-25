import Mathlib

/-!
# Substochastic completion typing: renormalisation vs self-loop

Abstract completion algebra (no census constants). For a substochastic
matrix `P` there are two standard stochastic completions: renormalise each
row (`renorm`) or put the leaked mass on the diagonal (`selfLoop`).
They agree on rows already summing to `1`, both are stochastic, and the
expectations of a fixed `f` under the two completions differ by at most
`osc f = b - a` whenever `a ≤ f ≤ b`. In particular the difference cannot
grow without bound in the number of steps for fixed `P, f, μ`. The bound
`b - a` is sharp: already in one step, a two-state example makes the gap
arbitrarily close to `osc f`, so no smaller uniform transfer constant
exists without extra hypotheses.
-/

namespace SubstochasticCompletion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Row sum of a matrix. -/
def rowSum (P : n → n → ℚ) (i : n) : ℚ := ∑ j, P i j

/-- Self-loop completion: leaked mass `1 - rowSum P i` goes on the diagonal. -/
def selfLoop (P : n → n → ℚ) (i j : n) : ℚ :=
  P i j + if j = i then 1 - rowSum P i else 0

/-- Renormalised completion: scale each nonzero row to sum `1`;
a zero row becomes the delta row at `i`. -/
def renorm (P : n → n → ℚ) (i j : n) : ℚ :=
  if rowSum P i = 0 then (if j = i then 1 else 0) else P i j / rowSum P i

/-- One step of the Markov operator. -/
def act (P : n → n → ℚ) (f : n → ℚ) (i : n) : ℚ := ∑ j, P i j * f j

/-- `m` steps of the Markov operator. -/
def actIter (P : n → n → ℚ) : ℕ → (n → ℚ) → n → ℚ
  | 0, f => f
  | m + 1, f => act P (actIter P m f)

/-- Expectation against a weight vector. -/
def expect (μ : n → ℚ) (f : n → ℚ) : ℚ := ∑ i, μ i * f i

/-- The two completions agree on a row already summing to `1`. -/
theorem selfLoop_eq_renorm_of_rowSum_eq_one {P : n → n → ℚ} {i : n}
    (h : rowSum P i = 1) (j : n) : selfLoop P i j = renorm P i j := by
  simp [selfLoop, renorm, h]

theorem rowSum_selfLoop (P : n → n → ℚ) (i : n) :
    rowSum (selfLoop P) i = 1 := by
  simp [rowSum, selfLoop, Finset.sum_add_distrib]

theorem rowSum_renorm (P : n → n → ℚ) (i : n) :
    rowSum (renorm P) i = 1 := by
  show ∑ j, renorm P i j = 1
  by_cases h : rowSum P i = 0
  · simp only [renorm, h, if_true]
    simp
  · simp only [renorm, h, if_false]
    rw [← Finset.sum_div]
    exact div_self h

theorem selfLoop_nonneg {P : n → n → ℚ} (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, rowSum P i ≤ 1) (i j : n) : 0 ≤ selfLoop P i j := by
  unfold selfLoop
  split_ifs with hji
  · have := hrow i
    have := hP i j
    linarith
  · simpa using hP i j

theorem renorm_nonneg {P : n → n → ℚ} (hP : ∀ i j, 0 ≤ P i j) (i j : n) :
    0 ≤ renorm P i j := by
  unfold renorm
  by_cases h : rowSum P i = 0
  · simp [h]
    split_ifs <;> norm_num
  · rw [if_neg h]
    apply div_nonneg (hP i j)
    have hsum : 0 ≤ rowSum P i :=
      Finset.sum_nonneg fun j _ => hP i j
    linarith

/-- A stochastic row maps `[a, b]`-valued functions into `[a, b]`. -/
theorem act_mem {Q : n → n → ℚ} {f : n → ℚ} {a b : ℚ}
    (hQ : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, rowSum Q i = 1)
    (hf : ∀ j, a ≤ f j ∧ f j ≤ b) (i : n) :
    a ≤ act Q f i ∧ act Q f i ≤ b := by
  constructor
  · have h1 : ∑ j, Q i j * a ≤ ∑ j, Q i j * f j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hf j).1 (hQ i j)
    have h2 : ∑ j, Q i j * a = a := by
      rw [← Finset.sum_mul]
      simp [rowSum] at hrow
      rw [hrow i, one_mul]
    unfold act
    linarith
  · have h1 : ∑ j, Q i j * f j ≤ ∑ j, Q i j * b :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hf j).2 (hQ i j)
    have h2 : ∑ j, Q i j * b = b := by
      rw [← Finset.sum_mul]
      simp [rowSum] at hrow
      rw [hrow i, one_mul]
    unfold act
    linarith

theorem actIter_mem {Q : n → n → ℚ} {f : n → ℚ} {a b : ℚ}
    (hQ : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, rowSum Q i = 1)
    (hf : ∀ j, a ≤ f j ∧ f j ≤ b) (m : ℕ) (i : n) :
    a ≤ actIter Q m f i ∧ actIter Q m f i ≤ b := by
  induction m generalizing i with
  | zero => exact hf i
  | succ m ih =>
      exact act_mem hQ hrow (fun j => ih j) i

theorem expect_mem {μ f : n → ℚ} {a b : ℚ}
    (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hf : ∀ j, a ≤ f j ∧ f j ≤ b) :
    a ≤ expect μ f ∧ expect μ f ≤ b := by
  constructor
  · have h1 : ∑ i, μ i * a ≤ ∑ i, μ i * f i :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hf i).1 (hμ i)
    have h2 : ∑ i, μ i * a = a := by
      rw [← Finset.sum_mul, hsum, one_mul]
    unfold expect
    linarith
  · have h1 : ∑ i, μ i * f i ≤ ∑ i, μ i * b :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hf i).2 (hμ i)
    have h2 : ∑ i, μ i * b = b := by
      rw [← Finset.sum_mul, hsum, one_mul]
    unfold expect
    linarith

/-- Transfer bound: for fixed substochastic `P`, probability weights `μ`
and `a ≤ f ≤ b`, the self-loop and renormalised expectations after any
number of steps differ by at most `b - a`. Hence no fixed example has a
gap growing without bound in `m`. -/
theorem transfer_bound {P : n → n → ℚ} {μ f : n → ℚ} {a b : ℚ}
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, rowSum P i ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (hsum : ∑ i, μ i = 1)
    (hf : ∀ j, a ≤ f j ∧ f j ≤ b) (m : ℕ) :
    |expect μ (actIter (selfLoop P) m f)
      - expect μ (actIter (renorm P) m f)| ≤ b - a := by
  have hS := expect_mem hμ hsum
    (fun i => actIter_mem (selfLoop_nonneg hP hrow)
      (rowSum_selfLoop P) hf m i)
  have hR := expect_mem hμ hsum
    (fun i => actIter_mem (renorm_nonneg hP)
      (rowSum_renorm P) hf m i)
  rw [abs_le]
  constructor <;> linarith

/-- Two-state family: from state `0`, mass `p` moves to state `1` and the
rest leaks; state `1` is absorbing. -/
def twoState (p : ℚ) : Fin 2 → Fin 2 → ℚ :=
  fun i j => if i = 0 ∧ j = 1 then p else if i = 1 ∧ j = 1 then 1 else 0

/-- The test function `-1` at state `0`, `0` at state `1`; `osc f = 1`. -/
def twoStateF : Fin 2 → ℚ := fun j => if j = 0 then -1 else 0

theorem twoState_nonneg {p : ℚ} (hp : 0 ≤ p) (i j : Fin 2) :
    0 ≤ twoState p i j := by
  unfold twoState
  split_ifs <;> linarith

theorem twoState_rowSum_le {p : ℚ} (hp : p ≤ 1) (i : Fin 2) :
    rowSum (twoState p) i ≤ 1 := by
  fin_cases i <;>
    simp [rowSum, twoState, Fin.sum_univ_two] <;> linarith

/-- One self-loop step keeps leaked mass at the negative state. -/
theorem selfLoop_twoState_one {p : ℚ} :
    actIter (selfLoop (twoState p)) 1 twoStateF 0 = -(1 - p) := by
  simp [actIter, act, selfLoop, rowSum, twoState, twoStateF,
    Fin.sum_univ_two]

/-- One renormalised step moves all mass to the neutral state. -/
theorem renorm_twoState_one {p : ℚ} (hp : p ≠ 0) :
    actIter (renorm (twoState p)) 1 twoStateF 0 = 0 := by
  simp [actIter, act, renorm, rowSum, twoState, twoStateF,
    Fin.sum_univ_two, hp]

/-- Sharpness: no uniform transfer constant below `osc f` works. For every
`ε > 0` there is a substochastic two-state `P` whose one-step self-loop
expectation (starting at state `0`) is below the renormalised one by more
than `1 - ε = osc f - ε`. -/
theorem no_uniform_small_transfer (ε : ℚ) (hε : 0 < ε) :
    ∃ p : ℚ, 0 < p ∧ p ≤ 1 ∧
      actIter (renorm (twoState p)) 1 twoStateF 0
        - actIter (selfLoop (twoState p)) 1 twoStateF 0 > 1 - ε := by
  refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (by linarith),
    le_trans (min_le_left _ _) (by norm_num), ?_⟩
  rw [renorm_twoState_one (ne_of_gt (lt_min (by norm_num) (by linarith))),
    selfLoop_twoState_one]
  have hple : min (1 / 2 : ℚ) (ε / 2) ≤ ε / 2 := min_le_right _ _
  linarith

end SubstochasticCompletion
