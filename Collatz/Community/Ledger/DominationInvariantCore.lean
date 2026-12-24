import Mathlib

namespace DominationInvariant

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- One step of a finite-state kernel acting on row vectors:
`(apply K v) j = ∑ i, v i * K i j`, i.e. `v ᵥ* K`. -/
def apply (K : ι → ι → ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun j => ∑ i, v i * K i j

/-- `m`-fold kernel iteration, `v ᵥ* K^m`. -/
def iter (K : ι → ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, v => v
  | m + 1, v => apply K (iter K m v)

/-- Pushforward of a row vector along a cell map `π : ι → κ`. -/
def push (π : ι → κ) (v : ι → ℝ) : κ → ℝ :=
  fun c => ∑ i ∈ Finset.univ.filter (fun i => π i = c), v i

/-- (1a) Domination is preserved by every iterate of a nonnegative
kernel: `p * μ ≤ ν` pointwise implies `p * (μ ᵥ* K^m) ≤ ν ᵥ* K^m`
pointwise for all `m`. -/
theorem iter_domination {K : ι → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {p : ℝ} {μ ν : ι → ℝ} (h : ∀ i, p * μ i ≤ ν i) :
    ∀ m j, p * iter K m μ j ≤ iter K m ν j := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih =>
    intro j
    show p * (∑ i, iter K m μ i * K i j) ≤ ∑ i, iter K m ν i * K i j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h1 : p * (iter K m μ i * K i j) = (p * iter K m μ i) * K i j := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (ih i) (hK i j)

/-- (1b) Domination is also preserved after pushforward along any
cell map `π`, at every iterate. -/
theorem push_iter_domination {K : ι → ι → ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {p : ℝ} {μ ν : ι → ℝ} (h : ∀ i, p * μ i ≤ ν i) (π : ι → κ) :
    ∀ m c, p * push π (iter K m μ) c ≤ push π (iter K m ν) c := by
  intro m c
  show p * (∑ i ∈ Finset.univ.filter (fun i => π i = c), iter K m μ i)
      ≤ ∑ i ∈ Finset.univ.filter (fun i => π i = c), iter K m ν i
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => iter_domination hK h m i

/-- (2) TV defect bound: for probability vectors `μ, ν` with
`p * μ ≤ ν` pointwise, `∑ i, max (μ i - ν i) 0 ≤ 1 - p`. -/
theorem tv_defect_bound {p : ℝ} {μ ν : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ i, 0 ≤ ν i)
    (hμ1 : ∑ i, μ i = 1) (hν1 : ∑ i, ν i = 1)
    (h : ∀ i, p * μ i ≤ ν i) :
    ∑ i, max (μ i - ν i) 0 ≤ 1 - p := by
  have hp1 : p ≤ 1 := by
    have hsum : ∑ i, p * μ i ≤ ∑ i, ν i :=
      Finset.sum_le_sum fun i _ => h i
    rw [← Finset.mul_sum, hμ1, hν1, mul_one] at hsum
    exact hsum
  have hterm : ∀ i, max (μ i - ν i) 0 ≤ (1 - p) * μ i := by
    intro i
    apply max_le
    · have := h i; linarith
    · exact mul_nonneg (by linarith) (hμ i)
  calc ∑ i, max (μ i - ν i) 0 ≤ ∑ i, (1 - p) * μ i :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = 1 - p := by rw [← Finset.mul_sum, hμ1, mul_one]

/-- (3) CVaR bound: for a probability vector `μ`, `0 ≤ p`, and
`p * μ ≤ ν` pointwise, every `f` and threshold `t` satisfy
`p * ∑ i, μ i * f i ≤ p * t + ∑ i, ν i * max (f i - t) 0`.
(Probability normalization of `μ` is needed: without it the bound
fails for very negative `t`.) -/
theorem cvar_bound {p : ℝ} (hp : 0 ≤ p) {μ ν : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (h : ∀ i, p * μ i ≤ ν i) (f : ι → ℝ) (t : ℝ) :
    p * (∑ i, μ i * f i) ≤ p * t + ∑ i, ν i * max (f i - t) 0 := by
  have hterm : ∀ i, p * (μ i * f i)
      ≤ p * (μ i * t) + ν i * max (f i - t) 0 := by
    intro i
    have hmax : 0 ≤ max (f i - t) 0 := le_max_right _ _
    have hf : f i ≤ t + max (f i - t) 0 := by
      have := le_max_left (f i - t) 0; linarith
    have h1 : p * (μ i * f i) ≤ p * (μ i * (t + max (f i - t) 0)) := by
      apply mul_le_mul_of_nonneg_left _ hp
      exact mul_le_mul_of_nonneg_left hf (hμ i)
    have h2 : p * (μ i * max (f i - t) 0) ≤ ν i * max (f i - t) 0 := by
      have heq : p * (μ i * max (f i - t) 0)
          = (p * μ i) * max (f i - t) 0 := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (h i) hmax
    linarith [h1, h2]
  calc p * (∑ i, μ i * f i) = ∑ i, p * (μ i * f i) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ i, (p * (μ i * t) + ν i * max (f i - t) 0) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = p * t + ∑ i, ν i * max (f i - t) 0 := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_mul, hμ1, one_mul]

end DominationInvariant
