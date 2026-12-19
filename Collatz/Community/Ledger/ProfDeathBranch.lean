import Mathlib.Tactic

/- Part `lean-0d5ec23f1520`: abstract prof-limit death-branch lemmas.

Scalar-pairing abstraction: `law j` and `g k` are the already-paired real
numbers `law_j` and `g_k` (in the application, dot products / entrywise
pairings).  No census data, no substochastic instantiation, no persistence
claim: those identifications are explicit unproved inputs for a consumer.
-/

namespace ProfDeathBranch

open Finset

/-- Diagonal term `t_j(m) = law_j * g_{m-1-j}`. -/
def diag (law g : ℕ → ℝ) (m j : ℕ) : ℝ := law j * g (m - 1 - j)

/-- `prof_m = max (pos diagonal sum, neg diagonal sum)`. -/
def prof (law g : ℕ → ℝ) (m : ℕ) : ℝ :=
  max (∑ j ∈ range m, max (diag law g m j) 0)
      (∑ j ∈ range m, max (-diag law g m j) 0)

/-- `R0_m = ∑_{j<m} |law_j| * |g_{m-1-j}|`. -/
def R0 (law g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, |law j| * |g (m - 1 - j)|

/-- (1) `prof_m ≤ R0_m` for every `m`. -/
theorem prof_le_R0 (law g : ℕ → ℝ) (m : ℕ) : prof law g m ≤ R0 law g m := by
  unfold prof R0 diag
  apply max_le <;> apply sum_le_sum <;> intro j _
  · calc max (law j * g (m - 1 - j)) 0 ≤ |law j * g (m - 1 - j)| :=
          max_le (le_abs_self _) (abs_nonneg _)
      _ = |law j| * |g (m - 1 - j)| := abs_mul _ _
  · calc max (-(law j * g (m - 1 - j))) 0 ≤ |law j * g (m - 1 - j)| :=
          max_le (neg_le_abs _) (abs_nonneg _)
      _ = |law j| * |g (m - 1 - j)| := abs_mul _ _

/-- (2) Exact diagonal error bound.  If `|g_k - ginf| ≤ C * rate^k` for all
`k`, then `R0_m` is at most the `ginf` diagonal plus the explicit error
`C * ∑_{j<m} |law_j| * rate^{m-1-j}`.  No rate/mass hypothesis is hidden. -/
theorem R0_le_ginf_add_error (law g : ℕ → ℝ) (ginf C rate : ℝ) (m : ℕ)
    (hg : ∀ k, |g k - ginf| ≤ C * rate ^ k) :
    R0 law g m ≤ (∑ j ∈ range m, |law j| * |ginf|)
      + C * ∑ j ∈ range m, |law j| * rate ^ (m - 1 - j) := by
  unfold R0
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro j _
  have h1 : |g (m - 1 - j)| ≤ |ginf| + C * rate ^ (m - 1 - j) := by
    calc |g (m - 1 - j)| = |(g (m - 1 - j) - ginf) + ginf| := by ring_nf
      _ ≤ |g (m - 1 - j) - ginf| + |ginf| := abs_add_le _ _
      _ ≤ C * rate ^ (m - 1 - j) + |ginf| := by
          linarith [hg (m - 1 - j)]
      _ = |ginf| + C * rate ^ (m - 1 - j) := by ring
  calc |law j| * |g (m - 1 - j)|
      ≤ |law j| * (|ginf| + C * rate ^ (m - 1 - j)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |law j| * |ginf| + C * (|law j| * rate ^ (m - 1 - j)) := by ring

/-- (2') Split form of the error: head mass `M` over `j < J` is damped by
`rate^{m-J}` (for `0 ≤ rate ≤ 1`), tail mass `T` over `J ≤ j < m` is not.
This is the diagonal-pairing error with both masses stated exactly. -/
theorem error_le_split (law : ℕ → ℝ) (C rate M T : ℝ) (m J : ℕ)
    (hJ : J ≤ m) (hC : 0 ≤ C) (hr0 : 0 ≤ rate) (hr1 : rate ≤ 1)
    (hM : ∑ j ∈ range J, |law j| ≤ M)
    (hT : ∑ j ∈ Ico J m, |law j| ≤ T) :
    C * ∑ j ∈ range m, |law j| * rate ^ (m - 1 - j)
      ≤ C * (rate ^ (m - J) * M + T) := by
  have hsplit : ∑ j ∈ range m, |law j| * rate ^ (m - 1 - j)
      = (∑ j ∈ range J, |law j| * rate ^ (m - 1 - j))
        + ∑ j ∈ Ico J m, |law j| * rate ^ (m - 1 - j) := by
    rw [← Finset.sum_range_add_sum_Ico _ hJ]
  have hhead : ∑ j ∈ range J, |law j| * rate ^ (m - 1 - j)
      ≤ rate ^ (m - J) * M := by
    calc ∑ j ∈ range J, |law j| * rate ^ (m - 1 - j)
        ≤ ∑ j ∈ range J, |law j| * rate ^ (m - J) := by
          apply sum_le_sum
          intro j hj
          rw [mem_range] at hj
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply pow_le_pow_of_le_one hr0 hr1
          omega
      _ = rate ^ (m - J) * ∑ j ∈ range J, |law j| := by
          rw [Finset.mul_sum]; apply sum_congr rfl; intro j _; ring
      _ ≤ rate ^ (m - J) * M :=
          mul_le_mul_of_nonneg_left hM (pow_nonneg hr0 _)
  have htail : ∑ j ∈ Ico J m, |law j| * rate ^ (m - 1 - j) ≤ T := by
    calc ∑ j ∈ Ico J m, |law j| * rate ^ (m - 1 - j)
        ≤ ∑ j ∈ Ico J m, |law j| := by
          apply sum_le_sum
          intro j _
          calc |law j| * rate ^ (m - 1 - j) ≤ |law j| * 1 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_one₀ hr0 hr1) (abs_nonneg _)
            _ = |law j| := mul_one _
      _ ≤ T := hT
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left (add_le_add hhead htail) hC

/-- Geometric decay of mass along the orbit, from a one-step contraction. -/
theorem mass_le_pow (mass : ℕ → ℝ) (lam : ℝ) (J k : ℕ)
    (hstep : ∀ j, mass (j + 1) ≤ lam * mass j)
    (hlam : 0 ≤ lam) (_hmass : 0 ≤ mass J) :
    mass (J + k) ≤ lam ^ k * mass J := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : mass (J + (k + 1)) ≤ lam * mass (J + k) := by
        have := hstep (J + k)
        rwa [show J + k + 1 = J + (k + 1) by ring] at this
      calc mass (J + (k + 1)) ≤ lam * mass (J + k) := h1
        _ ≤ lam * (lam ^ k * mass J) :=
            mul_le_mul_of_nonneg_left ih hlam
        _ = lam ^ (k + 1) * mass J := by ring

/-- (3) Geometric tail sum, finite form uniform in the truncation `K`:
if `mass` contracts by `lam < 1` each step and `|a_j| ≤ A * mass_j`, then
`∑_{k<K} |a_{J+k}| ≤ A * mass_J / (1 - lam)` for every `K`. -/
theorem geom_tail_le (a mass : ℕ → ℝ) (A lam : ℝ) (J K : ℕ)
    (hstep : ∀ j, mass (j + 1) ≤ lam * mass j)
    (ha : ∀ j, |a j| ≤ A * mass j)
    (hA : 0 ≤ A) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hmass : 0 ≤ mass J) :
    ∑ k ∈ range K, |a (J + k)| ≤ A * mass J / (1 - lam) := by
  have hterm : ∀ k, |a (J + k)| ≤ A * mass J * lam ^ k := by
    intro k
    calc |a (J + k)| ≤ A * mass (J + k) := ha _
      _ ≤ A * (lam ^ k * mass J) :=
          mul_le_mul_of_nonneg_left
            (mass_le_pow mass lam J k hstep hlam0 hmass) hA
      _ = A * mass J * lam ^ k := by ring
  calc ∑ k ∈ range K, |a (J + k)|
      ≤ ∑ k ∈ range K, A * mass J * lam ^ k :=
        sum_le_sum fun k _ => hterm k
    _ = A * mass J * ∑ k ∈ range K, lam ^ k := by
        rw [Finset.mul_sum]
    _ ≤ A * mass J * (1 - lam)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hmass)
        have hpow : (0:ℝ) ≤ lam ^ K := pow_nonneg hlam0 K
        have hpos : (0:ℝ) < 1 - lam := by linarith
        rw [← one_div, le_div_iff₀ hpos]
        calc (∑ k ∈ range K, lam ^ k) * (1 - lam)
            = 1 - lam ^ K := geom_sum_mul_neg lam K
          _ ≤ 1 := by linarith
    _ = A * mass J / (1 - lam) := by ring

end ProfDeathBranch
