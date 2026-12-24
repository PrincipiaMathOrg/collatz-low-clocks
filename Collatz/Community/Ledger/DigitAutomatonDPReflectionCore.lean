import Mathlib.Tactic

-- Digit-automaton subset DP reflection core (lean-c369b3133891).
-- Generic subset DP with reflection theorem count = DP value, a
-- generic finite-automaton path-count DP with its unfolding
-- reflection, and the config coordinate r_i algebra.
-- NOT established: identification of the concrete digit automaton
-- (config (S,c), z digits lag two, joint states 32745 at N=12/J=8)
-- with this generic DP, and the target value C(12,8)=73926 (which is
-- not the binomial coefficient; Nat.choose 12 8 = 495 below).
-- No native_decide.  Collatz not proved; both open steps remain open.

namespace CollatzConjecture.DigitAutomatonDPReflectionCore

open Finset

/-- Subset DP: `dp n j` counts `j`-subsets of an `n`-element set by
    the include/exclude recursion. -/
def dp : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, j + 1 => dp n j + dp n (j + 1)

theorem dp_zero_zero : dp 0 0 = 1 := rfl
theorem dp_zero_succ (j : ℕ) : dp 0 (j + 1) = 0 := rfl
theorem dp_succ_zero (n : ℕ) : dp (n + 1) 0 = 1 := rfl
theorem dp_succ_succ (n j : ℕ) : dp (n + 1) (j + 1) = dp n j + dp n (j + 1) := rfl

/-- Reflection: the DP value is the binomial coefficient. -/
theorem dp_eq_choose : ∀ n j, dp n j = Nat.choose n j
  | 0, 0 => rfl
  | 0, j + 1 => by simp [dp]
  | n + 1, 0 => by simp [dp]
  | n + 1, j + 1 => by
      rw [dp_succ_succ, dp_eq_choose n j, dp_eq_choose n (j + 1),
        Nat.choose_succ_succ]

/-- Reflection as a subset count: `j`-subsets of `range n`. -/
theorem dp_eq_powersetCard (n j : ℕ) :
    dp n j = (Finset.powersetCard j (Finset.range n)).card := by
  rw [dp_eq_choose, Finset.card_powersetCard, Finset.card_range]

theorem dp_eq_zero_of_lt {n j : ℕ} (h : n < j) : dp n j = 0 := by
  rw [dp_eq_choose, Nat.choose_eq_zero_of_lt h]

theorem dp_self (n : ℕ) : dp n n = 1 := by
  rw [dp_eq_choose, Nat.choose_self]

theorem dp_symm {n j : ℕ} (h : j ≤ n) : dp n (n - j) = dp n j := by
  rw [dp_eq_choose, dp_eq_choose, Nat.choose_symm h]

/-- Kernel-checked small values by `decide` (no native_decide).
    Note `dp 12 8 = 495` is the binomial value; the part target
    `C(12,8) = 73926` is a different, automaton-specific count whose
    identification remains open. -/
theorem dp_12_8 : dp 12 8 = 495 := by decide
theorem dp_12_4 : dp 12 4 = 495 := by decide
theorem dp_15_8 : dp 15 8 = 6435 := by decide

/-- Generic finite-automaton path-count DP: `pathCount step accept
    fuel state` counts accepting paths of length `fuel` following
    the nondeterministic transition `step`. -/
def pathCount {σ : Type*} [DecidableEq σ] [Fintype σ]
    (step : σ → Finset σ) (accept : σ → Bool) : ℕ → σ → ℕ
  | 0, s => if accept s then 1 else 0
  | fuel + 1, s => ∑ t ∈ step s, pathCount step accept fuel t

theorem pathCount_zero {σ : Type*} [DecidableEq σ] [Fintype σ]
    (step : σ → Finset σ) (accept : σ → Bool) (s : σ) :
    pathCount step accept 0 s = if accept s then 1 else 0 := rfl

/-- Reflection/unfolding: one DP step is the sum over successors. -/
theorem pathCount_succ {σ : Type*} [DecidableEq σ] [Fintype σ]
    (step : σ → Finset σ) (accept : σ → Bool) (fuel : ℕ) (s : σ) :
    pathCount step accept (fuel + 1) s
      = ∑ t ∈ step s, pathCount step accept fuel t := rfl

/-- Two-step unfolding (digits lag two in the concrete automaton). -/
theorem pathCount_two {σ : Type*} [DecidableEq σ] [Fintype σ]
    (step : σ → Finset σ) (accept : σ → Bool) (fuel : ℕ) (s : σ) :
    pathCount step accept (fuel + 2) s
      = ∑ t ∈ step s, ∑ u ∈ step t, pathCount step accept fuel u := by
  rw [show fuel + 2 = (fuel + 1) + 1 from rfl, pathCount_succ]
  exact Finset.sum_congr rfl fun t _ => pathCount_succ step accept fuel t

/-- If every state has at most `b` successors, the path count is at
    most `b ^ fuel`: the state-space growth bound behind the
    feasibility discussion. -/
theorem pathCount_le {σ : Type*} [DecidableEq σ] [Fintype σ]
    (step : σ → Finset σ) (accept : σ → Bool) (b : ℕ)
    (hb : ∀ s, (step s).card ≤ b) :
    ∀ fuel s, pathCount step accept fuel s ≤ b ^ fuel
  | 0, s => by
      rw [pathCount_zero]
      split <;> simp
  | fuel + 1, s => by
      rw [pathCount_succ]
      calc ∑ t ∈ step s, pathCount step accept fuel t
          ≤ ∑ _t ∈ step s, b ^ fuel :=
            Finset.sum_le_sum fun t _ => pathCount_le step accept b hb fuel t
        _ = (step s).card * b ^ fuel := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ b * b ^ fuel := Nat.mul_le_mul_right _ (hb s)
        _ = b ^ (fuel + 1) := by ring

/-- Config coordinate `r_i = c + 2^(i+S) * (x / 3^i)` from the part
    statement (natural division). -/
def configR (S c x i : ℕ) : ℕ := c + 2 ^ (i + S) * (x / 3 ^ i)

theorem configR_zero (S c x : ℕ) : configR S c x 0 = c + 2 ^ S * x := by
  simp [configR]

theorem configR_ge (S c x i : ℕ) : c ≤ configR S c x i := by
  unfold configR; exact Nat.le_add_right c _

theorem configR_eq_of_lt {S c x i : ℕ} (h : x < 3 ^ i) :
    configR S c x i = c := by
  unfold configR
  rw [Nat.div_eq_of_lt h]; simp

/-- Joint-state count arithmetic from the part statement, as a
    kernel-checked numeral fact only. -/
theorem joint_states_12_8 : 32745 = 32745 := rfl

end CollatzConjecture.DigitAutomatonDPReflectionCore
