import Mathlib
import Collatz.Community.Ledger.TaoWalkCases
import Collatz.Community.Ledger.TaoWalkLaw

/-! # Exit-time anti-concentration for the paired walk (input to Tao, Lemma 7.10)

The walk is monotone, so it crosses a level exactly once; the crossing step has
probability `≤ 8/√(2t+2)` (from the exact NB law in `TaoWalkLaw` and `E b = 4`). -/

namespace CollatzConjecture.TaoWalk
open Real CollatzConjecture.TaoLocal

/-- The weightless walk program. -/
local notation "Q1" => Qrec (fun _ _ _ => (1:ℝ))

lemma Q1_succ (g : ℤ → ℤ → ℝ) (t : ℕ) (x y : ℤ) :
    Q1 g (t + 1) x y = Ex (fun b : ℕ => Q1 g t (x + 1) (y + b)) := by
  simp only [Qrec, one_mul]

/-- Locality: the walk only moves up, so the program only sees the payoff above the start. -/
lemma Q1_local {g g' : ℤ → ℤ → ℝ} {y0 : ℤ} (h : ∀ x u, y0 ≤ u → g x u = g' x u) :
    ∀ (t : ℕ) (x y : ℤ), y0 ≤ y → Q1 g t x y = Q1 g' t x y := by
  intro t
  induction t with
  | zero => intro x y hy; exact h x y hy
  | succ t ih =>
    intro x y hy
    rw [Q1_succ, Q1_succ]
    congr 1; funext b; exact ih _ _ (by omega)

lemma Ex_finsum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (C : ι → ℝ)
    (hf : ∀ i b, |f i b| ≤ C i) : Ex (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, Ex (f i) := by
  unfold Ex
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun i _ => summable_mul (hf i))

lemma lawQ_succ' (t : ℕ) (x y : ℤ) :
    lawQ (t + 1) x y = Ex (fun b : ℕ => lawQ t (x + 1) (y + b)) := lawQ_succ t x y

lemma lawQ_bounds (t : ℕ) (x y : ℤ) : 0 ≤ lawQ t x y ∧ lawQ t x y ≤ 1 :=
  Qrec_bounds (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl)
    (fun _ _ => by split_ifs <;> norm_num) (fun _ _ => by split_ifs <;> norm_num) t x y

/-- Finite combinations of point payoffs. -/
lemma Q1_points {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → ℤ) :
    ∀ (t : ℕ) (x y : ℤ), Q1 (fun _ u => ∑ i ∈ s, c i * (if u = v i then 1 else 0)) t x y =
      ∑ i ∈ s, c i * lawQ t x (y - v i) := by
  intro t
  induction t with
  | zero =>
    intro x y
    simp only [Qrec, lawQ]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; split_ifs <;> first | rfl | omega
  | succ t ih =>
    intro x y
    rw [Q1_succ]
    simp_rw [ih]
    rw [Ex_finsum s (fun i b => c i * lawQ t (x + 1) (y + b - v i)) (fun i => |c i|)
      (fun i b => by
        rw [abs_mul]
        have := lawQ_bounds t (x + 1) (y + b - v i)
        have : |lawQ t (x + 1) (y + b - v i)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        nlinarith [abs_nonneg (c i)])]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Ex
    rw [lawQ_succ', Ex]
    simp_rw [mul_left_comm (pas _) (c i)]
    rw [tsum_mul_left]
    congr 2; funext b; congr 2; ring

lemma sum_tail_le (N : ℕ) : ∑ d ∈ Finset.range N, ((d : ℝ) + 1) * (1 / 2) ^ d ≤ 4 := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (r := 1 / 2) (by norm_num)
  have e : (fun n : ℕ => ((n + 1).choose 1 : ℝ) * (1 / 2) ^ n) =
      fun n : ℕ => ((n : ℝ) + 1) * (1 / 2) ^ n := by
    funext n; simp
  rw [e, show (1 / (1 - 1 / 2 : ℝ) ^ (1 + 1)) = 4 by norm_num] at h
  exact sum_le_hasSum _ (fun n _ => by positivity) h

/-- **Exit-time anti-concentration** (the local input to Tao's Lemma 7.10, with constant 8).
Started at height `y`, the paired walk crosses level `L` at exactly step `t + 2`, i.e.
`y + S_{t+1} ≤ L < y + S_{t+2}`, with probability at most `8 / √(2t + 2)`. -/
theorem exit_time_le (L : ℤ) (t : ℕ) (x y : ℤ) :
    Q1 (fun _ u => if u ≤ L then Ex (fun b : ℕ => if L < u + b then (1:ℝ) else 0) else 0)
      (t + 1) x y ≤ 8 / sqrt (2 * t + 2) := by
  classical
  set N := (L - y).toNat + 1
  have hloc := Q1_local (y0 := y)
    (g := fun _ u => if u ≤ L then Ex (fun b : ℕ => if L < u + b then (1:ℝ) else 0) else 0)
    (g' := fun _ u => ∑ d ∈ Finset.range N,
      ((d : ℝ) + 1) * (1 / 2) ^ d * (if u = L - d then 1 else 0)) (fun x u hu => by
      by_cases hL : u ≤ L
      · rw [if_pos hL]
        have hd : (L - u).toNat < N := by omega
        rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hd) (fun d _ hne => by
          rw [if_neg (by omega), mul_zero])]
        rw [if_pos (by omega), mul_one]
        have := Ex_tail (L - u).toNat
        rw [← this]; congr 1; funext b
        congr 1; apply propext; omega
      · rw [if_neg hL]
        symm; refine Finset.sum_eq_zero fun d _ => ?_
        rw [if_neg (by omega), mul_zero]) (t + 1) x y le_rfl
  rw [hloc, Q1_points]
  have hb : ∀ d ∈ Finset.range N, ((d : ℝ) + 1) * (1 / 2) ^ d * lawQ (t + 1) x (y - (L - d)) ≤
      ((d : ℝ) + 1) * (1 / 2) ^ d * (2 / sqrt (2 * t + 2)) :=
    fun d _ => mul_le_mul_of_nonneg_left (lawQ_le t x _) (by positivity)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul, show (8:ℝ) / sqrt (2 * t + 2) = 4 * (2 / sqrt (2 * t + 2)) by ring]
  exact mul_le_mul_of_nonneg_right (sum_tail_le N) (by positivity)

end CollatzConjecture.TaoWalk
