import Mathlib
import Collatz.Community.Ledger.TaoPaths

/-! # Chernoff tails for the Pascal walk, in path space

`ρ(z) = E z^b = z²/(2-z)²` (`0 < z < 2`). With `S(h) = h.sum` the total vertical displacement:
* `P(S_k ≥ a) ≤ z^{-a} ρ(z)^k` for `1 ≤ z < 2` (`tail_up`),
* `P(S_k ≤ a) ≤ z^{-a} ρ(z)^k` for `0 < z ≤ 1` (`tail_down`).
E.g. `z = 3/2`: `P(S_k ≥ a) ≤ (2/3)^a 9^k`; `z = 1/2`: `P(S_k ≤ a) ≤ 2^a 9^{-k}`. -/

namespace CollatzConjecture.TaoWalk
open Real Classical

lemma chernoff_step' {z : ℝ} (hz0 : 0 < z) (hz1 : z < 2) (y : ℤ) (k : ℕ) :
    Ex (fun b : ℕ => min 1 (z ^ (y + b) * (z ^ 2 / (2 - z) ^ 2) ^ k)) ≤
      min 1 (z ^ y * (z ^ 2 / (2 - z) ^ 2) ^ (k + 1)) := by
  have hρ : 0 ≤ z ^ 2 / (2 - z) ^ 2 := by positivity
  have hb : ∀ b : ℕ, |min 1 (z ^ (y + b) * (z ^ 2 / (2 - z) ^ 2) ^ k)| ≤ 1 := fun b => by
    rw [abs_of_nonneg (le_min zero_le_one (by positivity))]; exact min_le_left _ _
  apply le_min
  · exact Ex_le_const (fun b => min_le_left _ _) (fun b => by linarith [hb b])
  · calc _ ≤ Ex (fun b : ℕ => z ^ y * (z ^ 2 / (2 - z) ^ 2) ^ k * z ^ b) := by
          unfold Ex
          refine Summable.tsum_le_tsum (fun b => mul_le_mul_of_nonneg_left ?_ (pas_nonneg b))
            (summable_mul hb) ?_
          · refine (min_le_right _ _).trans (le_of_eq ?_)
            rw [zpow_add₀ hz0.ne', zpow_natCast]
            ring
          · exact ((hasSum_pas_mgf hz0.le hz1).summable.mul_left
              (z ^ y * (z ^ 2 / (2 - z) ^ 2) ^ k)).congr (fun b => by ring)
      _ = _ := by
          unfold Ex
          rw [show (fun b : ℕ => pas b * (z ^ y * (z ^ 2 / (2 - z) ^ 2) ^ k * z ^ b)) =
            fun b => z ^ y * (z ^ 2 / (2 - z) ^ 2) ^ k * (pas b * z ^ b) by
              funext b; ring, tsum_mul_left, (hasSum_pas_mgf hz0.le hz1).tsum_eq]
          ring

/-- Generic Chernoff supersolution in path space. -/
lemma PE_chernoff {z : ℝ} (hz0 : 0 < z) (hz1 : z < 2) {F : List ℕ → ℝ} (a : ℤ)
    (hF : ∀ h, |F h| ≤ 1) (hFz : ∀ h, F h ≤ min 1 (z ^ ((h.sum : ℕ) - a : ℤ))) :
    ∀ k h, PE k F h ≤ min 1 (z ^ ((h.sum : ℕ) - a : ℤ) * (z ^ 2 / (2 - z) ^ 2) ^ k) := by
  intro k
  induction k with
  | zero => intro h; rw [PE_zero, pow_zero, mul_one]; exact hFz h
  | succ k ih =>
    intro h
    rw [PE_succ]
    have hb : ∀ b : ℕ, |min 1 (z ^ (((b :: h).sum : ℕ) - a : ℤ) * (z ^ 2 / (2 - z) ^ 2) ^ k)| ≤ 1 :=
      fun b => by
        rw [abs_of_nonneg (le_min zero_le_one (by positivity))]; exact min_le_left _ _
    calc _ ≤ Ex (fun b : ℕ => min 1 (z ^ (((b :: h).sum : ℕ) - a : ℤ) * (z ^ 2 / (2 - z) ^ 2) ^ k)) :=
          Ex_mono (C := 1) (fun b => ih (b :: h)) (fun b => PE_abs_le hF _) hb
      _ = Ex (fun b : ℕ => min 1 (z ^ ((((h.sum : ℕ) - a : ℤ)) + b) * (z ^ 2 / (2 - z) ^ 2) ^ k)) := by
          congr 1; funext b; congr 3; simp only [List.sum_cons]; push_cast; ring
      _ ≤ _ := chernoff_step' hz0 hz1 _ k

theorem tail_up {z : ℝ} (hz : 1 ≤ z) (hz1 : z < 2) (a : ℤ) (k : ℕ) :
    PE k (fun h => if a ≤ (h.sum : ℤ) then 1 else 0) [] ≤
      z ^ (-a) * (z ^ 2 / (2 - z) ^ 2) ^ k := by
  have := PE_chernoff (by linarith) hz1 a (F := fun h => if a ≤ (h.sum : ℤ) then 1 else 0)
    (fun h => by split_ifs <;> simp) (fun h => by
      split_ifs with h1
      · exact le_min le_rfl (one_le_zpow₀ hz (by omega))
      · exact le_min zero_le_one (by positivity)) k []
  simpa using this.trans (min_le_right _ _)

theorem tail_down {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 1) (a : ℤ) (k : ℕ) :
    PE k (fun h => if (h.sum : ℤ) ≤ a then 1 else 0) [] ≤
      z ^ (-a) * (z ^ 2 / (2 - z) ^ 2) ^ k := by
  have := PE_chernoff hz0 (by linarith) a (F := fun h => if (h.sum : ℤ) ≤ a then 1 else 0)
    (fun h => by split_ifs <;> simp) (fun h => by
      split_ifs with h1
      · exact le_min le_rfl (one_le_zpow_of_nonpos₀ hz0 hz (by omega))
      · exact le_min zero_le_one (by positivity)) k []
  simpa using this.trans (min_le_right _ _)

end CollatzConjecture.TaoWalk
