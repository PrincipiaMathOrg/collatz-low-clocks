import Mathlib
import Collatz.Community.Ledger.VarlenSlope

/- Variable-length lookahead block, lifting stage (lean-f60de97913eb
stage 3, source n-b6d4159c15). Word existence per odd residue class
mod 2^26 is an explicit hypothesis (extraction remains paper +
finite check); this file proves the abstract consequences: lifting
to every odd m, the affine bound |m'| <= |m|/16 + C/256 from
VarlenSlope.slope_le_sixteenth, and iterated contraction. Nothing
about actual block words is proved here. -/

namespace VarlenLift

theorem affine_abs_le {A S : ℕ} (hS8 : 8 <= S) (hS25 : S <= 25)
    (h : 4 * A + 1 <= S) {m c C : ℝ} (hc : |c| <= C) :
    |(3 : ℝ) ^ A * m + c| / (2 : ℝ) ^ S <= |m| / 16 + C / 256 := by
  have hC0 : 0 <= C := le_trans (abs_nonneg c) hc
  have hden : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have h256 : (256 : ℝ) <= (2 : ℝ) ^ S := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ <= (2 : ℝ) ^ S := pow_le_pow_right₀ (by norm_num) hS8
  have hslope := VarlenSlope.slope_le_sixteenth hS8 hS25 h
  have hnum : |(3 : ℝ) ^ A * m + c| <= (3 : ℝ) ^ A * |m| + C := by
    calc |(3 : ℝ) ^ A * m + c| <= |(3 : ℝ) ^ A * m| + |c| := abs_add_le _ _
      _ = (3 : ℝ) ^ A * |m| + |c| := by
          rw [abs_mul, abs_pow]
          norm_num
      _ <= (3 : ℝ) ^ A * |m| + C := by linarith [hc]
  have h1 : |(3 : ℝ) ^ A * m + c| / (2 : ℝ) ^ S
      <= ((3 : ℝ) ^ A * |m| + C) / (2 : ℝ) ^ S :=
    by gcongr
  have h2 : ((3 : ℝ) ^ A * |m| + C) / (2 : ℝ) ^ S
      = ((3 : ℝ) ^ A / (2 : ℝ) ^ S) * |m| + C / (2 : ℝ) ^ S := by ring
  have h3 : ((3 : ℝ) ^ A / (2 : ℝ) ^ S) * |m| <= (1 / 16) * |m| :=
    mul_le_mul_of_nonneg_right hslope (abs_nonneg m)
  have h4 : C / (2 : ℝ) ^ S <= C / 256 := by
    have hrec : (1 : ℝ) / (2 : ℝ) ^ S <= 1 / 256 :=
      one_div_le_one_div_of_le (by norm_num) h256
    calc C / (2 : ℝ) ^ S = C * (1 / (2 : ℝ) ^ S) := by ring
      _ <= C * (1 / 256) := mul_le_mul_of_nonneg_left hrec hC0
      _ = C / 256 := by ring
  rw [h2] at h1
  linarith [h1, h3, h4]

theorem iter_contraction {x : ℕ -> ℝ} {D : ℝ} (hD : 0 <= D)
    (hstep : ∀ n, x (n + 1) <= x n / 16 + D) :
    ∀ n, x n <= x 0 / (16 : ℝ) ^ n + (16 / 15) * D := by
  intro n
  induction n with
  | zero => simp; linarith [hD]
  | succ n ih =>
    have heq : x 0 / (16 : ℝ) ^ (n + 1) = (x 0 / (16 : ℝ) ^ n) / 16 := by
      rw [pow_succ, div_div]
    rw [heq]
    have h := hstep n
    linarith [h, ih]

theorem odd_mod_pow {m : ℕ} (hm : Odd m) : Odd (m % 2 ^ 26) := by
  have hdvd : (2 : ℕ) ∣ 2 ^ 26 := dvd_pow_self 2 (by norm_num)
  have hmod : m % 2 ^ 26 % 2 = m % 2 := Nat.mod_mod_of_dvd m hdvd
  rw [Nat.odd_iff] at hm ⊢
  omega

theorem lift_of_residue_words {block : ℕ -> ℝ} {C : ℝ}
    (hword : ∀ r : ℕ, Odd r -> r < 2 ^ 26 ->
      ∃ S A : ℕ, ∃ c : ℝ, 8 <= S ∧ S <= 25 ∧ 4 * A + 1 <= S ∧ |c| <= C ∧
        ∀ m : ℕ, m % 2 ^ 26 = r ->
          block m = ((3 : ℝ) ^ A * (m : ℝ) + c) / (2 : ℝ) ^ S)
    {m : ℕ} (hm : Odd m) :
    ∃ S A : ℕ, ∃ c : ℝ, 8 <= S ∧ S <= 25 ∧ 4 * A + 1 <= S ∧ |c| <= C ∧
      block m = ((3 : ℝ) ^ A * (m : ℝ) + c) / (2 : ℝ) ^ S ∧
      |block m| <= (m : ℝ) / 16 + C / 256 := by
  obtain ⟨S, A, c, hS8, hS25, h4, hc, hblock⟩ :=
    hword (m % 2 ^ 26) (odd_mod_pow hm)
      (Nat.mod_lt m (by positivity : 0 < 2 ^ 26))
  refine ⟨S, A, c, hS8, hS25, h4, hc, hblock m rfl, ?_⟩
  rw [hblock m rfl, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)]
  have h := affine_abs_le hS8 hS25 h4 (m := (m : ℝ)) hc
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) <= (m : ℝ))] at h

end VarlenLift
