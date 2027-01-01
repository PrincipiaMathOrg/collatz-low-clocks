import Mathlib
import Collatz.Community.Ledger.TaoLocalLimit
open Real

/-! # Gaussian tails for the negative binomial law of the paired walk

`NB(k, 1/2)` has mode `k`; its point masses decay like `exp(-i²/(4k))` on both sides
(explicit constants). Input to the Gaussian local estimate behind Tao's (7.48)/Lemma 7.10. -/

namespace CollatzConjecture.TaoLocal

lemma nb_succ_real (k f : ℕ) : 2 * (f + 1) * nb k (f + 1) = (f + k + 1) * nb k f := by
  unfold nb
  have h := Nat.choose_mul_succ_eq (f + k) k
  rw [show f + k + 1 - k = f + 1 by omega] at h
  have h' : ((f + k).choose k : ℝ) * (f + k + 1) = ((f + k + 1).choose k : ℝ) * (f + 1) := by
    exact_mod_cast h
  rw [show f + 1 + k = f + k + 1 by ring, show f + k + 1 + 1 = (f + k + 1) + 1 by ring, pow_succ]
  linear_combination (-(1 / 2 : ℝ) ^ (f + k + 1)) * h'

/-- **Gaussian decay above the mode.** `P(k+i) ≤ P(k) exp(-i(i+1)/(4(k+i)))`. -/
theorem nb_gauss_up (k : ℕ) : ∀ i : ℕ,
    nb k (k + i) ≤ nb k k * exp (-((i : ℝ) * (i + 1)) / (4 * (k + i + 1))) := by
  -- prove the stronger statement with a frozen denominator `D ≥ k + i + 1`
  suffices h : ∀ (D : ℝ) (i : ℕ), (k : ℝ) + i + 1 ≤ D →
      nb k (k + i) ≤ nb k k * exp (-((i : ℝ) * (i + 1)) / (4 * D)) by
    intro i; exact h _ i le_rfl
  intro D i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hD
    have hD0 : 0 < D := by have : (0:ℝ) ≤ k + i := by positivity
                           push_cast at hD; linarith
    have ih' := ih (by push_cast at hD; linarith)
    have h := nb_succ_real k (k + i)
    push_cast at h hD ⊢
    have hpos : (0:ℝ) < 2 * (k + i + 1) := by positivity
    -- ratio ≤ exp(-(i+1)/(2D))
    have hr : nb k (k + i + 1) = (1 - (i + 1) / (2 * (k + i + 1))) * nb k (k + i) := by
      field_simp; linarith
    have hr2 : 1 - ((i : ℝ) + 1) / (2 * (k + i + 1)) ≤ exp (-((i + 1) / (2 * D))) := by
      have e1 : ((i : ℝ) + 1) / (2 * D) ≤ (i + 1) / (2 * (k + i + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hpos (by linarith)
      have := add_one_le_exp (-((i + 1 : ℝ) / (2 * D)))
      linarith
    have hr0 : 0 ≤ 1 - ((i : ℝ) + 1) / (2 * (k + i + 1)) := by
      rw [sub_nonneg, div_le_one hpos]; have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
    rw [show k + (i + 1) = k + i + 1 by ring, hr]
    calc (1 - ((i : ℝ) + 1) / (2 * (k + i + 1))) * nb k (k + i)
        ≤ exp (-((i + 1) / (2 * D))) * (nb k k * exp (-((i : ℝ) * (i + 1)) / (4 * D))) :=
          mul_le_mul hr2 ih' (nb_nonneg _ _) (exp_pos _).le
      _ = nb k k * exp (-(((i : ℝ) + 1) * (i + 1 + 1)) / (4 * D)) := by
          rw [mul_left_comm, ← exp_add]; congr 2; field_simp; ring

/-- **Gaussian decay below the mode.** `P(k-i) ≤ P(k) exp(-i(i-1)/(4k))`. -/
theorem nb_gauss_down (k : ℕ) : ∀ i : ℕ, i ≤ k →
    nb k (k - i) ≤ nb k k * exp (-((i : ℝ) * (i - 1)) / (4 * k)) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    -- f := k - (i+1), f + 1 = k - i
    have h := nb_succ_real k (k - (i + 1))
    rw [show k - (i + 1) + 1 = k - i by omega] at h
    have hcast : ((k - (i + 1) : ℕ) : ℝ) = k - i - 1 := by
      rw [Nat.cast_sub hi]; push_cast; ring
    have hcast' : ((k - i : ℕ) : ℝ) = k - i := by rw [Nat.cast_sub (by omega)]
    rw [hcast] at h
    have hden : (0:ℝ) < 2 * k - i - 1 + 1 := by
      have : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
      linarith
    -- nb(k-i-1) = 2(k-i)/(2k-i) * nb(k-i)
    have hr : nb k (k - (i + 1)) = (1 - i / (2 * k - i)) * nb k (k - i) := by
      have h2 : (2 * k - i : ℝ) ≠ 0 := by linarith
      field_simp
      push_cast at h
      linarith
    have hr0 : 0 ≤ 1 - (i : ℝ) / (2 * k - i) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      have : (i:ℝ) + 1 ≤ k := by exact_mod_cast hi
      linarith
    have hr2 : 1 - (i : ℝ) / (2 * k - i) ≤ exp (-(i / (2 * k))) := by
      have e1 : (i : ℝ) / (2 * k) ≤ i / (2 * k - i) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by
          have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith)
      have := add_one_le_exp (-((i : ℝ) / (2 * k)))
      linarith
    rw [hr]
    calc (1 - (i : ℝ) / (2 * k - i)) * nb k (k - i)
        ≤ exp (-(i / (2 * k))) * (nb k k * exp (-((i : ℝ) * (i - 1)) / (4 * k))) :=
          mul_le_mul hr2 ih' (nb_nonneg _ _) (exp_pos _).le
      _ = nb k k * exp (-(((i + 1 : ℕ) : ℝ) * ((i + 1 : ℕ) - 1)) / (4 * k)) := by
          rw [mul_left_comm, ← exp_add]; congr 2; push_cast; field_simp; ring

/-- **Local Gaussian bound, above the mode**: `P(k+i) ≤ 2/√(k+1) · exp(-i(i+1)/(4(k+i+1)))`. -/
theorem nb_local_up (k i : ℕ) :
    nb k (k + i) ≤ 2 / sqrt (k + 1) * exp (-((i : ℝ) * (i + 1)) / (4 * (k + i + 1))) :=
  (nb_gauss_up k i).trans (mul_le_mul_of_nonneg_right (nb_le k k) (exp_pos _).le)

/-- **Local Gaussian bound, below the mode**: `P(k-i) ≤ 2/√(k+1) · exp(-i(i-1)/(4k))`. -/
theorem nb_local_down (k i : ℕ) (hi : i ≤ k) :
    nb k (k - i) ≤ 2 / sqrt (k + 1) * exp (-((i : ℝ) * (i - 1)) / (4 * k)) :=
  (nb_gauss_down k i hi).trans (mul_le_mul_of_nonneg_right (nb_le k k) (exp_pos _).le)

end CollatzConjecture.TaoLocal
