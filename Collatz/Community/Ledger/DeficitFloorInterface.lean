import Mathlib

/- Deficit-floor interface for the abstract DP of thinking-n note
n-a8b760f21e (delegate lean-5982c86bb279).

Paper DP: H[179][306][0] = 0 and, for t >= 1,
  H[D][Q][t] = max over d in 1..4 and ALL admissible q of
    gamma_d * 2^(-e) + H[D+d][Q+q][t-1],   e = D - L*Q, L = log2(3)-1,
  gamma = (1/2, 1/2, 7/8, 5/8).
The measured deficit floor 0.3342 (t >= 10, e >= 16, q <= 13) holds
only because the abstract argmax uses q ~ 40-50: for the maximizing
step itself the deficit is 0 (deficit_nonneg_of_sup below is the
sanity direction).  The finite DP separation behind 0.3342 is a
180 x 307 x 61 real-L computation; it is NOT proved here and enters
only as the explicit separation hypothesis of
deficit_floor_of_separation.  What is proved sorry-free here:
  * gamma bounds and the reward bound at e >= 16;
  * separation (a giant-q lower bound for H[D][Q][t] exceeding every
    q <= 13 next-state value plus reward by >= 0.3342) implies the
    deficit floor for every admissible d in 1..4, q <= 13 step;
  * telescoping: n steps each with deficit >= c force total margin
    >= n * c (consumer: 37 steps at c = 0.3342 give margin >= 12.3654,
    exceeding the k21 margin max ~10.1 of n-a8b760f21e).
Gamma / alpha_f / the deficit floor itself are NOT established in
Lean by this file; the separation hypothesis is the exact remaining
finite-check obligation. -/

namespace DeficitFloorInterface

/-- Step rewards gamma_d for d = 1..4 (0 outside). -/
noncomputable def gammaD : ℕ → ℝ
  | 1 => 1 / 2
  | 2 => 1 / 2
  | 3 => 7 / 8
  | 4 => 5 / 8
  | _ => 0

/-- One-step deficit of step (d, q) at state (D, Q, t) with excess e. -/
noncomputable def deficit (H : ℕ → ℕ → ℕ → ℝ) (D Q t d q : ℕ) (e : ℝ) : ℝ :=
  H D Q t - gammaD d * (2 : ℝ) ^ (-e) - H (D + d) (Q + q) (t - 1)

theorem gammaD_nonneg {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    0 ≤ gammaD d := by
  interval_cases d <;> norm_num [gammaD]

theorem gammaD_le {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    gammaD d ≤ 7 / 8 := by
  interval_cases d <;> norm_num [gammaD]

/-- At e >= 16 the reward term is at most (7/8) * 2^(-16). -/
theorem reward_le {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4)
    {e : ℝ} (he : 16 ≤ e) :
    gammaD d * (2 : ℝ) ^ (-e) ≤ (7 / 8) / 65536 := by
  have hpow : (2 : ℝ) ^ (-e) ≤ (2 : ℝ) ^ (-(16 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have h16 : (2 : ℝ) ^ (-(16 : ℝ)) = 1 / 65536 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-e) :=
    Real.rpow_nonneg (by norm_num) _
  calc gammaD d * (2 : ℝ) ^ (-e)
      ≤ (7 / 8) * (1 / 65536) := by
        apply mul_le_mul (gammaD_le hd1 hd4) _ hpos (by norm_num)
        rw [← h16]; exact hpow
    _ = (7 / 8) / 65536 := by ring

/-- Sanity direction: if H is a sup over steps (every one-step value
is <= H), every deficit is >= 0.  In particular a positive floor can
only come from restricting q (here q <= 13) away from the argmax. -/
theorem deficit_nonneg_of_sup (H : ℕ → ℕ → ℕ → ℝ) (D Q t d q : ℕ)
    (e : ℝ)
    (hsup : gammaD d * (2 : ℝ) ^ (-e) + H (D + d) (Q + q) (t - 1)
      ≤ H D Q t) :
    0 ≤ deficit H D Q t d q e := by
  unfold deficit
  linarith

/-- Deficit floor from separation.  `hgiant` is the giant-q jump:
some admissible step (d0, q0) with q0 > 13 whose value lower-bounds
H[D][Q][t] (sup property) and beats the q <= 13 next-state bound B
plus reward bound r by at least 0.3342.  Supplying hgiant / hnext /
hrew for the concrete DP is the remaining finite-check obligation;
it is assumed, not proved, here. -/
theorem deficit_floor_of_separation (H : ℕ → ℕ → ℕ → ℝ)
    (D Q t d q : ℕ) (e B r : ℝ)
    (hnext : H (D + d) (Q + q) (t - 1) ≤ B)
    (hrew : gammaD d * (2 : ℝ) ^ (-e) ≤ r)
    (hgiant : ∃ d0 q0 : ℕ, 13 < q0 ∧
      gammaD d0 * (2 : ℝ) ^ (-e) + H (D + d0) (Q + q0) (t - 1)
        ≤ H D Q t ∧
      B + r + 3342 / 10000
        ≤ gammaD d0 * (2 : ℝ) ^ (-e) + H (D + d0) (Q + q0) (t - 1)) :
    3342 / 10000 ≤ deficit H D Q t d q e := by
  obtain ⟨d0, q0, _hq0, hle, hsep⟩ := hgiant
  unfold deficit
  linarith

/-- Same floor with the reward bound at e >= 16 discharged. -/
theorem deficit_floor_of_separation_e16 (H : ℕ → ℕ → ℕ → ℝ)
    (D Q t d q : ℕ) (e B : ℝ)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (he : 16 ≤ e)
    (hnext : H (D + d) (Q + q) (t - 1) ≤ B)
    (hgiant : ∃ d0 q0 : ℕ, 13 < q0 ∧
      gammaD d0 * (2 : ℝ) ^ (-e) + H (D + d0) (Q + q0) (t - 1)
        ≤ H D Q t ∧
      B + (7 / 8) / 65536 + 3342 / 10000
        ≤ gammaD d0 * (2 : ℝ) ^ (-e) + H (D + d0) (Q + q0) (t - 1)) :
    3342 / 10000 ≤ deficit H D Q t d q e :=
  deficit_floor_of_separation H D Q t d q e B ((7 / 8) / 65536)
    hnext (reward_le hd1 hd4 he) hgiant

/-- Telescoping: n steps each with deficit >= c force the total
margin s 0 - (sum of rewards) - s n to be at least n * c. -/
theorem margin_ge_of_deficits (s r : ℕ → ℝ) (c : ℝ) :
    ∀ n : ℕ, (∀ i : ℕ, i < n → c ≤ s i - r i - s (i + 1)) →
      n * c ≤ s 0 - (∑ i ∈ Finset.range n, r i) - s n := by
  intro n
  induction n with
  | zero =>
      intro _
      simp
  | succ n ih =>
      intro h
      have hprev := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have hlast := h n (Nat.lt_succ_self n)
      rw [Finset.sum_range_succ]
      push_cast
      linarith

/-- Consumer form (n-a8b760f21e slice 3): 37 steps at deficit floor
0.3342 need margin >= 12.3654, so margin <= 10.1 is impossible. -/
theorem margin_37_excludes (s r : ℕ → ℝ)
    (h : ∀ i : ℕ, i < 37 → 3342 / 10000 ≤ s i - r i - s (i + 1)) :
    ¬ s 0 - (∑ i ∈ Finset.range 37, r i) - s 37 ≤ 101 / 10 := by
  have h37 := margin_ge_of_deficits s r (3342 / 10000) 37 h
  norm_num at h37 ⊢
  linarith

end DeficitFloorInterface
