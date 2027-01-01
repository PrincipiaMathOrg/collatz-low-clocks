import Collatz.Community.Ledger.OrientAdjPowerTransfer
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Octave fate balance (fprime-hart §2, Lemma 1 and Corollary 2)

* `R k = #{n ∈ [2^k, 2^(k+1)) : n reaches 1}`;
* `B k = orientCount reachesOneBool formX form3x2 true false (2^k)`
  (`n` reaches 1, `3n+2` does not: Hart's forward count `V_k`);
* `A k = orientCount reachesOneBool formX form3x2 false true (2^k)` (the reverse).

**Lemma 1** (`octave_identity`): `R (k+1) + B k = 2 R k + A k`, i.e.
`R_{k+1} = 2 R_k + A_k − B_k`, because octave `k+1` is `{2n, 2n+1 : n ∈ oct k}`,
`2n` reaches 1 iff `n` does, and `2n+1 ↦ 6n+4 ↦ 3n+2`.

**Corollary 2**: with `ρ k = R k / 2^k ∈ [0,1]`, `(A k − B k)/2^k = 2(ρ (k+1) − ρ k)`.
For every antitone `w ≥ 0`, Abel summation gives
`|∑_{k<N} w k (A k − B k)/2^k| ≤ 2 w 0` (`abs_weighted_partial_le`), so
`∑ w k A k / 2^k < ∞ ↔ ∑ w k B k / 2^k < ∞` (`summable_A_iff_summable_B`).
If moreover `w → 0`, the series `∑ w k (A k − B k)/2^k` converges (Dirichlet test,
`summable_weighted_diff`).
-/

namespace CollatzConjecture.OctaveFateBalance

open Finset Filter
open CollatzConjecture.AffineCriterion
open CollatzConjecture.AffineCriterion.OrientAdjPower

/-- Number of `n` in octave `k` that reach 1. -/
noncomputable def R (k : ℕ) : ℕ :=
  ((Ico (2^k) (2 * 2^k)).filter (fun n => reachesOneBool n = true)).card

/-- `n` reaches 1, `3n+2` does not (Hart's forward count). -/
noncomputable def B (k : ℕ) : ℕ := orientCount reachesOneBool formX form3x2 true false (2^k)

/-- `n` does not reach 1, `3n+2` does (reverse orientation). -/
noncomputable def A (k : ℕ) : ℕ := orientCount reachesOneBool formX form3x2 false true (2^k)

lemma formX_evalNat (n : ℕ) : formX.evalNat n = n := by
  show (((1:ℕ):ℤ) * (n:ℤ) + 0).toNat = n
  omega

lemma form3x2_evalNat (n : ℕ) : form3x2.evalNat n = 3 * n + 2 := by
  show (((3:ℕ):ℤ) * (n:ℤ) + 2).toNat = 3 * n + 2
  omega

lemma reachesOneBool_eq_true_iff' (n : ℕ) : reachesOneBool n = true ↔ ReachesOne n := by
  delta reachesOneBool
  simp only [decide_eq_true_eq]

lemma step_even (n : ℕ) : collatzStep (2 * n) = n := by
  show (if Even (2 * n) then 2 * n / 2 else 3 * (2 * n) + 1) = n
  split_ifs with h
  · omega
  · exact absurd ⟨n, by ring⟩ h

lemma step_odd (n : ℕ) : collatzStep (2 * n + 1) = 6 * n + 4 := by
  show (if Even (2 * n + 1) then (2 * n + 1) / 2 else 3 * (2 * n + 1) + 1) = 6 * n + 4
  split_ifs with h
  · exact absurd h (by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩)
  · omega

theorem reachesOne_two_mul (n : ℕ) : ReachesOne (2 * n) ↔ ReachesOne n := by
  have h := reachesOne_iff_iterate 1 (2 * n)
  rw [Function.iterate_one, step_even] at h
  exact h.symm

theorem reachesOne_two_mul_add_one (n : ℕ) : ReachesOne (2 * n + 1) ↔ ReachesOne (3 * n + 2) := by
  have h := reachesOne_iff_iterate 2 (2 * n + 1)
  rw [show (2:ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, step_odd,
    show 6 * n + 4 = 2 * (3 * n + 2) by ring, step_even] at h
  exact h.symm

/-- Splitting `[2X, 2X+2j)` into even and odd members. -/
lemma sum_Ico_double (f : ℕ → ℕ) (X j : ℕ) :
    ∑ m ∈ Ico (2 * X) (2 * X + 2 * j), f m = ∑ n ∈ Ico X (X + j), (f (2 * n) + f (2 * n + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * X + 2 * (j + 1) = (2 * X + 2 * j + 1) + 1 by ring,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih,
      show X + (j + 1) = X + j + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    rw [show 2 * (X + j) = 2 * X + 2 * j by ring]
    ring

/-- Indicator of a boolean condition. -/
private lemma card_eq_sum (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ n ∈ s, (if p n then 1 else 0) := Finset.card_filter p s

/-- **Lemma 1 (exact octave identity).** `R_{k+1} + B_k = 2 R_k + A_k`. -/
theorem octave_identity (k : ℕ) : R (k + 1) + B k = 2 * R k + A k := by
  classical
  have hR1 : R (k + 1) = ∑ n ∈ Ico (2^k) (2 * 2^k),
      ((if reachesOneBool (2 * n) = true then 1 else 0) +
        (if reachesOneBool (2 * n + 1) = true then 1 else 0)) := by
    have e : R (k + 1) = ∑ m ∈ Ico (2 * 2^k) (2 * 2^k + 2 * 2^k),
        (if reachesOneBool m = true then 1 else 0) := by
      rw [← card_eq_sum]
      show ((Ico (2^(k+1)) (2 * 2^(k+1))).filter _).card = _
      rw [pow_succ, show 2 * (2^k * 2) = 2 * 2^k + 2 * 2^k by ring, mul_comm (2^k) 2]
    rw [e, sum_Ico_double (fun m => if reachesOneBool m = true then 1 else 0),
      show 2^k + 2^k = 2 * 2^k by ring]
  have hR : R k = ∑ n ∈ Ico (2^k) (2 * 2^k), (if reachesOneBool n = true then 1 else 0) :=
    card_eq_sum _ _
  have hB : B k = ∑ n ∈ Ico (2^k) (2 * 2^k),
      (if reachesOneBool (formX.evalNat n) = true ∧ reachesOneBool (form3x2.evalNat n) = false
        then 1 else 0) := by delta B orientCount; exact card_eq_sum _ _
  have hA : A k = ∑ n ∈ Ico (2^k) (2 * 2^k),
      (if reachesOneBool (formX.evalNat n) = false ∧ reachesOneBool (form3x2.evalNat n) = true
        then 1 else 0) := by delta A orientCount; exact card_eq_sum _ _
  rw [hR1, hR, hB, hA, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [formX_evalNat, form3x2_evalNat]
  have h2 : reachesOneBool (2 * n) = reachesOneBool n := by
    cases h : reachesOneBool n <;> cases h' : reachesOneBool (2 * n) <;> try rfl
    · exact absurd ((reachesOneBool_eq_true_iff' _).mpr
        ((reachesOne_two_mul n).mp ((reachesOneBool_eq_true_iff' _).mp h'))) (by simp [h])
    · exact absurd ((reachesOneBool_eq_true_iff' _).mpr
        ((reachesOne_two_mul n).mpr ((reachesOneBool_eq_true_iff' _).mp h))) (by simp [h'])
  have h3 : reachesOneBool (2 * n + 1) = reachesOneBool (3 * n + 2) := by
    cases h : reachesOneBool (3 * n + 2) <;> cases h' : reachesOneBool (2 * n + 1) <;> try rfl
    · exact absurd ((reachesOneBool_eq_true_iff' _).mpr
        ((reachesOne_two_mul_add_one n).mp ((reachesOneBool_eq_true_iff' _).mp h'))) (by simp [h])
    · exact absurd ((reachesOneBool_eq_true_iff' _).mpr
        ((reachesOne_two_mul_add_one n).mpr ((reachesOneBool_eq_true_iff' _).mp h))) (by simp [h'])
  rw [h2, h3]
  cases reachesOneBool n <;> cases reachesOneBool (3 * n + 2) <;> simp

/-- Integer form: `R_{k+1} = 2 R_k + A_k − B_k`. -/
theorem octave_identity_int (k : ℕ) :
    (R (k + 1) : ℤ) = 2 * R k + A k - B k := by
  have := octave_identity k
  omega

lemma R_le (k : ℕ) : R k ≤ 2^k := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Ico]
  omega

/-- The reach-one share of octave `k`. -/
noncomputable def ρ (k : ℕ) : ℝ := (R k : ℝ) / 2^k

lemma ρ_nonneg (k : ℕ) : 0 ≤ ρ k := by
  unfold ρ; positivity

lemma ρ_le_one (k : ℕ) : ρ k ≤ 1 := by
  unfold ρ
  rw [div_le_one (by positivity)]
  exact_mod_cast R_le k

/-- **Telescoping.** `(A_k − B_k)/2^k = 2 (ρ_{k+1} − ρ_k)`. -/
theorem diff_eq (k : ℕ) :
    ((A k : ℝ) - B k) / 2^k = 2 * (ρ (k + 1) - ρ k) := by
  have h : (R (k + 1) : ℝ) + B k = 2 * R k + A k := by exact_mod_cast octave_identity k
  unfold ρ
  rw [pow_succ]
  field_simp
  linarith

/-- **Abel summation bound.** For antitone `w ≥ 0` and `x k ∈ [0,1]`,
`|∑_{k<N} w k (x (k+1) − x k)| ≤ w 0`. -/
theorem abs_abel_le (w x : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k)
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1) (N : ℕ) :
    |∑ k ∈ range N, w k * (x (k + 1) - x k)| ≤ w 0 := by
  -- Q N := S N − w N x N + w 0 x 0 satisfies 0 ≤ Q N ≤ w 0 − w N.
  have key : ∀ N, 0 ≤ (∑ k ∈ range N, w k * (x (k + 1) - x k)) - w N * x N + w 0 * x 0 ∧
      (∑ k ∈ range N, w k * (x (k + 1) - x k)) - w N * x N + w 0 * x 0 ≤ w 0 - w N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hd : 0 ≤ w N - w (N + 1) := sub_nonneg.mpr (hw (Nat.le_succ N))
      have e : (∑ k ∈ range N, w k * (x (k + 1) - x k)) + w N * (x (N + 1) - x N)
          - w (N + 1) * x (N + 1) + w 0 * x 0 =
          ((∑ k ∈ range N, w k * (x (k + 1) - x k)) - w N * x N + w 0 * x 0) +
            (w N - w (N + 1)) * x (N + 1) := by ring
      rw [e]
      have p1 : 0 ≤ (w N - w (N + 1)) * x (N + 1) := mul_nonneg hd (hx0 _)
      have p2 : (w N - w (N + 1)) * x (N + 1) ≤ w N - w (N + 1) :=
        mul_le_of_le_one_right hd (hx1 _)
      constructor <;> linarith [ih.1, ih.2]
  obtain ⟨k1, k2⟩ := key N
  have a1 : w N * x N ≤ w N := mul_le_of_le_one_right (hw0 N) (hx1 N)
  have a2 : 0 ≤ w N * x N := mul_nonneg (hw0 N) (hx0 N)
  have a3 : w 0 * x 0 ≤ w 0 := mul_le_of_le_one_right (hw0 0) (hx1 0)
  have a4 : 0 ≤ w 0 * x 0 := mul_nonneg (hw0 0) (hx0 0)
  rw [abs_le]
  constructor <;> linarith

/-- **Corollary 2 (bounded partial sums).** For antitone `w ≥ 0`,
`|∑_{k<N} w k (A k − B k)/2^k| ≤ 2 w 0`. -/
theorem abs_weighted_partial_le (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k) (N : ℕ) :
    |∑ k ∈ range N, w k * (((A k : ℝ) - B k) / 2^k)| ≤ 2 * w 0 := by
  have e : ∑ k ∈ range N, w k * (((A k : ℝ) - B k) / 2^k) =
      2 * ∑ k ∈ range N, w k * (ρ (k + 1) - ρ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diff_eq]; ring
  rw [e, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_abel_le w ρ hw hw0 ρ_nonneg ρ_le_one N) (by norm_num)

/-- **Corollary 2 (orientation-free weighted criterion).** For antitone `w ≥ 0`,
`∑ w k A k / 2^k < ∞ ↔ ∑ w k B k / 2^k < ∞`. -/
theorem summable_A_iff_summable_B (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k) :
    Summable (fun k => w k * (A k : ℝ) / 2^k) ↔ Summable (fun k => w k * (B k : ℝ) / 2^k) := by
  have hb := abs_weighted_partial_le w hw hw0
  have split : ∀ N, ∑ k ∈ range N, w k * (A k : ℝ) / 2^k =
      ∑ k ∈ range N, w k * (B k : ℝ) / 2^k +
        ∑ k ∈ range N, w k * (((A k : ℝ) - B k) / 2^k) := by
    intro N
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have nA : ∀ k, 0 ≤ w k * (A k : ℝ) / 2^k := fun k => by have := hw0 k; positivity
  have nB : ∀ k, 0 ≤ w k * (B k : ℝ) / 2^k := fun k => by have := hw0 k; positivity
  constructor
  · intro hA
    refine summable_of_sum_range_le nB (c := (∑' k, w k * (A k : ℝ) / 2^k) + 2 * w 0) fun N => ?_
    have h1 := hA.sum_le_tsum (range N) (fun k _ => nA k)
    have h2 := (abs_le.mp (hb N)).1
    linarith [split N]
  · intro hB
    refine summable_of_sum_range_le nA (c := (∑' k, w k * (B k : ℝ) / 2^k) + 2 * w 0) fun N => ?_
    have h1 := hB.sum_le_tsum (range N) (fun k _ => nB k)
    have h2 := (abs_le.mp (hb N)).2
    linarith [split N]

/-- The same equivalence for the sum `S_k = A_k + B_k`: either orientation is summable
iff the sum is. -/
theorem summable_B_iff_summable_S (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k) :
    Summable (fun k => w k * (B k : ℝ) / 2^k) ↔
      Summable (fun k => w k * ((A k : ℝ) + B k) / 2^k) := by
  constructor
  · intro hB
    have hA := (summable_A_iff_summable_B w hw hw0).mpr hB
    refine (hA.add hB).congr fun k => ?_
    ring
  · intro hS
    have nB : ∀ k, 0 ≤ w k * (B k : ℝ) / 2^k := fun k => by have := hw0 k; positivity
    refine Summable.of_nonneg_of_le nB (fun k => ?_) hS
    have := hw0 k
    have : 0 ≤ w k * (A k : ℝ) / 2^k := by positivity
    rw [mul_add, add_div]
    linarith

/-- **Dirichlet form.** If moreover `w → 0`, the signed series `∑ w k (A k − B k)/2^k`
converges. -/
theorem summable_weighted_diff (w : ℕ → ℝ) (hw : Antitone w)
    (hlim : Tendsto w atTop (nhds 0)) :
    ∃ L : ℝ, Tendsto (fun N => ∑ k ∈ range N, w k * (((A k : ℝ) - B k) / 2^k)) atTop (nhds L) := by
  have hz : ∀ N, ‖∑ k ∈ range N, (((A k : ℝ) - B k) / 2^k)‖ ≤ 2 := by
    intro N
    have := abs_weighted_partial_le (fun _ => (1:ℝ)) (fun _ _ _ => le_rfl) (fun _ => zero_le_one) N
    simpa using this
  have hc := hw.cauchySeq_series_mul_of_tendsto_zero_of_bounded hlim hz
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L, by simpa [smul_eq_mul] using hL⟩

end CollatzConjecture.OctaveFateBalance

#print axioms CollatzConjecture.OctaveFateBalance.octave_identity
#print axioms CollatzConjecture.OctaveFateBalance.octave_identity_int
#print axioms CollatzConjecture.OctaveFateBalance.diff_eq
#print axioms CollatzConjecture.OctaveFateBalance.abs_abel_le
#print axioms CollatzConjecture.OctaveFateBalance.abs_weighted_partial_le
#print axioms CollatzConjecture.OctaveFateBalance.summable_A_iff_summable_B
#print axioms CollatzConjecture.OctaveFateBalance.summable_B_iff_summable_S
#print axioms CollatzConjecture.OctaveFateBalance.summable_weighted_diff
