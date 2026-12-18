import Mathlib
import Collatz.Community.Ledger.CumulativeTransfer

/-!
# Finite superblock B-mu bridge (first-hit count)

lean-g, 2026-12-16, lean-005f723841b3.

Abstract form of thinking-f n-0f34b00b64 sec.2.  A hit set `H` with
first hit at least `19` and distinct hits at least `21` apart has
`#{k < J : k in H} <= J / 21 + 1 / 21` (sharper transient than the
generic `J / 21 + 1` of `SuperblockRotation.hit_count_le`, using the
first-hit offset).  Hence `e j <= E` on `H`, `e j <= -sigma` off `H`
implies the finite `B - mu * J` form
`sum_{j<J} 2 * e j <= 2 * (E + sigma) / 21 - 2 * (20 * sigma - E) / 21 * J`
consumed by landed `CumulativeTransfer.superblock_cumulative_transfer_exp_le`.

Correction flagged, not silent: the delegate statement of (b) omitted
any sign hypothesis; it is false without `0 <= E + sigma`
(counterexample `H` empty, `e = -sigma`, `E = -sigma - 1` gives
LHS `-2 * sigma * J` exceeding the stated RHS by `2 * (J + 1) / 21`).
The hypothesis `0 <= E + sigma` is therefore explicit below, matching
`SuperblockRotation.superblock_average_le_of_count`.

Scope: abstract hit set/sequences.  No census slack, persistence,
S cover/StepOnS, Q(B), callbacks, or ChartAsk claim.
-/

namespace CollatzConjecture.FiniteSuperblockBridge

/-- First-hit count bound: hits at least `19`, gaps at least `21`,
so `#{k < J : k in H} <= J / 21 + 1 / 21`. -/
theorem hit_count_le_of_first {H : ℕ → Prop} [DecidablePred H]
    (hfirst : ∀ h, H h → 19 ≤ h)
    (hgap : ∀ a b, H a → H b → a < b → a + 21 ≤ b) :
    ∀ J : ℕ,
      ((Finset.filter H (Finset.range J)).card : ℝ) ≤ J / 21 + 1 / 21 := by
  intro J
  induction J using Nat.strong_induction_on with
  | _ J ih =>
      by_cases hJ : J ≤ 21
      · by_cases hJ19 : J ≤ 19
        · have hempty : Finset.filter H (Finset.range J) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro k hk
            simp only [Finset.mem_range] at hk
            intro hHk
            have := hfirst k hHk
            omega
          rw [hempty]
          simp only [Finset.card_empty, Nat.cast_zero]
          positivity
        · have hcard : (Finset.filter H (Finset.range J)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_range] at ha hb
            by_contra hne
            rcases lt_or_gt_of_ne hne with hab | hab
            · have := hgap a b ha.2 hb.2 hab
              omega
            · have := hgap b a hb.2 ha.2 hab
              omega
          have hcast : ((Finset.filter H (Finset.range J)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard
          have hJR : (20 : ℝ) ≤ J := by exact_mod_cast (by omega : 20 ≤ J)
          linarith
      · have hsplit : Finset.range J =
            Finset.range (J - 21) ∪ Finset.Ico (J - 21) J := by
          have hunion := Finset.Ico_union_Ico_eq_Ico
            (a := 0) (b := J - 21) (c := J) (by omega) (by omega)
          simp only [Finset.range_eq_Ico]
          exact hunion.symm
        have hcard2 : (Finset.filter H (Finset.Ico (J - 21) J)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
          by_contra hne
          rcases lt_or_gt_of_ne hne with hab | hab
          · have := hgap a b ha.2 hb.2 hab
            omega
          · have := hgap b a hb.2 ha.2 hab
            omega
        have hcardle : (Finset.filter H (Finset.range J)).card ≤
            (Finset.filter H (Finset.range (J - 21))).card + 1 := by
          rw [hsplit, Finset.filter_union]
          refine le_trans (Finset.card_union_le _ _) ?_
          omega
        have hih := ih (J - 21) (by omega)
        have hcast : ((Finset.filter H (Finset.range J)).card : ℝ) ≤
            ((Finset.filter H (Finset.range (J - 21))).card : ℝ) + 1 := by
          exact_mod_cast hcardle
        have hJR : ((J - 21 : ℕ) : ℝ) / 21 + 1 / 21 + 1 = J / 21 + 1 / 21 := by
          have hJ21 : 21 ≤ J := by omega
          rw [Nat.cast_sub hJ21]
          push_cast
          ring
        linarith

/-- Finite `B - mu * J` superblock bound with
`B = 2 * (E + sigma) / 21`, `mu = 2 * (20 * sigma - E) / 21`.
Requires `0 <= E + sigma` (see header correction). -/
theorem finite_superblock_B_mu {H : ℕ → Prop} [DecidablePred H]
    {e : ℕ → ℝ} {E sigma : ℝ} (hEsigma : 0 ≤ E + sigma)
    (hfirst : ∀ h, H h → 19 ≤ h)
    (hgap : ∀ a b, H a → H b → a < b → a + 21 ≤ b)
    (hE : ∀ j, H j → e j ≤ E) (hsigma : ∀ j, ¬ H j → e j ≤ -sigma)
    (J : ℕ) :
    (∑ j ∈ Finset.range J, 2 * e j) ≤
      2 * (E + sigma) / 21 - 2 * (20 * sigma - E) / 21 * J := by
  have hcount := hit_count_le_of_first hfirst hgap J
  set c : ℝ := ((Finset.filter H (Finset.range J)).card : ℝ) with hc
  have hsum : (∑ j ∈ Finset.range J, e j) ≤ c * (E + sigma) - sigma * J := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range J) H e
    have h1 : (∑ j ∈ Finset.filter H (Finset.range J), e j) ≤ c * E := by
      refine le_trans (Finset.sum_le_sum fun j hj =>
        hE j (Finset.mem_filter.mp hj).2) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ j ∈ Finset.filter (fun j => ¬ H j) (Finset.range J), e j) ≤
        ((Finset.filter (fun j => ¬ H j) (Finset.range J)).card : ℝ) *
          (-sigma) := by
      refine le_trans (Finset.sum_le_sum fun j hj =>
        hsigma j (Finset.mem_filter.mp hj).2) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : c +
        ((Finset.filter (fun j => ¬ H j) (Finset.range J)).card : ℝ) = J := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range J) H
      rw [Finset.card_range] at h
      rw [hc]
      exact_mod_cast h
    have hle := add_le_add h1 h2
    rw [hsplit] at hle
    have hkey : c * (E + sigma) - sigma * J =
        c * E + ((Finset.filter (fun j => ¬ H j) (Finset.range J)).card : ℝ) *
          (-sigma) := by
      have hσ : (c + ((Finset.filter (fun j => ¬ H j)
            (Finset.range J)).card : ℝ)) * sigma = J * sigma := by rw [hcard]
      linear_combination hσ
    rw [hkey]
    exact hle
  have hcmul : c * (E + sigma) ≤ (J / 21 + 1 / 21) * (E + sigma) :=
    mul_le_mul_of_nonneg_right hcount hEsigma
  have hsum2 : (∑ j ∈ Finset.range J, 2 * e j) =
      2 * (∑ j ∈ Finset.range J, e j) := by
    rw [Finset.mul_sum]
  rw [hsum2]
  linarith [hsum, hcmul]

end CollatzConjecture.FiniteSuperblockBridge
