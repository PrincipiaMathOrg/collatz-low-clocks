import Collatz.Community.Ledger.OriginalDirectMeetingShares
import Collatz.Community.Ledger.OriginalMeetingClockDichotomy
import Collatz.Community.Ledger.SparseRow6138Transplant

/-!
# Positive relative shares at every exact physical meeting clock from 39

The lower and upper original arms meet at the same clock J. Every pair of
independent clocks whose maximum is smaller than J is ruled out. For each
J≥39, the finite and eventual counts below use the literal sparse set S on
both sides and keep the dependence on J explicit.
-/

namespace CollatzConjecture.OriginalMeetingClockShares

open Function
open OriginalSourceShareTransfer (sites funded)
open OriginalDirectMeetingShares (ChartFamily chart_relative_share)
open SparseRow6138Meeting (FirstMeeting)

/-- J is the least possible maximum of two independent meeting clocks, and
both physical arms meet at J itself. -/
def Optimal (J b : ℕ) : Prop :=
  shortcutStep^[J] b=shortcutStep^[J] (9*b-1) ∧
    ∀ i j, max i j < J → shortcutStep^[i] b≠shortcutStep^[j] (9*b-1)

private theorem double_bound (J b : ℕ) : shortcutStep^[J] b+1 ≤ 2^J*(b+1) := by
  induction J generalizing b with
  | zero => simp
  | succ J ih =>
    have step : shortcutStep b+1 ≤ 2*(b+1) := by
      rw [shortcutStep];split <;> omega
    calc
      shortcutStep^[J+1] b+1 ≤ 2^J*(shortcutStep b+1) := ih _
      _ ≤ 2^J*(2*(b+1)) := Nat.mul_le_mul_left _ step
      _ = 2^(J+1)*(b+1) := by rw [pow_succ,Nat.mul_assoc]

/-- Target height that forces the parent above the asynchronous exclusion
threshold for all shorter pairs of clocks. -/
def targetFloor (J : ℕ) := 2^J*(2*3^J+1)+1

theorem optimal_of_large_target {J b t : ℕ} (meet : FirstMeeting b J (t-1))
    (large : targetFloor J ≤ t) : Optimal J b := by
  have cut : 2^J*(2*3^J+1)<t := large
  have tp : 0<t := Nat.zero_lt_of_lt cut
  have growth := double_bound J b
  rw [meet.lower,Nat.sub_add_cancel tp] at growth
  have big : 2*3^J<b := by
    have gap := Nat.lt_of_mul_lt_mul_left (cut.trans_le growth)
    omega
  refine ⟨meet.lower.trans meet.upper.symm,?_⟩
  intro i j short
  have low := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<3) short.le)
  exact OriginalMeetingClockDichotomy.no_early (low.trans_lt big) (meet.earlier _ short)
    (le_max_left i j) (le_max_right i j)

/-- The row 6138 transplant supplies independently optimal original pairs
for the complete live input of a single ternary chart at every grade g≥21. -/
theorem optimal_chart {g : ℕ} (deep : 21≤g) :
    ChartFamily (Optimal (g+18)) (g+18) (SparseRow6138Transplant.modulus g)
      (SparseRow6138Transplant.residue g) (targetFloor (g+18)) := by
  intro n h t ch large live
  obtain ⟨b,bp,sp,cap,meet⟩ := SparseRow6138Transplant.transfer deep ch live
  exact ⟨b,bp,sp,optimal_of_large_target meet large,cap,meet.lower⟩

/-- Every clock J≥39 has positive lower relative share among actual sparse
parents. The first conclusion keeps the finite cutoff and additive term. -/
theorem exact_clock_share {J : ℕ} (deep : 39≤J) :
    (∀ Y, 51208120046 ≤ Y → (sites Y).card ≤
      18822*max (10*3^(J-10)) (20*targetFloor J) +
        (188220*3^(J-10))*(funded (Optimal J) Y).card) ∧
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, (sites Y).card ≤
      (376440*3^(J-10))*(funded (Optimal J) Y).card := by
  let g:=J-18
  have grade : 21≤g := by dsimp only [g];omega
  have length : g+18=J := by dsimp only [g];omega
  have Q : SparseRow6138Transplant.modulus g=3^(J-10) := by
    rw [SparseRow6138Transplant.modulus,show g+8=J-10 by omega]
  have pos : 0<SparseRow6138Transplant.modulus g := by rw [Q];positivity
  have cop : (SparseRow6138Transplant.modulus g).Coprime 2 := by
    rw [Q];exact (by decide : Nat.Coprime 3 2).pow_left _
  simpa only [length,Q] using chart_relative_share pos cop (optimal_chart grade)

#print axioms optimal_of_large_target
#print axioms optimal_chart
#print axioms exact_clock_share

end CollatzConjecture.OriginalMeetingClockShares
