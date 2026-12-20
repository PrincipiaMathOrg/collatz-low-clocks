import Collatz.Community.Ledger.OriginalMeetingClockDichotomy

/-! # A smaller incoming source must overshoot the original upper arm

For every B equal to one modulo three, an ordinary trajectory from a
positive c below B to 9B−1 attains at least 32B−6. The branch through
4B−1 cannot be entered by a cheaper source, since every inverse step from
a multiple of three is a doubling. The remaining inverse branches have
an explicit first exit beyond the stated height.
-/
namespace CollatzConjecture.OriginalUpperArmExcursion

open Function
local notation "T" => shortcutStep

private def belowExit (B x : ℕ) : Prop :=
  (B≤x ∧ 3∣x) ∨ x=9*B-1 ∨ x=6*B-1 ∨ x=18*B-2 ∨
    x=12*B-2 ∨ x=24*B-4 ∨ x=16*B-3

private theorem previous {B x : ℕ} (phase : B%3=1) (cap : x<32*B-6)
    (after : belowExit B (T x)) : belowExit B x := by
  have step : x=2*T x ∨ 3*x+1=2*T x := by
    unfold shortcutStep
    split
    · rename_i even
      rw [Nat.even_iff] at even
      left;omega
    · rename_i odd
      rw [Nat.even_iff] at odd
      right;omega
  unfold belowExit at after ⊢
  rcases after with h|h|h|h|h|h|h <;> rcases step with even|odd <;> omega

private theorem trapped {B c t : ℕ} (phase : B%3=1)
    (cap : ∀ i≤t, T^[i] c<32*B-6) (last : belowExit B (T^[t] c)) : belowExit B c := by
  induction t with
  | zero => exact last
  | succ t ih =>
    rw [iterate_succ_apply'] at last
    exact ih (fun i small => cap i (by omega))
      (previous phase (cap t (by omega)) last)

theorem upper {B c t : ℕ} (phase : B%3=1) (small : c<B) (hit : T^[t] c=9*B-1) :
    ∃ i≤t, 32*B-6≤T^[i] c := by
  by_contra! failure
  have last : belowExit B (T^[t] c) := Or.inr (Or.inl hit)
  have start := trapped phase failure last
  unfold belowExit at start
  omega

theorem triple {B c t : ℕ} (phase : B%3=1) (small : c<B) (hit : T^[t] c=9*B-1) :
    ∃ i≤t, 3*(9*B-1)<T^[i] c := by
  obtain ⟨i,clock,high⟩ := upper phase small hit
  exact ⟨i,clock,by omega⟩

#print axioms upper
end CollatzConjecture.OriginalUpperArmExcursion
