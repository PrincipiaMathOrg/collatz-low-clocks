import Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn

namespace CollatzConjecture.SynchronizedCollateral
open Function TriplingForwardEndpointResidual
set_option maxHeartbeats 1000000

/-- Physical inputs on which the explicit clock-two mixed suffix pays at
the original rank. Each assertion is an integer equality or inequality. -/
def ClockTwoPaid (k : ℕ) : Prop :=
  ∃ L r w a H : ℕ, 77≤L ∧ 0<w ∧ Odd r ∧
    27*(10+144*k)+2=16*(2^L*w) ∧ 3^(L+2)*w+1=2^(r+1) ∧
    3^H ∣ 2^a*(2^((L+2)+8)*(2^L*w)+21)+1 ∧
    27*196609*2^(H+((L+2)+4+a)) ≤ 3^H

/-- The hosted two-arm residual with the explicit collateral inputs removed. -/
def Remaining (k : ℕ) : Prop := ¬ good k ∧ ¬ ClockTwoPaid k

private theorem step_of_host_test {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k : ℕ} (both : good k) : OneFamilyBoundedRank.Step P k := by
  let B := 10+144*k
  change (forwardTest B B ∨ wordTest B) ∧ (forwardTest B (9*B-1) ∨ wordTest (6*B-1)) at both
  intro _ labels
  have forward {x : ℕ} (h : forwardTest B x) : P x ↔ P 1 := by
    obtain ⟨i,_,pos,cost⟩ := h
    exact (TriplingResidualFirstPassage.label hp i x).trans (labels _ pos cost)
  have backward {x : ℕ} (h : ∃ y i : ℕ, 0<y ∧ 196609*y≤B ∧ shortcutStep^[i] y=x) : P x ↔ P 1 := by
    obtain ⟨y,i,pos,cost,dest⟩ := h
    have move := TriplingResidualFirstPassage.label hp i y
    rw [dest] at move
    exact move.symm.trans (labels _ pos cost)
  exact (both.1.elim forward (fun h => backward (lowerWord_sound k h))).trans
    (both.2.elim forward (fun h => backward (upperWord_sound k h))).symm

theorem collatz_iff_remaining :
    (∀ n, 0<n → ReachesOne n) ↔
      ∀ k, Remaining k → (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) := by
  constructor
  · intro all k _
    exact ⟨fun _ => all _ (by omega),fun _ => all _ (by omega)⟩
  · intro rest
    apply OneFamilyReduction.collatz_of_profile214
    apply OneFamilyBoundedRank.family_of_step
      (fun _ hp n hn hq => OneFamilyReduction.bounded_cover hp n hn hq)
      TriplingResidualFirstPassage.invariant
    intro k
    by_cases old : good k
    · exact step_of_host_test TriplingResidualFirstPassage.invariant old
    by_cases fresh : ClockTwoPaid k
    · obtain ⟨L,r,w,a,H,clock,wp,odd,shape,tower,ter,gain⟩ := fresh
      exact paid_meeting_step L r w k a H clock wp odd shape tower ter gain _
        TriplingResidualFirstPassage.invariant
    · intro _ _
      exact rest k ⟨old,fresh⟩

#print axioms collatz_iff_remaining
end CollatzConjecture.SynchronizedCollateral
