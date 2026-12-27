import Collatz.Community.Ledger.SeparatePilotLifts
import Collatz.Community.Ledger.NegativeCentreClockSquares
namespace CollatzConjecture.SeparatePilotEarlyClocks
open Function CommonRankParentTail SeparatePilotLifts
open private affine start coeff from Collatz.Community.Ledger.NegativeCentreClockSquares
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2000

def First (B x k : ℕ) : Prop :=
  (0<shortcutStep^[k] x ∧ budget*shortcutStep^[k] x ≤ 81000*B) ∧
  ∀ j < k, 81000*B < budget*shortcutStep^[j] x

private def before (b P : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,x,y => decide (81000*b<budget*x ∧ 81000*P ≤ budget*(y-x)) &&
      before b P n (shortcutStep x) (shortcutStep y)

private theorem before_sound {b P k x y : ℕ} (h : before b P k x y=true) :
    ∀ j < k, 81000*b<budget*shortcutStep^[j] x ∧
      81000*P ≤ budget*(shortcutStep^[j] y-shortcutStep^[j] x) := by
  induction k generalizing x y with
  | zero => omega
  | succ k ih =>
    obtain ⟨here,rest⟩:=Bool.and_eq_true_iff.mp h
    intro j hj
    cases j with
    | zero => exact of_decide_eq_true here
    | succ j =>
      rw [iterate_succ_apply,iterate_succ_apply]
      exact ih rest j (by omega)

private def finalTest (b P k x y : ℕ) : Bool :=
  let a:=shortcutStep^[k] x
  let t:=shortcutStep^[k] y
  decide (0<a ∧ budget*a≤81000*b ∧ budget*(t-a)≤81000*P)

private theorem shift {j J : ℕ} (le : j≤J) (x q w : ℕ) :
    shortcutStep^[j] (x+2^J*(q*w))=shortcutStep^[j] x+
      (shortcutStep^[j] (x+2^J*q)-shortcutStep^[j] x)*w := by
  have low:=affine le x q w
  have unit:=affine le x q 1
  simp only [Nat.mul_one,start] at low unit
  rw [low,unit,Nat.add_sub_cancel_left]

private theorem certified {J b q x k : ℕ} (le : k≤J)
    (past : before b (2^J) k x (x+2^J*q)=true)
    (now : finalTest b (2^J) k x (x+2^J*q)=true) (w : ℕ) :
    First (b+2^J*w) (x+2^J*(q*w)) k := by
  obtain ⟨pos,cash,slope⟩:=of_decide_eq_true now
  constructor
  · rw [shift le]
    have inc:=Nat.mul_le_mul_right w slope
    exact ⟨by omega,by nlinarith only [cash,inc]⟩
  · intro j lim
    obtain ⟨cash,gradient⟩:=before_sound past j lim
    have inc:=Nat.mul_le_mul_right w gradient
    rw [shift (Nat.le_trans (Nat.le_of_lt lim) le)]
    nlinarith only [cash,inc]

private theorem forms {m J z : ℕ} (fits : centre m<2^J) (positive : 0<z) :
    parent m J z=(2^J-centre m)+2^J*(z-1) ∧
    9*parent m J z-1=(9*(2^J-centre m)-1)+2^J*(9*(z-1)) := by
  have f : 2^J*z=2^J*(z-1)+2^J := by
    calc _ = 2^J*((z-1)+1) := congrArg (fun v : ℕ=>2^J*v) (by omega)
         _ = _ := by ring
  have one : parent m J z=(2^J-centre m)+2^J*(z-1) := by unfold parent;omega
  refine ⟨one,?_⟩
  rw [one,show (2:ℕ)^J*(9*(z-1))=9*(2^J*(z-1)) by ring,Nat.mul_add]
  omega

theorem first105 {z : ℕ} (positive : 0<z) :
    First (parent 105 740 z) (parent 105 740 z) 103 ∧
    First (parent 105 740 z) (9*parent 105 740 z-1) 730 := by
  let b:=2^740-centre 105
  obtain ⟨f,g⟩:=forms (m:=105) (J:=740) (by decide +kernel) positive
  have one:=certified (J:=740) (b:=b) (q:=1) (x:=b) (k:=103)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have nine:=certified (J:=740) (b:=b) (q:=9) (x:=9*b-1) (k:=730)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  constructor
  · rw [f];simpa only [Nat.one_mul] using one
  · rw [g,f];exact nine

theorem first111 {z : ℕ} (positive : 0<z) :
    First (parent 111 670 z) (parent 111 670 z) 103 ∧
    First (parent 111 670 z) (9*parent 111 670 z-1) 643 := by
  let b:=2^670-centre 111
  obtain ⟨f,g⟩:=forms (m:=111) (J:=670) (by decide +kernel) positive
  have one:=certified (J:=670) (b:=b) (q:=1) (x:=b) (k:=103)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have nine:=certified (J:=670) (b:=b) (q:=9) (x:=9*b-1) (k:=643)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  constructor
  · rw [f];simpa only [Nat.one_mul] using one
  · rw [g,f];exact nine

theorem first115 {z : ℕ} (positive : 0<z) :
    First (parent 115 674 z) (parent 115 674 z) 103 ∧
    First (parent 115 674 z) (9*parent 115 674 z-1) 629 := by
  let b:=2^674-centre 115
  obtain ⟨f,g⟩:=forms (m:=115) (J:=674) (by decide +kernel) positive
  have one:=certified (J:=674) (b:=b) (q:=1) (x:=b) (k:=103)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  have nine:=certified (J:=674) (b:=b) (q:=9) (x:=9*b-1) (k:=629)
    (by decide) (by decide +kernel) (by decide +kernel) (z-1)
  constructor
  · rw [f];simpa only [Nat.one_mul] using one
  · rw [g,f];exact nine
end CollatzConjecture.SeparatePilotEarlyClocks
