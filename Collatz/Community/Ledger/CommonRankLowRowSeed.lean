import Collatz.Community.Ledger.CommonRankParentTail

namespace CollatzConjecture.CommonRankLowRowSeed
open Function CommonRankParentTail

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem data_768 : shortcutStep^[768] 244=1 ∧ shortcutSlope 768 244=3^381 ∧
    shortcutStep^[768] 2195=2 ∧ shortcutSlope 768 2195=3^389 := by decide +kernel

theorem rail (w : ℕ) (pw : 0<w) :
    let b:=244+2^768*w
    let x:=shortcutStep^[768] b
    let y:=shortcutStep^[768] (9*b-1)
    0<x ∧ 0<y ∧ budget*x<b ∧ budget*y<b := by
  dsimp only
  have form : 9*(244+2^768*w)-1=2195+2^768*(9*w) := by omega
  obtain ⟨a,b,c,d⟩:=data_768
  rw [form,shortcutIterate_add_pow,shortcutIterate_add_pow,a,b,c,d]
  have wide (z q : ℕ) (cost : budget*(z+q)<2^768) :
      budget*(z+q*w)<244+2^768*w := by
    have first : z+q*w ≤ (z+q)*w := by
      have h:=Nat.le_mul_of_pos_right z pw
      nlinarith only [h]
    have less:=Nat.mul_lt_mul_of_pos_right cost pw
    have p:=Nat.mul_le_mul_left budget first
    nlinarith only [less,p]
  refine ⟨by omega,by omega,wide 1 (3^381) (by decide +kernel),?_⟩
  rw [←Nat.mul_assoc (3^389) 9 w]
  exact wide 2 (3^389*9) (by decide +kernel)

theorem old_guard (t : ℕ) : ¬2^19 ∣ 56+72*(2^768*t) := by
  intro h
  obtain ⟨q,eq⟩:=(by decide : (16:ℕ) ∣ 2^19).trans h
  have form : 72*(2^768*t)=16*(9*(2^767*t)) := by rw [show (768:ℕ)=767+1 by decide,pow_succ];ring
  rw [form] at eq
  omega
#print axioms rail
#print axioms old_guard
end CollatzConjecture.CommonRankLowRowSeed
