import Collatz.Community.Ledger.PhysicalRectangleTransfer
namespace CollatzConjecture.FiniteClockShape
open private growth distinct from Collatz.Community.Ledger.PhysicalRectangleTransfer
set_option maxHeartbeats 2000000
theorem line {a b s u n : ℕ} (lo : a<n) (hi : b<n) :
    a+s*n=b+u*n ↔ a=b ∧ a+s=b+u :=by
  constructor
  · intro eq
    by_cases same : s=u
    · subst u;have head:=Nat.add_right_cancel eq;exact ⟨head,congrArg (fun k=>k+s) head⟩
    · exact False.elim (distinct lo hi same eq)
  · rintro ⟨rfl,eq⟩
    rw [Nat.add_left_cancel eq]
theorem physical {a b s u A B n i j : ℕ} (os : Odd s) (ou : Odd u)
    (lo : 2^A*a<n) (hi : 2^B*b<n) (iA : i≤A) (jB : j≤B) :
    shortcutStep^[i] (a+2^A*s*n)=shortcutStep^[j] (b+2^B*u*n) ↔
    shortcutStep^[i] a=shortcutStep^[j] b ∧
    shortcutStep^[i] (a+2^A*s)=shortcutStep^[j] (b+2^B*u) :=by
  obtain ⟨p,_,l⟩:=PhysicalRectangleTransfer.affine a s A i os iA
  obtain ⟨q,_,r⟩:=PhysicalRectangleTransfer.affine b u B j ou jB
  have l1:=l 1;have r1:=r 1
  simp only [Nat.mul_one] at l1 r1
  rw [l n,r n,l1,r1]
  exact line ((growth a i).trans_lt ((Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) iA)).trans_lt lo))
    ((growth b j).trans_lt ((Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide : 0<2) jB)).trans_lt hi))
theorem meetings {a b s u A B n : ℕ} (os : Odd s) (ou : Odd u)
    (lo : 2^A*a<n) (hi : 2^B*b<n) :
    (∃ i≤A,∃ j≤B,shortcutStep^[i] (a+2^A*s*n)=shortcutStep^[j] (b+2^B*u*n)) ↔
    ∃ i≤A,∃ j≤B,shortcutStep^[i] a=shortcutStep^[j] b ∧
      shortcutStep^[i] (a+2^A*s)=shortcutStep^[j] (b+2^B*u) :=by
  constructor
  · rintro ⟨i,ii,j,jj,h⟩;exact ⟨i,ii,j,jj,(physical os ou lo hi ii jj).mp h⟩
  · rintro ⟨i,ii,j,jj,h⟩;exact ⟨i,ii,j,jj,(physical os ou lo hi ii jj).mpr h⟩
#print axioms physical
#print axioms meetings
end CollatzConjecture.FiniteClockShape
