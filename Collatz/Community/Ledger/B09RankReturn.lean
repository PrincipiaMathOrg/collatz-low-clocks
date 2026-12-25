import Collatz.Community.Ledger.B09Unwind
import Collatz.Community.Ledger.B09Grammar

/-! Returning to the common induction after the signed expansion. -/
namespace CollatzConjecture.B09RankReturn
open AdjacentSmoothTransport B09BottomDescent B09Grammar
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem affordable {j b q g h t : ℕ} (scale : 48341+59049*j=2^b*q)
    (run : 3^(b+1)*q+1=8*g) (entry : 9*g+25=256*(8^h*t))
    (bound : b≤12) (large : 9≤h) : 162*(2^(2*h+3)*t) ≤ b9 j := by
  have rate : 3^b ≤ 130*2^b := by
    apply le_of_mul_le_mul_right _ (show 0<2^(12-b) by positivity)
    calc
      _ ≤ 3^b * 3^(12-b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3^12 := by rw [←pow_add,Nat.add_sub_of_le bound]
      _ ≤ 130*2^12 := by decide
      _ = _ := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le bound]
  have u := Nat.mul_le_mul_right q rate
  rw [Nat.mul_assoc 130,←scale] at u
  have v : 512*(4^h*t)≤8^h*t := by
    rw [show (8:ℕ)=2*4 by decide,mul_pow,Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) large)
  rw [pow_succ',Nat.mul_assoc] at run
  rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide,show 4^h*2^3*t=8*(4^h*t) by ring]
  unfold b9
  clear * - run entry u v
  omega

variable {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
include inv

/-- The signed return is either settled or strictly decreases the
same weight used for the Q row of the common grammar. -/
theorem alternative {j b q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (bound : b≤12) (large : 9≤h) :
    Q P (b9 j) ∨ ∃ z, 0<z ∧ 32*z+13=3*g ∧ 503*z+162<503*g+162 ∧
      (Q P (b9 j) ↔ Q P z) := by
  rcases B09Unwind.unwind inv paid scale run entry out lo large
      (affordable scale run entry bound large) with e|⟨z,p,f,_,l⟩
  · exact Or.inl e
  exact Or.inr ⟨z,p,f,by clear * - f;omega,l⟩

/-- Further compress the reduced Q comparison by moving its larger
entry to the row (x,9x-19), now with x=z+2. -/
theorem reduced {j b q g h t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^b*q) (run : 3^(b+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^h*t)) (out : 8*w+5=81*(9^h*t))
    (lo : 2≤b) (bound : b≤12) (large : 9≤h) (size : 22≤j)
    (tests : Test P (148*((3*g+51)/32))) : Q P (b9 j) := by
  rcases alternative inv paid scale run entry out lo bound large with e|⟨z,p,f,_,l⟩
  · exact e
  have hb : 2048*3173<b9 j := by unfold b9;omega
  apply l.mpr
  have e := induction_bound inv paid hb tests (Node.node9minus19 (z+2))
    (by omega) (by omega) (by omega)
  rw [show 9*(z+2)-19=9*z-1 by omega] at e
  have a := induction_bound inv paid hb tests (Node.adj z) p (by omega) (by omega)
  have b' := induction_bound inv paid hb tests (Node.adj (z+1)) (by omega) (by omega) (by omega)
  simp only [one_mul] at a b'
  exact a.trans (b'.trans e)

#print axioms alternative
#print axioms reduced
end CollatzConjecture.B09RankReturn
