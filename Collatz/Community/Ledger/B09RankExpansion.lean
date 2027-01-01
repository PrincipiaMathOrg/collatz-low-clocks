import Collatz.Community.Ledger.B09DirectRank

/-! A signed exit for U. One earlier 82 comparison jumps across
an arbitrarily long string of growing blocks 8a-5 to 9a-5. -/
namespace CollatzConjecture.B09RankExpansion
open AdjacentSmoothTransport B09BottomDescent B09DirectRank
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem bridge {H x : ℕ} (paid : Paid P H) (bit : x%4=2) (tr : x%9=5)
    (fee : 98*x<5*H) : P (3*x-11) ↔ P (9*(8*x-30)-1) := by
  have a := paid (8*x-30) (by omega) (Or.inr (Or.inr (by omega))) (by omega)
  have b : P (8*x-30) ↔ P (3*x-11) := by
    rw [show 8*x-30=2*(4*x-15) by omega,double_label inv,
      odd_label inv (x:=4*x-15) (y:=2*(3*x-11)) (by omega) (by omega),double_label inv]
  exact b.symm.trans a

theorem signed {H x : ℕ} (paid : Paid P H) (bit : x%4=2) (tr : x%9=5)
    (fee : 98*x<5*H) : P (3*x-11) ↔ P (27*(3*x-11)-7) := by
  refine (bridge inv paid bit tr fee).trans ?_
  rw [odd_label inv (x:=9*(8*x-30)-1) (y:=2*(54*x-203)) (by omega) (by omega),
    double_label inv]
  exact odd_label inv (by omega) (by omega)

theorem jump {s : ℕ} (pos : 0<s) :
    P (9*(8*(2+4096*s)-30)-1) ↔ P (9*(2187*s)-8) := by
  have e := shortcutLabel_add_mul_of_eq (k:=15) (r:=294785) (y:=19675) (c:=7)
    (β:=294912) (γ:=19683) (u:=9) inv (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (s-1)
  convert e using 2 <;> omega

theorem exit {H x : ℕ} (paid : Paid P H) (base : 2048*1100<H)
    (prev : Tests P (98*x-1)) (tr : x%9=5) (fee : 98*x<5*H)
    (long : x%4096=2) : P (3*x-11) ↔ P 1 := by
  obtain ⟨s,h,rfl⟩ : ∃ s : ℕ, 0<s ∧ x=2+4096*s := ⟨x/4096,by omega,by omega⟩
  exact (bridge inv paid (by omega) tr fee).trans ((jump inv h).trans
    (one inv paid base prev (by omega) (by omega)))

#print axioms bridge
#print axioms signed
#print axioms jump
#print axioms exit
end CollatzConjecture.B09RankExpansion
