import Collatz.Community.Ledger.B09Grammar

/-! On W=1 mod 32 the W-1 arm of B09 belongs to the base
label via three earlier comparisons. The intermediate transfer
is on an entire ternary class without a parity condition. -/
namespace CollatzConjecture.B09LeftThirtyTwo
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

/-- Just the first two earlier comparisons for the larger trit class. -/
theorem two {H : ℕ} (paid : Paid P H) (s : ℕ) (le : 7435+36864*s<H) :
    P (3971+19683*s) ↔ P (523+2592*s) := by
  have a := paid (7435+36864*s) (by omega) (Or.inl (by omega)) le
  have b := paid (523+2592*s) (by omega) (Or.inl (by omega)) (by omega)
  have f := shortcutLabel_add_mul_of_eq (k:=12) (c:=5) (u:=81)
    (r:=66914) (β:=331776) (y:=3971) (γ:=19683)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) s
  have g := shortcutLabel_add_mul_of_eq (k:=7) (c:=4) (u:=288)
    (r:=7435) (β:=36864) (y:=4706) (γ:=23328)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) s
  rw [show 9*(7435+36864*s)-1=66914+331776*s by omega,f,g] at a
  rw [show 9*(523+2592*s)-1=4706+23328*s by omega] at b
  exact a.symm.trans b.symm

theorem third {H : ℕ} (paid : Paid P H) (t : ℕ) (le : 14770+36864*t<H) :
    P (3115+7776*t) ↔ P (1558+3888*t) := by
  have c := paid (14770+36864*t) (by omega) (Or.inr (Or.inr (by omega))) le
  have l := shortcutLabel_add_mul_of_eq (k:=2) (c:=2) (u:=1944)
    (r:=3115) (β:=7776) (y:=7010) (γ:=17496)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have r := shortcutLabel_add_mul_of_eq (k:=9) (c:=3) (u:=648)
    (r:=132929) (β:=331776) (y:=7010) (γ:=17496)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have f := shortcutLabel_add_mul_of_eq (k:=8) (c:=3) (u:=144)
    (r:=14770) (β:=36864) (y:=1558) (γ:=3888)
    inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  rw [show 9*(14770+36864*t)-1=132929+331776*t by omega,r,f] at c
  exact l.trans c.symm

theorem transfer {H q : ℕ} (paid : Paid P H) (tr : q%59049=23654)
    (le : 4096*q<2187*H+4871) : P q ↔ P ((16*q+130)/243) := by
  obtain ⟨t,rfl⟩ : ∃ t, q=23654+59049*t := ⟨q/59049,by omega⟩
  have a := two inv paid (1+3*t) (by omega)
  rw [show 3971+19683*(1+3*t)=23654+59049*t by omega,
      show 523+2592*(1+3*t)=3115+7776*t by omega] at a
  rw [show (16*(23654+59049*t)+130)/243=1558+3888*t by omega]
  exact a.trans (third inv paid t (by omega))

theorem arm {j : ℕ} (paid : Paid P (b9 j)) (bit : (48341+59049*j)%32=1) :
    P (48340+59049*j) ↔ P 1 := by
  obtain ⟨t,h⟩ : ∃ t, j=12+32*t := ⟨j/32,by omega⟩
  rw [show 48340+59049*j=2^5*(23654+59049*t) by omega,shortcutLabel_two_pow_mul inv,
    transfer inv paid (by omega) (by unfold b9;omega)]
  exact interval inv paid (by omega) (by unfold b9;omega)

theorem right_iff {j : ℕ} (paid : Paid P (b9 j)) (bit : (48341+59049*j)%32=1) :
    Q P (b9 j) ↔ (P (48341+59049*j) ↔ P 1) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48340+59049*j by omega,arm inv paid bit,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  exact iff_comm

#print axioms two
#print axioms third
#print axioms transfer
#print axioms arm
#print axioms right_iff
end CollatzConjecture.B09LeftThirtyTwo
