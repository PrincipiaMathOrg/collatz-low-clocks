import Collatz.Ledger.PowerPairedFiveStrict

/-!
# Paying neighbours of the original reversed buyer

Every donor costs a strict fraction of the original binary input.
It can use either the first omission or the least failed B index.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


theorem buyer_less (d : U s) (f : Reverse s q) (p : 5 < a) (b : a < 2^63)
    (w : a*q ≤ s.m ∨ 2^63 ∣ a*q) : s.P (a*q-5) := by
  have o:=f.price.pos
  have l:=Nat.le_mul_of_pos_right a o
  rcases w with e|⟨i,e⟩
  · exact d.frame.first.earlier _ (by omega) (by omega)
  have x:=Nat.mul_lt_mul_of_pos_right b o
  rw [e]
  exact (d.pin f).located.before i (by omega) (by omega)

theorem buyer_period (d : U s) (f : Reverse s q) (p : 5 < a) (b₀ : a < 2^63)
    (w : a*q ≤ s.m ∨ 2^63 ∣ a*q) (c : 0< i)
    (e : a*q=2^(3*i)*b) : s.P (3^(2*i)*b-5) := by
  have o:=f.price.pos
  have h : 0< b := Nat.pos_of_mul_pos_left (e ▸ (by positivity : 0< a*q))
  have l:=buyer_less d f p b₀ w
  rwa [e,iterate d.frame.inv (3*i),shortcut_signedFive_periods_of_positive c h] at l

def BuyerCosts (m q : ℕ) :=
  (6*2^60*q≤ m ∨ 8∣q) ∧ (6*2^57*q≤ m ∨ 32∣q)

def buyerX (j u : ℕ) := 3^40*(9^j*u)

theorem buyerX_pow (j u : ℕ) : buyerX j u=3^(40+2*j)*u := by
  unfold buyerX
  rw [pow_add,pow_mul]
  ring

theorem buyer_twenty (d : U s) (f : Reverse s q) (e : q=8^j*u)
    (c : 6*2^60*q≤ s.m ∨ 8∣q) (p : 0< b) (h : b≤ 6) :
    s.P (b*buyerX j u-5) := by
  rw [buyerX_pow,show b*(3^(40+2*j)*u)=3^(2*(20+j))*(b*u) by
    rw [show 2*(20+j)=40+2*j by omega];ring]
  apply buyer_period d f (a:=b*2^60) (by omega) (by omega) _ (by omega)
  · rw [e,show 3*(20+j)=60+3*j by omega,pow_add,pow_mul]
    ring
  rcases c with r|⟨v,r⟩
  · have z:=Nat.mul_le_mul_right q (show b*2^60≤ 6*2^60 by omega)
    exact .inl (z.trans r)
  exact .inr ⟨b*v,by rw [r];ring⟩

theorem buyer_old_seven (d : U s) (f : Reverse s q) (e : q=8^j*u)
    (c : 6*2^57*q≤ s.m ∨ 32∣q) (o : 0< u) : s.P (buyerX j u-7) := by
  let Y:=3^(2*(19+j))*u
  have z : buyerX j u=9*Y := by
    rw [buyerX_pow,show 40+2*j=2+2*(19+j) by omega,pow_add]
    unfold Y
    ring
  have p : 3≤ Y := (show 3≤ 3^(2*(19+j)) by
    simpa using Nat.pow_le_pow_right (by decide : 0< 3) (by omega : 1≤ 2*(19+j))).trans
      (Nat.le_mul_of_pos_right _ o)
  rw [z,←seven_clock d.frame.inv p]
  unfold Y
  rw [mul_left_comm]
  apply buyer_period d f (a:=6*2^57) (by decide) (by decide) _ (by omega)
  · rw [e,show 3*(19+j)=57+3*j by omega,pow_add,pow_mul]
    ring
  rcases c with r|⟨v,r⟩
  · exact .inl r
  exact .inr ⟨3*v,by rw [r];ring⟩

theorem buyer_panel (d : U s) (f : Reverse s q) (e : q=8^j*u)
    (c : BuyerCosts s.m q) (o : u%2=1) :
    OddPanel s.P (buyerX j u) ∧ s.P (3*buyerX j u-7) ∧ s.P (9*buyerX j u-10) := by
  have phase:=(d.pin f).phase d e
  have p : 0< 9^j*u:=by
    have h : 0< u:=by omega
    positivity
  have div : 9 ∣ buyerX j u := ⟨3^38*(9^j*u),by unfold buyerX;ring⟩
  have size : 27≤ buyerX j u :=
    (by unfold buyerX;have := Nat.le_mul_of_pos_right (3^40) p;omega)
  have odd : buyerX j u%2=1 := by rw [buyerX_pow];exact odd_three o _
  have good (b : ℕ) := buyer_twenty d f e c.1 (b:=b)
  have a : s.P (3*buyerX j u-7) := by
    have g:=good (b:=2) (by decide) (by decide)
    exact (turn d.frame.inv (by omega) (by omega)).mp g
  refine ⟨⟨odd,div,size,phase.start,?_,buyer_old_seven d f e c.2 (by omega),
    good 3 (by decide) (by decide),?_,phase.bad⟩,a,?_⟩
  · simpa only [one_mul] using good (b:=1) (by decide) (by decide)
  · exact (seven_clock d.frame.inv (by omega)).mp (good 6 (by decide) (by decide))
  exact (ten_clock d.frame.inv (by omega)).mp (good 4 (by decide) (by decide))

#print axioms buyer_less
#print axioms buyer_period
#print axioms buyerX_pow
#print axioms buyer_twenty
#print axioms buyer_old_seven
#print axioms buyer_panel
end CollatzConjecture.PowerPairedPropagation
