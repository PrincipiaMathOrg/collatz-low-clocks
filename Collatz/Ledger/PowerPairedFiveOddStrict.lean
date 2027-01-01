import Collatz.Ledger.PowerPairedFiveOddJoin
import Collatz.Ledger.PowerPairedFiveDifference

/-!
# Neither shift at the failed odd join can have the incoming cofactor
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


theorem OddJoin.no_plus_five (f : OddJoin s (3^n*r) w) (h : 6≤n)
    (p : w+1=2^a*r) : False := by
  rcases f.2.2 with g|⟨g,_⟩
  · apply FiveDifference.upper (a:=a+1) (n:=1) (r:=r) h (.inl rfl)
    rw [pow_succ',mul_assoc,←p]
    omega
  apply FiveDifference.upper (a:=a+3) (b:=n+1) (n:=5) (r:=r) (by omega) (.inr rfl)
  rw [pow_add,pow_succ' 3,mul_assoc (3:ℕ),mul_comm (2^a) (2^3),mul_assoc,←p]
  omega

theorem OddJoin.no_plus_one (f : OddJoin s (3^n*r) w) (h : 6≤n)
    (p : 3*w+1=2^a*r) : False := by
  rcases f.2.2 with g|⟨g,_⟩
  · apply FiveDifference.lower (a:=a+1) (b:=n+1) (n:=1) (r:=r) (by omega) (.inl rfl)
    rw [pow_succ',mul_assoc,pow_succ' 2,mul_assoc (2:ℕ),←p]
    omega
  apply FiveDifference.lower (a:=a+3) (b:=n+2) (n:=1) (r:=r) (by omega) (.inl rfl)
  rw [show 3^(n+2)*r=9*(3^n*r) by ring,show 2^(a+3)*r=8*(2^a*r) by ring,←p]
  omega

theorem OddJoin.raised (g : OddJoin s (3^n*r) w) (d : U s)
    (h : FirstFive s r n) (f : Lowest s t) (b : r ≤ toll t) :
    (w+1)%3≠0 ∧ (∀ i v, w+1=2^i*v → r<v) ∧
    (∀ i v, 3*w+1=2^i*v → toll t≤v ∧ r<v) := by
  have l:=h.floor
  have o:=g.1.odd
  have e:=g.1.middle
  have div : 3 ∣ 3^n*r := dvd_mul_of_dvd_left (by
    simpa only [pow_one] using pow_dvd_pow 3 (by omega : 1≤n)) _
  refine ⟨by rcases g.2.2 with y|⟨y,_⟩ <;> omega,?_,?_⟩
  · intro i v a
    have p : 6*w+1+5=2^(i+1)*3^1*v := by
      rw [show 2^(i+1)*3^1*v=6*(2^i*v) by ring,←a]
      omega
    have c:=(h.price d (by omega) e p).1
    exact lt_of_le_of_ne c (fun b₀ => g.no_plus_five (by omega) (by rw [b₀]; exact a))
  intro i v a
  have y : Loss s.P w := ⟨by omega,g.1.start,e⟩
  have u:=f.upper d y a
  exact ⟨u,lt_of_le_of_ne (b.trans u) (fun b₀ => g.no_plus_one (by omega) (by rw [b₀]; exact a))⟩

theorem FirstFive.odd_strict (g : FirstFive s r n) (d : U s) (f : FirstColumn s t k)
    (a : r < toll t ∨ (r=toll t ∧ n+3≤k))
    (p : s.P (9*(3^n*r)-7)) (b : ¬s.P (9*(3^n*r)-5)) :
    ∃ w, OddJoin s (3^n*r) w ∧ (w+1)%3≠0 ∧
      (∀ i v, w+1=2^i*v → r<v) ∧
      (∀ i v, 3*w+1=2^i*v → toll t≤v ∧ r<v) := by
  obtain ⟨w,h⟩:=g.odd_join d f a p b
  exact ⟨w,h,h.raised d g f.toLowest (by omega)⟩

#print axioms OddJoin.no_plus_five
#print axioms OddJoin.no_plus_one
#print axioms OddJoin.raised
#print axioms FirstFive.odd_strict
end CollatzConjecture.PowerPairedPropagation
