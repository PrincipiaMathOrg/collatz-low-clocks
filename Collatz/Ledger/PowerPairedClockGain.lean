import Collatz.Ledger.PowerPairedClockCarry
import Collatz.Ledger.PowerPairedClockPrice

/-!
# A cheaper genuine trit after arbitrarily many 37 resets

The estimate uses one proof predicate and does not reuse a first-omission
floor at a new caller. The final restriction applies at every global
minimum, including when its initial tripling comparison is lifted.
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

set_option maxHeartbeats 720000
set_option maxRecDepth 8200

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedGaps (Price Affordable Arrives Common)
open PowerCofactorJoins (C right second_iff)
open PowerTradedPrice (factor)
open PowerPairedControls (Fwd)

variable {p n c : ℕ}


namespace Carry

theorem factorization (h₀ : 6*n+2≤h) (e : E k c n=2^h*y) :
    E k c n=4*64^n*(2^(h-(6*n+2))*y) := by
  rw [e,show (4:ℕ)=2^2 by decide,show (64:ℕ)=2^6 by decide,
    ← pow_mul,← pow_add,← mul_assoc,← pow_add,show 2+6*n+(h-(6*n+2))=h by omega]

theorem price (f : Lowest s t) (d : U s)
    (o : 0<x) (g : ¬s.P x) (a₀ : x+1=2^(k+1)*c)
    (h₀ : 6*n+2≤h) (b₀ : 2^h ∣ E k c n) : 2^h*toll t ≤ E k c n := by
  obtain ⟨y,e⟩:=b₀
  have r₀:=clock a₀ (factorization h₀ e)
  have p:=Monks.shortcut_iterate_pos o (6*n+(k+3))
  rw [iterate d.frame.inv (6*n+(k+3))] at g
  rw [e]
  apply Nat.mul_le_mul_left
  apply f.price (i:=h-(6*n+2)) (j:=1) d p g
  rw [r₀,pow_one,mul_left_comm,mul_assoc]

/-- At a genuine failure any sufficiently deep final carry gives a
    strictly cheaper trit. The comparison need not be the first one. -/
theorem cheaper (d : U s) (a₀ : Break s a) (o : c%2=1)
    (e : 3*a+1=2^(k+1)*c) (h₀ : 6*n+2≤h) (g : 2^h ∣ E k c n)
    (r₀ : E k c n<2^h*c) :
    ∃ b, Break s b ∧ weight b<weight a ∧ 2^h*weight b≤E k c n := by
  obtain ⟨t,b,f,g₀,l,_,_⟩:=trit_min d
  have p:=a₀.odd
  have z₀:=price f d (by omega) a₀.high e h₀ g
  refine ⟨b,g₀,?_,by rwa [l]⟩
  rw [l,weight_eq o e]
  exact (Nat.mul_lt_mul_left (show 0<2^h by positivity)).mp (z₀.trans_lt r₀)

/-- The carry bound for every loss, with no condition on the label
    of the intermediate centre. -/
theorem at_loss (f : Lowest s t) (d : U s) (g : Loss s.P v)
    (e : 4*v+1=3^k*c) (h₀ : 6*n+2≤h) (b₀ : 2^h ∣ E k c n) :
    2^h*toll t≤E k c n := by
  have p:=g.floor d e
  have l:=d.hi
  exact price f d (by omega) (g.inverse e).2 (k:=k) (by omega) h₀ b₀

/-- A universal missing-carry condition on any surviving minimum. -/
theorem minimum (f : Lowest s t) (d : U s)
    (e : 4*t+1=3^k*toll t) (h₀ : 6*n+2≤h)
    (l : 3^(k+4*n+1)*toll t+addend n<2^h*toll t) :
    ¬2^h ∣ E k (toll t) n :=
  fun b₀ => (Nat.not_le.mpr l) (at_loss f d f.toLoss e h₀ b₀)

theorem bit_test (f : Lowest s t) (d : U s)
    (e : 4*t+1=3^k*toll t) (h₀ : 6*n+2≤h)
    (l : 3^(k+4*n+1)<2^h) (b₀ : addend n<toll t) :
    ¬2^h ∣ E k (toll t) n := by
  have r₀:=Nat.mul_le_mul_right (toll t) (Nat.succ_le_of_lt l)
  rw [Nat.succ_mul] at r₀
  exact minimum f d e h₀ (by omega)

theorem remaining (d : U s) :
    ∃ t a k, Lowest s t ∧ Break s a ∧ weight a=toll t ∧
      0<k ∧ 4*t+1=3^k*toll t ∧
      ∀ n h, 6*n+2≤h → 2^h ∣ E k (toll t) n → 2^h*toll t≤E k (toll t) n := by
  obtain ⟨t,a,f,g,l,_,_⟩:=trit_min d
  obtain ⟨k,e,q₀⟩:=toll_spec t
  have o:=f.nonzero d
  have p : 0<k:=by
    by_contra! b₀
    rw [show k=0 by omega,pow_zero,one_mul] at e
    omega
  exact ⟨t,a,k,f,g,l,p,e,fun _ _ h₀ g₀ => at_loss f d f.toLoss e h₀ g₀⟩

end Carry

#print axioms Carry.factorization
#print axioms Carry.price
#print axioms Carry.cheaper
#print axioms Carry.at_loss
#print axioms Carry.minimum
#print axioms Carry.bit_test
#print axioms Carry.remaining
end CollatzConjecture.PowerPairedPropagation
