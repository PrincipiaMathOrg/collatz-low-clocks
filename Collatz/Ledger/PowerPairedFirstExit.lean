import Collatz.Ledger.PowerPairedFiveRaw

/-!
# The unique orientation of the actual first exit

When the half is paid, the second formal alignment is impossible.
The ordinary clocks are independent of any first-drop bound.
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

variable {c : ℕ}

theorem paid_half_exit (d : U s) (p : s.P (x/2)) (g : ¬s.P x)
    (o : c%2=1) (b : x+1=2^(e+1)*c) :
    (3^(e+1)*c)%4=3 ∧ ∃ v, 4*v+1=3^e*c ∧ Loss s.P v ∧
      Tick (e+2) (x/2) v ∧ Tick (e+3) x (9*v+2) := by
  have w:=b
  rw [pow_succ',mul_assoc] at w
  have h : x/2+1=2^e*c := by omega
  have t₀:=odd_three o e
  have a : (3^e*c)%4≠3 := by
    intro r₀
    have ex : Exit (x/2+1) := ⟨e,c,h,r₀⟩
    have z₀:=ex.free d.frame.inv
    rw [show 2*(x/2+1)-1=x by omega,Nat.add_sub_cancel] at z₀
    exact g (z₀.mpr p)
  let v := 3^e*c/4
  have y₀ : 3^e*c=4*v+1 := by unfold v;omega
  have f:=hinge h y₀
  have z₀ : x=2*(x/2)+1 := by omega
  have u₀:=f.2
  rw [←z₀] at u₀
  have hi : ¬s.P (6*v+1) := by
    rw [iterate d.frame.inv (e+2) x,u₀] at g
    exact g
  have lo : s.P v := by
    rw [iterate d.frame.inv (e+2) (x/2),f.1] at p
    exact p
  have v₀ : 0<v := by
    by_contra! l₀
    have m:=d.hi
    exact hi (d.frame.first.earlier _ (by omega) (by omega))
  exact ⟨by rw [pow_succ',mul_assoc];omega,v,y₀.symm,⟨v₀,lo,hi⟩,
    ⟨f.1⟩,pair_y h y₀ z₀⟩

theorem near_exit (d : U s) (p : 1<x) (a : x<2*s.m) (g : ¬s.P x)
    (o : c%2=1) (b : x+1=2^(e+1)*c) :
    (3^(e+1)*c)%4=3 ∧ ∃ v, 4*v+1=3^e*c ∧ Loss s.P v ∧
      Tick (e+2) (x/2) v ∧ Tick (e+3) x (9*v+2) :=
  paid_half_exit d (d.frame.first.earlier _ (by omega) (by omega)) g o b

theorem physical_exit (d : U s) (o : c%2=1) (b : s.m+1=2^(e+1)*c) :
    (3^(e+1)*c)%4=3 ∧ ∃ v, 4*v+1=3^e*c ∧ Loss s.P v ∧
      Tick (e+2) (s.m/2) v ∧ Tick (e+3) s.m (9*v+2) :=
  near_exit d d.hi (by have := d.hi;omega) d.frame.first.missing o b

theorem FirstColumn.m_bound (f : FirstColumn s t k) (d : U s) :
    s.m+1 ≤ 2^(k+1)*toll t := by
  have p:=toll_pos t
  have u : 0<2^k*toll t := by positivity
  have v : 1<2^(k+1)*toll t := by rw [pow_succ',mul_assoc];omega
  have a : s.m ≤ 2^(k+1)*toll t-1 := le_of_not_gt
    (fun q₀ => f.physical.2.1 (d.frame.first.earlier _ (by omega) q₀))
  omega

/-- This also works if c has not yet been made odd. -/
theorem FirstColumn.m_exact (f : FirstColumn s t k) (d : U s)
    (b : s.m+1=2^(e+1)*c) :
    (e=k ∧ c=toll t ∧ s.m+1=2^(k+1)*toll t) ∨ (e<k ∧ toll t<c) := by
  have hi:=d.hi
  have u:=f.toLowest.twos d (by omega) d.frame.first.missing b
  have p:=toll_pos t
  have a:=f.m_bound d
  have l : e ≤ k := by
    by_contra! z₀
    have l₀:=Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : k+1<e+1)) p
    have y₀:=Nat.mul_le_mul_left (2^(e+1)) u
    omega
  rcases lt_or_eq_of_le u with z₀|z₀
  · refine .inr ⟨lt_of_le_of_ne l ?_,z₀⟩
    rintro rfl
    have x₀:=Nat.mul_lt_mul_of_pos_left z₀ (show 0<2^(e+1) by positivity)
    omega
  rw [←z₀] at b
  have h:=f.first s.m (e+1) (by omega) d.frame.first.missing b
  exact .inl ⟨by omega,z₀.symm,by rwa [show k=e by omega]⟩

theorem FirstColumn.one_shape (f : FirstColumn s t 1) (d : U s) :
    s.m+1=4*toll t ∧ s.m%32=27 ∧ s.m%24≠15 := by
  have a:=d.anchor.price.shape.bits
  have o:=toll_odd t
  have l:=f.m_exact d (e:=1) (c:=(s.m+1)/4) (by omega)
  omega

theorem FirstColumn.fifteen48 (f : FirstColumn s t k) (d : U s)
    (p : s.m%48=15) : 3≤k ∧ 16*toll t≤ s.m+1 := by
  have l:=f.m_exact d (e:=3) (c:=(s.m+1)/16) (by omega)
  omega

theorem FirstColumn.fifteen24 (f : FirstColumn s t k) (d : U s)
    (p : s.m%24=15) : 2≤k ∧ 8*toll t≤ s.m+1 := by
  have l:=f.m_exact d (e:=2) (c:=(s.m+1)/8) (by omega)
  omega

#print axioms paid_half_exit
#print axioms near_exit
#print axioms physical_exit
#print axioms FirstColumn.m_bound
#print axioms FirstColumn.m_exact
#print axioms FirstColumn.one_shape
#print axioms FirstColumn.fifteen48
#print axioms FirstColumn.fifteen24
end CollatzConjecture.PowerPairedPropagation
