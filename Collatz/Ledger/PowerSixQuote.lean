import Collatz.Ledger.PowerSixTariff

/-!
# Closed formula for the price

Only the first three positions in the progression of sixfold indices
can improve the price. At most one has the required residue modulo 8.
All three types give strict improvements on infinite progressions.
-/
namespace CollatzConjecture.PowerSixQuote
open PowerSixOrbit (Primitive core middle early head)
open PowerSixTariff (price index Offer issued lowest ceiling decode discount)
set_option maxRecDepth 66000
set_option maxHeartbeats 92000000

variable {u v m a : ℕ}

def ask (u : ℕ) :=
  if u%8=5 then u
  else if u%64=47 then (9*u+1)/8
  else if u%512=383 then (81*u+17)/64
  else u

def quote (u : ℕ) :=
  let m:=early (ask u)
  if Offer u m then min m (6*u+1) else 6*u+1

theorem next (o : v%2=1) :
    core v=v ∨ ∃ w, w%2=1 ∧ core w=core v ∧ 8*(v+1)=9*(w+1) := by
  rw [core]
  split
  · exact .inr ⟨16*(v/18)+15,by omega,rfl,by omega⟩
  exact .inl rfl

theorem positions (g : core v=u) (o : v%2=1) (d : 9*v+1 < 2*(6*u+1)) :
    v=u ∨ 8*(v+1)=9*(u+1) ∨ 64*(v+1)=81*(u+1) := by
  rcases next o with e|⟨x,a,q,b⟩
  · exact .inl (e.symm.trans g)
  rcases next a with e|⟨y,h,r,c⟩
  · right;left
    rwa [← g,← q,e]
  rcases next h with e|⟨z,p,s,t⟩
  · right;right
    rw [← g,← q,← r,e]
    omega
  have l:=(PowerSixOrbit.base p).2
  rw [s,r,q,g] at l
  omega

theorem unique (g : core v=u) (o : v%8=5) (d : 9*v+1 < 2*(6*u+1)) :
    ask u=v := by
  have t:=positions g (by omega) d
  unfold ask
  split_ifs <;> omega

theorem small (h : Offer u m) (s : m < 6*u+1) : m=early (ask u) := by
  rcases h with a|⟨r,b,g⟩
  · omega
  obtain ⟨o,e⟩:=decode r
  have t : 9*index m+1 < 2*(6*u+1) := by unfold early at e;omega
  rwa [unique g o t]

theorem quote_eq (u : ℕ) : quote u=price u := by
  have l:=ceiling u
  unfold quote
  dsimp only
  split
  · rename_i h
    have a:=lowest h
    by_cases t : price u < 6*u+1
    · have r:=small (issued u) t
      omega
    omega
  rename_i h
  by_contra s
  have e:=small (issued u) (show price u < 6*u+1 by omega)
  exact h (e ▸ issued u)

theorem four (r : a%16=4) : head a%4=1 := by
  rw [head,dite_eq_left (by omega),head,dite_eq_left (by omega),
    head,dite_eq_right (by omega)]
  omega

theorem eight (r : a%32=24) : head a%4=1 := by
  rw [head,dite_eq_left (by omega),head,dite_eq_left (by omega),
    head,dite_eq_left (by omega),head,dite_eq_right (by omega)]
  omega

theorem shift (j : ℕ) : core (18*j+17)=core (16*j+15) := by
  rw [core,dite_eq_left (by omega),show (18*j+17)/18=j by omega]

theorem strict (q : v%8=5) (h : head (middle v)%4=1)
    (e : core v=u) (s : early v < 6*u+1) : price u=early v := by
  have l:=discount q h
  rw [e] at l
  have r:=small (issued u) (l.trans_lt s)
  have t : 9*v+1 < 2*(6*u+1) := by unfold early at s;omega
  rwa [unique e q t] at r

theorem strict_zero (n : ℕ) :
    Primitive (13+288*n) ∧ price (13+288*n)=59+1296*n ∧
    59+1296*n < 6*(13+288*n)+1 := by
  have p : Primitive (13+288*n) := by unfold Primitive;omega
  refine ⟨p,?_,by omega⟩
  rw [strict (v:=13+288*n) (by omega) (four (by unfold middle;omega))
    (PowerSixOrbit.unchanged p) (by unfold early;omega)]
  unfold early
  omega

theorem strict_one (n : ℕ) :
    Primitive (239+2304*n) ∧ price (239+2304*n)=1211+11664*n ∧
    1211+11664*n < 6*(239+2304*n)+1 := by
  have p : Primitive (239+2304*n) := by unfold Primitive;omega
  have e : core (269+2592*n)=239+2304*n := by
    rw [show 269+2592*n=18*(14+144*n)+17 by omega,shift,
      show 16*(14+144*n)+15=239+2304*n by omega,PowerSixOrbit.unchanged p]
  refine ⟨p,?_,by omega⟩
  rw [strict (by omega) (four (by unfold middle;omega)) e (by unfold early;omega)]
  unfold early
  omega

theorem strict_two (n : ℕ) :
    Primitive (383+36864*n) ∧ price (383+36864*n)=2183+209952*n ∧
    2183+209952*n < 6*(383+36864*n)+1 := by
  have p : Primitive (383+36864*n) := by unfold Primitive;omega
  have e : core (485+46656*n)=383+36864*n := by
    rw [show 485+46656*n=18*(26+2592*n)+17 by omega,shift,
      show 16*(26+2592*n)+15=18*(23+2304*n)+17 by omega,shift,
      show 16*(23+2304*n)+15=383+36864*n by omega,PowerSixOrbit.unchanged p]
  refine ⟨p,?_,by omega⟩
  rw [strict (by omega) (eight (by unfold middle;omega)) e (by unfold early;omega)]
  unfold early
  omega

#print axioms next
#print axioms positions
#print axioms unique
#print axioms small
#print axioms quote_eq
#print axioms four
#print axioms eight
#print axioms shift
#print axioms strict
#print axioms strict_zero
#print axioms strict_one
#print axioms strict_two
end CollatzConjecture.PowerSixQuote
