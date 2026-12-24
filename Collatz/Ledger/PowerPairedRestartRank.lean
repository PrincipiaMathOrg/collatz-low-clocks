import Collatz.Ledger.PowerPairedReturnPath

/-!
# A single natural rank on all failed tripling comparisons

The value on the caller of a restart is exactly 4v+1. This prices
all trits of the new loss at once except possible high valuations.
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

set_option maxHeartbeats 5800000
set_option maxRecDepth 64000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


def Bill (a y : ℕ) : Prop := ∃ k z : ℕ, z%2=1 ∧ 3*a/2+1=2^k*z ∧ 3^k*z=y

theorem bill (a : ℕ) : ∃ y, Bill a y := by
  obtain ⟨k,z,o,h⟩:=Nat.exists_eq_two_pow_mul_odd (by omega : 3*a/2+1≠0)
  exact ⟨_,k,z,Nat.odd_iff.mp o,h,rfl⟩

noncomputable def charge (a : ℕ) := Classical.choose (bill a)

theorem account (a : ℕ) : Bill a (charge a) := Classical.choose_spec (bill a)

theorem strip_two (a₀ : a%2=1) (b₀ : b%2=1)
    (p : 2^i*a=2^j*b) : i=j ∧ a=b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using p
    | succ k => rw [pow_zero,one_mul,pow_succ',mul_assoc] at p; omega
  | succ i ih =>
    cases j with
    | zero => rw [pow_zero,one_mul,pow_succ',mul_assoc] at p; omega
    | succ j =>
      rw [pow_succ',pow_succ' 2 j,mul_assoc,mul_assoc 2 (2^j)] at p
      obtain ⟨rfl,rfl⟩:=ih (j:=j) (by omega)
      simp

theorem Bill.value (h : Bill a y) : charge a=y := by
  obtain ⟨k,z,o,p,rfl⟩:=h
  obtain ⟨i,b,w,u,c⟩:=account a
  obtain ⟨rfl,rfl⟩:=strip_two o w (p.symm.trans u)
  exact c.symm

theorem charge_odd (a : ℕ) : charge a%2=1 := by
  obtain ⟨k,z,o,_,c⟩:=account a
  rw [← c]
  exact odd_three o k

theorem Turn.value (g : Turn (3*a/2) v) : charge a=4*v+1 := by
  obtain ⟨k,z,p,c⟩:=g.data
  refine Bill.value ⟨k,z,?_,p,c⟩
  by_contra! h
  obtain ⟨i,d⟩:=Nat.dvd_of_mod_eq_zero (show z%2=0 by omega)
  rw [d,mul_left_comm] at c
  omega

theorem Restart.value (g : Restart s a v) : charge a=4*v+1 := g.turn.value

theorem charge_scale (o : a%2=1) (p : 3*a/2+1=2^k*z) (w : z%2=1) :
    2^(k+1)*charge a=3^k*(3*a+1) := by
  have e : charge a=3^k*z:=Bill.value ⟨k,z,w,p,rfl⟩
  rw [e,show 3*a+1=2*(2^k*z) by omega]
  ring

theorem charge_lt (o : a%2=1) : charge a<4*a+1 ↔ a%16≠5 := by
  obtain ⟨k,z,w,p,h⟩:=account a
  rw [← h]
  rcases k with _|(_|(_|j))
  · norm_num at p ⊢
    omega
  · norm_num at p ⊢
    omega
  · norm_num at p ⊢
    omega
  rw [show j+1+1+1=3+j by omega,pow_add,mul_assoc] at p ⊢
  have q:=Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by decide : 2≤3) j)
  norm_num at p ⊢
  omega

theorem charge_four (o : x%2=1) : charge (4*x+1)=9*charge x := by
  obtain ⟨k,z,w,p,h⟩:=account x
  refine Bill.value ⟨2+k,z,w,?_,?_⟩
  · rw [pow_add,mul_assoc,← p]
    norm_num
    omega
  rw [pow_add,mul_assoc,h]
  rfl

structure Cheapest (s : Data) (a : ℕ) : Prop extends Break s a where
  least : ∀ r, Break s r → charge a≤charge r

theorem cheapest (f : Break s a) : ∃ t, Cheapest s t := by
  classical
  have y : ∃ b, ∃ r, Break s r ∧ charge r=b := ⟨_,a,f,rfl⟩
  obtain ⟨t,g,w⟩:=Nat.find_spec y
  exact ⟨t,g,fun r e => w.symm ▸ (Nat.find_min' y ⟨r,e,rfl⟩)⟩

theorem cheapest_of_three (d : U s) (h : 3 ∣ s.m) : ∃ t, Cheapest s t := by
  obtain ⟨a,j⟩:=h
  exact cheapest (at_minimum d j).1

theorem Cheapest.pay (f : Cheapest s a) (o : r%2=1)
    (g : charge r<charge a) (c : s.P r) : s.P (3*r) :=
  Classical.byContradiction fun h => Nat.not_le_of_lt g (f.least r ⟨o,c,h⟩)

theorem Cheapest.quarter (f : Cheapest s (4*x+1)) (o : x%2=1) :
    s.P x ∧ s.P (3*x) := by
  have z : Inv s.P:=inv
  have h:=(PowerRayTernary.oddStep z f.odd).mp f.low
  rw [show 1+3*(4*x+1)=2*(2*(1+3*x)) by omega,halves z,halves z,
    ← PowerRayTernary.oddStep z o] at h
  have b:=charge_odd x
  exact ⟨h,f.pay o (by rw [charge_four o];omega) h⟩

#print axioms bill
#print axioms account
#print axioms strip_two
#print axioms Bill.value
#print axioms charge_odd
#print axioms Turn.value
#print axioms Restart.value
#print axioms charge_scale
#print axioms charge_lt
#print axioms charge_four
#print axioms cheapest
#print axioms cheapest_of_three
#print axioms Cheapest.pay
#print axioms Cheapest.quarter
end CollatzConjecture.PowerPairedPropagation
