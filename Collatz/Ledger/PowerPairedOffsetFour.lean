import Collatz.Ledger.PowerPairedOffsetSeed

/-!
# A four-step column with one remaining input

For w = 42 modulo 81 put 2w = 27v + 3. The input at 8v+1
has the label of 6v+1. The input at 16v+1 has the label of 3v.
Since v is paid, only the latter needs a separate source.
-/
namespace CollatzConjecture.PowerPairedOffset
open PowerPairTransfer (Inv)
open PowerPairedHeight (Early Index side labels)
open PowerSixBand (First)
open PowerShortWitness (Missing)
open PowerPairedUnit (one_mod edge)
open PowerPairedSlide (half)
open PowerSixShort (turn)
open PowerPairedThird (Join)
open Row314TowerZero (zero_line minus_line)

set_option maxHeartbeats 5600000
set_option maxRecDepth 64000
variable {P L : ℕ → Prop} {w m k l v h u r : ℕ}

/-- Buy one additional doubling at the upper end of any minus-one line. -/
theorem extra (i : Inv P) (e : Early P w)
    (a : 0<k) (s : 3^k*u=v) (t : (2^k*u)%3=1)
    (z : 2^k*u < 3*w+1) (p : P u) (q : P (v-1)) : P (3*v-1) := by
  have o : 0<u := by
    by_contra! n
    rw [show u=0 by omega,mul_zero] at t
    omega
  have h₀:=minus_line i k u o
  rw [s] at h₀
  have h₁:=minus_line i (k+1) u o
  rw [pow_succ',pow_succ',mul_assoc,mul_assoc,s] at h₁
  have ev : (2^k*u)%2=0 := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero a.ne'
    rw [pow_succ',mul_assoc]
    omega
  obtain ⟨j,c⟩ : ∃ j, 3*j+1=2^k*u := ⟨(2^k*u-1)/3,by omega⟩
  have pay : P j := by
    apply (turn i (y:=(2^k*u)/2) (by omega) (by omega)).mpr
    exact (half i (by omega : 2^k*u=2*((2^k*u)/2))).mp ((zero_line i _ _).mpr p)
  apply h₁.mp
  rw [show 2*(2^k*u)-1=6*j+1 by omega]
  exact e j (by omega) (by omega) pay (by rw [show 3*j=2^k*u-1 by omega];exact h₀.mpr q)

theorem legs (i : Inv P) (o : v%2=1) :
    (P (8*v+1) ↔ P (6*v+1)) ∧ (P (16*v+1) ↔ P (3*v)) := by
  refine ⟨quarter i (by omega) (by omega),?_⟩
  apply (quarter i (y:=12*v+1) (by omega) (by omega)).trans
  apply (quarter i (y:=9*v+1) (by omega) (by omega)).trans
  exact (half i (n:=(9*v+1)/2) (by omega)).trans (turn i (by omega) (by omega)).symm

theorem pair (i : Inv P) (e : Early P w) (o : v%2=1) (z : v<w)
    (p : P v) (q : P (3*v)) (a : 0<l) (s : l%2=0)
    (t : (2^l*(8*v+1))%3=1) (lt : 2^l*(8*v+1) < 12*w+4) :
    P (3^l*(8*v+1)-1) := by
  have d : (3^l*(8*v+1))%4=1 := by
    obtain ⟨j,rfl⟩ : ∃ j, l=2*j := ⟨l/2,by omega⟩
    have x : (3:ℕ)^(2*j)%4=1 := by
      rw [pow_mul]
      clear s a t lt
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ,Nat.mul_mod,ih]; decide
    rw [Nat.mul_mod,x]
    omega
  obtain ⟨x,y⟩:=legs i o
  apply run i e a d t lt (x.mpr (e v o z p q))
  rw [show foot l (8*v+1)-1=16*v+1 by simp [foot,s]; omega]
  exact y.mpr q

structure Debt (P : ℕ → Prop) (m w v : ℕ) : Prop where
  line : 2*w=27*v+3
  odd : v%4=1
  thirds : v%3=0
  paid : P v
  part : P (v/3)
  neighbour : P (v-1)
  next : P (2*v+1)
  due : ¬P (3*v)
  small : v < 3*m
  low : m ≤ 3*v

theorem debt (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (d : 2*w=27*v+3) (t : v%3=0) : Debt P m w v := by
  have o:=g.odd
  have h:=PowerPairedThird.bound i f e g
  unfold PowerPairedClearance.Bound at h
  have z:=PowerTriplingBand.large i f
  have pp : P (v/3) := f.earlier _ (by omega) (by omega)
  have p : P v := (quarter i (y:=(3*v+1)/4) (by omega) (by omega)).mpr
    (one_mod i f e (by omega) (by unfold edge; omega))
  have q : P (v-1) := by
    rw [show v-1=2^2*((v-1)/4) by norm_num; omega]
    exact (zero_line i _ _).mpr (f.earlier _ (by omega) (by omega))
  have b : P (2*v+1) := by
    rw [show 2*v+1=6*(v/3)+1 by omega]
    exact e _ (by omega) (by omega) pp (by rwa [show 3*(v/3)=v by omega])
  have no : ¬P (3*v) := by
    intro y
    apply g.middle
    apply (align i (b:=3) (l:=4) (u:=8*v+1) (by norm_num; omega)).mp
    exact pair i e (by omega) (by omega) p y (by decide) (by decide)
      (by norm_num; omega) (by norm_num; omega)
  exact ⟨d,by omega,t,p,pp,q,b,no,by omega,le_of_not_gt (fun c => no (f.earlier _ (by omega) c))⟩

/-- The last alternative is an explicit strict price, not a hypothesis
    about any reverse middle. -/
theorem Debt.no_index (d : Debt P m w v) (i : Inv P) (f : First P m)
    (e : Early P w) (j : Join P L) {flag : Bool}
    (a : 0<k) (o : u%2=1) (s : v=3^k*u)
    (g : Index flag k u r) (l : L r)
    (buy : flag=true ∨ k%2=1 ∨ 3*v<4*m+3) : False := by
  have x:=d.small
  have y:=d.line
  have t:=d.odd
  have b : 3*u≤v := by
    rw [s]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) a)
  have p:=f.earlier u (by omega) (by omega)
  obtain ⟨first,mid,last⟩:=labels i o g
  rw [← s] at mid
  rw [pow_succ',mul_assoc,← s] at last
  have or₁:=g.mod_four
  apply d.due
  cases flag with
  | true => exact last.mp (j _ (by omega) l (mid.mpr d.paid) (first.mpr p))
  | false =>
    have nq : P (6*v+1) := by
      have h:=last.mp (j _ (by omega) l (mid.mpr d.next) (first.mpr p))
      change P (2*(3*v)+1) at h
      rwa [show 6*v+1=2*(3*v)+1 by omega]
    rcases PowerSixTriple.triple i (m:=3*v) (by omega) with h|h
    · apply h.mpr
      rcases buy with a₀|k₀|z
      · contradiction
      · have u₀ : u%3=2 := by
          change 9*r+1=4^(k+1)*(2*u) at g
          have h₀ : (4:ℕ)^(k+1)%3=1 := by
            generalize k+1=m'
            induction m' with
            | zero => decide
            | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
          have := congrArg (fun n : ℕ => n%3) g
          change (9*r+1)%3=(4^(k+1)*(2*u))%3 at this
          rw [Nat.mul_mod,h₀] at this
          omega
        have u₁ : (2^k*u)%3=1 := by
          obtain ⟨z,hz⟩ : ∃ z, k=2*z+1 := ⟨k/2,by omega⟩
          rw [hz,pow_succ',pow_mul]
          have h₀ : ((2:ℕ)^2)^z%3=1 := by
            clear hz
            induction z with
            | zero => decide
            | succ j ih => rw [pow_succ,Nat.mul_mod,ih]; decide
          rw [Nat.mul_mod,Nat.mul_mod 2,h₀,u₀]
        have u₂ : 2^k*u ≤ 3^k*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
        exact (half i (by omega : 3*v-1=2*(3*v/2))).mp
          (extra i e a s.symm u₁ (by omega) p d.neighbour)
      exact one_mod i f e (by omega) (by unfold edge; omega)
    exact h.mpr (by rw [show 2*(3*v)+1=6*v+1 by omega]; exact nq)

#print axioms extra
#print axioms legs
#print axioms pair
#print axioms debt
#print axioms Debt.no_index
end CollatzConjecture.PowerPairedOffset
