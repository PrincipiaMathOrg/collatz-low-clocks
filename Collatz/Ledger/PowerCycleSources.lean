import Collatz.Ledger.PowerCycleLine
import Collatz.Ledger.PowerPairTrace

/-!
# The actual indices required at the neighbouring cycle labels

Keep the original source index j, the actual terminal index d, and
the index i after all available two-step contractions d = 4u ↦ 3u.
Only the last index needs to be solved. It is never divisible by four.
-/
namespace CollatzConjecture.PowerCycleSources
open ThreeHeightSixGateCertificates (Form value)
open PowerPairTransfer (Inv Test)
open PowerPairTrace (Uses)
open PowerCycleLine (Near Far nearPair farPair plan table checked descent)
set_option maxRecDepth 84000
set_option maxHeartbeats 88000000
set_option exponentiation.threshold 8192

def buyer (j : ℕ) := 7570+9216*j

def Call (j d : ℕ) :=
  Uses ⟨0,1⟩ j d table ∧ 0<d ∧ d<2^13*buyer j

def Reduces (d i : ℕ) :=
  ∃ k r : ℕ, d=4^k*r ∧ i=3^k*r ∧ 0<r ∧ r%4≠0

def Source (j i : ℕ) := ∃ d, Call j d ∧ Reduces d i

variable {P : ℕ → Prop} {i j d : ℕ}

theorem reduces (pos : 0<d) : ∃ i, Reduces d i := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases div : d%4=0
    · obtain ⟨i,k,r,a,b,p,h⟩:=ih (d/4) (by omega) (by omega)
      exact ⟨3*i,k+1,r,by rw [pow_succ',Nat.mul_assoc,←a];omega,
        by rw [pow_succ',Nat.mul_assoc,b],p,h⟩
    exact ⟨d,0,d,by simp,by simp,pos,div⟩

theorem transport (inv : Inv P) (step : Reduces d i) : Near P d ↔ Near P i := by
  obtain ⟨k,r,rfl,rfl,_,_⟩:=step
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' 4,Nat.mul_assoc,descent inv,Nat.mul_left_comm 3,
      ih (3*r) (by omega) (by omega),pow_succ 3,Nat.mul_assoc]

theorem shape (s : Reduces d i) : 0 < i ∧ i%4≠0 ∧ i≤d := by
  obtain ⟨k,r,rfl,rfl,p,h⟩:=s
  refine ⟨Nat.mul_pos (by positivity) p,?_,Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by decide) k)⟩
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ',Nat.mul_assoc];omega

theorem bounds (s : Source j i) : 0 < i ∧ i%4≠0 ∧ i < 2^13*buyer j := by
  obtain ⟨d,hit,r⟩:=s
  have h:=shape r
  exact ⟨h.1,h.2.1,h.2.2.trans_lt hit.2.2⟩

theorem failed_call (inv : Inv P) (miss : ¬Far P j) : ∃ d, Call j d ∧ ¬Near P d := by
  have pr:=PowerPairTrace.failure inv checked j
  rw [show value ⟨0,1⟩ j=j by change 0+1*j=j;omega] at pr
  obtain ⟨d,h,p,b,m⟩:=pr miss
  change d<2^13*7570+2^13*9216*j at b
  exact ⟨d,⟨h,p,by unfold buyer;omega⟩,m⟩

theorem failed_source (inv : Inv P) (miss : ¬Far P j) :
    ∃ i, Source j i ∧ ¬Near P i := by
  obtain ⟨d,hit,m⟩:=failed_call inv miss
  obtain ⟨i,r⟩:=reduces hit.2.1
  exact ⟨i,⟨d,hit,r⟩,fun n => m ((transport inv r).mpr n)⟩

def Step (P : ℕ → Prop) (j : ℕ) := ∀ i, Source j i →
  (∀ m, m < i → Source j m → Near P m) → Near P i

theorem solve (inv : Inv P) (ok : Step P j) : Far P j := by
  have all (i : ℕ) : Source j i → Near P i := by
    induction i using Nat.strong_induction_on with
    | _ i ih => exact fun hit => ok i hit ih
  by_contra miss
  obtain ⟨i,h,m⟩:=failed_source inv miss
  exact m (all i h)

#print axioms reduces
#print axioms transport
#print axioms shape
#print axioms bounds
#print axioms failed_call
#print axioms failed_source
#print axioms solve
end CollatzConjecture.PowerCycleSources
