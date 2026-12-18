import Collatz.Ledger.PowerMovingBlocks
import Collatz.Ledger.PowerPhaseBoundary

/-!
# Earlier directed comparisons with a common odd part

The return certificate uses only integer equalities, one pair of
ordinary orbits and strict order. Its clock can be bounded before
choosing the odd part, the starting exponent or the input.
-/

namespace CollatzConjecture.PowerMovingPositive
open PowerMovingIndex (atIndex height scale Fits Band Often)
open Row314CriticalTransfer (Inv)
open PowerPhaseDirection (F Lift Group)
open PowerPhaseRay (Before)
set_option maxHeartbeats 5500000
set_option maxRecDepth 64000

def Grow (s : ℕ) (P : ℕ → Prop) (v : ℕ) :=
  P (1+3^s*v) → P (1+3^s*(2*v))

def Return (s J u v : ℕ) :=
  u<v ∧ ∃ z a b, Odd z ∧ 1+3^s*u=2^a*z ∧ 1+3^s*v=2^b*z ∧
    shortcutStep^[J] (3^(a+1)*z-1)=shortcutStep^[J] (3^(b+1)*z-1)

def Earlier (s v : ℕ) := ∃ u J, Return s J u v

variable {P : ℕ → Prop} {u v s a z b J p K r N : ℕ}

theorem positive (o : Odd z) : 0<z := by
  have := Nat.odd_iff.mp o
  omega

theorem normal (i : Inv P) (o : Odd z) (e : 1+3^s*u=2^a*z) :
    Grow s P u ↔ (P z → P (3^(a+1)*z-1)) := by
  have c : 1+3^s*(2*u)=2^(a+1)*z-1 := by
    rw [pow_succ,show 2^a*2*z=2*(2^a*z) by ring,← e,mul_left_comm (3^s) 2 u]
    omega
  unfold Grow
  rw [c,e,PowerRayUnit.powers i,Row314TowerZero.minus_line i _ _ (positive o)]

theorem Return.agree (g : Return s J u v) (i : Inv P) : Grow s P u ↔ Grow s P v := by
  obtain ⟨_,z,a,b,o,e,f,l⟩:=g
  rw [normal i o e,normal i o f]
  have q:=PowerLeftRay.iterate i J (3^(a+1)*z-1)
  rw [l] at q
  rw [q.trans (PowerLeftRay.iterate i J _).symm]

theorem step (p a n z : ℕ) :
    3^(height p a n+1)*z=scale (2*p) (3^(a+1)*z) n := by
  rw [scale,←pow_mul,show height p a n+1=a+1+2*(2*p)*n by unfold height;ring,pow_add]
  ring

def row (s p u : ℕ) := atIndex s p (1+3^s*u) u

theorem block (f : Fits s p) (o : Odd z) (e : 1+3^s*u=2^a*z)
    (l : Band (fun y => y-1) (2*p) N (scale (2*p) (3^(a+1)*z) r) J) :
    ∀ j, j<N → Return s J (row s p u r) (row s p u (r+(j+1))) := by
  intro j h
  unfold row
  rw [e]
  have z0:=positive o
  refine ⟨PowerMovingIndex.strict f (by positivity) u (by omega),z,
    height p a r,height p a (r+(j+1)),o,
    PowerMovingIndex.positive f e _,PowerMovingIndex.positive f e _,?_⟩
  rw [step,step,PowerMovingIndex.next _ _ r (j+1)]
  exact (l j h).symm

theorem paid (i : Inv P) (g : Earlier 170 v) (l : Before P v) : Lift P v := by
  obtain ⟨u,J,g⟩:=g
  apply (g.agree i).mp
  by_cases h : u=0
  · subst u;simp [Grow]
  exact l u (by omega) g.1

theorem primitive (g : Return s J u v) : ¬4∣v := by
  obtain ⟨l,z,a,b,o,e,f,_⟩:=g
  have t : 2^a*z<2^b*z := by
    rw [← e,← f]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left l (by positivity)) _
  have h : 0<b := by
    by_contra! h
    exact (not_le_of_gt t) (Nat.mul_le_mul_right z
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : b≤a)))
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [pow_succ,show 2^j*2*z=2*(2^j*z) by ring] at f
  rintro ⟨w,rfl⟩
  rw [mul_left_comm (3^s) 4 w] at f
  omega

#print axioms normal
#print axioms Return.agree
#print axioms block
#print axioms paid
#print axioms primitive
end CollatzConjecture.PowerMovingPositive
