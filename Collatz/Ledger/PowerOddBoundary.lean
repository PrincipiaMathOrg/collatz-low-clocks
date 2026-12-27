import Collatz.Ledger.PowerOddInterval
import Collatz.Ledger.PowerMovingPositive

/-!
# What a first failure at a positive comparison must avoid

The moving returns use the odd part of X. The high case uses the
odd part of 3X-1. At depth two the two ordinary clocks for visiting
the paid interval are arbitrary and independent.
-/
namespace CollatzConjecture.PowerOddBoundary
open PowerPairTransfer (Inv)
open PowerOddPrefix (F Deal Before High Sale period)
open PowerMovingPositive (Return Earlier)
open PowerLeftRay (iterate)
set_option maxHeartbeats 7500000
set_option maxRecDepth 66000

variable {P : ℕ → Prop} {s J u v a z t j : ℕ}

theorem normal (i : Inv P) (o : Odd z) (e : 1+3^s*u=2^a*z) :
    Deal P s u ↔ (P z ↔ P (3^(a+1)*z-1)) := by
  have c : 1+3^s*(2*u)=2^(a+1)*z-1 := by
    rw [pow_succ,show 2^a*2*z=2*(2^a*z) by ring,←e,mul_left_comm (3^s) 2 u]
    omega
  unfold Deal F
  rw [c,e,PowerRayUnit.powers i,Row314TowerZero.minus_line i _ _
    (PowerMovingPositive.positive o)]

theorem agree (g : Return s J u v) (i : Inv P) : Deal P s u ↔ Deal P s v := by
  obtain ⟨_,z,a,b,o,e,f,l⟩:=g
  rw [normal i o e,normal i o f]
  have q:=iterate i J (3^(a+1)*z-1)
  rw [l] at q
  rw [q.trans (iterate i J _).symm]

theorem separate (g : Sale s j t v) (a : 1 ≤ s) :
    v%4=2 ∧ ¬Earlier s v := by
  have e : 3*(1+3^s*v)=1+2*(4^s*(2^j*t)) := by
    unfold Sale at g
    rw [PowerOddPrefix.factor,pow_succ' 3 s,mul_assoc 3,mul_assoc 2 (4^s)] at g
    rw [mul_add,mul_one]
    omega
  constructor
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
    have h:=PowerHart.Arm.pow_odd k
    have d : 3^k=2*(3^k/2)+1 := by omega
    rw [pow_succ 3,pow_succ 4] at e
    generalize 4^k=w at e
    rw [d] at e
    rcases Nat.mod_two_eq_zero_or_one v with r|r
    · obtain ⟨b,f⟩:=Nat.dvd_of_mod_eq_zero r
      rw [f] at e
      ring_nf at e
      omega
    rw [show v=2*(v/2)+1 by omega] at e
    ring_nf at e
    omega
  rintro ⟨u,J,b,z,p,q,_,h,k,_⟩
  have l : 2^p*z < 2^q*z := by
    rw [←h,←k]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left b (by positivity)) _
  have y : 0 < q := by
    by_contra! w
    exact (not_le_of_gt l) (Nat.mul_le_mul_right z
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : q ≤ p)))
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero y.ne'
  rw [pow_succ',mul_assoc] at k
  omega

def Visit (V n : ℕ) := ∃ k, 0 < shortcutStep^[k] n ∧ 8388608*shortcutStep^[k] n < V
def Both (s v : ℕ) := s=2 ∧ Visit v (1+3^s*v) ∧ Visit v (1+3^s*(2*v))
def Rest (s v : ℕ) := 0 < v ∧ ¬4∣v ∧ ¬Earlier s v ∧ ¬High s v ∧ ¬Both s v

theorem visit (i : Inv P) (l : Before P 2 v) (q : Visit v t) : P t ↔ P 1 := by
  obtain ⟨k,p,e⟩:=q
  exact (iterate i k t).trans (PowerOddInterval.interval i l p e)

theorem covered (i : Inv P) (a : 1 ≤ s) (l : Before P s v) (e : ¬Rest s v) :
    Deal P s v := by
  by_cases z : v=0
  · subst v;simp [Deal]
  by_cases b : 4∣v
  · obtain ⟨m,rfl⟩:=b
    exact PowerOddPrefix.cheaper i (l _ (by omega))
  by_cases m : Earlier s v
  · obtain ⟨u,J,h⟩:=m
    exact (agree h i).mp (l u h.1)
  by_cases d : High s v
  · exact PowerOddPrefix.high i a l d
  have h : Both s v := by
    by_contra no
    exact e ⟨by omega,b,m,d,no⟩
  obtain ⟨rfl,x,y⟩:=h
  exact (visit i l x).trans (visit i l y).symm

theorem all (i : Inv P) (a : 1 ≤ s)
    (f : ∀ v, Rest s v → Before P s v → Deal P s v) (v : ℕ) : Deal P s v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases h : Rest s v
    · exact f v h ih
    exact covered i a ih h

theorem up (i : Inv P) (h : ∀ v, Deal P s v) : PowerRayDirected.Up P s := by
  intro x e
  have l : Before P s (2*x+1) := fun t _ => h t
  have k:=(PowerOddPrefix.three i l (t:=x) (by omega)).mpr e
  unfold PowerRayDirected.A
  rw [pow_succ,mul_assoc]
  exact k

private theorem invariant : Inv ReachesOne := fun n =>
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem open_steps_iff (a : 1 ≤ s) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ P : ℕ → Prop, Inv P → ∀ v, Rest s v → Before P s v → Deal P s v := by
  constructor
  · intro done P i v _ _
    unfold Deal F
    exact PowerWalkRank.Plan.full done i (by positivity : 0 < 1+3^s*v)
      (by positivity : 0 < 1+3^s*(2*v))
  intro h
  exact PowerHart.up (up invariant (all invariant a (h _ invariant)))

#print axioms normal
#print axioms agree
#print axioms separate
#print axioms visit
#print axioms covered
#print axioms all
#print axioms up
#print axioms open_steps_iff
end CollatzConjecture.PowerOddBoundary
