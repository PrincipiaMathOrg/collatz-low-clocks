import Collatz.Community.Ledger.Carry39551Chart
namespace CollatzConjecture.Carry39551Machine
open Function Carry39551Chart
set_option maxHeartbeats 240000
set_option maxRecDepth 33000

def Rel (r : ℕ) (b : ℤ) (u v : ℕ) := (v:ℤ)=3^r*(u:ℤ)+b
def bit (b : ℤ) (p : ℕ) := ((p+b)%2).toNat
def jump (r : ℕ) (b : ℤ) (p q : ℕ) : ℤ := (3^q*b+q-3^(r+q-p)*(p:ℤ))/2

theorem parity {r u v : ℕ} {b : ℤ} (e : Rel r b u v) : v%2=bit b (u%2) := by
  have odd : Odd ((3:ℤ)^r) := Odd.pow (by decide) 
  obtain ⟨a,ha⟩:=odd
  unfold Rel at e
  rw [ha,add_mul,one_mul,mul_assoc] at e
  unfold bit
  omega

theorem affine (u : ℕ) : 2*(shortcutStep u:ℤ)=3^(u%2)*(u:ℤ)+(u%2:ℕ) := by
  by_cases e : Even u
  · rw [shortcutStep,ite_eq_left e,Nat.even_iff.mp e];rw [Nat.even_iff] at e;omega
  rw [Nat.even_iff] at e
  rw [shortcutStep,ite_eq_right (mt Nat.even_iff.mp e),show u%2=1 by omega];omega

theorem straight {r u v : ℕ} {b : ℤ} (e : Rel r b u v) {p q : ℕ}
    (l : p=u%2) (k : q=bit b p) (stay : p ≤ r+q) :
    Rel (r+q-p) (jump r b p q) (shortcutStep u) (shortcutStep v) := by
  have x:=affine u
  have y:=affine v
  rw [←l] at x
  rw [parity e,←l,←k] at y
  have f : (3:ℤ)^(r+q-p)*3^p=3^q*3^r := by
    rw [←pow_add,Nat.sub_add_cancel stay,←pow_add,add_comm]
  have m : 2*(shortcutStep v:ℤ) =
      2*(3^(r+q-p)*(shortcutStep u:ℤ))+(3^q*b+q-3^(r+q-p)*(p:ℤ)) := by
    unfold Rel at e
    rw [y,e]
    linear_combination -(3:ℤ)^(r+q-p)*x - (u:ℤ)*f
  unfold Rel jump
  omega

theorem flip {r u v : ℕ} {b : ℤ} (e : Rel r b u v) {p q : ℕ}
    (l : p=u%2) (k : q=bit b p) (sw : ¬p≤r+q) :
    Rel 1 ((1-3*b)/2) (shortcutStep v) (shortcutStep u) := by
  have vq:=parity e
  rw [←l,←k] at vq
  have x:=affine u
  have y:=affine v
  rw [show u%2=1 by omega,pow_one] at x
  rw [show v%2=0 by omega,pow_zero,one_mul] at y
  unfold Rel at *
  rw [show r=0 by omega,pow_zero,one_mul] at e
  rw [pow_one]
  omega

inductive Wins : ℕ → ℤ → ℕ → ℕ → ℕ → Prop where
  | endAt {u v} : Wins 0 0 u v 0
  | front {r b p q u v n} (l : p=u%2) (k : q=bit b p) (stay : p≤r+q)
      (tail : Wins (r+q-p) (jump r b p q) (shortcutStep u) (shortcutStep v) n) :
      Wins r b u v (n+1)
  | turn {r b p q u v n} (l : p=u%2) (k : q=bit b p) (sw : ¬p≤r+q)
      (tail : Wins 1 ((1-3*b)/2) (shortcutStep v) (shortcutStep u) n) :
      Wins r b u v (n+1)

theorem sound {r b u v n} (go : Wins r b u v n) (e : Rel r b u v) :
    shortcutStep^[n] u=shortcutStep^[n] v := by
  induction go with
  | endAt => unfold Rel at e;simp only [pow_zero,one_mul,add_zero] at e;simp;omega
  | front l k stay _ ih =>
    rw [iterate_succ_apply,iterate_succ_apply]
    exact ih (straight e l k stay)
  | turn l k sw _ ih =>
    rw [iterate_succ_apply,iterate_succ_apply]
    exact (ih (flip e l k sw)).symm

def Repaired (v n : ℕ) :=
  Wins 5 (-136) (x v) (shortcutStep^[29] (9*C v-1)) n

theorem merge {v n} (ok : Repaired v n) :
    shortcutStep^[n+29] (C v)=shortcutStep^[n+29] (9*C v-1) := by
  obtain ⟨a,b⟩:=start v
  rw [iterate_add_apply,iterate_add_apply,a]
  have e : Rel 5 (-136) (x v) (shortcutStep^[29] (9*C v-1)) := by
    unfold Rel
    rw [show (3:ℤ)^5=243 by decide]
    omega
  exact sound ok e

theorem paid {v n} (ok : Repaired v n) (W : ℕ → ℕ) : Row314CommonRank.Paid W (index v) := by
  refine .inl ⟨n+29,?_⟩
  rw [(chart v).1];exact merge ok

#print axioms straight
#print axioms flip
#print axioms sound
#print axioms paid
end CollatzConjecture.Carry39551Machine
