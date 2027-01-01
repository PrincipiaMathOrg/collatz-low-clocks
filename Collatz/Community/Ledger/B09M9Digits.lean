import Collatz.Community.Ledger.B09M9Access

/-! An algebra of normalized affine labels. Its rules need neither a
path length bound nor a choice of search radius. -/
namespace CollatzConjecture.B09M9Digits
open B09BottomDescent B09ShiftRank AdjacentSmoothTransport B09M9Access
open B09NestedFork (nf scale)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem between {u : ℕ} (p : 0<u) :
    (P (3*u-1) ↔ P (u-1)) ∨ (P (3*u-1) ↔ P (9*u-1)) := by
  obtain ⟨q,o,f⟩ := B09ForkGraph.coupled inv u 1 0 p
  by_cases z : q%4=3
  · have h := f 0 (by simp [z])
    left
    change P (1*u-1) ↔ P (3*u-1) at h
    simpa only [one_mul] using h.symm
  · have h := f 1 (by norm_num;omega)
    right
    exact h

theorem digit (x d : ℕ) (r : d=1 ∨ d=2) :
    (P (3*x+d) ↔ P x) ∨ (P (3*x+d) ↔ P (9*x+4*d)) := by
  rcases r with rfl|rfl
  · have f := between inv (u:=2*x+1) (by omega)
    rw [show 3*(2*x+1)-1=2*(3*x+1) by omega,
      show 2*x+1-1=2*x by omega,show 9*(2*x+1)-1=2*(9*x+4*1) by omega,
      double_label inv,double_label inv,double_label inv] at f
    exact f
  have f := between inv (u:=x+1) (by omega)
  rw [show 3*(x+1)-1=3*x+2 by omega,show x+1-1=x by omega,
    show 9*(x+1)-1=9*x+4*2 by omega] at f
  exact f

/-- Generate the least collection from low values, rank comparisons
in either direction, and the two last-digit alternatives. -/
inductive Lit (a m : ℕ) : Form → Prop
  | seed (c k l : ℕ) (p : 0<c) (h : 48*c<b9 a)
      (b : 48*(2^k*3^l) ≤ 294912*2^m) : Lit a m (nf k c (3^l))
  | forward (c k l : ℕ) (ok : B09M9Descent.valid a (2^m) c k l=true)
      (pre : Lit a m (nf k c (3^l))) : Lit a m (nf k (9*c-1) (9*3^l))
  | backward (c k l : ℕ) (ok : B09M9Descent.valid a (2^m) c k l=true)
      (pre : Lit a m (nf k (9*c-1) (9*3^l))) : Lit a m (nf k c (3^l))
  | fork (x d s : ℕ) (r : d=1 ∨ d=2) (lo : Lit a m (x,s))
      (hi : Lit a m (9*x+4*d,9*s)) : Lit a m (3*x+d,3*s)

theorem sound {a m : ℕ} {v : Form} (t : ℕ) (h : Lit a m v)
    (paid : Below P (b9 (a+2^m*t))) (iv : Interval P (b9 (a+2^m*t))) :
    P (value v t) ↔ P 1 := by
  induction h with
  | seed c k l p g b =>
    rw [←scale inv k c]
    apply iv _ (by omega)
    have u := Nat.mul_le_mul_right t b
    rw [mul_assoc 48,mul_assoc 294912] at u
    unfold b9 at *
    rw [mul_add 48,mul_add 294912]
    omega
  | forward c k l ok _ ih => exact (B09M9Descent.prior inv paid ok).symm.trans ih
  | backward c k l ok _ ih => exact (B09M9Descent.prior inv paid ok).trans ih
  | fork x d s r _ _ lo hi =>
    have g := digit inv (x+s*t) d r
    rw [show 3*(x+s*t)+d=3*x+d+3*s*t by ring,show 9*(x+s*t)+4*d=9*x+4*d+9*s*t by ring] at g
    rcases g with g|g
    · exact g.trans lo
    exact g.trans hi

theorem endpoint {a m : ℕ} (t : ℕ)
    (h : Lit a m (nf m (48340+59049*a) 59049))
    (paid : Below P (b9 (a+2^m*t))) (iv : Interval P (b9 (a+2^m*t))) :
    P (48340+59049*(a+2^m*t)) ↔ P 1 := by
  rw [show 48340+59049*(a+2^m*t)=48340+59049*a+2^m*59049*t by ring,scale inv m]
  exact sound inv t h paid iv

theorem other {a m : ℕ} (t : ℕ)
    (h : Lit a m (nf m (48341+59049*a) 59049))
    (paid : Below P (b9 (a+2^m*t))) (iv : Interval P (b9 (a+2^m*t))) :
    P (48341+59049*(a+2^m*t)) ↔ P 1 := by
  rw [show 48341+59049*(a+2^m*t)=48341+59049*a+2^m*59049*t by ring,scale inv m]
  exact sound inv t h paid iv

end CollatzConjecture.B09M9Digits
