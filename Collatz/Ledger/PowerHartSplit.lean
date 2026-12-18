import Collatz.Ledger.PowerRayTernary
import Collatz.Ledger.PowerBoundaryBasin

/-!
# A finite recursion for comparisons of ternary units

An arm has the form 3^i n + a with i positive and a a ternary unit.
At an odd value the ordinary exponent is 1. The extra exponent q+1
is available under a recovery hypothesis. We use it only on one arm.
-/
namespace CollatzConjecture.PowerHart
open PowerBoundaryQuartet (total edge mark halves)
open PowerPairTransfer (Inv)
open PowerRayUniversal (Period)
noncomputable section
set_option maxRecDepth 54000
set_option maxHeartbeats 14000000

structure Arm where
  i : ℕ
  a : ℕ
  pos : 0 < i
  unit : a%3 ≠ 0

variable {P : ℕ → Prop} {s q p t r N : ℕ}

def Rule (P : ℕ → Prop) (q : ℕ) :=
  ∀ u, u%2=1 → u%3≠0 → (P u ↔ P (3^(q+1)*u+1))

theorem usual (inv : Inv P) : Rule P 0 := by
  intro u o _
  simpa only [zero_add,pow_one,add_comm] using PowerRayTernary.oddStep inv o

theorem extra (inv : Inv P) (g : Period P s) (l : s ≤ q+1) : Rule P q := by
  intro u _ h
  rw [Nat.add_comm _ 1]
  exact (PowerRayTernary.recover inv g _ l u h).symm

namespace Arm
variable (x : Arm)

def val (n : ℕ) := 3^x.i*n+x.a
def bit (r : ℕ) := x.val r%2
def rise (q r : ℕ) := (q+1)*x.bit r
def step (q r : ℕ) := (3^(x.rise q r)*x.val r+x.bit r)/2

theorem trit (n : ℕ) : x.val n%3≠0 := by
  obtain ⟨i,e⟩:=Nat.exists_eq_succ_of_ne_zero x.pos.ne'
  unfold val
  rw [e,pow_succ,show 3^i*3*n=3*(3^i*n) by ring]
  have:=x.unit
  omega

theorem pow_odd (n : ℕ) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

theorem bits (r : ℕ) : x.bit r=0 ∨ x.bit r=1 := by unfold bit;omega

theorem fair : x.bit 0+x.bit 1=1 := by
  simp only [bit,val,mul_zero,zero_add,mul_one]
  have:=pow_odd x.i
  omega

theorem rises (q : ℕ) : x.rise q 0 + x.rise q 1 = q+1 := by
  rw [rise,rise,←Nat.mul_add,fair,Nat.mul_one]

theorem equation (q r : ℕ) : 2*x.step q r=3^(x.rise q r)*x.val r+x.bit r := by
  unfold step
  have b : x.bit r = x.val r%2 := rfl
  have e : (3^(x.rise q r)*x.val r)%2=x.val r%2 := by
    rw [Nat.mul_mod,pow_odd,one_mul,Nat.mod_mod]
  omega

theorem step_unit (q r : ℕ) : x.step q r%3≠0 := by
  have e:=x.equation q r
  rcases x.bits r with a|a
  · rw [show x.rise q r=0 by simp [rise,a],pow_zero,one_mul,a] at e
    have:=x.trit r
    omega
  rw [show x.rise q r=q+1 by simp [rise,a],pow_succ,
      show 3^q*3*x.val r=3*(3^q*x.val r) by ring,a] at e
  omega

def child (q r : ℕ) : Arm :=
  ⟨x.i+x.rise q r,x.step q r,Nat.add_pos_left x.pos _,x.step_unit q r⟩

theorem shift (r n : ℕ) : x.val (2*n+r)=2*(3^x.i*n)+x.val r := by unfold val;ring

theorem doubled (q r n : ℕ) :
    2*(x.child q r).val n=3^(x.rise q r)*x.val (2*n+r)+x.bit r := by
  simp only [child,val]
  rw [pow_add,Nat.mul_add 2 _ (x.step q r),equation]
  unfold val
  ring

theorem labels (inv : Inv P) (rule : Rule P q) (r n : ℕ) :
    P (x.val (2*n+r)) ↔ P ((x.child q r).val n) := by
  rw [←halves inv ((x.child q r).val n),doubled]
  have o : x.val (2*n+r)%2=x.bit r := by rw [shift,bit];omega
  rcases x.bits r with a|a
  · simp [rise,a]
  rw [show x.rise q r=q+1 by simp [rise,a],a]
  exact rule _ (o.trans a) (x.trit _)

end Arm

variable (P : ℕ → Prop) (x y : Arm)

def loss (n : ℕ) := edge (P (x.val n)) (P (y.val n))
def frac (t : ℕ) : ℝ := (total (loss P x y) (2^t) : ℝ)/2^t
def bill (N : ℕ) : ℝ := ∑ t ∈ Finset.range N, frac P x y t

theorem total_pair (f g h : ℕ → ℕ) (e : ∀ n, f (2*n)=g n)
    (o : ∀ n, f (2*n+1)=h n) (k : ℕ) :
    total f (2*k)=total g k+total h k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2=2*k+1+1 by omega,total,total,e,o,ih,total,total]
    omega

theorem loss_symm : loss P x y=loss P y x := by
  funext n
  unfold loss edge
  rw [iff_comm (a:=P (x.val n))]

theorem bill_symm (N : ℕ) : bill P x y N=bill P y x N := by
  simp only [bill,frac,loss_symm P x y]

theorem loss_le (n : ℕ) : loss P x y n ≤ 1 := by
  unfold loss edge mark
  split <;> omega

theorem frac_bound (t : ℕ) : frac P x y t ≤ 1 := by
  have aux (k : ℕ) : total (loss P x y) k ≤ k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [total];have:=loss_le P x y k;omega
  unfold frac
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast aux (2^t)

theorem bill_le (N : ℕ) : bill P x y N ≤ N := by
  have:=Finset.sum_le_sum (s:=Finset.range N) (fun t _ => frac_bound P x y t)
  simpa [bill] using this

theorem bill_zero : bill P x y 0=0 := by simp [bill]

variable {P}

theorem fork (inv : Inv P) (a : Rule P q) (b : Rule P p) (r n : ℕ) :
    loss P x y (2*n+r)=loss P (x.child q r) (y.child p r) n := by
  unfold loss
  rw [propext (x.labels inv a r n),propext (y.labels inv b r n)]

theorem frac_succ (inv : Inv P) (a : Rule P q) (b : Rule P p) (t : ℕ) :
    frac P x y (t+1) = (frac P (x.child q 0) (y.child p 0) t+
      frac P (x.child q 1) (y.child p 1) t)/2 := by
  have h:=total_pair (loss P x y) (loss P (x.child q 0) (y.child p 0))
      (loss P (x.child q 1) (y.child p 1))
      (fun n => by simpa using fork x y inv a b 0 n) (fork x y inv a b 1) (2^t)
  unfold frac
  rw [pow_succ',h,Nat.cast_add,pow_succ']
  ring

theorem bill_succ (inv : Inv P) (a : Rule P q) (b : Rule P p) (N : ℕ) :
    bill P x y (N+1) ≤ 1+(bill P (x.child q 0) (y.child p 0) N+
      bill P (x.child q 1) (y.child p 1) N)/2 := by
  unfold bill
  rw [Finset.sum_range_succ']
  simp_rw [frac_succ x y inv a b]
  rw [←Finset.sum_div,Finset.sum_add_distrib]
  linarith [frac_bound P x y 0]

def Hit (P : ℕ → Prop) (x y : Arm) (t : ℕ) :=
  ∃ r, r<2^t ∧ ∀ n, P (x.val (2^t*n+r)) ↔ P (y.val (2^t*n+r))

theorem hit_zero (h : Hit P x y 0) (N : ℕ) : bill P x y N=0 := by
  obtain ⟨r,l,h⟩:=h
  rw [pow_zero] at l
  have z : loss P x y=fun _=>0 := by
    funext n
    have g:=h n
    simp only [show r=0 by omega,pow_zero,one_mul,add_zero] at g
    simp [loss,edge,mark,g]
  have v (i : ℕ) : total (fun _=>0) i=0 := by
    induction i <;> simp_all only [total,add_zero]
  simp [bill,frac,z,v]

theorem hit_succ (inv : Inv P) (h : Hit P x y (t+1)) :
    Hit P (x.child 0 0) (y.child 0 0) t ∨ Hit P (x.child 0 1) (y.child 0 1) t := by
  obtain ⟨r,l,h⟩:=h
  rw [pow_succ'] at l
  have a : Hit P (x.child 0 (r%2)) (y.child 0 (r%2)) t := by
    refine ⟨r/2,by omega,fun n=>?_⟩
    rw [←x.labels inv (usual inv),←y.labels inv (usual inv)]
    have e : 2*(2^t*n+r/2)+r%2=2^(t+1)*n+r := by
      rw [pow_succ',Nat.mul_assoc];omega
    rw [e]
    exact h n
  rcases show r%2=0 ∨ r%2=1 by omega with e|e
  · exact .inl (e ▸ a)
  exact .inr (e ▸ a)

#print axioms extra
#print axioms Arm.labels
#print axioms frac_succ
#print axioms bill_succ
#print axioms hit_zero
#print axioms hit_succ

end
end CollatzConjecture.PowerHart
