import Collatz.Community.Ledger.B09ShiftCenter

/-! Three linked signed offsets on the entire plus branch.
The slowest expanding one yields a test at every power of 2048. -/
namespace CollatzConjecture.B09NegativeCarry
open B09BottomDescent B09NestedFork B09ShiftCenter AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 3200000

theorem growth {n w : ℕ} (hw : n≤10*w) : 2187^n ≤ 2048^n*2^w := by
  have p : 2187^(10*w) ≤ 2048^(10*w)*2^w := by
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2048^(10*w-n))
  calc
    2187^n*2048^(10*w-n) ≤ 2187^n*2187^(10*w-n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2187^(10*w) := by rw [←pow_add,Nat.add_sub_of_le hw]
    _ ≤ 2048^(10*w)*2^w := p
    _ = 2048^n*2^w*2048^(10*w-n) := by
      rw [mul_right_comm,←pow_add,Nat.add_sub_of_le hw]

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem link (i c p a b : ℕ) (ops : List Op) {x y : ℕ}
    (ok : verify (j 4) (2^21) (c,p) (a,b) [] (.path ops)=true)
    (hx : x=c+p*i) (hy : y=a+b*i) (paid : Paid P (h (4+32*i))) : P x ↔ P y := by
  unfold h at paid
  rw [show j (4+32*i)=j 4+2^21*i by unfold j;omega] at paid
  rw [hx,hy]
  exact sound inv (x:=(c,p)) (y:=(a,b)) (t:=i) paid (by simp [Knows]) ok

theorem linked (i : ℕ) (paid : Paid P (h (4+32*i))) :
    (P (243*A i-1) ↔ P (243*A i-10)) ∧
    (P (243*A i-10) ↔ P (729*A i-37)) := by
  constructor
  · exact link inv i 36093928211 282429536481 36093928202 282429536481
      [.row 23738744818 20 11] (by decide +kernel) (by unfold A;omega) (by unfold A;omega) paid
  · exact link inv i 36093928202 282429536481 108281784599 847288609443
      [.row 14259329659 5 20] (by decide +kernel) (by unfold A;omega) (by unfold A;omega) paid

theorem slow (i : ℕ) (paid : Paid P (h (4+32*i))) :
    Plus P i ↔ (P (729*A i-37) ↔ P 1) := by
  obtain ⟨a,b⟩ := linked inv i paid
  rw [(plusCore inv i paid).1,HitOne,show 2*U i=2^5*A i by unfold U;omega,
    shortcutLabel_two_pow_mul_sub_one inv,show 3^5=243 by decide,a,b]

theorem loop (n q : ℕ) (hq : 0<q) :
    P (729*(2048^n*q)-37) ↔ P (729*(2187^n*q)-37) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    let z := 2048^n*q
    have hz : 0<z := by unfold z;positivity
    have h0 := scale inv 11 1492955 729 (z-1)
    rw [show nf 11 1492955 729=(1594286,1594323) by decide +kernel,
      show 1492955+2^11*729*(z-1)=729*(2048*z)-37 by omega,
      show value (1594286,1594323) (z-1)=729*(2187*z)-37 by unfold value;dsimp;omega] at h0
    rw [pow_succ' 2048,mul_assoc,pow_succ 2187,mul_assoc]
    refine h0.trans ?_
    unfold z
    rw [mul_left_comm 2187]
    exact ih (2187*q) (by omega)

theorem allDepths {i n q w : ℕ} (paid : Paid P (h (4+32*i)))
    (e : A i=2048^n*q) (hw : n≤10*w) (bits : 2^(12+w) ∣ 729*(2187^n*q)-37) :
    Plus P i := by
  have pos : 0<q := by
    by_contra! g
    rw [show q=0 by omega,mul_zero] at e
    unfold A at e;omega
  rw [slow inv i paid,e,loop inv n q pos]
  obtain ⟨y,hy⟩ := bits
  rw [hy,shortcutLabel_two_pow_mul inv]
  have v : 0<2187^n*q := by positivity
  have py : 0<y := by
    by_contra! l
    rw [show y=0 by omega,mul_zero] at hy
    omega
  apply interval inv paid py
  have lo : 532*(2048^n*q)<h (4+32*i) := by rw [←e];unfold A h b9 j;omega
  have g := Nat.mul_le_mul_right q (growth hw)
  rw [mul_right_comm (2048^n)] at g
  apply lt_of_le_of_lt _ lo
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^w)
  rw [pow_add,pow_succ 2 11] at hy
  rw [mul_assoc] at hy
  rw [mul_assoc,mul_assoc,mul_comm y]
  omega

end CollatzConjecture.B09NegativeCarry
