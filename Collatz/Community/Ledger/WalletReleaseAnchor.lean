import Mathlib
namespace CollatzConjecture.WalletReleaseAnchor
set_option maxHeartbeats 450000
def run : List Bool → ℚ → ℚ
  | [],s=>s
  | t::w,s=>run w (if t then (3*s+1)/2 else s/2)

def ones (w : List Bool) : ℕ :=w.count true

theorem positive (w : List Bool) {s : ℚ} (h : 0<s) : 0<run w s :=by
  induction w generalizing s with
  | nil =>exact h
  | cons t w ih =>apply ih;cases t <;> simp <;> linarith

theorem away (w : List Bool) {s : ℚ} (all : ones w=w.length) (h : s≠ -1) :
    run w s≠ -1 :=by
  induction w generalizing s with
  | nil =>exact h
  | cons t w ih =>
    have le : ones w≤w.length := List.count_le_length ..
    cases t with
    | false =>simp [ones,List.count_cons] at all;unfold ones at le;omega
    | true =>
      apply ih
      · simpa [ones,List.count_cons] using all
      · simp only [if_true];intro eq;apply h;linarith

private theorem big {E F : ℕ} {a x y s : ℚ} (h : E≤F)
    (pos : 0<a-x) (pay : 0<y+(a-x))
    (eqn : (3:ℚ)^E*(s-y)=3^F*(a-x)) : 0<s :=by
  have inc : (3:ℚ)^E≤3^F := pow_le_pow_right₀ (by norm_num) h
  have cmp:=mul_le_mul_of_nonneg_right inc pos.le
  have lt:(0:ℚ)<3^E:=by positivity
  have cmp2 : (3:ℚ)^E*(a-x)≤3^E*(s-y) :=by linarith
  have diff : a - x ≤ s - y := (mul_le_mul_iff_right₀ lt).mp cmp2
  linarith

theorem minus_one (w : List Bool) {E F : ℕ} {x y s : ℚ}
    (pos : 0< -1-x) (pay : 0<y+(-1-x))
    (eqn : (3:ℚ)^E*(s-y)=3^F*(-1-x))
    (grade : E+w.length=F+ones w) : run w s≠ -1 :=by
  have le : ones w≤w.length :=List.count_le_length ..
  have hs:=big (a:=-1) (by omega : E≤F) pos pay eqn
  have out:=positive w hs
  linarith

theorem minus_two (w : List Bool) {E F : ℕ} {x y s : ℚ}
    (pos : 0< -2-x) (pay : 0<y+(-2-x)) (except : x≠1+3*y)
    (eqn : (3:ℚ)^E*(s-y)=3^F*(-2-x))
    (grade : E+(w.length-1)=F+ones w) :
    run w s≠if w=[] then -2 else -1 :=by
  have le : ones w≤w.length :=List.count_le_length ..
  by_cases ge:E≤F
  · have hs:=big (a:=-2) ge pos pay eqn
    have out:=positive w hs
    split <;> linarith
  · have ef:E=F+1:=by omega
    have nonempty : w≠[] :=by intro empty;subst w;simp [ones] at grade;omega
    rw [if_neg nonempty]
    apply away w (by omega)
    rw [ef,pow_succ] at eqn
    have cast : 3*(s-y)= -2-x :=by
      exact mul_left_cancel₀ (show (3:ℚ)^F≠0 by positivity) (by linarith only [eqn,show (3:ℚ)^F*3*(s-y)=(3:ℚ)^F*(3*(s-y)) by ring])
    intro h;apply except;linarith

def ys (x : ℤ) : List ℤ := if x∈([-5,-7,-10]:List ℤ) then [-1] else [-1,-5,-7,-10]
def phases : List ℤ := [-5,-7,-10,-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34]
theorem table : ∀ x∈phases,∀ y∈ys x,if x%2=0 then 0< -1-x ∧ 0<y+(-1-x)
    else 0< -2-x ∧ 0<y+(-2-x) ∧ x≠1+3*y :=by decide +kernel

#print axioms minus_one
#print axioms minus_two
#print axioms table
end CollatzConjecture.WalletReleaseAnchor
