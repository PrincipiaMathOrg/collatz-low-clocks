import Collatz.Community.Ledger.RayFortyMenuControl
import Collatz.Community.Ledger.RayFortyClockRigidity
namespace CollatzConjecture.RayFortyRectangle
open RayFortyMenuControl (Node turn lower upper)
open Function
open private shortcutStep_add_double from Collatz.Ledger.MixedResiduesMore
open private exp_unique from Collatz.Community.Ledger.RayFortyClockRigidity
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
def physical (a : Node) (h w : ℕ) := a.1+2^h*3^a.2*w

theorem single (a : Node) (h w : ℕ) :
    shortcutStep (physical a (h+1) w)=physical (turn a) h w := by
  rcases a with ⟨y,k⟩
  change shortcutStep (y+2^(h+1)*3^k*w)=_
  rw [show y+2^(h+1)*3^k*w=y+2*(2^h*3^k*w) by rw [pow_succ];ring,shortcutStep_add_double]
  by_cases ev : y%2=0
  · have even := Nat.even_iff.mpr ev
    simp only [physical,turn,ev,ite_true,even,one_mul]
    rw [show shortcutStep y=y/2 from if_pos even]
  · have odd : ¬Even y := fun eq=>ev (Nat.even_iff.mp eq)
    simp only [physical,turn,ev,ite_false,odd,pow_succ]
    rw [show shortcutStep y=(3*y+1)/2 from if_neg odd]
    ring

theorem orbit (j h w : ℕ) (a : Node) :
    shortcutStep^[j] (physical a (j+h) w)=physical (turn^[j] a) h w := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [show j+1+h=(j+h)+1 by omega,iterate_succ_apply,single,ih,iterate_succ_apply]

private theorem turn_bound (a : Node) : (turn a).1+1 ≤ 3*(a.1+1) := by
  unfold turn
  split <;> simp only <;> omega

theorem intercept_bound (j : ℕ) (a : Node) : (turn^[j] a).1+1≤3^j*(a.1+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',pow_succ]
    exact (turn_bound _).trans ((Nat.mul_le_mul_left 3 ih).trans_eq (by ring))

private theorem odd3 (n : ℕ) : (3^n)%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

theorem distinct {a b : Node} (ha : a∈lower) (hb : b∈upper)
    {j k h w : ℕ} (jh : j≤h) (kh : k≤h)
    (aw : (turn^[j] a).1<w) (bw : (turn^[k] b).1<w) :
    shortcutStep^[j] (physical a h w)≠shortcutStep^[k] (physical b h w) := by
  intro eq
  have l := orbit j (h-j) w a
  have r := orbit k (h-k) w b
  rw [show j+(h-j)=h by omega] at l
  rw [show k+(h-k)=h by omega] at r
  rw [l,r] at eq
  let A:=turn^[j] a
  let B:=turn^[k] b
  let L:=2^(h-j)*3^A.2
  let R:=2^(h-k)*3^B.2
  change A.1+L*w=B.1+R*w at eq
  have ir := congrArg (fun n : ℕ=>n%w) eq
  change (A.1+L*w)%w=(B.1+R*w)%w at ir
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt aw,Nat.mod_eq_of_lt bw] at ir
  have lm : L*w=R*w := Nat.add_left_cancel (ir ▸ eq : B.1+L*w=B.1+R*w)
  have slopes : L=R := Nat.eq_of_mul_eq_mul_right (by omega : 0<w) lm
  have powers := exp_unique _ _ (odd3 A.2) (odd3 B.2) (h-j) (h-k) slopes
  have jk : j=k := by omega
  subst k
  have p : 3^A.2=3^B.2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) slopes
  have ex : A.2=B.2 := (Nat.pow_right_injective (by decide : 1<3)) p
  exact RayFortyMenuControl.all_clocks a b ha hb j (Prod.ext ir ex)

def bound (h : ℕ) := 3^h * 4000000000000

theorem missed {a b : Node} (ha : a∈lower) (hb : b∈upper) {j k h w : ℕ}
    (jh : j≤h) (kh : k≤h) (large : bound h≤w) :
    shortcutStep^[j] (physical a h w)≠shortcutStep^[k] (physical b h w) := by
  have smallL : ∀ y∈lower, y.1+1≤4000000000000 := by decide +kernel
  have smallR : ∀ y∈upper, y.1+1≤4000000000000 := by decide +kernel
  apply distinct ha hb jh kh
  · have p:=(intercept_bound j a).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) jh) (smallL a ha))
    exact lt_of_lt_of_le (Nat.lt_of_succ_le p) large
  · have p:=(intercept_bound k b).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) kh) (smallR b hb))
    exact lt_of_lt_of_le (Nat.lt_of_succ_le p) large

#print axioms missed
end CollatzConjecture.RayFortyRectangle
