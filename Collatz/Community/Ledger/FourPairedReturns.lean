import Collatz.Community.Ledger.ProtectedRunReturnAlgebra

/-! Whole progressions from C4's 53-run search. A proof of both port
identities and the original two strict price inequalities, independent
of registration or any empirical convergence bound. -/
namespace CollatzConjecture.FourPairedReturns
open Function ProtectedRunReturnAlgebra
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

def advance : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a,b)
  | h+1, a, b => if a%2=0 then advance h (a/2) (b/2)
                   else advance h ((3*a+1)/2) (3*(b/2))

theorem advance_sound (h a b t : ℕ) (hv : 2^h ∣ b) :
    shortcutStep^[h] (a+b*t) = (advance h a b).1 + (advance h a b).2*t := by
  induction h generalizing a b with
  | zero => rfl
  | succ h ih =>
    obtain ⟨c,rfl⟩ := hv
    rw [pow_succ',mul_assoc 2 (2^h) c]
    let u := 2^h*c
    change shortcutStep^[h+1] (a+2*u*t) = (advance (h+1) a (2*u)).1 + (advance (h+1) a (2*u)).2*t
    have hx := two_mul_step (a+2*u*t)
    have hd : 2^h ∣ u := dvd_mul_right _ _
    rw [iterate_succ_apply,advance,show 2*u/2=u by omega]
    rw [show 2*u*t=2*(u*t) by ring] at hx ⊢
    split
    next ha =>
      rw [ite_eq_left (show Even (a+2*(u*t)) by rw [Nat.even_iff]; omega)] at hx
      rw [show shortcutStep (a+2*(u*t))=a/2+u*t by omega]
      exact ih _ _ hd
    next ha =>
      rw [ite_eq_right (show ¬Even (a+2*(u*t)) by rw [Nat.even_iff]; omega)] at hx
      have he : shortcutStep (a+2*(u*t))=(3*a+1)/2+3*u*t := by
        rw [mul_assoc 3]; omega
      rw [he]
      exact ih _ _ (dvd_mul_of_dvd_right hd 3)

def source (s : ℕ) := 273737926450+990677827584*s

def Paired (h x y : ℕ) : Prop :=
  0 < y ∧ 2^30*y < 2^65*x ∧
  shortcutStep^[24] x = shortcutStep^[h] y ∧
  shortcutStep^[24] (9*x-1) = shortcutStep^[h] (9*y-1)

theorem paired_of_equal (r d e h : ℕ) (hd : 0 < d)
    (hp : 2^30*d < 2^65*source r)
    (hq : 2^30*e < 2^65*(990677827584*19683))
    (hv : 2^h ∣ e)
    (h1 : advance 24 (source r) (990677827584*19683) = advance h d e)
    (h2 : advance 24 (9*source r-1) (9*(990677827584*19683)) = advance h (9*d-1) (9*e))
    (t : ℕ) : Paired h (source (r+19683*t)) (d+e*t) := by
  have hr : 0 < source r := by unfold source; omega
  rw [show source (r+19683*t)=source r+(990677827584*19683)*t by unfold source; ring]
  refine ⟨by omega,?_,?_,?_⟩
  · rw [mul_add,mul_add,← mul_assoc,← mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le hp (Nat.mul_le_mul_right t hq.le)
  · rw [advance_sound _ _ _ _ (by decide : 2^24 ∣ (990677827584:ℕ)*19683),
        advance_sound _ _ _ _ hv,h1]
  · have aux (a b : ℕ) (ha : 0 < a) : 9*(a+b*t)-1 = 9*a-1+9*b*t := by
      rw [mul_add,mul_assoc]; omega
    rw [aux _ _ hr,aux _ _ hd,
      advance_sound _ _ _ _ (by decide : 2^24 ∣ (9:ℕ)*(990677827584*19683)),
      advance_sound _ _ _ _ (dvd_mul_of_dvd_right hv 9),h2]

theorem paired_8327 (t : ℕ) :
    Paired 85 (source (8327+19683*t))
      (147300365326502762883614098+348170636049013202315378688*t) := by
  apply paired_of_equal
  all_goals decide +kernel

#print axioms paired_8327

theorem paired_16787 (t : ℕ) :
    Paired 85 (source (16787+19683*t))
      (296948466783325995703209874+348170636049013202315378688*t) := by
  apply paired_of_equal
  all_goals decide +kernel

#print axioms paired_16787

theorem paired_19262 (t : ℕ) :
    Paired 84 (source (19262+19683*t))
      (170364248232421715418301138+174085318024506601157689344*t) := by
  apply paired_of_equal
  all_goals decide +kernel

#print axioms paired_19262
theorem paired_12570 (t : ℕ) :
    Paired 81 (source (12570+19683*t))
      (13897148235398303092741522+21760664753063325144711168*t) := by
  apply paired_of_equal
  all_goals decide +kernel

#print axioms paired_12570
end CollatzConjecture.FourPairedReturns
