import Collatz.Community.Ledger.B09RunRank

namespace CollatzConjecture.B09GapPull
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000


variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)
private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

/-- Coordinates are shifted so the two-step exponent change has no constant term. -/
def G (P : ℕ → Prop) (y : ℕ) := P (y-7) ↔ P (y-10)

theorem original (j : ℕ) : Q P (b9 j) ↔ G P (2*b9 j+7) := by
  unfold G Q
  rw [Nat.add_sub_cancel,double_label inv]
  apply iff_congr Iff.rfl
  unfold b9
  rw [show 9*(241426+294912*j)-1=2172833+2^14*162*j by omega,
      show 2*(241426+294912*j)+7-10=482849+2^15*18*j by omega]
  exact (nf inv 14 2172833 162 96680 118098 j (by decide +kernel)).trans
    (nf inv 15 482849 18 96680 118098 j (by decide +kernel)).symm

theorem shrink (u : ℕ) (h : 2≤u) : G P (9*u) ↔ G P (8*u) := by
  symm
  unfold G
  rw [show 8*u-7=9+2^3*1*(u-2) by omega,show 8*u-10=6+2^3*1*(u-2) by omega,
      show 9*u-7=11+9*(u-2) by omega,show 9*u-10=8+9*(u-2) by omega]
  exact iff_congr (nf inv 3 9 1 11 9 _ (by decide +kernel))
    (nf inv 3 6 1 8 9 _ (by decide +kernel))

theorem chain (d u : ℕ) (h : 2≤u) : G P (9^d*u) ↔ G P (8^d*u) := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    have e : 2 ≤ 9^d*u := le_trans h (Nat.le_mul_of_pos_left _ (by positivity))
    rw [pow_succ' 9,mul_assoc,shrink inv _ e,mul_left_comm 8,ih (8*u) (by omega),
      pow_succ 8,mul_assoc]

theorem first (t : ℕ) : Q P (91+2304*t) ↔ G P (270+6561*t) := by
  unfold Q G
  rw [show 9*(91+2304*t)-1=818+2^8*81*t by omega,
      show 270+6561*t-7=263+6561*t by omega,show 270+6561*t-10=260+6561*t by omega]
  exact iff_congr (nf inv 8 91 9 263 6561 t (by decide +kernel))
    (nf inv 8 818 81 260 6561 t (by decide +kernel))

theorem second (t : ℕ) : Q P (667+2304*t) ↔ G P (1910+6561*t) := by
  unfold Q G
  rw [show 9*(667+2304*t)-1=6002+2^8*81*t by omega,
      show 1910+6561*t-7=1903+6561*t by omega,show 1910+6561*t-10=1900+6561*t by omega]
  exact iff_congr (nf inv 8 667 9 1903 6561 t (by decide +kernel))
    (nf inv 8 6002 81 1900 6561 t (by decide +kernel))

theorem pull {j d u : ℕ} (eq : 2*b9 j+7=9^d*u) (lo : 2≤u) :
    Q P (b9 j) ↔ G P (8^d*u) := by rw [original inv,eq,chain inv d u lo]

theorem earlier {j d u : ℕ} (eq : 2*b9 j+7=9^d*u)
    (endpt : (8^d*u)%6561=270 ∨ (8^d*u)%6561=1910) :
    ∃ c, 0<c ∧ Bottom c ∧ 729*c<512*b9 j ∧ (Q P (b9 j) ↔ Q P c) := by
  have h : 8^d*u ≤ 2*b9 j+7 := by
    rw [eq]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have p : 2 ≤ u := by
    by_contra! hu
    have odd : 2*b9 j+7>1 := by omega
    have one : u=1 := by
      by_contra no
      rw [show u=0 by omega,mul_zero] at eq
      omega
    rw [one,mul_one] at eq
    have r : 9^d%8=1 := by rw [Nat.pow_mod];norm_num
    unfold b9 at eq
    omega
  rw [pull inv eq p]
  rcases endpt with e|e
  · obtain ⟨t,ht⟩ : ∃ t,8^d*u=270+6561*t := ⟨8^d*u/6561,by omega⟩
    refine ⟨91+2304*t,by omega,Or.inl (by omega),by omega,?_⟩
    rw [ht,first inv]
  · obtain ⟨t,ht⟩ : ∃ t,8^d*u=1910+6561*t := ⟨8^d*u/6561,by omega⟩
    refine ⟨667+2304*t,by omega,Or.inl (by omega),by omega,?_⟩
    rw [ht,second inv]

theorem close {j d u : ℕ} (eq : 2*b9 j+7=9^d*u)
    (endpt : (8^d*u)%6561=270 ∨ (8^d*u)%6561=1910)
    (paid : Paid P (b9 j)) : Q P (b9 j) := by
  obtain ⟨c,a,b,l,f⟩ := earlier inv eq endpt
  exact f.mpr (paid c a b (by omega))

#print axioms earlier
#print axioms close
end CollatzConjecture.B09GapPull
