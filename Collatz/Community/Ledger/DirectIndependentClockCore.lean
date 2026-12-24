import Collatz.Community.Ledger.DirectCountSensitiveBalance

namespace CollatzConjecture.DirectIndependentClockCore
open Function PureDirectArbitraryShrink

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem base_le {a b : ℕ} (h : a ≤ b) (q : ℕ) : a^q ≤ b^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ]; exact Nat.mul_le_mul ih h

private theorem exp_le (a m n : ℕ) (ha : 0<a) (h : m ≤ n) : a^m ≤ a^n := by
  rw [show n=m+(n-m) by omega,pow_add]
  have hp : 1 ≤ a^(n-m) := by
    have hh : 0<a^(n-m) := by positivity
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (a^m) hp

private theorem mul_cancel_le {a b c : ℕ} (hc : 0<c) (h : a*c ≤ b*c) : a ≤ b := by
  by_contra! hn
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hn hc)

private theorem mul_cancel_lt {a b c : ℕ} (h : a*c < b*c) : a<b := by
  by_contra! hn
  exact (not_lt_of_ge (Nat.mul_le_mul_right c hn)) h

/-- Eliminate a common smaller caller using just the two slopes and
the count-sensitive carry bounds. The two cross-products are close,
and a nonzero gap must be paid by the carries. -/
theorem carry_gap {A D s u E F B C g : ℕ}
    (hc : 0<C) (hb : 0<B)
    (lo : s*C ≤ A*B) (hi : u*(9*C-1) ≤ D*(9*B-1))
    (lc : A*(B+1) ≤ s*(C+E))
    (uc : D*((9*B-1)+1) ≤ u*(9*C-1+F))
    (lr : 4*(s*E) ≤ A*B) (ur : 4*(u*F) ≤ D*B)
    (gap : u*A+g ≤ s*D ∨ s*D+g ≤ u*A)
    (ep : 1 ≤ E) :
    2*(u*A) ≤ 3*(s*D) ∧ 2*(s*D) ≤ 3*(u*A) ∧
      (9*g*B ≤ 10*s*u*E ∨ 9*g*B ≤ 10*s*u*F) := by
  have hL : A*B+A ≤ s*C+s*E := by simpa only [Nat.mul_add,Nat.mul_one] using lc
  have hU : 9*(D*B) ≤ 9*(u*C)+u*F := calc
    _ = D*((9*B-1)+1) := by rw [show (9*B-1)+1=9*B by omega];ring
    _ ≤ u*(9*C-1+F) := uc
    _ ≤ u*(9*C+F) := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sub_le _ _) _)
    _ = _ := by ring
  have U8 : 8*(u*C) ≤ 9*(D*B) := calc
    _ = u*(8*C) := by ring
    _ ≤ u*(9*C-1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ D*(9*B-1) := hi
    _ ≤ D*(9*B) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := by ring
  have L3 : 3*(A*B) ≤ 4*(s*C) := by omega
  have U2 : 2*(D*B) ≤ 3*(u*C) := by omega
  have h1 : (2*(u*A))*B ≤ (3*(s*D))*B := by
    have h := Nat.mul_le_mul_left (8*u) L3
    have k := Nat.mul_le_mul_left (4*s) U8
    nlinarith only [h,k]
  have h2 : (2*(s*D))*B ≤ (3*(u*A))*B := by
    have h := Nat.mul_le_mul_left s U2
    have k := Nat.mul_le_mul_left (3*u) lo
    nlinarith only [h,k]
  refine ⟨mul_cancel_le hb h1,mul_cancel_le hb h2,?_⟩
  rcases gap with gap|gap
  · right
    have h := Nat.mul_le_mul_left s hU
    have k := Nat.mul_le_mul_left (9*u) lo
    have j := Nat.mul_le_mul_right (9*B) gap
    have hgap : 9*g*B ≤ s*u*F := by nlinarith only [h,k,j]
    calc
      _ ≤ s*u*F := hgap
      _ ≤ 10*(s*u*F) := by omega
      _ = _ := by ring
  · left
    have h := Nat.mul_le_mul_left (9*u) hL
    have k : 9*(u*C) ≤ 9*(D*B)+u := calc
      _ = u*(9*C) := by ring
      _ = u*((9*C-1)+1) := by rw [show (9*C-1)+1=9*C by omega]
      _ = u*(9*C-1)+u := by ring
      _ ≤ D*(9*B-1)+u := Nat.add_le_add_right hi _
      _ ≤ D*(9*B)+u := Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _
      _ = _ := by ring
    have ks := Nat.mul_le_mul_left s k
    have j := Nat.mul_le_mul_right (9*B) gap
    have he : s*u ≤ s*u*E := by simpa only [mul_one] using Nat.mul_le_mul_left (s*u) ep
    nlinarith only [h,ks,j,he]

/-- Arithmetic obstruction from an ordered unequal dyadic/ternary
slope pair: the near ratio and normalized carry gap bound B. -/
theorem ordered_gap_power {m v r n B : ℕ} (hv : v ≤ m) (hr : 0<r)
    (hn : 0<n) (ratio : 3^n ≤ 2^(r+1))
    (gap : 9*B*2^(v+n) ≤ 10*3^(v+n)*2^r) :
    B^65 ≤ (2:ℕ)^(89*(m+r)+34) := by
  let w := v+n
  have hg : (9*B*2^w)^65 ≤ (10*3^w*2^r)^65 := base_le gap 65
  simp only [mul_pow] at hg
  have h3 : ((3:ℕ)^w)^65 = (3^41)^w*3^(24*w) := by
    rw [←pow_mul,←pow_mul (3:ℕ) 41 w,←pow_add]
    congr 1
    omega
  have h3' : ((3:ℕ)^w)^65 ≤ (2^w)^65*3^(24*w) := by
    rw [h3]
    have h := base_le (by decide +kernel : (3:ℕ)^41 ≤ 2^65) w
    rw [←pow_mul (2:ℕ) 65 w,show 65*w=w*65 by omega,pow_mul (2:ℕ)] at h
    exact Nat.mul_le_mul_right _ h
  have hcancel : 9^65*B^65*(2^w)^65 ≤ (10^65*3^(24*w)*(2^r)^65)*(2^w)^65 := calc
    _ ≤ 10^65*(3^w)^65*(2^r)^65 := hg
    _ ≤ 10^65*((2^w)^65*3^(24*w))*(2^r)^65 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3')
    _ = _ := by ring
  have hB := mul_cancel_le (by positivity : 0<((2:ℕ)^w)^65) hcancel
  have hv' : (3:ℕ)^(24*v) ≤ 2^(39*v) := by
    rw [pow_mul,pow_mul]
    exact base_le (by decide +kernel) v
  have hn' : (3:ℕ)^(24*n) ≤ 2^(24*(r+1)) := by
    rw [show 24*n=n*24 by omega,show 24*(r+1)=(r+1)*24 by omega,pow_mul,pow_mul]
    exact base_le ratio 24
  have hw' : (3:ℕ)^(24*w) ≤ 2^(39*v+24*(r+1)) := by
    rw [show 24*w=24*v+24*n by dsimp [w];omega,pow_add,pow_add]
    exact Nat.mul_le_mul hv' hn'
  have hpow : 10^65*3^(24*w)*(2^r)^65 ≤ (9:ℕ)^65*2^(89*(m+r)+34) := calc
    _ ≤ (9^65*2^10)*2^(39*v+24*(r+1))*(2^r)^65 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide +kernel) hw')
    _ = 9^65*2^(39*v+89*r+34) := by
      rw [←pow_mul (2:ℕ) r 65]
      calc
        _ = 9^65*(2^10*2^(39*v+24*(r+1))*2^(r*65)) := by ring
        _ = _ := by rw [←pow_add,←pow_add];congr 2;omega
    _ ≤ _ := Nat.mul_le_mul_left _ (exp_le 2 _ _ (by decide) (by omega))
  have hb := hB.trans hpow
  rw [show (9:ℕ)^65*B^65=B^65*9^65 by ring,show (9:ℕ)^65*2^(89*(m+r)+34)=2^(89*(m+r)+34)*9^65 by ring] at hb
  exact mul_cancel_le (by positivity) hb

#print axioms carry_gap
#print axioms ordered_gap_power
end CollatzConjecture.DirectIndependentClockCore
