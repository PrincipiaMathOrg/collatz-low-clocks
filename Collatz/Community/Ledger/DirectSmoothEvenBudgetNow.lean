import Collatz.Community.Ledger.PreparedDebtConstructiveNow

namespace CollatzConjecture.DirectSmoothEvenBudgetNow
open Function PreparedDebtConstructiveNow
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

private theorem cnt_le (w : List Bool) : w.count true≤w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp <;> omega

private theorem cancel_right {a b c : ℕ} (hc : 0<c) (h : a*c≤b*c) : a≤b := by
  by_contra! bad
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right bad hc)

private theorem pow2_le_pow3 (n : ℕ) : (2:ℕ)^n≤3^n := by
  exact Nat.pow_le_pow_left (by decide) _

private theorem pow_split {n m : ℕ} (h : m≤n) (b : ℕ) :
    b^n=b^m*b^(n-m) := by rw [←pow_add,Nat.add_sub_of_le h]

private theorem pow_lt_left {a b n : ℕ} (hab : a<b) (hn : 0<n) : a^n<b^n := by
  cases n with
  | zero => omega
  | succ k =>
    have h : a^k≤b^k := Nat.pow_le_pow_left hab.le _
    have bp : 0<b^k := Nat.pow_pos (by omega)
    calc
      _ = a^k*a := pow_succ _ _
      _ ≤ b^k*a := Nat.mul_le_mul_right _ h
      _ < b^k*b := Nat.mul_lt_mul_of_pos_left hab bp
      _ = _ := (pow_succ _ _).symm

private theorem pow2_lt_exp {m n : ℕ} (h : m<n) : (2:ℕ)^m<2^n := by
  have q : (2:ℕ)^(m+1)≤2^n := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at q
  have p := Nat.two_pow_pos m
  omega

/-- The gain bound uses the actual even count, not the physical clock. -/
theorem gain (w : List Bool) :
    S w+2^w.length ≤ 2^(w.length-w.count true)*3^w.count true := by
  induction w with
  | nil => simp [S,triplingShortcutWordConstant]
  | cons b w ih =>
    have co := cnt_le w
    cases b
    · rw [show (false::w).count true=w.count true by simp,List.length_cons,
        show w.length+1-w.count true=(w.length-w.count true)+1 by omega,pow_succ,pow_succ]
      change 2*S w+2^w.length*2≤2^(w.length-w.count true)*2*3^w.count true
      nlinarith only [ih]
    · rw [show (true::w).count true=w.count true+1 by simp,List.length_cons,
        show w.length+1-(w.count true+1)=w.length-w.count true by omega,pow_succ,pow_succ]
      change 3^w.count true+2*S w+2^w.length*2≤2^(w.length-w.count true)*(3^w.count true*3)
      have pd : 1≤(2:ℕ)^(w.length-w.count true) := Nat.two_pow_pos _
      have p := Nat.mul_le_mul_right (3^w.count true) pd
      simp only [one_mul] at p
      nlinarith only [ih,p]

/-- Ratio inequality extracted from the actual affine presentation and
a bound on the normalized successor cofactor. -/
theorem lead_ratio (X y o e v A : ℕ)
    (lo : 3^o*X≤2^(o+e)*(y+1))
    (buy : 2^v*(y+1)≤2^A*3^v) :
    2^(v-o)*X≤2^(A+e)*3^(v-o) := by
  have z : (2:ℕ)^v*3^o*X≤2^(o+e)*2^A*3^v := calc
    _ = 2^v*(3^o*X) := by ring
    _ ≤ 2^v*(2^(o+e)*(y+1)) := Nat.mul_le_mul_left _ lo
    _ = 2^(o+e)*(2^v*(y+1)) := by ring
    _ ≤ 2^(o+e)*(2^A*3^v) := Nat.mul_le_mul_left _ buy
    _ = _ := by ring
  by_cases hv : o≤v
  · let g := v-o
    have ev : v=o+g := by dsimp [g];omega
    have zz : (2^g*X)*(2^o*3^o)≤(2^(A+e)*3^g)*(2^o*3^o) := calc
      _ = 2^v*3^o*X := by rw [ev,pow_add];ring
      _ ≤ 2^(o+e)*2^A*3^v := z
      _ = _ := by rw [ev];simp only [pow_add];ring
    exact cancel_right (by positivity) zz
  · let g := o-v
    have eo : o=v+g := by dsimp [g];omega
    have zv : (3^g*X)*(2^v*3^v)≤(2^(A+e)*2^g)*(2^v*3^v) := calc
      _ = 2^v*3^o*X := by rw [eo,pow_add];ring
      _ ≤ 2^(o+e)*2^A*3^v := z
      _ = _ := by rw [eo];simp only [pow_add];ring
    have j := cancel_right (by positivity) zv
    have jj : X*2^g≤2^(A+e)*2^g := calc
      _ = 2^g*X := by ring
      _ ≤ 3^g*X := Nat.mul_le_mul_right _ (pow2_le_pow3 g)
      _ ≤ _ := j
    have hx := cancel_right (Nat.two_pow_pos g) jj
    simpa only [show v-o=0 by omega,pow_zero,one_mul,mul_one] using hx

/-- Every nonzero difference of multiples of m has absolute magnitude >=m. -/
private theorem separated_mult (m L R : ℕ) (hm : 0 < m)
    (hL : m ∣ L) (hR : m ∣ R) (hne : L ≠ R) :
    m ≤ L-R ∨ m ≤ R-L := by
  obtain ⟨i,hi⟩ := hL
  obtain ⟨j,hj⟩ := hR
  have hn : i≠j := by intro eq;apply hne;rw [hi,hj,eq]
  rcases lt_or_gt_of_ne hn with hil|hjl
  · right
    rw [hi,hj,←Nat.mul_sub_left_distrib]
    have h : 1 ≤ j - i := by omega
    simpa only [mul_one] using Nat.mul_le_mul_left m h
  · left
    rw [hi,hj,←Nat.mul_sub_left_distrib]
    have h : 1 ≤ i - j := by omega
    simpa only [mul_one] using Nat.mul_le_mul_left m h

private theorem pow_dvd {m n : ℕ} (h : m≤n) (b : ℕ) : b^m∣b^n :=
  ⟨b^(n-m),pow_split h b⟩

/-- Direct endpoints: if the even budget is not already enormous, the
ternary part of the successor above the source odd count is small. -/
theorem val_bound (p d H o e S0 y u v c : ℕ)
    (hp : 2^e<3^p) (hd : 0<d) (ed : 2*d≤2^e)
    (hH : 0<H) (hh : H=o+e) (dp : d≤3^p)
    (id : 3^o*(3^p-d)+S0=2^H*y)
    (sg : S0+2^H≤2^e*3^o) (shape : y+1=c*2^u*3^v) :
    3^(v-o)≤2^e := by
  have tr : (2:ℕ)^H*(y+1)+3^o*d=3^(p+o)+S0+2^H := by
    have a := congrArg (fun n : ℕ => 3^o*n) (Nat.sub_add_cancel dp)
    rw [Nat.mul_add] at a
    rw [pow_add]
    nlinarith only [a,id]
  let L := (2:ℕ)^H*(y+1)
  let R := (3:ℕ)^(p+o)
  have neg : R-L<2^e*3^o := by
    have h := Nat.mul_le_mul_right (3^o) ed
    have pos : 0<3^o := by positivity
    change L+3^o*d=R+S0+2^H at tr
    have hd2 : 2*(3^o*d)≤2^e*3^o := by
      rw [show 2*(3^o*d)=(2*d)*3^o by ring];exact h
    have zd : 0<3^o*d := Nat.mul_pos pos hd
    have rr : R≤3^o*d+L := calc
      _ ≤ R+S0+2^H := (Nat.le_add_right R S0).trans (Nat.le_add_right _ _)
      _ = L+3^o*d := tr.symm
      _ = _ := by ac_rfl
    have ss : R-L≤3^o*d := Nat.sub_le_iff_le_add.mpr rr
    exact ss.trans_lt (by omega)
  have plus : L-R<2^e*3^o := by
    change L+3^o*d=R+S0+2^H at tr
    have zd : 0<3^o*d := Nat.mul_pos (by positivity) hd
    dsimp [L,R] at tr ⊢
    omega
  have ne : L≠R := by
    have h2 : 2∣L := by
      unfold L
      exact dvd_mul_of_dvd_left (by simpa only [pow_one] using (pow_dvd (by omega : 1≤H) 2)) _
    have odd : R%2=1 := by dsimp [R];exact Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
    intro eq
    rw [eq] at h2
    obtain ⟨i,hi⟩ := h2
    omega
  let m := min v (p+o)
  have dv : 3^m∣L := by
    dsimp [L]
    rw [shape]
    apply dvd_mul_of_dvd_right
    exact dvd_mul_of_dvd_right (pow_dvd (Nat.min_le_left _ _) 3) _
  have dr : 3^m∣R := pow_dvd (Nat.min_le_right _ _) 3
  have hm : (3:ℕ)^m<2^e*3^o := by
    rcases separated_mult _ L R (by positivity) dv dr ne with h|h <;> omega
  have hR : 2^e*3^o<3^(p+o) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hp (by positivity)
  have mm : m<p+o := by
    by_contra! bad
    have hpw : (3:ℕ)^(p+o)≤3^m := Nat.pow_le_pow_right (by decide) bad
    omega
  have mv : m=v := by
    dsimp [m] at mm ⊢
    omega
  rw [mv] at hm
  by_cases vv : o≤v
  · rw [pow_split vv 3] at hm
    have z : (3:ℕ)^(v-o)*3^o≤2^e*3^o := by
      rw [mul_comm (3^(v-o))];exact hm.le
    exact cancel_right (by positivity) z
  · rw [show v-o=0 by omega,pow_zero]
    exact Nat.two_pow_pos e

/-- Exact rational-power comparison without logarithms. -/
theorem rational_budget (X A e g : ℕ)
    (ratio : 2^g*X≤2^(A+e)*3^g) (vg : 3^g≤2^e) :
    X^323≤2^(323*A+443*e) := by
  have e1 : (2:ℕ)^(19*g)≤2^(12*e) := calc
    _ = (2^19)^g := by rw [pow_mul]
    _ ≤ (3^12)^g := Nat.pow_le_pow_left (by decide) _
    _ = (3^g)^12 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 12 g]
    _ ≤ (2^e)^12 := Nat.pow_le_pow_left vg _
    _ = _ := by rw [←pow_mul,Nat.mul_comm e 12]
  have ge : 19*g≤12*e := by
    by_contra! bad
    have z : (2:ℕ)^(12*e)<2^(19*g) := pow2_lt_exp bad
    omega
  have q : (3:ℕ)^(323*g)≤2^(323*g+120*e) := calc
    _ = (3^17)^(19*g) := by rw [←pow_mul];congr 1;omega
    _ ≤ (2^27)^(19*g) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(323*g+190*g) := by rw [←pow_mul];congr 1;omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have mulh := Nat.pow_le_pow_left ratio 323
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul] at mulh
  have mulh' : X^323*2^(323*g)≤2^(323*A+443*e)*2^(323*g) := calc
    _ = 2^(g*323)*X^323 := by rw [Nat.mul_comm 323 g,mul_comm]
    _ ≤ 2^((A+e)*323)*3^(g*323) := mulh
    _ ≤ 2^((A+e)*323)*2^(323*g+120*e) := by rw [Nat.mul_comm g 323];exact Nat.mul_le_mul_left _ q
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega
  exact cancel_right (by positivity) mulh'

theorem linear_budget (p d A e : ℕ) (big : 2*d<3^p)
    (h : (3^p-d)^323≤2^(323*A+443*e)) :
    6137*p<5316*e+3876*(A+1) := by
  have z : (3:ℕ)^p<2*(3^p-d) := by omega
  have u := pow_lt_left z (by decide : 0<323*12)
  rw [mul_pow] at u
  have v := Nat.pow_le_pow_left h 12
  have v' : ((3:ℕ)^p-d)^(323*12)≤2^((323*A+443*e)*12) := by
    simpa only [←pow_mul] using v
  have r : (3:ℕ)^(3876*p)<2^(5316*e+3876*(A+1)) := calc
    _ = ((3:ℕ)^p)^(323*12) := by rw [←pow_mul];congr 1;omega
    _ < 2^(323*12)*((3:ℕ)^p-d)^(323*12) := u
    _ ≤ 2^(323*12)*2^((323*A+443*e)*12) := Nat.mul_le_mul_left _ v'
    _ = _ := by rw [←pow_add];congr 1;omega
  have q : (2:ℕ)^(6137*p)≤3^(3876*p) := calc
    _ = (2^19)^(323*p) := by rw [←pow_mul];congr 1;omega
    _ ≤ (3^12)^(323*p) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [←pow_mul];congr 1;omega
  by_contra! bad
  have c := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) bad
  omega

/-- Actual direct endpoint with paid normalized successor: no assumptions
on the eventual Collatz orbit of the residual cofactor. -/
theorem actual_even_budget (p d H u v c A : ℕ)
    (hH : 0<H) (hd : 0<d) (big : 2*d<3^p)
    (ed : 2*d≤2^(H-shortcutOddCount H (3^p-d)))
    (shape : shortcutStep^[H] (3^p-d)+1=c*2^u*3^v)
    (buy : c*2^(u+v)≤2^A) :
    6137*p<5316*(H-shortcutOddCount H (3^p-d))+3876*(A+1) := by
  let x := (3:ℕ)^p-d
  let y := shortcutStep^[H] x
  let o := shortcutOddCount H x
  let e := H-o
  let w := actualWord H x
  obtain ⟨wl,wc,wi⟩ := actualWord_identity H x
  change w.length=H at wl
  change w.count true=o at wc
  change 3^w.count true*x+S w=2^H*y at wi
  rw [wc] at wi
  have hg := gain w
  rw [wl,wc] at hg
  have oc := cnt_le w
  rw [wl,wc] at oc
  have he : H=o+e := by dsimp [e];omega
  have hs : 2^v*(y+1)≤2^A*3^v := by
    have eq : (2:ℕ)^v*(y+1)=(c*2^(u+v))*3^v := by
      change _ = _
      rw [show y+1=c*2^u*3^v from shape,pow_add]
      ring
    rw [eq]
    exact Nat.mul_le_mul_right _ buy
  have lo : 3^o*x≤2^(o+e)*(y+1) := by
    rw [←he]
    have j := (Nat.mul_le_mul_left (2^H) (show y≤y+1 by omega))
    omega
  have r := lead_ratio x y o e v A lo hs
  apply linear_budget p d A e big
  by_cases hp : 2^e<3^p
  · have vg := val_bound p d H o e (S w) y u v c hp hd ed hH he (by omega) wi hg shape
    exact rational_budget x A e (v-o) r vg
  · have xle : x≤2^e := by dsimp [x];omega
    calc
      _ = x^323 := rfl
      _ ≤ (2^e)^323 := Nat.pow_le_pow_left xle _
      _ ≤ 2^(323*A+443*e) := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms gain
#print axioms lead_ratio
#print axioms val_bound
#print axioms rational_budget
#print axioms linear_budget
#print axioms actual_even_budget
end CollatzConjecture.DirectSmoothEvenBudgetNow
