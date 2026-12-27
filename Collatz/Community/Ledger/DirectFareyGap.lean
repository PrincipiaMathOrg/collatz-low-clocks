import Collatz.Community.Ledger.DirectRelativeGapShrink

namespace CollatzConjecture.DirectFareyGap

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

private theorem cancel_le {a b c : ℕ} (hc : 0<c) (h : a*c ≤ b*c) : a ≤ b := by
  by_contra! hn
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hn hc)

/-- Elementary geometric-sum bound, with no analysis of logarithms. -/
theorem power_gap {x y : ℕ} (hxy : x ≤ y) (q : ℕ) :
    y^(q+1) ≤ x^(q+1)+(q+1)*(y-x)*y^q := by
  have hd : x+(y-x)=y := by omega
  induction q with
  | zero => simp only [zero_add,pow_one,pow_zero,one_mul,mul_one]; omega
  | succ q ih =>
    have hh : (q+1)*(y-x)*y^q*x ≤ (q+1)*(y-x)*y^(q+1) := by
      rw [pow_succ]
      simpa only [mul_assoc] using Nat.mul_le_mul_left ((q+1)*(y-x)*y^q) hxy
    calc
      y^(q+1+1) = y^(q+1)*x+y^(q+1)*(y-x) := by
        rw [←Nat.mul_add,hd,pow_succ]
      _ ≤ (x^(q+1)+(q+1)*(y-x)*y^q)*x+y^(q+1)*(y-x) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right x ih) _
      _ = x^(q+1+1)+(q+1)*(y-x)*y^q*x+y^(q+1)*(y-x) := by rw [pow_succ x (q+1)]; ring
      _ ≤ x^(q+1+1)+(q+1)*(y-x)*y^(q+1)+y^(q+1)*(y-x) :=
        Nat.add_le_add_right (Nat.add_le_add_left hh _) _
      _ = x^(q+1+1)+(q+1+1)*(y-x)*y^(q+1) := by ring

private theorem double_power_gap {x y q : ℕ} (hy : 0<y) (hxy : x ≤ y)
    (hq : 0<q) (h : 2*x^q ≤ y^q) : y ≤ 2*q*(y-x) := by
  have he := power_gap hxy (q-1)
  rw [show q-1+1=q by omega] at he
  have hh : y^q ≤ 2*(q*(y-x)*y^(q-1)) := by omega
  have hp : y^q ≤ 2*q*(y-x)*y^(q-1) := by simpa only [mul_assoc] using hh
  have hr : y^q=y*y^(q-1) := by
    calc
      _ = y^(q-1+1) := by congr 1;omega
      _ = _ := by rw [pow_succ];ring
  rw [hr] at hp
  exact cancel_le (by positivity) hp

/-- No rational of positive denominator at most M lies in this
determinant-one interval whose two denominators exceed M. -/
theorem bracket_outside {u q v p M r n : ℕ}
    (hq : M<q) (hp : M<p) (hdet : v*q=u*p+1)
    (hn : 0<n) (hm : n≤M) : q*r<u*n ∨ v*n<p*r := by
  by_contra! hbad
  obtain ⟨h1,h2⟩ := hbad
  let A := q*r-u*n
  let D := v*n-p*r
  have ha : u*n+A=q*r := by dsimp [A];omega
  have hd : p*r+D=v*n := by dsimp [D];omega
  have e1 : p*(u*n)+p*A=p*(q*r) := by rw [←Nat.mul_add,ha]
  have e2 : q*(p*r)+q*D=q*(v*n) := by rw [←Nat.mul_add,hd]
  have e3 : q*(v*n)=p*(u*n)+n := by
    calc
      _ = (v*q)*n := by ring
      _ = _ := by rw [hdet];ring
  have e4 : p*(q*r)=q*(p*r) := by ring
  have he : p*A+q*D=n := by omega
  by_cases haz : A=0
  · rw [haz,Nat.mul_zero,Nat.zero_add] at he
    have hD : 1≤D := by
      by_contra! h
      have hz : D=0 := by omega
      rw [hz,Nat.mul_zero] at he
      omega
    have hsmall := Nat.mul_le_mul_left q hD
    rw [Nat.mul_one] at hsmall
    omega
  · have hA : 1≤A := by omega
    have hsmall := Nat.mul_le_mul_left p hA
    rw [Nat.mul_one] at hsmall
    omega

private theorem doubled_pow {x y k : ℕ} (hy : 0<y) (h : 2*x^k≤y^k)
    (hk : 0<k) : x≤y := by
  by_contra! hxy
  have hle := base_le hxy.le k
  have hpos : 0<y^k := by positivity
  omega

/-- Exact two-power rational certificate of the relative gap.
The numerator r is unrestricted; only the denominator n is bounded. -/
theorem gap_bound {u q v p M r n : ℕ}
    (hq : M<q) (hp : M<p) (hdet : v*q=u*p+1)
    (lower : (2:ℕ)^u≤3^q) (upper : (3:ℕ)^p≤2^v)
    (hn : 0<n) (hm : n≤M) :
    (2:ℕ)^r ≤ 2*max p q*((2^r-3^n)+(3^n-2^r)) := by
  rcases bracket_outside hq hp hdet hn hm (r:=r) with h|h
  · have he : 2*((2:ℕ)^r)^q ≤ ((3:ℕ)^n)^q := calc
      _ = (2:ℕ)^(q*r+1) := by rw [←pow_mul,pow_succ,show r*q=q*r by ring];ring
      _ ≤ 2^(u*n) := exp_le _ _ _ (by decide) (by omega)
      _ ≤ (3^q)^n := by rw [pow_mul]; exact base_le lower _
      _ = _ := by rw [←pow_mul,←pow_mul, Nat.mul_comm q n]
    have hxy : (2:ℕ)^r≤3^n := doubled_pow (by positivity) he (by omega)
    have hb := double_power_gap (by positivity) hxy (by omega : 0<q) he
    have hh := Nat.mul_le_mul_right (3^n-2^r) (Nat.mul_le_mul_left 2 (Nat.le_max_right p q))
    rw [Nat.sub_eq_zero_of_le hxy,Nat.zero_add]
    exact hxy.trans (hb.trans hh)
  · have he : 2*((3:ℕ)^n)^p ≤ ((2:ℕ)^r)^p := calc
      _ = 2*((3:ℕ)^p)^n := by rw [←pow_mul,←pow_mul, Nat.mul_comm n p]
      _ ≤ 2*((2:ℕ)^v)^n := Nat.mul_le_mul_left _ (base_le upper _)
      _ = (2:ℕ)^(v*n+1) := by rw [←pow_mul,pow_succ];ring
      _ ≤ 2^(p*r) := exp_le _ _ _ (by decide) (by omega)
      _ = _ := by rw [←pow_mul, Nat.mul_comm p r]
    have hxy : (3:ℕ)^n≤2^r := doubled_pow (by positivity) he (by omega)
    have hb := double_power_gap (by positivity) hxy (by omega : 0<p) he
    have hh := Nat.mul_le_mul_right (2^r-3^n) (Nat.mul_le_mul_left 2 (Nat.le_max_left p q))
    rw [Nat.sub_eq_zero_of_le hxy,Nat.add_zero]
    exact hb.trans hh

/-- A fixed small exact bracket; certificate uses only two integer powers. -/
theorem fixed_bound {r n : ℕ} (hn : 0<n) (hm : n≤15600) :
    (2:ℕ)^r ≤ 32532*((2^r-3^n)+(3^n-2^r)) := by
  have h := gap_bound (u:=25781) (q:=16266) (v:=24727) (p:=15601)
    (M:=15600) (r:=r) (n:=n) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hn hm
  change (2:ℕ)^r ≤ 32532*((2^r-3^n)+(3^n-2^r)) at h
  exact h

theorem fixed_shrink_separation {r n : ℕ} (hr : 0<r) (hm : n≤15600)
    (hle : (3:ℕ)^n≤2^r) : (2:ℕ)^r≤2^16*(2^r-3^n) := by
  by_cases hz : n=0
  · subst n
    simp only [pow_zero]
    have hp := exp_le 2 1 r (by decide) (by omega)
    norm_num at hp ⊢
    omega
  · have h := fixed_bound (by omega) hm (r:=r)
    rw [Nat.sub_eq_zero_of_le hle,Nat.add_zero] at h
    exact h.trans (Nat.mul_le_mul_right _ (by decide : 32532≤(2:ℕ)^16))

#print axioms power_gap
#print axioms bracket_outside
#print axioms gap_bound
#print axioms fixed_bound
#print axioms fixed_shrink_separation
end CollatzConjecture.DirectFareyGap
