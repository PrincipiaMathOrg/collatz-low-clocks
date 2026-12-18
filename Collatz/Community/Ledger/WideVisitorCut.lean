import Collatz.Community.Ledger.DoubleExitBarrier

/- A wider comparison interval for virtual endpoints. The second input
   at the cut has to be odd too. This excludes n+2 and permits the
   full upper endpoint n+4 of the shifted projection. -/
namespace CollatzConjecture.WideVisitorCut
open Function FirstForkClock OneHalvingBarrier DoubleExitBarrier
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem ratio {k b : ℕ} (hg : b+4≤k) : 2^(k+2)*3^b < 2^b*3^k := by
  induction k,hg using Nat.le_induction with
  | base =>
    rw [show b+4+2=b+6 by omega,pow_add,pow_add]
    have : 0<2^b*3^b := by positivity
    norm_num
    linarith only [this]
  | succ k _ ih =>
    rw [show k+1+2=k+2+1 by omega,pow_succ,pow_succ 3]
    linarith only [ih,Nat.zero_le (2^(k+2)*3^b)]

/-- A shorter arrival cannot pay for both forced halves. -/
theorem length {b k v Y n m j : ℕ} (hg : b+4≤k) (hn : 3<n)
    (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (lo : 3^k*(n+1)<2^(k+2)*(Y+1))
    (hm : m<n) (hs : shortcutStep^[j] m=Y) : k+2 ≤ j := by
  let q := shortcutOddCount j m
  have hq : b<q := by
    by_contra! h
    have h0 := ceiling (j:=j) (m:=m) (u:=b) h
    rw [hs] at h0
    have h1 := h0.trans (Nat.mul_le_mul_left _ (show m+1≤n+1 by omega))
    have ht := Nat.mul_lt_mul_of_pos_right (ratio hg) (by omega : 0<n+1)
    have hu := Nat.mul_le_mul_left (2^(k+2)) h1
    have ha := Nat.mul_lt_mul_of_pos_left lo (show 0<2^b by positivity)
    linarith only [ht,hu,ha]
  have hj : q+2≤j := need_two hy hv hs hq
  by_contra! he
  have hqk : q<k := by omega
  have h0 := even_cap j m
  rw [hs] at h0
  have hx : 2^(q+2)*(Y+1) ≤ 3^q*(m+4) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^(j-(q+2)))
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
    apply h0.trans
    rw [mul_left_comm (2^(j-(q+2)))]
    apply Nat.mul_le_mul_left
    rw [mul_add,show 2^(j-q)=2^(j-(q+2))*4 by rw [show j-q=j-(q+2)+2 by omega,pow_add];rfl]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
  have gap (i : ℕ) (hi : q < i) : 2^(i+2)*(Y+1)<3^i*(n+1) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [show q.succ+2=q+2+1 by omega,pow_succ,pow_succ 3]
      have := Nat.mul_lt_mul_of_pos_left (show 2*(m+4)<3*(n+1) by omega) (by positivity : 0<3^q)
      linarith only [this,hx]
    | succ i _ ih =>
      rw [show i+1+2=i+2+1 by omega,pow_succ,pow_succ 3]
      linarith only [ih,Nat.zero_le (2^(i+2)*(Y+1))]
  exact (not_lt_of_ge lo.le) (gap k hqk)

private theorem high {b k v Y n x : ℕ} (hg : b+4≤k) (hn : n%4=3)
    (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (lo : 3^k*(n+1)<2^(k+2)*(Y+1)) (hi : 2^(k+2)*(Y+1)≤3^k*(n+4))
    (hne : x≠n) (hs : shortcutStep^[k+2] x=Y) : shortcutOddCount (k+2) x<k := by
  by_contra! h
  have h1 := need_two hy hv hs (by omega)
  have hc : shortcutOddCount (k+2) x=k := by omega
  have hx : x%2=1 := by
    by_contra! hz
    rw [shortcutOddCount_succ_mod,show x%2=0 by omega,add_zero] at hc
    rw [iterate_succ_apply] at hs
    have := need_two hy hv hs (by omega)
    omega
  have hb := (shortcutIterate_add_one_bounds (k+2) x).1
  rw [shortcutSlope_eq_three_pow,hc,hs] at hb
  have hx' : x+1≤n+4 := Nat.le_of_mul_le_mul_left (hb.trans hi) (by positivity : 0<3^k)
  have hsecond : shortcutStep x%2=1 := by
    by_contra! hz
    have ht := hc
    have ht' := hs
    rw [shortcutOddCount_succ_mod,hx,shortcutOddCount_succ_mod,
      show shortcutStep x%2=0 by omega,add_zero] at ht
    rw [iterate_succ_apply,iterate_succ_apply] at ht'
    have := need_two hy hv ht' (by omega)
    omega
  rw [shortcutStep_of_mod_two_eq_one hx] at hsecond
  have hxl : x+3≤n+1 := by omega
  rw [shortcutOddCount_succ_mod,hx] at hc
  rw [iterate_succ_apply] at hs
  let t := shortcutOddCount (k+1) (shortcutStep x)
  have hkt : t+1=k := hc
  have hu := even_cap (k+1) (shortcutStep x)
  rw [hs,show k+1-shortcutOddCount (k+1) (shortcutStep x)=2 by omega,show (2:ℕ)^2=4 by rfl] at hu
  have hx2 : 2*(shortcutStep x+4)≤3*(n+1) := by rw [shortcutStep_of_mod_two_eq_one hx]; omega
  have ht := Nat.mul_le_mul_left (3^t) hx2
  have hpow : 3^k=3^t*3 := by rw [←pow_succ,hkt]
  rw [hpow,pow_succ (2:ℕ) (k+1)] at lo
  change 2^(k+1)*(Y+1) ≤ 3^t*(shortcutStep x+4) at hu
  linarith only [lo,ht,hu]

/-- The shifted projection also applies to a virtual endpoint Y.
    The original trajectory need not itself visit Y. -/
theorem projection {b k v Y n m j K : ℕ} (hg : b+4≤k) (hn : 3<n)
    (ho : n%4=3) (hn3 : 3 ∣ n) (hd : 3^K ∣ n-3)
    (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (lo : 3^k*(n+1)<2^(k+2)*(Y+1)) (hi : 2^(k+2)*(Y+1)≤3^k*(n+4))
    (hm : m<n) (hs : shortcutStep^[j] m=Y) : k+K<shortcutOddCount j m := by
  have hj := length hg hn hy hv lo hm hs
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hj
  let x := shortcutStep^[p] m
  have hx : shortcutStep^[k+2] x=Y := by unfold x; rw [← iterate_add_apply,←hp,hs]
  have hne : x≠n := fun he => (not_le_of_gt hm) (triple (m:=m) (j:=p) he hn3)
  let c := shortcutOddCount (k+2) x
  have hc : c<k := high hg ho hy hv lo hi hne hx
  let d := 3^(k-c)
  have hd3 : 3≤d := Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤k-c by omega)
  have hprod : 3^c*d=3^k := by unfold d; rw [←pow_add,Nat.add_sub_of_le hc.le]
  have lb := (shortcutIterate_add_one_bounds (k+2) x).1
  rw [shortcutSlope_eq_three_pow,hx] at lb
  have hlow : d*(n+1) ≤ x+3*d := by
    have ub := even_cap (k+2) x
    rw [hx] at ub
    have ha : 2^(k+2-c)≤3*d := by
      have aux (a : ℕ) (ha : 1≤a) : 2^(a+2) ≤ 3*3^a := by
        induction a,ha using Nat.le_induction with
        | base => decide
        | succ a _ ih => rw [pow_succ _ (a+2),pow_succ 3]; omega
      rw [show k+2-c=k-c+2 by omega]
      exact aux _ (by omega)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    exact lo.le.trans (ub.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _)))
  have hu : x+1 ≤ d*(n+4) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    exact lb.trans hi
  by_contra! h
  have hct : shortcutOddCount p m+c ≤ k+K := by
    rw [hp,add_comm (k+2) p,shortcutOddCount_iterate_add] at h
    exact h
  have hdiv : shortcutSlope p m ∣ d*(n-3) := by
    rw [shortcutSlope_eq_three_pow]
    refine (pow_dvd_pow 3 (show shortcutOddCount p m≤k-c+K by omega)).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul_left d hd
  exact forbid hd3 hn hm hdiv hlow hu


#print axioms length
#print axioms projection
end CollatzConjecture.WideVisitorCut
