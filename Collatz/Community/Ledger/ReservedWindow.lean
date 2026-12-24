import Collatz.Community.Ledger.ReservedHalvings

/- Three adjacent possible times for the entrance via the other edge.
   Arithmetic forces an initial odd run that is too long or two
   consecutive early halvings in the original trajectory. -/
namespace CollatzConjecture.ReservedWindow
open Function DoubleExitBarrier OneHalvingBarrier FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 2500000

structure Window (n k b v Y : ℕ) : Prop where
  lower : 3^k*(n+1)<2^(k+3)*(Y+1)
  upper : 3*(2^(k+3)*(Y+1)) ≤ 3^k*(3*n+10)
  factor : Y+1=3^b*v
  residue : (2^(b+1)*v)%3=2
  big : n<2^b*v
  room : b+5≤k
  start : n%4=3
  early : n%16≠3
  short : ¬ 2^(k-b) ∣ n+1
  triple : 3 ∣ n
  size : 15≤n

variable {n k b v Y j x : ℕ}

private theorem simple (w : Window n k b v Y) (hs : shortcutStep^[j] x=Y)
    (hc : shortcutOddCount j x+2=j) (h : k+1≤j) (h' : j≤k+3) : False := by
  let c := shortcutOddCount j x
  have hr := w.room
  have d := ReservedHalvings.initial w.factor w.residue hs hc
  change 2^(c-b) ∣ x+1 at d
  have dx : 4 ∣ x+1 := (pow_dvd_pow 2 (show 2≤c-b by unfold c;omega)).trans d
  have lo := w.lower
  have hi := w.upper
  have ha := w.start
  have he := w.early
  have ht := w.triple
  have hl := (shortcutIterate_add_one_bounds j x).1
  rw [shortcutSlope_eq_three_pow,hs] at hl
  have hu0 := ReservedHalvings.cap (p:=4) (t:=0) w.factor w.residue hs (by omega) (by omega)
  rw [pow_zero,one_mul,show (3:ℕ)^4=81 by rfl,show (2:ℕ)^4=16 by rfl] at hu0
  have hu : 5*(2^j*(Y+1)) ≤ 3^c*(5*x+8) := by
    change 81*(2^j*(Y+1)) ≤ 3^c*_ at hu0
    linarith only [hu0,Nat.zero_le (3^c)]
  change c+2=j at hc
  change 3^c*(x+1) ≤ _ at hl
  change _ ≤ 3^c*(5*x+8) at hu
  rcases (show c+1=k ∨ c=k ∨ c=k+1 by omega) with h1|h1|h1
  · rw [←h1,pow_succ (3:ℕ) c,show c+1+3=j+2 by omega,pow_add _ j] at lo hi
    have l : 15*(n+1)<4*(5*x+8) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^c)
      linarith only [lo,hu]
    have u : 4*(x+1) ≤ 3*n+10 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
      linarith only [hi,hl]
    have heq : 4*(x+1)=3*(n+1) := by omega
    apply w.short
    apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
    rw [←heq]
    exact (pow_dvd_pow 2 (show k-b≤2+(c-b) by omega)).trans (by
      rw [pow_add];exact Nat.mul_dvd_mul_left 4 d)
  · rw [←h1,show c+3=j+1 by omega,pow_succ] at lo hi
    have l : 5*(n+1)<2*(5*x+8) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^c)
      linarith only [lo,hu]
    have u : 6*(x+1) ≤ 3*n+10 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
      linarith only [hi,hl]
    have heq : n+1=2*(x+1) := by omega
    apply w.short
    rw [heq,←h1]
    exact d.trans (dvd_mul_left _ _)
  · rw [h1,pow_succ] at hl hu
    rw [show k+3=j by omega] at lo hi
    have l : 5*(n+1)<3*(5*x+8) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
      linarith only [lo,hu]
    have u : 9*(x+1) ≤ 3*n+10 := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^k)
      linarith only [hi,hl]
    omega

/-- A competing arrival with just one extra halving must begin at n. -/
private theorem same (w : Window n k b v Y) (hs : shortcutStep^[k+3] x=Y)
    (hc : shortcutOddCount (k+3) x=k) (hne : x≠n) : False := by
  have hr := w.room
  have hl := (shortcutIterate_add_one_bounds (k+3) x).1
  rw [shortcutSlope_eq_three_pow,hs,hc] at hl
  have hu := ReservedHalvings.five (t:=1) w.factor w.residue hs (by omega) (by omega)
  rw [hc,pow_one] at hu
  have l : 5*(n+1)<5*x+14 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
    linarith only [w.lower,hu]
  have u : 3*(x+1) ≤ 3*n+10 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^k)
    linarith only [w.upper,hl]
  have ha := w.start
  by_cases hx : x%2=0
  · rw [shortcutOddCount_succ_mod,hx,add_zero] at hc
    rw [iterate_succ_apply] at hs
    have d := ReservedHalvings.initial w.factor w.residue hs (by omega)
    rw [hc,shortcutStep_of_mod_two_eq_zero hx] at d
    have dx : 2 ∣ x/2+1 := (pow_dvd_pow 2 (show 1≤k-b by omega)).trans d
    have eq : n+1=2*(x/2+1) := by omega
    apply w.short
    rw [eq]
    exact d.trans (dvd_mul_left _ _)
  · have hx1 : x=n+2 := by omega
    have ho : x%2=1 := by omega
    have he : shortcutStep x%2=0 := by rw [shortcutStep_of_mod_two_eq_one ho];omega
    rw [shortcutOddCount_succ_mod,ho,shortcutOddCount_succ_mod,he,add_zero] at hc
    rw [iterate_succ_apply,iterate_succ_apply] at hs
    let t := shortcutOddCount (k+1) (shortcutStep (shortcutStep x))
    have htk : t+1=k := hc
    have hd := (shortcutIterate_add_one_bounds (k+1) (shortcutStep (shortcutStep x))).1
    rw [shortcutSlope_eq_three_pow,hs] at hd
    change 3^t*(shortcutStep (shortcutStep x)+1) ≤ _ at hd
    have hh : 4*(shortcutStep (shortcutStep x)+1)=3*n+11 := by
      rw [shortcutStep_of_mod_two_eq_zero he,shortcutStep_of_mod_two_eq_one ho];omega
    have hmul := congrArg (fun z => 3^t*z) hh
    have hi := w.upper
    rw [show k+3=k+1+2 by omega,pow_add _ (k+1),show (3:ℕ)^k=3^t*3 by rw [←pow_succ,htk]] at hi
    linarith only [hi,hd,hmul,show 0<3^t by positivity]

theorem high (w : Window n k b v Y) (hs : shortcutStep^[k+3] x=Y) (hne : x≠n) :
    shortcutOddCount (k+3) x<k := by
  have hr := w.room
  by_contra! h
  have := need_two w.factor w.residue hs (by omega)
  by_cases hc : shortcutOddCount (k+3) x=k
  · exact same w hs hc hne
  · exact simple w hs (by omega) (by omega) le_rfl


theorem length (w : Window n k b v Y) (hs : shortcutStep^[j] x=Y) (hm : x<n) :
    k+3≤j := by
  have hn := w.size
  let q := shortcutOddCount j x
  have hq : b<q := by
    by_contra! h
    have hh := ceiling (j:=j) (m:=x) (u:=b) h
    rw [hs,w.factor,mul_left_comm] at hh
    have := Nat.le_of_mul_le_mul_left hh (by positivity : 0<3^b)
    have := w.big
    omega
  have hj : q+2≤j := need_two w.factor w.residue hs hq
  by_contra! he
  have h0 := even_cap j x
  rw [hs] at h0
  have hx : 2^(q+2)*(Y+1) ≤ 3^q*(x+4) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^(j-(q+2)))
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
    apply h0.trans
    rw [mul_left_comm (2^(j-(q+2)))]
    apply Nat.mul_le_mul_left
    rw [mul_add,show 2^(j-q)=2^(j-(q+2))*4 by rw [show j-q=j-(q+2)+2 by omega,pow_add];rfl]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by positivity)) _
  have gap (i : ℕ) (hi : q+2 ≤ i) : 2^(i+3)*(Y+1)≤3^i*(n+1) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [pow_add _ (q+2),pow_add (3:ℕ) q]
      have := Nat.mul_le_mul_left (3^q) (show 8*(x+4)≤9*(n+1) by omega)
      linarith only [this,hx]
    | succ i _ ih =>
      rw [show i+1+3=i+3+1 by omega,pow_succ,pow_succ 3]
      linarith only [ih,Nat.zero_le (2^(i+3)*(Y+1))]
  have hk : k<q+2 := Nat.lt_of_not_le fun h => (not_le_of_gt w.lower) (gap k h)
  by_cases h1 : q+2=j
  · exact simple w hs h1 (by omega) (by omega)
  have hk1 : k=q+1 := by omega
  have h2 : j=q+3 := by omega
  change 2^j*(Y+1) ≤ 3^q*(x+2^(j-q)) at h0
  rw [show j-q=3 by omega] at h0
  have lo := w.lower
  rw [hk1,pow_succ (3:ℕ) q,show q+1+3=j+1 by omega,pow_succ] at lo
  have := Nat.mul_le_mul_left (3^q) (show 2*(x+8)≤3*(n+1) by omega)
  linarith only [lo,h0,this]

/-- For a visitor of arbitrary length, subtract the scaled shift n-3
    before the final k+3 steps. The reserved pair is only needed for
    the two smallest positive deficits in the number of odd steps. -/
theorem projection {K m : ℕ} (w : Window n k b v Y) (hd : 3^K ∣ n-3)
    (hm : m<n) (hs : shortcutStep^[j] m=Y) :
    k+K<shortcutOddCount j m := by
  have hj := length w hs hm
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hj
  let x := shortcutStep^[p] m
  have hx : shortcutStep^[k+3] x=Y := by unfold x; rw [← iterate_add_apply,←hp,hs]
  have hne : x≠n := fun he => (not_le_of_gt hm) (triple (m:=m) (j:=p) he w.triple)
  let c := shortcutOddCount (k+3) x
  have hc : c<k := high w hx hne
  let d := 3^(k-c)
  have hd3 : 3≤d := Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤k-c by omega)
  have hprod : 3^c*d=3^k := by unfold d; rw [←pow_add,Nat.add_sub_of_le hc.le]
  have lb := (shortcutIterate_add_one_bounds (k+3) x).1
  rw [shortcutSlope_eq_three_pow,hx] at lb
  have hlow : d*(n+1) ≤ x+3*d := by
    have ub : 2^(k+3)*(Y+1) ≤ 3^c*(x+3*d) := by
      by_cases hh : k-c≤2
      · have hr := w.room
        have h1 := ReservedHalvings.cap (p:=3) (t:=k-c+1) w.factor w.residue hx
          (by unfold c; omega) (by unfold c at *;omega)
        rw [show (3:ℕ)^3=27 by rfl,show (2:ℕ)^3=8 by rfl] at h1
        change 27*(2^(k+3)*(Y+1)) ≤ 3^c*(27*x+2^(k-c+1)*(27+3*8)) at h1
        have h2 : 51*2^(k-c+1) ≤ 81*d := by
          unfold d
          have hl : 1≤k-c := by omega
          interval_cases k-c <;> decide
        linarith only [h1,Nat.mul_le_mul_left (3^c) h2]
      have h1 := even_cap (k+3) x
      rw [hx] at h1
      have aux (a : ℕ) (ha : 3≤a) : 2^(a+3) ≤ 3*3^a := by
        induction a,ha using Nat.le_induction with
        | base => decide
        | succ a _ ih => rw [pow_succ _ (a+3),pow_succ 3]; omega
      have ha : 2^(k+3-c)≤3*d := by
        rw [show k+3-c=k-c+3 by omega]
        exact aux _ (by omega)
      exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _))
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    exact w.lower.le.trans ub
  have hu : x+1 ≤ d*(n+4) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    linarith only [lb,w.upper,Nat.zero_le (3^k)]
  by_contra! h
  have hct : shortcutOddCount p m+c ≤ k+K := by
    rw [hp,add_comm (k+3) p,shortcutOddCount_iterate_add] at h
    exact h
  have hdiv : shortcutSlope p m ∣ d*(n-3) := by
    rw [shortcutSlope_eq_three_pow]
    refine (pow_dvd_pow 3 (show shortcutOddCount p m≤k-c+K by omega)).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul_left d hd
  exact forbid hd3 (by have := w.size;omega) hm hdiv hlow hu

#print axioms projection
#print axioms high
#print axioms length
end CollatzConjecture.ReservedWindow
