import Collatz.Community.Ledger.ExitThreshold
import Collatz.Community.Ledger.ThirdReservedHalving

/- Reserving three halvings places a bound on the additive term
   depending only on the unreserved steps and the initial odd count. -/
namespace CollatzConjecture.TripleReservation
open Function FirstForkClock OneHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 2200000

/-- With only three halvings available, the first c-b steps are odd. -/
theorem initial {b v Y j x : ℕ} (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (hs : shortcutStep^[j] x=Y) (hc : shortcutOddCount j x+3=j) :
    2^(shortcutOddCount j x-b) ∣ x+1 := by
  induction j generalizing x with
  | zero => omega
  | succ j ih =>
    rw [shortcutOddCount_succ_mod] at hc ⊢
    rw [iterate_succ_apply] at hs
    by_cases ht : shortcutOddCount j (shortcutStep x)+x%2≤b
    · rw [Nat.sub_eq_zero_of_le ht,pow_zero];simp
    have ho : x%2=1 := by
      by_contra! h
      have := ThirdReservedHalving.need_three hy hv hs (by omega)
      omega
    obtain ⟨u,hu⟩ := ih hs (by omega)
    have heq : 3*(x+1)=2*(shortcutStep x+1) := by
      rw [shortcutStep_of_mod_two_eq_one ho];omega
    rw [ho,show shortcutOddCount j (shortcutStep x)+1-b=shortcutOddCount j (shortcutStep x)-b+1 by omega]
    apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
    rw [heq,hu,←mul_assoc,←pow_succ']
    exact dvd_mul_right _ _

/-- Bound the additive term by 2^t times (1+7*(2/3)^p), where
    t is the number of halvings in excess of the reserved pair. -/
theorem cap {b v Y j x p t : ℕ} (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (hs : shortcutStep^[j] x=Y) (hc : shortcutOddCount j x+t+3=j)
    (hp : p+b≤ shortcutOddCount j x) :
    3^p*(2^j*(Y+1)) ≤ 3^shortcutOddCount j x*(3^p*x+2^t*(3^p+7*2^p)) := by
  induction j generalizing x p t with
  | zero => omega
  | succ j ih =>
    cases p with
    | zero =>
      have hh := even_cap (j+1) x
      rw [hs,show j+1-shortcutOddCount (j+1) x=t+3 by omega,pow_add _ t] at hh
      simpa [show (2:ℕ)^3=8 by rfl] using hh
    | succ p =>
      rw [iterate_succ_apply] at hs
      rw [shortcutOddCount_succ_mod] at hc hp ⊢
      let c := shortcutOddCount j (shortcutStep x)
      by_cases hx : x%2=0
      · have hh := ThirdReservedHalving.need_three hy hv hs (by omega)
        obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
        have hb := ih (p:=p+1) (t:=u) hs (by omega) (by omega)
        have he : x=2*shortcutStep x := by rw [shortcutStep_of_mod_two_eq_zero hx];omega
        rw [hx,add_zero,pow_succ (2:ℕ) j,pow_succ (2:ℕ) u]
        change _ ≤ 3^c*_
        have hmul := congrArg (fun z => 3^c*(3^(p+1)*z)) he
        change 3^(p+1)*(2^j*(Y+1)) ≤ 3^c*_ at hb
        linarith only [hb,hmul]
      · have ho : x%2=1 := by omega
        have hb := ih (p:=p) (t:=t) hs (by omega) (by omega)
        have he : 2*shortcutStep x=3*x+1 := by rw [shortcutStep_of_mod_two_eq_one ho];omega
        have hmul := congrArg (fun z => 3^c*(3^p*z)) he
        have hpos := Nat.mul_le_mul_left (3^c*3^p) (show 1≤2^t by exact Nat.one_le_pow _ _ (by decide))
        rw [ho,pow_succ (2:ℕ) j,pow_succ (2:ℕ) p,pow_succ (3:ℕ) p,pow_succ]
        change _ ≤ 3^c*3*_
        change 3^p*(2^j*(Y+1)) ≤ 3^c*_ at hb
        linarith only [hb,hmul,hpos]

theorem five {b v Y j x t : ℕ} (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (hs : shortcutStep^[j] x=Y) (hc : shortcutOddCount j x+t+3=j)
    (hp : b+5≤ shortcutOddCount j x) :
    2^j*(Y+1) ≤ 3^shortcutOddCount j x*(x+2*2^t) := by
  have h := cap (p:=5) hy hv hs hc (by omega)
  rw [show (3:ℕ)^5=243 by rfl,show (2:ℕ)^5=32 by rfl] at h
  linarith only [h,Nat.zero_le (3^shortcutOddCount j x*2^t)]

#print axioms initial
#print axioms cap
#print axioms five
end CollatzConjecture.TripleReservation


/- Three adjacent possible times for the entrance via the other edge.
   Arithmetic forces an initial odd run that is too long or two
   consecutive early halvings in the original trajectory. -/
namespace CollatzConjecture.TripleWindow
open Function DoubleExitBarrier OneHalvingBarrier FirstForkClock
set_option autoImplicit false
set_option maxHeartbeats 2500000

structure Window (n k b v Y : ℕ) : Prop where
  lower : 3^k*(n+1)<2^(k+4)*(Y+1)
  upper : 3*(2^(k+4)*(Y+1)) < 3^k*(3*n+11)
  factor : Y+1=3^b*v
  residue : (2^(b+1)*v)%3=2
  big : n<2^b*v
  room : b+7≤k
  start : n%4=3
  early : n%16≠3
  short : ¬ 2^(k-b) ∣ n+1
  triple : 3 ∣ n
  size : 15≤n

variable {n k b v Y j x : ℕ}

private theorem simple (w : Window n k b v Y) (hs : shortcutStep^[j] x=Y)
    (hc : shortcutOddCount j x+3=j) (h : k+2≤j) (h' : j≤k+4) : False := by
  let c := shortcutOddCount j x
  have hr := w.room
  have d := TripleReservation.initial w.factor w.residue hs hc
  change 2^(c-b) ∣ x+1 at d
  have dx : 4 ∣ x+1 := (pow_dvd_pow 2 (show 2≤c-b by unfold c;omega)).trans d
  have lo := w.lower
  have hi := w.upper
  have ha := w.start
  have he := w.early
  have ht := w.triple
  have hl := (shortcutIterate_add_one_bounds j x).1
  rw [shortcutSlope_eq_three_pow,hs] at hl
  have hu := TripleReservation.five (t:=0) w.factor w.residue hs (by omega) (by omega)
  rw [pow_zero,mul_one] at hu
  change c+3=j at hc
  change 3^c*(x+1) ≤ _ at hl
  change _ ≤ 3^c*(x+2) at hu
  rcases (show c+1=k ∨ c=k ∨ c=k+1 by omega) with h1|h1|h1
  · rw [←h1,pow_succ (3:ℕ) c,show c+1+4=j+2 by omega,pow_add _ j] at lo hi
    have l : 3*(n+1)<4*(x+2) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^c)
      linarith only [lo,hu]
    have u : 4*(x+1) < 3*n+11 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^c)
      linarith only [hi,hl]
    have heq : 4*(x+1)=3*(n+1) := by omega
    apply w.short
    apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
    rw [←heq]
    exact (pow_dvd_pow 2 (show k-b≤2+(c-b) by omega)).trans (by
      rw [pow_add];exact Nat.mul_dvd_mul_left 4 d)
  · rw [←h1,show c+4=j+1 by omega,pow_succ] at lo hi
    have l : n+1<2*(x+2) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^c)
      linarith only [lo,hu]
    have u : 6*(x+1) < 3*n+11 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^c)
      linarith only [hi,hl]
    have heq : n+1=2*(x+1) := by omega
    apply w.short
    rw [heq,←h1]
    exact d.trans (dvd_mul_left _ _)
  · rw [h1,pow_succ] at hl hu
    rw [show k+4=j by omega] at lo hi
    have l : n+1<3*(x+2) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
      linarith only [lo,hu]
    have u : 9*(x+1) < 3*n+11 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
      linarith only [hi,hl]
    omega

/-- A competing arrival with just one extra halving must begin at n. -/
private theorem same (w : Window n k b v Y) (hs : shortcutStep^[k+4] x=Y)
    (hc : shortcutOddCount (k+4) x=k) (hne : x≠n) : False := by
  have hr := w.room
  have hl := (shortcutIterate_add_one_bounds (k+4) x).1
  rw [shortcutSlope_eq_three_pow,hs,hc] at hl
  have hu := TripleReservation.cap (p:=7) (t:=1) w.factor w.residue hs (by omega) (by omega)
  rw [hc,pow_one,show (3:ℕ)^7=2187 by rfl,show (2:ℕ)^7=128 by rfl] at hu
  have l : n+1<x+3 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
    linarith only [w.lower,hu,Nat.zero_le (3^k)]
  have u : 3*(x+1) < 3*n+11 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^k)
    linarith only [w.upper,hl]
  have ha := w.start
  by_cases hx : x%2=0
  · rw [shortcutOddCount_succ_mod,hx,add_zero] at hc
    rw [iterate_succ_apply] at hs
    have d := TripleReservation.initial w.factor w.residue hs (by omega)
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
    let t := shortcutOddCount (k+2) (shortcutStep (shortcutStep x))
    have htk : t+1=k := hc
    have hd := (shortcutIterate_add_one_bounds (k+2) (shortcutStep (shortcutStep x))).1
    rw [shortcutSlope_eq_three_pow,hs] at hd
    change 3^t*(shortcutStep (shortcutStep x)+1) ≤ _ at hd
    have hh : 4*(shortcutStep (shortcutStep x)+1)=3*n+11 := by
      rw [shortcutStep_of_mod_two_eq_zero he,shortcutStep_of_mod_two_eq_one ho];omega
    have hmul := congrArg (fun z => 3^t*z) hh
    have hi := w.upper
    rw [show k+4=k+2+2 by omega,pow_add _ (k+2),show (3:ℕ)^k=3^t*3 by rw [←pow_succ,htk]] at hi
    linarith only [hi,hd,hmul,show 0<3^t by positivity]

theorem high (w : Window n k b v Y) (hs : shortcutStep^[k+4] x=Y) (hne : x≠n) :
    shortcutOddCount (k+4) x<k := by
  have hr := w.room
  by_contra! h
  have := ThirdReservedHalving.need_three w.factor w.residue hs (by omega)
  by_cases hc : shortcutOddCount (k+4) x=k
  · exact same w hs hc hne
  · exact simple w hs (by omega) (by omega) le_rfl


theorem length (w : Window n k b v Y) (hs : shortcutStep^[j] x=Y) (hm : x<n) :
    k+4≤j := by
  have hn := w.size
  let q := shortcutOddCount j x
  have hq : b<q := by
    by_contra! h
    have hh := ceiling (j:=j) (m:=x) (u:=b) h
    rw [hs,w.factor,mul_left_comm] at hh
    have := Nat.le_of_mul_le_mul_left hh (by positivity : 0<3^b)
    have := w.big
    omega
  have hj : q+3≤j := ThirdReservedHalving.need_three w.factor w.residue hs hq
  by_contra! he
  have hx := ExitThreshold.discounted hj (le_refl q)
  rw [hs,←pow_add] at hx
  have gap (i : ℕ) (hi : q+3 ≤ i) : 2^(i+4)*(Y+1)≤3^i*(n+1) := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [pow_add _ (q+3),pow_add (3:ℕ) q]
      have := Nat.mul_le_mul_left (3^q) (show 16*(x+8)≤27*(n+1) by omega)
      linarith only [this,hx]
    | succ i _ ih =>
      rw [show i+1+4=i+4+1 by omega,pow_succ,pow_succ 3]
      linarith only [ih,Nat.zero_le (2^(i+4)*(Y+1))]
  have hk : k<q+3 := Nat.lt_of_not_le fun h => (not_le_of_gt w.lower) (gap k h)
  have hr := w.room
  let t := j-(q+3)
  have hf := TripleReservation.five (t:=t) w.factor w.residue hs
    (by unfold t q; omega) (by unfold q at *;omega)
  change 2^j*(Y+1) ≤ 3^q*(x+2*2^t) at hf
  have heq : j=q+3+t := by unfold t;omega
  have hh : 2^(q+3)*(Y+1) ≤ 3^q*(n+1) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^t)
    rw [←mul_assoc,←pow_add,add_comm t,←heq,mul_left_comm (2^t) (3^q)]
    apply hf.trans
    apply Nat.mul_le_mul_left
    have := Nat.le_mul_of_pos_left x (by positivity : 0<2^t)
    have := Nat.mul_le_mul_left (2^t) (show x+2≤n+1 by omega)
    linarith
  have lo := w.lower
  have hk' : k<q+2 := by
    by_contra! h0
    rw [show k=q+2 by omega,pow_add (3:ℕ) q,show q+2+4=q+3+3 by omega,pow_add _ (q+3)] at lo
    linarith only [lo,hh,Nat.zero_le (3^q*(n+1))]
  by_cases h1 : q+3=j
  · exact simple w hs h1 (by omega) (by omega)
  have hk1 : k=q+1 := by omega
  rw [show t=1 by omega,pow_one] at hf
  rw [hk1,pow_succ (3:ℕ) q,show q+1+4=j+1 by omega,pow_succ] at lo
  have := Nat.mul_le_mul_left (3^q) (show 2*(x+4)≤3*(n+1) by omega)
  linarith only [lo,hf,this]

/-- For a visitor of arbitrary length, subtract the scaled shift n-3
    before the final k+4 steps. The reserved pair is only needed for
    the four smallest positive deficits in the number of odd steps. -/
theorem projection {K m : ℕ} (w : Window n k b v Y) (hd : 3^K ∣ n-3)
    (hm : m<n) (hs : shortcutStep^[j] m=Y) :
    k+K<shortcutOddCount j m := by
  have hj := length w hs hm
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hj
  let x := shortcutStep^[p] m
  have hx : shortcutStep^[k+4] x=Y := by unfold x; rw [← iterate_add_apply,←hp,hs]
  have hne : x≠n := fun he => (not_le_of_gt hm) (triple (m:=m) (j:=p) he w.triple)
  let c := shortcutOddCount (k+4) x
  have hc : c<k := high w hx hne
  let d := 3^(k-c)
  have hd3 : 3≤d := Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤k-c by omega)
  have hprod : 3^c*d=3^k := by unfold d; rw [←pow_add,Nat.add_sub_of_le hc.le]
  have lb := (shortcutIterate_add_one_bounds (k+4) x).1
  rw [shortcutSlope_eq_three_pow,hx] at lb
  have hlow : d*(n+1) ≤ x+3*d := by
    have ub : 2^(k+4)*(Y+1) ≤ 3^c*(x+3*d) := by
      by_cases hh : k-c≤4
      · have hr := w.room
        by_cases hh2 : k-c≤2
        · have h1 := TripleReservation.five (t:=k-c+1) w.factor w.residue hx
            (by unfold c;omega) (by unfold c at *;omega)
          have h2 : 2*2^(k-c+1) ≤ 3*d := by
            unfold d
            have hl : 1≤k-c := by omega
            interval_cases k-c <;> decide
          exact h1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left h2 _))
        have h1 := TripleReservation.cap (p:=3) (t:=k-c+1) w.factor w.residue hx
          (by unfold c; omega) (by unfold c at *;omega)
        rw [show (3:ℕ)^3=27 by rfl,show (2:ℕ)^3=8 by rfl] at h1
        change 27*(2^(k+4)*(Y+1)) ≤ 3^c*(27*x+2^(k-c+1)*(27+7*8)) at h1
        have h2 : 83*2^(k-c+1) ≤ 81*d := by
          unfold d
          have hl : 3≤k-c := by omega
          interval_cases k-c <;> decide
        linarith only [h1,Nat.mul_le_mul_left (3^c) h2]
      have h1 := even_cap (k+4) x
      rw [hx] at h1
      have aux (a : ℕ) (ha : 5≤a) : 2^(a+4) ≤ 3*3^a := by
        induction a,ha using Nat.le_induction with
        | base => decide
        | succ a _ ih => rw [pow_succ _ (a+4),pow_succ 3]; omega
      have ha : 2^(k+4-c)≤3*d := by
        rw [show k+4-c=k-c+4 by omega]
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
    rw [hp,add_comm (k+4) p,shortcutOddCount_iterate_add] at h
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
end CollatzConjecture.TripleWindow
