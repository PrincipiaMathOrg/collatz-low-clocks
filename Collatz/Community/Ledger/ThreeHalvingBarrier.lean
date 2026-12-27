import Collatz.Community.Ledger.TwoHalvingBarrier
import Collatz.Community.Ledger.MixedVisitorClock

/- A third separated halving. Control the accumulated additive term
   by the earliest possible dates of the first three halvings. -/
namespace CollatzConjecture.ThreeHalvingBarrier
open Function FirstForkClock OneHalvingBarrier TwoHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The error in units of 1/729, with successive increments
    (2/3)^2, 2*(2/3)^4 and 4*(2/3)^6. -/
def allowance (e : ℕ) : ℕ :=
  if e=0 then 729 else if e=1 then 1053 else if e=2 then 1341 else 1597

private theorem ratio {k e : ℕ} (he : e≤2) (hk : 2*(e+1)≤k) :
    729*2^(k+e) ≤ 3^k*(allowance (e+1)-allowance e) := by
  induction k,hk using Nat.le_induction with
  | base => interval_cases e <;> decide
  | succ k _ ih =>
    rw [show k+1+e=k+e+1 by omega,pow_succ,pow_succ 3]
    linarith only [ih, Nat.zero_le (729*2^(k+e))]

private theorem earliest {k e n : ℕ} (he : e≤2) (hn : 9≤n)
    (hs : 729*(2^(k+e+1)*(n+2)) ≤ 3^k*(729*n+allowance e)+729*2^(k+e)) :
    2*(e+1)≤k := by
  by_contra! h
  interval_cases e <;> norm_num [allowance] at h hs <;> interval_cases k <;> norm_num at hs <;> omega

/-- Sharp enough even for the comparison with visitors two steps faster
    than the expected cut. It uses only strict survival. -/
theorem cap {n f : ℕ} (hn : 9≤n) (hc : f ≤ shortcutOddCount f n+3)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    729*(2^f*(shortcutStep^[f] n+1)) ≤
      3^shortcutOddCount f n*(729*n+allowance (f-shortcutOddCount f n)) := by
  induction f with
  | zero => simp [shortcutOddCount,allowance];omega
  | succ f ih =>
    let k := shortcutOddCount f n
    let e := f-k
    let y := shortcutStep^[f] n
    have hk : k≤f := shortcutOddCount_le f n
    have hf : f=k+e := by unfold e; omega
    rw [shortcutOddCount_succ_last] at hc ⊢
    have hp := ih (by omega) (fun i h1 h2 => hsafe i h1 (by omega))
    change 729*(2^f*(y+1)) ≤ 3^k*(729*n+allowance e) at hp
    change 729*(2^(f+1)*(shortcutStep^[f+1] n+1)) ≤ 3^(k+y%2)*(729*n+allowance (f+1-(k+y%2)))
    by_cases hy : y%2=0
    · have he : e≤2 := by change f+1 ≤ k+y%2+3 at hc; omega
      have hstep : 2^(f+1)*(shortcutStep^[f+1] n+1)=2^f*(y+1)+2^f := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero hy,pow_succ,mul_assoc]
        change 2^f*(2*(y/2+1))=_
        rw [show 2*(y/2+1)=y+1+1 by omega,mul_add (2^f) (y+1),mul_one]
      have hh : 729*(2^(f+1)*(shortcutStep^[f+1] n+1)) ≤ 3^k*(729*n+allowance e)+729*2^f := by
        rw [hstep,mul_add];exact Nat.add_le_add_right hp _
      have hs := hsafe _ (by omega) le_rfl
      have hm := (Nat.mul_le_mul_left 729 (Nat.mul_le_mul_left (2^(f+1))
        (show n+2 ≤ shortcutStep^[f+1] n+1 by omega))).trans hh
      rw [hf] at hm
      have hcost := ratio he (earliest he hn hm)
      rw [←hf] at hcost
      have ht : allowance e ≤ allowance (e+1) := by interval_cases e <;> decide
      rw [hy,add_zero,show f+1-k=e+1 by omega]
      apply hh.trans
      apply (Nat.add_le_add_left hcost _).trans
      rw [←mul_add,add_assoc,Nat.add_sub_of_le ht]
    · have ho : y%2=1 := by omega
      have hstep : 2^(f+1)*(shortcutStep^[f+1] n+1)=3*(2^f*(y+1)) := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho,pow_succ,mul_assoc]
        change 2^f*(2*((3*y+1)/2+1))=_
        rw [show 2*((3*y+1)/2+1)=3*(y+1) by omega];ring
      rw [ho,show f+1-(k+1)=e by omega,hstep,pow_succ']
      linarith only [hp]

private theorem strict_slack (f n : ℕ) (he : shortcutOddCount f n+1 < f) :
    3^shortcutOddCount f n*(n+1)+2^f < 2*(2^f*(shortcutStep^[f] n+1)) - 3^shortcutOddCount f n*(n+1) := by
  induction f with
  | zero => omega
  | succ f ih =>
    rw [shortcutOddCount_succ_last] at he ⊢
    let y := shortcutStep^[f] n
    have base : 3^shortcutOddCount f n*(n+1) < 2^f*(y+1) := by
      have aux (i : ℕ) (hi : shortcutOddCount i n < i) :
          3^shortcutOddCount i n*(n+1)<2^i*(shortcutStep^[i] n+1) := by
        induction i with
        | zero => omega
        | succ i ih' =>
          rw [shortcutOddCount_succ_last] at hi ⊢
          have hb := (shortcutIterate_add_one_bounds i n).1
          rw [shortcutSlope_eq_three_pow] at hb
          rw [iterate_succ_apply',pow_succ,mul_assoc]
          by_cases h : shortcutStep^[i] n%2=0
          · rw [h,add_zero,shortcutStep_of_mod_two_eq_zero h]
            exact hb.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))
          · rw [show shortcutStep^[i] n%2=1 by omega,pow_succ 3,shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[i] n%2=1),
              show 2*((3*shortcutStep^[i] n+1)/2+1)=3*(shortcutStep^[i] n+1) by omega]
            linarith only [ih' (by omega)]
      exact aux f (by omega)
    change shortcutOddCount f n + y%2+1<f+1 at he
    change 3^(shortcutOddCount f n+y%2)*(n+1)+2^(f+1) <
      2*(2^(f+1)*(shortcutStep^[f+1] n+1))-3^(shortcutOddCount f n+y%2)*(n+1)
    rw [Nat.lt_sub_iff_add_lt,iterate_succ_apply',pow_succ (2:ℕ) f,mul_assoc (2^f) 2]
    by_cases h : y%2=0
    · rw [h,add_zero,shortcutStep_of_mod_two_eq_zero h,
        show 2*(y/2+1)=y+1+1 by omega]
      linarith only [base]
    · have ho : y%2=1 := by omega
      rw [ho,pow_succ 3,shortcutStep_of_mod_two_eq_one ho,show 2*((3*y+1)/2+1)=3*(y+1) by omega]
      have hh := ih (by omega)
      rw [Nat.lt_sub_iff_add_lt] at hh
      unfold y
      linarith only [hh,Nat.zero_le (2^f)]

/-- Shorter prefixes at the cut are impossible. At the two borderline
    times the congruence n = 3 mod 4 is decisive. -/
private theorem long {n m Y j k : ℕ} (_hn : 9≤n) (hn4 : n%4=3) (hk : 2≤k)
    (lo : 3^k*(n+1) < 2^(k+1)*(Y+1)) (hi : 3*(2^(k+1)*(Y+1)) < 3^k*(3*n+7))
    (hm : m<n) (hs : shortcutStep^[j] m=Y) : k<j := by
  have small : k-1 ≤ shortcutOddCount j m := by
    by_contra! ht
    have hh := ceiling (j:=j) (m:=m) (u:=k-2) (by omega)
    rw [hs] at hh
    have tr := hh.trans (Nat.mul_le_mul_left _ (show m+1≤n by omega))
    have h1 : 2^(k+1)=8*2^(k-2) := by rw [show k+1=3+(k-2) by omega,pow_add]; rfl
    have h2 : 3^k=9*3^(k-2) := by
      calc _ = 3^(2+(k-2)) := by rw [Nat.add_sub_of_le hk]
           _ = _ := by rw [pow_add];rfl
    rw [h1,h2] at lo
    linarith only [lo,tr,Nat.zero_le (3^(k-2)*n),Nat.zero_le (3^(k-2))]
  have hj := shortcutOddCount_le j m
  by_contra! h
  by_cases he : j=k
  · subst j
    by_cases hc : shortcutOddCount k m=k
    · have ht := full hc
      rw [hs] at ht
      rw [pow_succ',mul_assoc,ht] at lo hi
      have la : n+1 < 2*(m+1) := Nat.lt_of_mul_lt_mul_left (by
        rw [mul_left_comm 2] at lo; exact lo : 3^k*(n+1)<3^k*(2*(m+1)))
      have ha : 3*(2*(m+1))<3*n+7 := Nat.lt_of_mul_lt_mul_left (by
        rw [mul_left_comm 2,mul_left_comm 3] at hi; exact hi : 3^k*(3*(2*(m+1)))<3^k*(3*n+7))
      omega
    · have hb := (shortcutIterate_add_one_bounds k m).2
      rw [shortcutSlope_eq_three_pow,show shortcutOddCount k m=k-1 by omega,hs] at hb
      have h3 : 3^k=3*3^(k-1) := by
        calc _ = 3^(1+(k-1)) := by rw [Nat.add_sub_of_le (show 1≤k by omega)]
             _ = _ := by rw [pow_add,pow_one]
      rw [h3] at hb
      rw [pow_succ',h3] at lo
      have := Nat.mul_le_mul_left (3^(k-1)) (show 2*m+6≤3*(n+1) by omega)
      linarith only [this,hb,lo]
  · have hf := full (show shortcutOddCount j m=j by omega)
    rw [hs] at hf
    have hk' : k=j+1 := by omega
    rw [hk',show j+1+1=j+2 by omega,pow_add (2:ℕ),show (2:ℕ)^2=4 by rfl,
      mul_comm (2^j) 4,mul_assoc 4,hf,pow_succ' 3] at lo hi
    have ha : 3*(n+1)<4*(m+1) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^j)
      linarith only [lo]
    have hb : 4*(m+1)<3*n+7 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^j)
      linarith only [hi]
    omega

private theorem cut_count {n k x Y : ℕ} (hn3 : 3 ∣ n) (hn4 : n%4=3) (hne : x≠n)
    (lo : 3^k*(n+1) < 2^(k+1)*(Y+1)) (hi : 3*(2^(k+1)*(Y+1)) < 3^k*(3*n+7))
    (hx : shortcutStep^[k+1] x=Y) : shortcutOddCount (k+1) x<k := by
  by_contra! h
  have hc := shortcutOddCount_le (k+1) x
  by_cases he : shortcutOddCount (k+1) x=k+1
  · have ht := full he
    rw [hx,pow_succ' 3] at ht
    rw [ht] at lo hi
    have ha : n+1<3*(x+1) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^k); linarith only [lo]
    have hb : 9*(x+1)<3*n+7 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=3^k); linarith only [hi]
    omega
  have hco : shortcutOddCount (k+1) x=k := by omega
  have hl := (shortcutIterate_add_one_bounds (k+1) x).1
  have hu := even_cap (k+1) x
  rw [shortcutSlope_eq_three_pow,hco,hx] at hl
  rw [hco,hx,show k+1-k=1 by omega,pow_one] at hu
  have ha : n+1<x+2 := Nat.lt_of_mul_lt_mul_left (lo.trans_le hu)
  have hb : 3*(x+1)<3*n+7 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^k); linarith only [hi,hl]
  have he : x=n+1 := by omega
  have hxe : x%2=0 := by omega
  rw [shortcutOddCount_succ_mod,hxe,add_zero] at hco
  have hx' := full hco
  rw [iterate_succ_apply] at hx
  rw [hx,shortcutStep_of_mod_two_eq_zero hxe] at hx'
  rw [pow_succ',mul_assoc 2,hx'] at hi
  have hh : 6*(x/2+1)<3*n+7 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^k);linarith only [hi]
  omega

/-- Exclude even-edge arrivals at an odd image after three halvings. -/
theorem fresh {n K k j m Y : ℕ} (hn : 9≤n) (hn4 : n%4=3) (hn3 : 3 ∣ n)
    (hk : 2≤k) (hd : 3^K ∣ n-3)
    (lo : 3^k*(n+1) < 2^(k+1)*(Y+1)) (hi : 3*(2^(k+1)*(Y+1)) < 3^k*(3*n+7))
    (hm : m<n) (hs : shortcutStep^[j] m=Y) :
    k+K < shortcutOddCount j m := by
  have hj := long hn hn4 hk lo hi hm hs
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le (show k+1≤j from hj)
  let x := shortcutStep^[p] m
  have hx : shortcutStep^[k+1] x=Y := by unfold x; rw [← iterate_add_apply,←hp,hs]
  have hne : x≠n := fun he => (not_le_of_gt hm) (triple (m:=m) (j:=p) he hn3)
  let c := shortcutOddCount (k+1) x
  have hc : c<k := cut_count hn3 hn4 hne lo hi hx
  let d := 3^(k-c)
  have hd3 : 3≤d := Nat.pow_le_pow_right (n:=3) (by decide) (show 1≤k-c by omega)
  have hprod : 3^c*d=3^k := by unfold d; rw [←pow_add,Nat.add_sub_of_le hc.le]
  have lb := (shortcutIterate_add_one_bounds (k+1) x).1
  rw [shortcutSlope_eq_three_pow,hx] at lb
  have hlow : d*(n+1) ≤ x+3*d := by
    have ub := even_cap (k+1) x
    rw [hx] at ub
    have ha : 2^(k+1-c)≤3*d := by
      rw [show k+1-c=k-c+1 by omega,pow_succ]
      have := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) (k-c)
      unfold d; omega
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    exact lo.le.trans (ub.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _)))
  have hu : x+1 ≤ d*(n+4) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^c)
    rw [←mul_assoc,hprod]
    apply lb.trans
    linarith only [hi,Nat.zero_le (3^k)]
  by_contra! h
  have hct : shortcutOddCount p m+c ≤ k+K := by
    rw [hp,add_comm (k+1) p,shortcutOddCount_iterate_add] at h
    exact h
  have hdiv : shortcutSlope p m ∣ d*(n-3) := by
    rw [shortcutSlope_eq_three_pow]
    refine (pow_dvd_pow 3 (show shortcutOddCount p m≤k-c+K by omega)).trans ?_
    rw [pow_add]
    exact Nat.mul_dvd_mul_left d hd
  exact forbid hd3 (by omega) hm hdiv hlow hu

private theorem range {n f k : ℕ} (hn : 9≤n)
    (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n)
    (hcf : shortcutOddCount (f+1) n=k)
    (hfk : f=k+2) (ho : shortcutStep^[f] n%2=1) :
    3^k*(n+1) < 2^(k+1)*(4*shortcutStep^[f+1] n+1) ∧
    3*(2^(k+1)*(4*shortcutStep^[f+1] n+1)) < 3^k*(3*n+7) := by
  have hu := cap hn (by omega : f+1 ≤ shortcutOddCount (f+1) n+3) hsafe
  rw [hcf,show f+1-k=3 by omega,show allowance 3=1597 by rfl] at hu
  have ho' : 2*(shortcutStep^[f+1] n+1)=3*(shortcutStep^[f] n+1) := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  have hC : shortcutOddCount f n=k-1 := by rw [shortcutOddCount_succ_last,ho] at hcf; omega
  have hsl := strict_slack f n (by omega)
  rw [Nat.lt_sub_iff_add_lt] at hsl
  have hpr : 3^k=3*3^shortcutOddCount f n := by
    rw [←hcf,shortcutOddCount_succ_last,ho,pow_succ']
  have hpow : 2^f=2^(k+1)*2 := by rw [hfk,pow_succ]
  have hh := congrArg (fun a => 2^f*a) ho'
  constructor
  · rw [hpr]
    rw [hpow] at hh hsl
    linarith only [hh,hsl]
  · rw [pow_succ (2:ℕ) f,hpow] at hu
    linarith only [hu,Nat.zero_le (2^(k+1)),show 0<3^k by positivity]
private theorem mod_four {n f : ℕ} (hf : 2≤f)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) : n%4=3 := by
  have h1 := hsafe 1 (by decide) (by omega)
  have h2 := hsafe 2 (by decide) hf
  rw [iterate_one] at h1
  rw [show 2=1+1 by rfl,iterate_succ_apply',iterate_one] at h2
  by_cases hn : Even n
  · rw [shortcutStep,ite_eq_left hn] at h1; omega
  · by_cases he : Even (shortcutStep n)
    · rw [shortcutStep,ite_eq_left he,shortcutStep,ite_eq_right hn] at h2; omega
    rw [Nat.even_iff,shortcutStep,ite_eq_right hn] at he
    rw [Nat.even_iff] at hn
    omega

/-- For all prefixes with at most three separated halvings. No limit
    on intervening odds, the final odd run, or the visitor's length. -/
theorem all_visits {n K f m j : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hcount : f ≤ shortcutOddCount f n+3)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    shortcutOddCount f n+K < shortcutOddCount j m := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  induction f generalizing j with
  | zero => exact OneHalvingBarrier.all_visits hn hk hd (by omega) hsafe hm hlt hs
  | succ f ih =>
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+2
    · exact TwoHalvingBarrier.all_visits hn hk hd hshort hsep hsafe hm hlt hs
    have hcf := shortcutOddCount_succ_last f n
    have hn4 := mod_four (by omega : 2≤f+1) hsafe
    have hn9 : 9≤n := by omega
    have hi := even_cap (f+1) n
    have lo := (shortcutIterate_add_one_bounds (f+1) n).1
    rw [shortcutSlope_eq_three_pow] at lo
    let k := shortcutOddCount (f+1) n
    have hfk : f+1=k+3 := by unfold k; omega
    have hstep : f+1-k=3 := by omega
    change 2^(f+1)*(shortcutStep^[f+1] n+1) ≤ 3^k*(n+2^(f+1-k)) at hi
    rw [hstep,show (2:ℕ)^3=8 by rfl] at hi
    have hlast := hsafe _ (by omega) le_rfl
    have hk3 : 3≤k := by
      have hbd := (Nat.mul_le_mul_left (2^(f+1)) (show n+2 ≤ shortcutStep^[f+1] n+1 by omega)).trans hi
      rw [hfk] at hbd
      by_contra! hb
      interval_cases k <;> norm_num at hbd <;> omega
    obtain ⟨l,rfl,he⟩ := peel hs (hlt.trans hlast)
    have common (hc : shortcutStep^[l] m=shortcutStep^[f] n) :
        shortcutOddCount (f+1) n + K < shortcutOddCount (l+1) m := by
      have hh : Separated f n := fun i hle => hsep i (by omega)
      have := ih (by omega) hh (fun i h1 h2 => hsafe i h1 (by omega)) hc
      rw [shortcutOddCount_succ_last l,hc]
      omega
    by_cases ho : shortcutStep^[f] n%2=1
    · rcases he with he|he
      · have hx : shortcutStep^[f+1] n%3=2 := by
          rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho]; omega
        obtain ⟨i,rfl,hp⟩ := peel he (by omega)
        have hR := range hn9 hsafe (show shortcutOddCount (f+1) n=k from rfl) (by omega) ho
        have h₀ := ThreeHalvingBarrier.fresh (j:=i) hn9 hn4 hn3 (by omega : 2≤k) hd
          hR.1 hR.2 hlt (by omega)
        rw [shortcutOddCount_succ_last (i+1),shortcutOddCount_succ_last i]
        change k+K < _
        omega
      · apply common
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho] at he
        omega
    · have hres : shortcutStep^[f] n%3=2 := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
        have hodd : shortcutStep^[t] n%2=1 := by
          by_contra! h
          have hp := hsep t (by omega) (by omega)
          rw [show t+1=f by omega] at hp
          omega
        rw [ht,iterate_succ_apply',shortcutStep_of_mod_two_eq_one hodd]; omega
      rw [iterate_succ_apply',shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega))] at he
      exact common (by omega)


/-- Combine the verified odd-count bound with the mixed clock theorem. -/
theorem clock {n K f m j : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hc : f ≤ shortcutOddCount f n+3)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    2^(f+1)*3^K < 2^j := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  cases f with
  | zero =>
    rw [iterate_zero_apply] at hs
    exact False.elim ((not_le_of_gt hlt) (triple hs (by omega)))
  | succ f =>
    have h1 := hsafe 1 (by omega) (by omega)
    have ho : n%2=1 := by
      by_contra! h
      rw [iterate_one,shortcutStep_of_mod_two_eq_zero (by omega : n%2=0)] at h1
      omega
    have hn9 : 9≤n := by omega
    have hv : 2*3^K ∣ n-3 :=
      ((show Nat.Coprime 2 3 by decide).pow_right K).mul_dvd_of_dvd_of_dvd (by omega) hd
    have hw := Nat.le_of_dvd (show 0 < n-3 by omega) hv
    have hu := cap hn9 hc hsafe
    have ha : allowance (f+1-shortcutOddCount (f+1) n) ≤ 1597 := by
      unfold allowance;split_ifs <;> decide
    have hub := hu.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _))
    have hcap : 2^(f+1)*(shortcutStep^[f+1] n+1) ≤ 3^shortcutOddCount (f+1) n*(n+1+2) := by
      linarith only [hub,Nat.zero_le (3^shortcutOddCount (f+1) n)]
    exact ProjectedVisitorClock.mixed (e:=2) hk hcap (by omega)
      (fun _ _ a b e => ThreeHalvingBarrier.all_visits hn hk hd hc hsep hsafe a b e) hm hlt hs

#print axioms cap
#print axioms fresh
#print axioms all_visits
#print axioms clock

end CollatzConjecture.ThreeHalvingBarrier
