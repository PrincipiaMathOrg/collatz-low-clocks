import Collatz.Community.Ledger.WideVisitorCut
import Collatz.Community.Ledger.SeparatedArrival

/- Separated halves through the fourth at arbitrary times. The virtual
   endpoint 4X absorbs both forced steps on a competing path. -/
namespace CollatzConjecture.FourHalvingBarrier
open Function FirstForkClock OneHalvingBarrier TwoHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem cost {k : ℕ} (hk : 7≤k) : 729*2^(k+3) ≤ 347*3^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [show k+1+3=k+3+1 by omega,pow_succ,pow_succ 3]
    linarith only [ih,Nat.zero_le (3^k)]

/-- In units of 1/729 the fourth halving costs at most 347.
    This uses strict survival and allows arbitrary odd stretches. -/
theorem cap {n f : ℕ} (hn : 9≤n) (hc : f ≤ shortcutOddCount f n+4)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    3*(2^f*(shortcutStep^[f] n+1)) ≤ 3^shortcutOddCount f n*(3*n+8) := by
  induction f with
  | zero => simp [shortcutOddCount];omega
  | succ f ih =>
    let k := shortcutOddCount f n
    let y := shortcutStep^[f] n
    have he := shortcutOddCount_succ_last f n
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+3
    · have hh := ThreeHalvingBarrier.cap hn hshort hsafe
      have ha : ThreeHalvingBarrier.allowance (f+1-shortcutOddCount (f+1) n) ≤ 1597 := by
        unfold ThreeHalvingBarrier.allowance;split_ifs <;> decide
      have hub := hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _))
      linarith only [hub,Nat.zero_le (3^shortcutOddCount (f+1) n)]
    by_cases hy : y%2=0
    · have hfk : f=k+3 := by unfold y at hy;unfold k;omega
      have hp := ThreeHalvingBarrier.cap (f:=f) hn (by omega) (fun i a b => hsafe i a (by omega))
      change 729*(2^f*(y+1)) ≤ 3^k*(729*n+ThreeHalvingBarrier.allowance (f-k)) at hp
      rw [show f-k=3 by omega,show ThreeHalvingBarrier.allowance 3=1597 by rfl] at hp
      have hstep : 2^(f+1)*(shortcutStep^[f+1] n+1)=2^f*(y+1)+2^f := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero hy,pow_succ,mul_assoc]
        change 2^f*(2*(y/2+1))=_
        rw [show 2*(y/2+1)=y+1+1 by omega,mul_add (2^f) (y+1),mul_one]
      have hh : 729*(2^(f+1)*(shortcutStep^[f+1] n+1)) ≤ 3^k*(729*n+1597)+729*2^f := by
        rw [hstep,mul_add];exact Nat.add_le_add_right hp _
      have hs := hsafe _ (by omega) le_rfl
      have hm := (Nat.mul_le_mul_left 729 (Nat.mul_le_mul_left (2^(f+1))
        (show n+2 ≤ shortcutStep^[f+1] n+1 by omega))).trans hh
      have hk : 7≤k := by
        rw [hfk] at hm
        by_contra! h
        interval_cases k <;> norm_num at hm <;> omega
      have hcost := cost hk
      rw [←hfk] at hcost
      rw [he,hy,add_zero]
      change _ ≤ 3^k*(3*n+8)
      linarith only [hh,hcost]
    · have ho : y%2=1 := by omega
      have hstep : 2^(f+1)*(shortcutStep^[f+1] n+1)=3*(2^f*(shortcutStep^[f] n+1)) := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho,pow_succ,mul_assoc]
        change 2^f*(2*((3*y+1)/2+1))=3*(2^f*(y+1))
        rw [show 2*((3*y+1)/2+1)=3*(y+1) by omega];ring
      rw [he,ho,hstep,pow_succ']
      linarith only [ih (by unfold y at ho;omega) (fun i a b => hsafe i a (by omega))]

theorem strict_slack (f n : ℕ) (he : shortcutOddCount f n+1 < f) :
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

private theorem range {n f k : ℕ} (hn : 9≤n)
    (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n)
    (hcf : shortcutOddCount (f+1) n=k)
    (hfk : f=k+3) (ho : shortcutStep^[f] n%2=1) :
    3^k*(n+1) < 2^(k+2)*(4*shortcutStep^[f+1] n+1) ∧
    3*(2^(k+2)*(4*shortcutStep^[f+1] n+1)) < 3^k*(3*n+9) := by
  have hu := cap hn (by omega : f+1 ≤ shortcutOddCount (f+1) n+4) hsafe
  rw [hcf] at hu
  have ho' : 2*(shortcutStep^[f+1] n+1)=3*(shortcutStep^[f] n+1) := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  have hC : shortcutOddCount f n=k-1 := by rw [shortcutOddCount_succ_last,ho] at hcf; omega
  have hsl := strict_slack f n (by omega)
  rw [Nat.lt_sub_iff_add_lt] at hsl
  have hpr : 3^k=3*3^shortcutOddCount f n := by
    rw [←hcf,shortcutOddCount_succ_last,ho,pow_succ']
  have hpow : 2^f=2^(k+2)*2 := by rw [hfk,pow_succ]
  have hh := congrArg (fun a => 2^f*a) ho'
  constructor
  · rw [hpr]
    rw [hpow] at hh hsl
    linarith only [hh,hsl]
  · rw [pow_succ (2:ℕ) f,hpow] at hu
    linarith only [hu,Nat.zero_le (2^(k+2)),show 0<3^k by positivity]

theorem mod_four {n f : ℕ} (hf : 2≤f)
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

/-- For all prefixes with at most four separated halvings. No limit
    on intervening odds, the final odd run, or the visitor's length. -/
theorem all_visits {n K f m j : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hcount : f ≤ shortcutOddCount f n+4)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    shortcutOddCount f n+K < shortcutOddCount j m := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  induction f generalizing j with
  | zero => exact OneHalvingBarrier.all_visits hn hk hd (by omega) hsafe hm hlt hs
  | succ f ih =>
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+3
    · exact ThreeHalvingBarrier.all_visits hn hk hd hshort hsep hsafe hm hlt hs
    have hcf := shortcutOddCount_succ_last f n
    have hn4 := mod_four (by omega : 2≤f+1) hsafe
    have hn9 : 9≤n := by omega
    let k := shortcutOddCount (f+1) n
    have hfk : f+1=k+4 := by unfold k;omega
    have hlast := hsafe _ (by omega) le_rfl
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
        obtain ⟨b,v,hb,hy,hv,_⟩ := SeparatedArrival.tag hn9 (by omega) hsep hsafe ho
        have hu : 2^(k+2)*(4*shortcutStep^[f+1] n+1) ≤ 3^k*(n+4) := by
          linarith only [hR.2,Nat.zero_le (3^k)]
        have h₀ := WideVisitorCut.projection (k:=k) (j:=i) hb hn hn4 hn3 hd
          hy hv hR.1 hu hlt (by omega)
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
    (hc : f ≤ shortcutOddCount f n+4)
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
    have hcap : 2^(f+1)*(shortcutStep^[f+1] n+1) ≤ 3^shortcutOddCount (f+1) n*(n+1+2) := by
      linarith only [hu,Nat.zero_le (3^shortcutOddCount (f+1) n)]
    exact ProjectedVisitorClock.mixed (e:=2) hk hcap (by omega)
      (fun _ _ a b e => FourHalvingBarrier.all_visits hn hk hd hc hsep hsafe a b e) hm hlt hs

#print axioms cap
#print axioms all_visits
#print axioms clock

end CollatzConjecture.FourHalvingBarrier
