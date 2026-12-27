import Collatz.Community.Ledger.SeparatedRuns
import Collatz.Community.Ledger.ReservedWindow

/- Five isolated halvings at arbitrary times. A short initial run and a
   reserved pair of halvings exclude each borderline comparison. -/
namespace CollatzConjecture.FiveHalvingBarrier
open Function FirstForkClock OneHalvingBarrier TwoHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem cost {k : ℕ} (hk : 8≤k) : 3*2^(k+4) ≤ 2*3^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [show k+1+4=k+4+1 by omega,pow_succ,pow_succ 3]
    linarith only [ih,Nat.zero_le (3^k)]

theorem cap {n f : ℕ} (hn : 9≤n) (hc : f ≤ shortcutOddCount f n+5)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    3*(2^f*(shortcutStep^[f] n+1)) ≤ 3^shortcutOddCount f n*(3*n+10) := by
  induction f with
  | zero => simp [shortcutOddCount];omega
  | succ f ih =>
    let k := shortcutOddCount f n
    let y := shortcutStep^[f] n
    have he := shortcutOddCount_succ_last f n
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+4
    · have hh := FourHalvingBarrier.cap hn hshort hsafe
      linarith only [hh,Nat.zero_le (3^shortcutOddCount (f+1) n)]
    by_cases hy : y%2=0
    · have hfk : f=k+4 := by unfold y at hy;unfold k;omega
      have hp := FourHalvingBarrier.cap (f:=f) hn (by omega) (fun i a b => hsafe i a (by omega))
      change 3*(2^f*(y+1)) ≤ 3^k*(3*n+8) at hp
      have hstep : 2^(f+1)*(shortcutStep^[f+1] n+1)=2^f*(y+1)+2^f := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero hy,pow_succ,mul_assoc]
        change 2^f*(2*(y/2+1))=_
        rw [show 2*(y/2+1)=y+1+1 by omega,mul_add (2^f) (y+1),mul_one]
      have hh : 3*(2^(f+1)*(shortcutStep^[f+1] n+1)) ≤ 3^k*(3*n+8)+3*2^f := by
        rw [hstep,mul_add];exact Nat.add_le_add_right hp _
      have hs := hsafe _ (by omega) le_rfl
      have hm := (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left (2^(f+1))
        (show n+2 ≤ shortcutStep^[f+1] n+1 by omega))).trans hh
      have hk : 8≤k := by
        rw [hfk] at hm
        by_contra! h
        interval_cases k <;> norm_num at hm <;> omega
      have hcost := cost hk
      rw [←hfk] at hcost
      rw [he,hy,add_zero]
      change _ ≤ 3^k*(3*n+10)
      linarith only [hh,hcost]
    · have ho : y%2=1 := by omega
      have hstep : 2^(f+1)*(shortcutStep^[f+1] n+1)=3*(2^f*(shortcutStep^[f] n+1)) := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho,pow_succ,mul_assoc]
        change 2^f*(2*((3*y+1)/2+1))=3*(2^f*(y+1))
        rw [show 2*((3*y+1)/2+1)=3*(y+1) by omega];ring
      rw [he,ho,hstep,pow_succ']
      linarith only [ih (by unfold y at ho;omega) (fun i a b => hsafe i a (by omega))]

private theorem range {n f k : ℕ} (hn : 9≤n)
    (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n)
    (hcf : shortcutOddCount (f+1) n=k)
    (hfk : f=k+4) (ho : shortcutStep^[f] n%2=1) :
    3^k*(n+1) < 2^(k+3)*(4*shortcutStep^[f+1] n+1) ∧
    3*(2^(k+3)*(4*shortcutStep^[f+1] n+1)) < 3^k*(3*n+10) := by
  have hu := cap hn (by omega : f+1 ≤ shortcutOddCount (f+1) n+5) hsafe
  rw [hcf] at hu
  have ho' : 2*(shortcutStep^[f+1] n+1)=3*(shortcutStep^[f] n+1) := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  have hC : shortcutOddCount f n=k-1 := by rw [shortcutOddCount_succ_last,ho] at hcf; omega
  have hsl := FourHalvingBarrier.strict_slack f n (by omega)
  rw [Nat.lt_sub_iff_add_lt] at hsl
  have hpr : 3^k=3*3^shortcutOddCount f n := by
    rw [←hcf,shortcutOddCount_succ_last,ho,pow_succ']
  have hpow : 2^f=2^(k+3)*2 := by rw [hfk,pow_succ]
  have hh := congrArg (fun a => 2^f*a) ho'
  constructor
  · rw [hpr]
    rw [hpow] at hh hsl
    linarith only [hh,hsl]
  · rw [pow_succ (2:ℕ) f,hpow] at hu
    linarith only [hu,show 0<2^(k+3) by positivity,show 0<3^k by positivity]

theorem early {n f : ℕ} (hf : 4≤f)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) : n%16≠3 := by
  intro h
  have h1 : shortcutStep n=(3*n+1)/2 := shortcutStep_of_mod_two_eq_one (by omega)
  have h2 : shortcutStep (shortcutStep n)=(3*shortcutStep n+1)/2 :=
    shortcutStep_of_mod_two_eq_one (by omega)
  have h3 : shortcutStep (shortcutStep (shortcutStep n))=shortcutStep (shortcutStep n)/2 :=
    shortcutStep_of_mod_two_eq_zero (by omega)
  have h4 := shortcutStep_of_mod_two_eq_zero
    (by omega : shortcutStep (shortcutStep (shortcutStep n))%2=0)
  have := hsafe 4 (by decide) hf
  change n<shortcutStep (shortcutStep (shortcutStep (shortcutStep n))) at this
  omega

/-- For all prefixes with at most five separated halvings. No limit
    on intervening odds, the final odd run, or the visitor's length. -/
theorem all_visits {n K f m j : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hcount : f ≤ shortcutOddCount f n+5)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    shortcutOddCount f n+K < shortcutOddCount j m := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  induction f generalizing j with
  | zero => exact OneHalvingBarrier.all_visits hn hk hd (by omega) hsafe hm hlt hs
  | succ f ih =>
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+4
    · exact FourHalvingBarrier.all_visits hn hk hd hshort hsep hsafe hm hlt hs
    have hcf := shortcutOddCount_succ_last f n
    have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f+1) hsafe
    have hn9 : 9≤n := by omega
    let k := shortcutOddCount (f+1) n
    have hfk : f+1=k+5 := by unfold k;omega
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
        obtain ⟨b,v,hb,hy,hv,hbig,hnd⟩ := SeparatedRuns.boundary hn9 (by omega) hsep hsafe ho
        have h15 : 15≤n := by omega
        have w : ReservedWindow.Window n k b v (4*shortcutStep^[f+1] n) :=
          ⟨hR.1,hR.2.le,hy,hv,hbig,by omega,hn4,early (by omega) hsafe,hnd,hn3,h15⟩
        have h₀ := ReservedWindow.projection (j:=i) w hd hlt (by omega)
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
    (hc : f ≤ shortcutOddCount f n+5)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    2^(f+1)*3^K < 2^j := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  cases f with
  | zero =>
    rw [iterate_zero_apply] at hs
    exact False.elim ((not_le_of_gt hlt) (triple hs (by omega)))
  | succ f =>
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+4
    · exact FourHalvingBarrier.clock hn hk hd hshort hsep hsafe hm hlt hs
    have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f+1) hsafe
    have hn9 : 9≤n := by omega
    have hv : 4*3^K ∣ n-3 :=
      ((show Nat.Coprime 4 3 by decide).pow_right K).mul_dvd_of_dvd_of_dvd (by omega) hd
    have hw := Nat.le_of_dvd (show 0 < n-3 by omega) hv
    have hu := cap hn9 hc hsafe
    have hcap : 2^(f+1)*(shortcutStep^[f+1] n+1) ≤ 3^shortcutOddCount (f+1) n*(n+1+3) := by
      linarith only [hu,Nat.zero_le (3^shortcutOddCount (f+1) n)]
    exact ProjectedVisitorClock.mixed (e:=3) hk hcap (by omega)
      (fun _ _ a b e => FiveHalvingBarrier.all_visits hn hk hd hc hsep hsafe a b e) hm hlt hs

#print axioms cap
#print axioms all_visits
#print axioms clock

end CollatzConjecture.FiveHalvingBarrier
