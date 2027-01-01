import Collatz.Community.Ledger.TripleWindow
import Collatz.Community.Ledger.FiveHalvingBarrier

/- Six isolated halvings. Reserving three even steps in the competing
   path handles the new borderline times without counting parity words. -/
namespace CollatzConjecture.SixHalvingBarrier
open Function FirstForkClock OneHalvingBarrier TwoHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem cost {k e : ℕ} (he : e=4 ∨ e=5) (hk : 2*e+1≤k) :
    2*2^(k+e) ≤ 3^k := by
  induction k,hk using Nat.le_induction with
  | base => rcases he with rfl|rfl <;> decide
  | succ k _ ih =>
    rw [show k+1+e=k+e+1 by omega,pow_succ,pow_succ 3]
    linarith only [ih,Nat.zero_le (3^k)]

/-- From the fourth safe halving to the sixth each increment of
    the normalized additive term is at most one half. -/
theorem cap {n f : ℕ} (hn : 15≤n) (hc : f ≤ shortcutOddCount f n+6)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n) :
    6*(2^f*(shortcutStep^[f] n+1)) ≤ 3^shortcutOddCount f n*
      (6*n+16+3*(f-shortcutOddCount f n-4)) := by
  induction f with
  | zero => simp [shortcutOddCount];omega
  | succ f ih =>
    let k := shortcutOddCount f n
    let y := shortcutStep^[f] n
    let e := f-k
    have he := shortcutOddCount_succ_last f n
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+4
    · have hh := FourHalvingBarrier.cap (by omega) hshort hsafe
      rw [show f+1-shortcutOddCount (f+1) n-4=0 by omega]
      linarith only [hh]
    have hp := ih (by omega) (fun i a b => hsafe i a (by omega))
    change 6*(2^f*(y+1)) ≤ 3^k*(6*n+16+3*(e-4)) at hp
    by_cases hy : y%2=0
    · have hes : e=4 ∨ e=5 := by unfold e k;unfold y at hy;omega
      have hfk : f=k+e := by have : k≤f := shortcutOddCount_le f n;unfold e;omega
      have hstep : 2^(f+1)*(shortcutStep^[f+1] n+1)=2^f*(y+1)+2^f := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero hy,pow_succ,mul_assoc]
        change 2^f*(2*(y/2+1))=_
        rw [show 2*(y/2+1)=y+1+1 by omega,mul_add (2^f) (y+1),mul_one]
      have hh : 6*(2^(f+1)*(shortcutStep^[f+1] n+1)) ≤ 3^k*(6*n+16+3*(e-4))+6*2^f := by
        rw [hstep,mul_add];exact Nat.add_le_add_right hp _
      have hs := hsafe _ (by omega) le_rfl
      have hm := (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left (2^(f+1))
        (show n+2 ≤ shortcutStep^[f+1] n+1 by omega))).trans hh
      have hk : 2*e+1≤k := by
        rw [hfk] at hm
        by_contra! h
        rcases hes with ha|ha <;> rw [ha] at hm h <;> norm_num at h <;>
          interval_cases k <;> norm_num at hm <;> omega
      have hcost := cost hes hk
      rw [←hfk] at hcost
      rw [he,hy,add_zero]
      change _ ≤ 3^k*(6*n+16+3*(f+1-k-4))
      rw [show f+1-k-4=e-4+1 by omega]
      linarith only [hh,hcost]
    · have ho : y%2=1 := by omega
      have hstep : 2^(f+1)*(shortcutStep^[f+1] n+1)=3*(2^f*(y+1)) := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho,pow_succ,mul_assoc]
        change 2^f*(2*((3*y+1)/2+1))=3*(2^f*(y+1))
        rw [show 2*((3*y+1)/2+1)=3*(y+1) by omega];ring
      rw [he,ho,hstep,pow_succ']
      change _ ≤ 3*3^k*(6*n+16+3*(f+1-(k+1)-4))
      rw [show f+1-(k+1)=e by unfold e;omega]
      linarith only [hp]

private theorem range {n f k : ℕ} (hn : 15≤n)
    (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n)
    (hcf : shortcutOddCount (f+1) n=k)
    (hfk : f=k+5) (ho : shortcutStep^[f] n%2=1) :
    3^k*(n+1) < 2^(k+4)*(4*shortcutStep^[f+1] n+1) ∧
    3*(2^(k+4)*(4*shortcutStep^[f+1] n+1)) < 3^k*(3*n+11) := by
  have hu := cap hn (by omega : f+1 ≤ shortcutOddCount (f+1) n+6) hsafe
  rw [hcf,show f+1-k-4=2 by omega] at hu
  have ho' : 2*(shortcutStep^[f+1] n+1)=3*(shortcutStep^[f] n+1) := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  have hC : shortcutOddCount f n=k-1 := by rw [shortcutOddCount_succ_last,ho] at hcf; omega
  have hsl := FourHalvingBarrier.strict_slack f n (by omega)
  rw [Nat.lt_sub_iff_add_lt] at hsl
  have hpr : 3^k=3*3^shortcutOddCount f n := by
    rw [←hcf,shortcutOddCount_succ_last,ho,pow_succ']
  have hpow : 2^f=2^(k+4)*2 := by rw [hfk,pow_succ]
  have hh := congrArg (fun a => 2^f*a) ho'
  constructor
  · rw [hpr]
    rw [hpow] at hh hsl
    linarith only [hh,hsl]
  · rw [pow_succ (2:ℕ) f,hpow] at hu
    linarith only [hu,show 0<2^(k+4) by positivity,show 0<3^k by positivity]

/-- For all prefixes with at most six separated halvings. No limit
    on intervening odds, the final odd run, or the visitor's length. -/
theorem all_visits {n K f m j : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hcount : f ≤ shortcutOddCount f n+6)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    shortcutOddCount f n+K < shortcutOddCount j m := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  induction f generalizing j with
  | zero => exact OneHalvingBarrier.all_visits hn hk hd (by omega) hsafe hm hlt hs
  | succ f ih =>
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+5
    · exact FiveHalvingBarrier.all_visits hn hk hd hshort hsep hsafe hm hlt hs
    have hcf := shortcutOddCount_succ_last f n
    have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f+1) hsafe
    have hn15 : 15≤n := by omega
    let k := shortcutOddCount (f+1) n
    have hfk : f+1=k+6 := by unfold k;omega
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
        have hR := range hn15 hsafe (show shortcutOddCount (f+1) n=k from rfl) (by omega) ho
        obtain ⟨b,v,hb,hy,hv,hbig,hnd⟩ := SeparatedRuns.boundary (by omega) (by omega) hsep hsafe ho
        have h15 : 15≤n := by omega
        have w : TripleWindow.Window n k b v (4*shortcutStep^[f+1] n) :=
          ⟨hR.1,hR.2,hy,hv,hbig,by omega,hn4,FiveHalvingBarrier.early (by omega) hsafe,hnd,hn3,h15⟩
        have h₀ := TripleWindow.projection (j:=i) w hd hlt (by omega)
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
    (hc : f ≤ shortcutOddCount f n+6)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (hm : 0 < m) (hlt : m<n) (hs : shortcutStep^[j] m=shortcutStep^[f] n) :
    2^(f+1)*3^K < 2^j := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  cases f with
  | zero =>
    rw [iterate_zero_apply] at hs
    exact False.elim ((not_le_of_gt hlt) (triple hs (by omega)))
  | succ f =>
    by_cases hshort : f+1 ≤ shortcutOddCount (f+1) n+5
    · exact FiveHalvingBarrier.clock hn hk hd hshort hsep hsafe hm hlt hs
    have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f+1) hsafe
    have hn15 : 15≤n := by omega
    have hv : 4*3^K ∣ n-3 :=
      ((show Nat.Coprime 4 3 by decide).pow_right K).mul_dvd_of_dvd_of_dvd (by omega) hd
    have hw := Nat.le_of_dvd (show 0 < n-3 by omega) hv
    have hu := cap hn15 hc hsafe
    rw [show f+1-shortcutOddCount (f+1) n-4=2 by omega] at hu
    have hcap : 2^(f+1)*(shortcutStep^[f+1] n+1) ≤ 3^shortcutOddCount (f+1) n*(n+1+3) := by
      linarith only [hu,Nat.zero_le (3^shortcutOddCount (f+1) n)]
    exact ProjectedVisitorClock.mixed (e:=3) hk hcap (by omega)
      (fun _ _ a b e => SixHalvingBarrier.all_visits hn hk hd hc hsep hsafe a b e) hm hlt hs

#print axioms cap
#print axioms all_visits
#print axioms clock

end CollatzConjecture.SixHalvingBarrier



/- Three isolated halvings followed by an arbitrary odd run and the
   first adjacent pair. Exact decision for the entire odd-step budget. -/
namespace CollatzConjecture.FiveExitDecision
open Function FirstForkClock DoubleExitBarrier TwoHalvingBarrier ExitThreshold
set_option autoImplicit false
set_option maxHeartbeats 2300000

private theorem window {n k f U b v z X : ℕ} (hn : 15≤n) (hn3 : 3 ∣ n)
    (hfk : f=k+3) (hc : shortcutOddCount f n=k) (hu : shortcutStep^[f] n=U)
    (hsep : Separated f n) (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (w : Exit U b v z X) (hbig : 2*n≤U) :
    TripleWindow.Window n (k+b) b v (2*z) := by
  have h4 := FourHalvingBarrier.mod_four (by omega : 2≤f) hsafe
  have hp := ThreeHalvingBarrier.cap (by omega : 9≤n) (by omega : f ≤ shortcutOddCount f n+3) hsafe
  rw [hu,hc,show f-k=3 by omega,show ThreeHalvingBarrier.allowance 3=1597 by rfl] at hp
  have hk : 7≤k := by
    have hh := (Nat.mul_le_mul_left 729 (Nat.mul_le_mul_left (2^f)
      (show 2*n+1 ≤ U+1 by omega))).trans hp
    rw [hfk] at hh
    by_contra! h
    interval_cases k <;> norm_num at hh <;> omega
  have hs := FourHalvingBarrier.strict_slack f n (by omega)
  rw [Nat.lt_sub_iff_add_lt,hc,hu] at hs
  have heq : 2^(k+b+4)*(2*z+1) = 3^b*(2^f*(U+1)) := by
    rw [w.parent,w.start,show k+b+4=f+(b+1) by omega,pow_add (2:ℕ) f]
    ring
  have lo : 3^k*(n+1)<2^f*(U+1) := by linarith only [hs,Nat.zero_le (2^f)]
  have hi : 3*(2^f*(U+1)) < 3^k*(3*n+11) := by linarith only [hp,show 0<3^k by positivity]
  have hun := w.start
  rw [pow_succ',mul_assoc] at hun
  refine ⟨?_,?_,w.parent,(unit w).1,by omega,by omega,h4,
    FiveHalvingBarrier.early (by omega : 4≤f) hsafe,?_,hn3,hn⟩
  · rw [heq,add_comm k b,pow_add,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lo (by positivity)
  · rw [heq,add_comm k b,pow_add,mul_assoc,mul_left_comm 3 (3^b)]
    exact Nat.mul_lt_mul_of_pos_left hi (by positivity)
  · rw [Nat.add_sub_cancel,←hc]
    exact SeparatedRuns.short (by omega) hsep

/-- The prefix to U has three separated halvings, followed by b+1 odds
    and two more halvings. All times on the competing path are allowed.
    The start U of the odd run is immediately after an isolated halving. -/
theorem classified {n K f U b v z X : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hc : f=shortcutOddCount f n+3) (hu : shortcutStep^[f] n=U) (w : Exit U b v z X)
    (hsep : Separated (f+(b+2)) n)
    (hsafe : ∀ i, 0 < i → i ≤ f+(b+3) → n<shortcutStep^[i] n) :
    Within n K (f+(b+3)) ↔ z<n ∨ U<2*n := by
  obtain ⟨h2,h3,hc2,hc3⟩ := ExitThreshold.original w
  have hX2 : shortcutStep^[f+(b+2)] n=2*X := by rw [add_comm,iterate_add_apply,hu,h2]
  have hX : shortcutStep^[f+(b+3)] n=X := by rw [add_comm,iterate_add_apply,hu,h3]
  have hC2 : shortcutOddCount (f+(b+2)) n=shortcutOddCount f n+(b+1) := by
    rw [shortcutOddCount_iterate_add,hu,hc2]
  have hC : shortcutOddCount (f+(b+3)) n=shortcutOddCount f n+(b+1) := by
    rw [shortcutOddCount_iterate_add,hu,hc3]
  have hlt : n<X := by rw [←hX];exact hsafe _ (by omega) le_rfl
  have ht := w.target
  have hz3 := (unit w).2.1
  unfold Within
  rw [hX,hC]
  constructor
  · rintro ⟨m,j,hm,hmn,hs,hq⟩
    by_contra! h
    have h3d := (dvd_pow_self 3 hk.ne').trans hd
    have hn3 : 3 ∣ n := by omega
    have hsafe' : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n :=
      fun i a d => hsafe i a (by omega)
    have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f) hsafe'
    obtain ⟨i,rfl,hp⟩ := peel hs (by omega)
    rw [shortcutOddCount_succ_last] at hq
    rcases hp with he|he
    · have := FourHalvingBarrier.all_visits hn hk hd (by omega) hsep
        (fun i a d => hsafe i a (by omega)) hm hmn (he.trans hX2.symm)
      omega
    · have hz : shortcutStep^[i] m=z := by omega
      obtain ⟨l,rfl,hl⟩ := peel hz (by omega)
      have h2z : shortcutStep^[l] m=2*z := by omega
      have hw := window (by omega : 15≤n) hn3 hc rfl hu (fun i a => hsep i (by omega)) hsafe' w h.2
      have := TripleWindow.projection hw hd hmn h2z
      rw [shortcutOddCount_succ_last] at hq
      omega
  · intro h
    obtain ⟨m,j,hm,hmn,hs,_,hq⟩ := visitor w h
    exact ⟨m,j,hm,hmn,hs,by omega⟩

private theorem exp_le {k t : ℕ} (h : k≤t) : 3^k*2^t ≤ 3^t*2^k := by
  induction t,h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [pow_succ,pow_succ 3];linarith only [ih,Nat.zero_le (3^k*2^t)]

/-- Eliminate both intermediate heights. If k odd steps have
    elapsed at the third halving, the answer is exactly k≤6 or k+b≤8. -/
theorem counts {n f U b v z X : ℕ} (hn : 15≤n)
    (hfk : f=shortcutOddCount f n+3) (hu : shortcutStep^[f] n=U)
    (hsafe : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n)
    (w : Exit U b v z X) :
    (z<n ∨ U<2*n) ↔ shortcutOddCount f n≤6 ∨ shortcutOddCount f n+b≤8 := by
  let k := shortcutOddCount f n
  have hp := ThreeHalvingBarrier.cap (by omega : 9≤n) (by omega : f ≤ shortcutOddCount f n+3) hsafe
  have hl := (shortcutIterate_add_one_bounds f n).1
  rw [hu,show f-shortcutOddCount f n=3 by omega,show ThreeHalvingBarrier.allowance 3=1597 by rfl] at hp
  rw [hu,shortcutSlope_eq_three_pow] at hl
  change 729*(2^f*(U+1)) ≤ 3^k*(729*n+1597) at hp
  change 3^k*(n+1) ≤ 2^f*(U+1) at hl
  change f=k+3 at hfk
  have heq : 2^(k+b+4)*(2*z+1) = 3^b*(2^f*(U+1)) := by
    rw [w.parent,w.start,show k+b+4=f+(b+1) by omega,pow_add (2:ℕ) f];ring
  have lz : 3^(k+b)*(n+1) ≤ 2^(k+b+4)*(2*z+1) := by
    rw [heq,add_comm k b,pow_add,mul_assoc];exact Nat.mul_le_mul_left _ hl
  have hz : 2^(k+b+4)*(2*z+1) ≤ 3^(k+b)*(n+3) := by
    rw [heq,add_comm k b,pow_add,mul_assoc]
    apply Nat.mul_le_mul_left
    linarith only [hp,Nat.zero_le (3^k)]
  change _ ↔ k≤6 ∨ k+b≤8
  rw [hfk,pow_add (2:ℕ) k 3] at hl hp
  rw [pow_add (2:ℕ) (k+b)] at lz hz
  constructor
  · rintro (h|h)
    · right
      by_contra! h'
      have h3 := Nat.mul_le_mul_right (n+1) (exp_le (show 9≤k+b by omega))
      have h2 := Nat.mul_le_mul_left (2^(k+b)) (show 2*z+1≤2*(n+1) by omega)
      linarith only [lz,h3,h2,show 0<2^(k+b)*(n+1) by positivity]
    · left
      by_contra! h'
      have h3 := Nat.mul_le_mul_right (n+1) (exp_le (show 7≤k by omega))
      have h2 := Nat.mul_le_mul_left (2^k) (show U+1≤2*(n+1) by omega)
      linarith only [hl,h3,h2,show 0<2^k*(n+1) by positivity]
  · rintro (h|h)
    · right
      have h3 := Nat.mul_le_mul_right (729*n+1597) (exp_le h)
      by_contra! hh
      have h2 := Nat.mul_lt_mul_of_pos_left (show 729*(729*n+1597)<64*729*8*(U+1) by omega)
        (by positivity : 0<2^k)
      linarith only [hp,h3,h2]
    · left
      have h3 := Nat.mul_le_mul_right (n+3) (exp_le h)
      by_contra! hh
      have h2 := Nat.mul_lt_mul_of_pos_left (show 6561*(n+3)<256*16*(2*z+1) by omega)
        (by positivity : 0<2^(k+b))
      linarith only [hz,h3,h2]


/-- After five even steps, a further odd step out of residue 2
    preserves the answer even if the original halvings were adjacent. -/
theorem persist {n K f : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hc : f=shortcutOddCount f n+5) (hr : shortcutStep^[f] n%3=2)
    (hd2 : ¬ 2^shortcutOddCount f n ∣ n+1)
    (ho : shortcutStep^[f] n%2=1) (hsafe : ∀ i, 0 < i → i ≤ f+1 → n<shortcutStep^[i] n) :
    Within n K (f+1) ↔ Within n K f := by
  refine ⟨?_,fun h => carry h 1⟩
  rintro ⟨m,j,hm,hmn,hs,hq⟩
  have hx : 2*shortcutStep^[f+1] n=3*shortcutStep^[f] n+1 := by
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  have hh := hsafe _ (by omega) le_rfl
  obtain ⟨l,rfl,hp⟩ := peel hs (by omega)
  rcases hp with he|he
  · obtain ⟨i,rfl,hi⟩ := peel he (by omega)
    have h4 : shortcutStep^[i] m=4*shortcutStep^[f+1] n := by omega
    have hd3 := (dvd_pow_self 3 hk.ne').trans hd
    have hn3 : 3 ∣ n := by omega
    have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f+1) hsafe
    have hn9 : 9≤n := by omega
    let k := shortcutOddCount (f+1) n
    have hcf : k=shortcutOddCount f n+1 := by unfold k;rw [shortcutOddCount_succ_last,ho]
    have ht := SeparatedRuns.prior (f:=f) hn9 (by omega) (fun i a d => hsafe i a (by omega))
    have hlow := FourHalvingBarrier.strict_slack f n (by omega)
    rw [Nat.lt_sub_iff_add_lt] at hlow
    have hhigh := FiveHalvingBarrier.cap hn9 (by omega : f+1 ≤ shortcutOddCount (f+1) n+5) hsafe
    have hpow : 2^f=2^(k+3)*2 := by rw [←pow_succ,show k+3+1=f by omega]
    have lo : 3^k*(n+1)<2^(k+3)*(4*shortcutStep^[f+1] n+1) := by
      have hx' := congrArg (fun t => 2^f*t) hx
      have hp3 : 3^k=3*3^shortcutOddCount f n := by rw [hcf,pow_succ']
      rw [hp3]
      rw [hpow] at hx' hlow
      linarith only [hx',hlow]
    have hu : 3*(2^(k+3)*(4*shortcutStep^[f+1] n+1)) ≤ 3^k*(3*n+10) := by
      change 3*(2^(f+1)*(shortcutStep^[f+1] n+1)) ≤ 3^k*(3*n+10) at hhigh
      rw [pow_succ (2:ℕ) f,hpow] at hhigh
      linarith only [hhigh,Nat.zero_le (2^(k+3)),Nat.zero_le (3^k)]
    have hw : ReservedWindow.Window n k 1 (2*shortcutStep^[f] n+1) (4*shortcutStep^[f+1] n) := by
      have hf := hsafe f (by omega) (by omega)
      refine ⟨lo,hu,by rw [pow_one];omega,by rw [show (2:ℕ)^(1+1)=4 by rfl];omega,
        by rw [pow_one];omega,by omega,hn4,FiveHalvingBarrier.early (by omega) hsafe,?_,hn3,by omega⟩
      rwa [hcf,Nat.add_sub_cancel]
    have h₀ := ReservedWindow.projection hw hd hmn h4
    rw [shortcutOddCount_succ_last (i+1),shortcutOddCount_succ_last i] at hq
    change _ ≤ k+K at hq
    omega
  · have hp' : shortcutStep^[l] m=shortcutStep^[f] n := by omega
    rw [shortcutOddCount_succ_last l,hp',shortcutOddCount_succ_last f] at hq
    exact ⟨m,l,hm,hmn,hp',by omega⟩

/-- Exact count criterion through an arbitrary final odd run. -/
theorem throughout {n K f U b v z X t : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (hc : f=shortcutOddCount f n+3) (hu : shortcutStep^[f] n=U) (w : Exit U b v z X)
    (hsep : Separated (f+(b+2)) n)
    (hsafe : ∀ i, 0 < i → i ≤ f+(b+3)+t → n<shortcutStep^[i] n)
    (ht : AllOddShortcutPrefix t X) :
    Within n K (f+(b+3)+t) ↔ shortcutOddCount f n≤6 ∨ shortcutOddCount f n+b≤8 := by
  let g := f+(b+3)
  have hX : shortcutStep^[g] n=X := by
    unfold g;rw [add_comm,iterate_add_apply,hu,(ExitThreshold.original w).2.1]
  have hC : g=shortcutOddCount g n+5 := by
    unfold g
    rw [shortcutOddCount_iterate_add,hu,(ExitThreshold.original w).2.2.2]
    omega
  have ht3 := w.target
  have hx : X%3=2 := by omega
  have hp (s : ℕ) (hh : s≤t) : (Within n K (g+s) ↔ Within n K g) ∧
      g+s=shortcutOddCount (g+s) n+5 ∧ shortcutStep^[g+s] n%3=2 := by
    induction s with
    | zero => exact ⟨Iff.rfl,hC,by rwa [add_zero,hX]⟩
    | succ s ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
      have ho : shortcutStep^[g+s] n%2=1 := by
        rw [add_comm,iterate_add_apply,hX];exact Nat.not_even_iff.mp (ht s hh)
      have hnd : ¬ 2^shortcutOddCount (g+s) n ∣ n+1 := by
        intro he
        have hle : shortcutOddCount f n ≤ shortcutOddCount (g+s) n := by unfold g at h₂;omega
        exact SeparatedRuns.short (by omega : shortcutOddCount f n+2≤f)
          (fun i d => hsep i (by omega)) ((pow_dvd_pow 2 hle).trans he)
      rw [←add_assoc g s 1]
      refine ⟨(persist hn hk hd h₂ h₃ hnd ho (fun i a d => hsafe i a (by unfold g at d;omega))).trans h₁,?_,?_⟩
      · rw [shortcutOddCount_succ_last,ho];omega
      · rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  have hf : ∀ i, 0 < i → i ≤ f → n<shortcutStep^[i] n := fun i a d => hsafe i a (by omega)
  have hn4 := FourHalvingBarrier.mod_four (by omega : 2≤f) hf
  exact (hp t le_rfl).1.trans ((classified hn hk hd hc hu w hsep
    (fun i a d => hsafe i a (by omega))).trans
    (counts (by omega) hc hu hf w))

#print axioms throughout
#print axioms classified
#print axioms counts
end CollatzConjecture.FiveExitDecision
