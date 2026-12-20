import Collatz.Community.Ledger.ThreeHalvingBarrier
import Collatz.Community.Ledger.MixedVisitRefinement

/- The third halving immediately follows the second. A forced pair
   of even steps on a competing path replaces an inverse word search. -/
namespace CollatzConjecture.DoubleExitBarrier
open Function FirstForkClock OneHalvingBarrier
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- For a competing entrance to Y, the first b inverse odd steps
    are free. Continuing requires at least two halvings in total. -/
theorem need_two {b v Y j m : ℕ} (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (hs : shortcutStep^[j] m=Y) (hc : b<shortcutOddCount j m) :
    shortcutOddCount j m+2≤j := by
  induction b generalizing v Y j with
  | zero =>
    have ht : shortcutOddCount j m=0 := by
      have hy3 : Y%3=0 := by norm_num at hv hy;omega
      by_contra! h
      exact MixedVisitRefinement.unit (Nat.pos_of_ne_zero h) (by rw [hs,hy3])
    omega
  | succ b ih =>
    have hy3 : Y%3=2 := by rw [pow_succ',mul_assoc] at hy;omega
    cases j with
    | zero => have := shortcutOddCount_le 0 m;omega
    | succ j =>
      rw [shortcutOddCount_succ_last] at hc ⊢
      rw [iterate_succ_apply'] at hs
      by_cases he : shortcutStep^[j] m%2=0
      · rw [shortcutStep_of_mod_two_eq_zero he] at hs
        cases j with
        | zero => have := shortcutOddCount_le 0 m;omega
        | succ j =>
          have hz : shortcutStep^[j] m%2=0 := by
            by_contra! h
            have h1 : shortcutStep^[j+1] m%3=2 := by
              rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[j] m%2=1)]
              omega
            omega
          rw [shortcutOddCount_succ_last]
          have := shortcutOddCount_le j m
          omega
      · rw [shortcutStep_of_mod_two_eq_one (by omega : shortcutStep^[j] m%2=1)] at hs
        have hy' : shortcutStep^[j] m+1=3^b*(2*v) := by
          rw [pow_succ',mul_assoc] at hy
          rw [mul_left_comm]; omega
        have hv' : (2^(b+1)*(2*v))%3=2 := by rwa [←mul_assoc,←pow_succ]
        have := ih hy' hv' rfl (show b<shortcutOddCount j m by omega)
        omega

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
private theorem length {b k v Y n m j : ℕ} (hg : b+4≤k) (hn : 3<n)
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

private theorem high {b k v Y n x : ℕ} (hg : b+4≤k) (hn : n%2=1)
    (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (lo : 3^k*(n+1)<2^(k+2)*(Y+1)) (hi : 2^(k+2)*(Y+1)<3^k*(n+2))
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
  have hx' : x+1<n+2 := Nat.lt_of_mul_lt_mul_left (hb.trans_lt hi)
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
    (ho : n%2=1) (hn3 : 3 ∣ n) (hd : 3^K ∣ n-3)
    (hy : Y+1=3^b*v) (hv : (2^(b+1)*v)%3=2)
    (lo : 3^k*(n+1)<2^(k+2)*(Y+1)) (hi : 2^(k+2)*(Y+1)<3^k*(n+2))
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
    exact lb.trans (hi.le.trans (Nat.mul_le_mul_left _ (by omega)))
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

/-- n starts O^a E O^(b+1) EE and then stands at X. The odd
    parent z of X satisfies 2z+1=3^b v. A budget of a+b+1+K
    suffices on this edge exactly in the two stated cases. -/
theorem odd_parent {n a b u v z K : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (ha : 0<a) (hu : n+1=2^a*u) (hv : 3^a*u+1=2^(b+2)*v)
    (hz : 2*z+1=3^b*v) (hzp : 0<z) :
    (∃ m j : ℕ, 0 < m ∧ m<n ∧ shortcutStep^[j] m=z ∧
        shortcutOddCount j m ≤ a+b+K) ↔ z<n ∨ a≤3 := by
  have h3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  have h2 := (dvd_pow_self 2 ha.ne').trans (show 2^a ∣ n+1 from ⟨u,hu⟩)
  have ho : n%2=1 := by omega
  have eq : 3^a*u+1=4*(2^b*v) := by rw [hv,pow_add];ring
  constructor
  · rintro ⟨m,j,_,hm,hs,hq⟩
    by_contra! hh
    obtain ⟨hl,ha4⟩ := hh
    have inv : (2^(b+1)*v)%3=2 := by
      have := (dvd_pow_self 3 ha.ne').trans (dvd_mul_right (3^a) u)
      rw [pow_succ',mul_assoc]
      omega
    have hz3 : z%3≠2 := by
      cases b with
      | zero => norm_num at inv hz; omega
      | succ b => rw [pow_succ',mul_assoc] at hz;omega
    obtain ⟨p,rfl,hp⟩ := peel hs (hm.trans_le hl)
    have hx : shortcutStep^[p] m=2*z := by omega
    have hw : 2^(a+b+2)*(2*z+1)=3^(a+b)*(n+1)+2^a*3^b := by
      rw [hz,hu]
      calc _ = 2^a*3^b*(2^(b+2)*v) := by simp only [pow_add];ring
           _ = _ := by rw [←hv,pow_add];ring
    have lo : 3^(a+b)*(n+1)<2^(a+b+2)*(2*z+1) := by rw [hw];exact Nat.lt_add_of_pos_right (by positivity)
    have hi : 2^(a+b+2)*(2*z+1)<3^(a+b)*(n+2) := by
      have hlt : 2^a*3^b<3^a*3^b :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by decide) ha.ne') (by positivity)
      rw [hw,pow_add]
      linarith only [hlt]
    have := projection (by omega : b+4≤a+b) hn ho hn3 hd hz inv lo hi hm hx
    rw [shortcutOddCount_succ_last] at hq
    omega
  · rintro (h|h)
    · exact ⟨z,0,hzp,h,rfl,by simp [shortcutOddCount]⟩
    have hb : 1<2^b*v ∧ 2^b*v≤n := by
      interval_cases a <;> norm_num at hu eq <;> omega
    have ht : shortcutStep^[b] (2^b*v-1)=2*z := by
      rw [shortcutIterate_two_pow_mul_sub_one,←hz,Nat.add_sub_cancel]
    have hvp : 0<v := Nat.pos_of_ne_zero (by rintro rfl;simp at hz)
    refine ⟨2^b*v-1,b+1,by omega,by omega,?_,?_⟩
    · rw [iterate_succ_apply',ht,shortcutStep_two_mul]
    · rw [shortcutOddCount_succ_last,shortcutOddCount_two_pow_mul_sub_one b hvp,ht]
      omega
#print axioms need_two
#print axioms projection
#print axioms odd_parent

private theorem exit_run {a n u y : ℕ} (hu : n+1=2^a*u) (hy : 3^a*u=2*y+1) :
    shortcutStep^[a] n=2*y ∧ shortcutStep^[a+1] n=y ∧ shortcutOddCount (a+1) n=a := by
  have hv : 0<u := Nat.pos_of_ne_zero (by rintro rfl;simp at hu)
  have ho := shortcutOddCount_two_pow_mul_sub_one a hv
  have he := shortcutIterate_two_pow_mul_sub_one_add_one a hv
  rw [←hu,Nat.add_sub_cancel] at ho he
  have h2 : shortcutStep^[a] n=2*y := by omega
  rw [shortcutOddCount_succ_last,iterate_succ_apply',ho,h2,shortcutStep_two_mul]
  omega

theorem original {n a b u v z X : ℕ} (hu : n+1=2^a*u) (hv : 3^a*u+1=2^(b+2)*v)
    (hz : 2*z+1=3^b*v) (hx : 3*z+1=2*X) :
    shortcutStep^[a+b+3] n=2*X ∧ shortcutStep^[a+b+4] n=X ∧
      shortcutOddCount (a+b+3) n=a+b+1 ∧ shortcutOddCount (a+b+4) n=a+b+1 ∧
      TwoHalvingBarrier.Separated (a+b+3) n := by
  rw [pow_succ' 2 (b+1),mul_assoc] at hv
  let y := 2^(b+1)*v-1
  have hy : y+1=2^(b+1)*v := by unfold y;omega
  obtain ⟨_,hy',h1⟩ := exit_run (y:=y) hu (by omega)
  obtain ⟨_,hq,h2⟩ := exit_run (y:=2*X) hy (by rw [pow_succ',mul_assoc,←hz];omega)
  have hq' : shortcutStep^[a+b+3] n=2*X := by
    rw [show a+b+3=b+1+1+(a+1) by omega,iterate_add_apply,hy',hq]
  have hcount : shortcutOddCount (a+b+3) n=a+b+1 := by
    rw [show a+b+3=a+1+(b+1+1) by omega,shortcutOddCount_iterate_add,hy',h1,h2];omega
  refine ⟨hq',by rw [iterate_succ_apply',hq',shortcutStep_two_mul],hcount,
    by rw [shortcutOddCount_succ_last,hq',hcount];omega,?_⟩
  have no (i : ℕ) (hi : i<a+b+2) (he : shortcutStep^[i] n%2=0) : i=a := by
    by_cases h : i<a
    · exact False.elim ((OddForkConstruction.odd_run (show 2^a ∣ n+1 from ⟨u,hu⟩) i h)
        (Nat.even_iff.mpr he))
    by_contra hne
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (by omega : a+1 ≤ i)
    rw [hl,add_comm,iterate_add_apply,hy'] at he
    exact (OddForkConstruction.odd_run (show 2^(b+1) ∣ y+1 from ⟨v,hy⟩) l (by omega))
        (Nat.even_iff.mpr he)
  intro i hi he
  have hi' := no i (by omega) he
  by_contra! h
  have := no (i+1) (by omega) (by omega)
  omega

/-- Exact decision for either entrance to the third halving when it
    follows the second. Earlier arrivals via the even edge are excluded
    by TwoHalvingBarrier. -/
theorem classified {n a b u v z X K : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (ha : 0<a) (hu : n+1=2^a*u) (hv : 3^a*u+1=2^(b+2)*v)
    (hz : 2*z+1=3^b*v) (hx : 3*z+1=2*X)
    (hsafe : ∀ i, 0 < i → i ≤ a+b+4 → n<shortcutStep^[i] n) :
    (∃ m j : ℕ, 0 < m ∧ m<n ∧ shortcutStep^[j] m=shortcutStep^[a+b+4] n ∧
      shortcutOddCount j m ≤ shortcutOddCount (a+b+4) n + K) ↔ z<n ∨ a≤3 := by
  obtain ⟨h1,h2,hc,hc',hsep⟩ := original hu hv hz hx
  have hX : n<X := by rw [←h2]; exact hsafe _ (by omega) le_rfl
  have hz' : z%2=1 := by omega
  have hiff := odd_parent hn hk hd ha hu hv hz (by omega)
  rw [h2,hc']
  constructor
  · rintro ⟨m,j,hm,hlt,hs,hq⟩
    obtain ⟨i,rfl,hp⟩ := peel hs (by omega)
    rw [shortcutOddCount_succ_last] at hq
    rcases hp with h|h
    · have := TwoHalvingBarrier.all_visits hn hk hd (by omega) hsep
        (fun i hi hi' => hsafe i hi (by omega)) hm hlt (h.trans h1.symm)
      omega
    · exact hiff.mp ⟨m,i,hm,hlt,by omega,by omega⟩
  · intro h
    obtain ⟨m,j,hm,hlt,hs,hq⟩ := hiff.mpr h
    refine ⟨m,j+1,hm,hlt,?_,?_⟩
    · rw [iterate_succ_apply',hs,shortcutStep_of_mod_two_eq_one hz',hx];omega
    · rw [shortcutOddCount_succ_last,hs,hz'];omega

#print axioms original
#print axioms classified

def Within (n K f : ℕ) : Prop :=
  ∃ m j : ℕ, 0 < m ∧ m<n ∧ shortcutStep^[j] m=shortcutStep^[f] n ∧
      shortcutOddCount j m ≤ shortcutOddCount f n + K

/-- A meeting already obtained at a given budget remains within that
    budget after any common continuation. -/
theorem carry {n K f : ℕ} (h : Within n K f) (t : ℕ) : Within n K (f+t) := by
  obtain ⟨m,j,hm,hlt,hs,hq⟩ := h
  refine ⟨m,j+t,hm,hlt,?_,?_⟩
  · rw [add_comm j t,iterate_add_apply,hs,←iterate_add_apply,add_comm t f]
  · rw [shortcutOddCount_iterate_add,shortcutOddCount_iterate_add f,hs];omega

/-- A final rise of arbitrary length cannot defeat the exact decision
    at this double exit. -/
theorem throughout {n a b u v z X K t : ℕ} (hn : 3<n) (hk : 0<K) (hd : 3^K ∣ n-3)
    (ha : 0<a) (hu : n+1=2^a*u) (hv : 3^a*u+1=2^(b+2)*v)
    (hz : 2*z+1=3^b*v) (hx : 3*z+1=2*X)
    (hsafe : ∀ i, 0 < i → i ≤ a+b+4+t → n<shortcutStep^[i] n)
    (ht : AllOddShortcutPrefix t X) :
    Within n K (a+b+4+t) ↔ z<n ∨ a≤3 := by
  obtain ⟨_,h2,_,hc',_⟩ := original hu hv hz hx
  have base : Within n K (a+b+4) ↔ z<n ∨ a≤3 :=
    classified hn hk hd ha hu hv hz hx (fun i hi hil => hsafe i hi (by omega))
  refine ⟨?_,fun h => carry (base.mpr h) t⟩
  intro h
  by_contra! hno
  have hn4 : n%4=3 := by
    have hh := (pow_dvd_pow 2 (by omega : 2≤a)).trans (show 2^a ∣ n+1 from ⟨u,hu⟩)
    norm_num at hh
    omega
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  have hn9 : 9≤n := by omega
  have low (s : ℕ) (hle : s≤t) :
      3^(a+b+1+s)*(n+1)<2^(a+b+1+s+1)*(4*shortcutStep^[a+b+4+s] n+1) := by
    induction s with
    | zero =>
      rw [add_zero,add_zero,h2,hu,show 4*X+1=3*(3^b*v) by omega]
      calc
        _ < 2^a*3^(b+1)*(3^a*u+1) := by
          simp only [pow_add]
          have : 0<2^a*3^b := by positivity
          linarith only [this]
        _ = _ := by rw [hv];simp only [pow_add];ring
    | succ s ih =>
      have ho : shortcutStep^[a+b+4+s] n%2=1 := by
        rw [add_comm,iterate_add_apply,h2]; exact Nat.not_even_iff.mp (ht s hle)
      have hs : 4*shortcutStep^[a+b+4+(s+1)] n+1 = 6*shortcutStep^[a+b+4+s] n+3 := by
        rw [←add_assoc,iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
      have hh := ih (by omega)
      rw [hs,←add_assoc (a+b+1) s 1,pow_succ 3,pow_succ (2:ℕ) (a+b+1+s+1)]
      linarith only [hh,Nat.zero_le (2^(a+b+1+s+1))]
  have hc (s : ℕ) (hle : s≤t) : shortcutOddCount (a+b+4+s) n=a+b+1+s := by
    induction s with
    | zero => exact hc'
    | succ s ih =>
      have ho : shortcutStep^[a+b+4+s] n%2=1 := by
        rw [add_comm,iterate_add_apply,h2]; exact Nat.not_even_iff.mp (ht s hle)
      rw [←add_assoc,shortcutOddCount_succ_last,ho,ih (by omega)];omega
  have aux (s : ℕ) (hle : s≤t) : ¬Within n K (a+b+4+s) := by
    induction s with
    | zero => exact fun h => (not_or_intro (by omega) (by omega)) (base.mp h)
    | succ s ih =>
      let f := a+b+4+s
      let k := a+b+1+s+1
      have hC : shortcutOddCount (f+1) n=k := hc (s+1) hle
      have hF : f+1=k+3 := by unfold k f; omega
      have ho : shortcutStep^[f] n%2=1 := by
        unfold f;rw [add_comm,iterate_add_apply,h2]; exact Nat.not_even_iff.mp (ht s hle)
      have hX : shortcutStep^[f+1] n%3=2 := by
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho];omega
      have hnX : n<shortcutStep^[f+1] n := hsafe _ (by omega) (by unfold f;omega)
      change ¬Within n K (f+1)
      rintro ⟨m,j,hm,hlt,hs,hq⟩
      obtain ⟨p,rfl,hp⟩ := peel hs (hlt.trans hnX)
      rcases hp with h0|h0
      · obtain ⟨i,rfl,hp'⟩ := peel h0 (by omega)
        have hi := ThreeHalvingBarrier.cap hn9 (by omega : f+1 ≤ shortcutOddCount (f+1) n+3)
          (fun i hi hil => hsafe i hi (by unfold f at hil; omega))
        rw [hC,show f+1-k=3 by omega,show ThreeHalvingBarrier.allowance 3=1597 by rfl] at hi
        have hpow : 2^(f+1)=2^(k+1)*4 := by rw [hF,show k+3=k+1+2 by omega,pow_add];rfl
        rw [hpow] at hi
        have hhigh : 3*(2^(k+1)*(4*shortcutStep^[f+1] n+1))<3^k*(3*n+7) := by
          linarith only [hi,Nat.zero_le (2^(k+1)),show 0<3^k by positivity]
        have ht' := ThreeHalvingBarrier.fresh hn9 hn4 hn3 (by unfold k;omega : 2≤k) hd
          (low (s+1) hle) hhigh hlt (by omega : shortcutStep^[i] m=4*shortcutStep^[f+1] n)
        rw [shortcutOddCount_succ_last (i+1),shortcutOddCount_succ_last i,hC] at hq
        omega
      · have hprev : shortcutStep^[p] m=shortcutStep^[f] n := by
          rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one ho] at h0;omega
        rw [shortcutOddCount_succ_last p,hprev,shortcutOddCount_succ_last f] at hq
        exact ih (by omega) ⟨m,p,hm,hlt,hprev,by change shortcutOddCount p m ≤ shortcutOddCount f n+K;omega⟩
  exact aux _ le_rfl h

#print axioms throughout

end CollatzConjecture.DoubleExitBarrier
