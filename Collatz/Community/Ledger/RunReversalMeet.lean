import Collatz.Community.Ledger.ShortcutBasics

/- Two paths with different starting clocks. After shortening an odd run,
   the active comparison can reverse direction without losing the meeting.
   All lengths of runs and all repetitions of the two reversals are allowed. -/
namespace CollatzConjecture.RunReversalMeet
open Function
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
local notation "T" => shortcutStep

/-- The same number of initial odd steps on x and 3x+2. -/
theorem heads {x h q : ℕ} (a : x+1=2^h*q) :
    T^[h] x=3^h*q-1 ∧ T^[h] (3*x+2)=3*(3^h*q)-1 := by
  have f : 3*x+2=2^h*(3*q)-1 := by rw [mul_left_comm]; omega
  constructor
  · rw [show x=2^h*q-1 by omega,shortcutIterate_two_pow_mul_sub_one]
  · rw [f,shortcutIterate_two_pow_mul_sub_one,mul_left_comm]

/-- Two final steps after a common odd run. -/
theorem finish (u : ℕ) :
    T^[2] (4*u+2)=T^[2] (12*u+8) := by
  rw [show 4*u+2=2*(2*u+1) by omega,show 12*u+8=2*(2*(3*u+2)) by omega]
  simp only [iterate_succ_apply,iterate_zero_apply,shortcutStep_two_mul,shortcutStep_two_mul_add_one]

/-- The two paths become 3w+2 and w, where w=35+81t. -/
theorem nine (t : ℕ) :
    T^[9] (220+512*t)=3*(35+81*t)+2 ∧ T^[9] (662+1536*t)=35+81*t := by
  rw [show 662+1536*t=662+2^9*(3*t) by omega,
    show 220+512*t=220+2^9*t by omega,
    shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul,
    show T^[9] 220=107 by rfl,show T^[9] 662=35 by rfl,
    show shortcutOddCount 9 220=5 by rfl,show shortcutOddCount 9 662=3 by rfl]
  omega

/-- A different reversal leading to w=8+81t. -/
theorem ten (t : ℕ) :
    T^[10] (100+1024*t)=3*(8+81*t)+2 ∧ T^[10] (302+3072*t)=8+81*t := by
  rw [show 302+3072*t=302+2^10*(3*t) by omega,
    show 100+1024*t=100+2^10*t by omega,
    shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul,
    show T^[10] 100=26 by rfl,show T^[10] 302=8 by rfl,
    show shortcutOddCount 10 100=5 by rfl,show shortcutOddCount 10 302=3 by rfl]
  omega

/-- A finite sequence of reversals followed by a meeting. The second index
    is the exact number of synchronized steps, including the final two. -/
inductive Return : ℕ → ℕ → Prop
  | stop {x h q u : ℕ} (a : x+1=2^h*q) (b : 3^h*q=4*u+3) :
      Return x (h+2)
  | flipNine {x h q t j : ℕ} (a : x+1=2^h*q) (b : 3^h*q=221+512*t)
      (tail : Return (35+81*t) j) : Return x (h+9+j)
  | flipTen {x h q t j : ℕ} (a : x+1=2^h*q) (b : 3^h*q=101+1024*t)
      (tail : Return (8+81*t) j) : Return x (h+10+j)

theorem Return.meet {x j : ℕ} (hr : Return x j) :
    T^[j] x=T^[j] (3*x+2) := by
  induction hr with
  | @stop x h q u a b =>
    obtain ⟨l,r⟩ := heads a
    rw [add_comm,iterate_add_apply,iterate_add_apply,l,r,b,
      show 4*u+3-1=4*u+2 by omega,show 3*(4*u+3)-1=12*u+8 by omega]
    exact finish u
  | @flipNine x h q t j a b _ ih =>
    obtain ⟨l,r⟩ := heads a
    rw [show h+9+j=j+(9+h) by omega,iterate_add_apply,iterate_add_apply T j,
      iterate_add_apply,iterate_add_apply T 9,l,r,b,
      show 221+512*t-1=220+512*t by omega,show 3*(221+512*t)-1=662+1536*t by omega,
      (nine t).1,(nine t).2,←ih]
  | @flipTen x h q t j a b _ ih =>
    obtain ⟨l,r⟩ := heads a
    rw [show h+10+j=j+(10+h) by omega,iterate_add_apply,iterate_add_apply T j,
      iterate_add_apply,iterate_add_apply T 10,l,r,b,
      show 101+1024*t-1=100+1024*t by omega,show 3*(101+1024*t)-1=302+3072*t by omega,
      (ten t).1,(ten t).2,←ih]

private theorem two (z : ℕ) : T^[2] (4*z)=z ∧ T^[2] (12*z+2)=9*z+2 := by
  have a : 12*z+2=2*(2*(3*z)+1) := by omega
  refine ⟨shortcutIterate_two_pow_mul 2 z,?_⟩
  rw [a,iterate_succ_apply,shortcutStep_two_mul,iterate_one,shortcutStep_two_mul_add_one]
  omega

/-- The same two reversals, starting at the residual plus comparison. -/
theorem plus_seven {z t : ℕ} (a : z=55+128*t) :
    T^[7] z=3*(35+81*t)+2 ∧ T^[7] (9*z+2)=35+81*t := by
  have p := nine t
  rw [show 220+512*t=4*z by omega,show 662+1536*t=12*z+2 by omega,
    show 9=7+2 by rfl,iterate_add_apply,iterate_add_apply T 7,(two z).1,(two z).2] at p
  exact p

theorem plus_eight {z t : ℕ} (a : z=25+256*t) :
    T^[8] z=3*(8+81*t)+2 ∧ T^[8] (9*z+2)=8+81*t := by
  have p := ten t
  rw [show 100+1024*t=4*z by omega,show 302+3072*t=12*z+2 by omega,
    show 10=8+2 by rfl,iterate_add_apply,iterate_add_apply T 8,(two z).1,(two z).2] at p
  exact p

/-- A peak divisible by 2^L can be compared with the peak of the run
    shortened by d odd steps, using only one affine identity. -/
structure Bridge (d L b v : ℕ) : Prop where
  small : b < 2^L
  residue : 3^d*b = 2^L*v+1
  image : T^[L] (b-1) = 3*v+2
  count : shortcutOddCount L (b-1) = d+1

theorem Bridge.transport {d L b v B W : ℕ} (e : Bridge d L b v)
    (peak : 3^d*B=2^L*W+1) : T^[L] (B-1)=3*W+2 := by
  have hp := e.residue
  have bp : 0<b := by
    by_contra! hb
    rw [show b=0 by omega,mul_zero] at hp
    omega
  have c : Nat.Coprime (2^L) (3^d) :=
    ((show Nat.Coprime 2 3 by decide).pow_left L).pow_right d
  have z : B ≡ b [MOD 2^L] := by
    apply Nat.ModEq.cancel_left_of_coprime c
    rw [peak,hp]
    simp only [Nat.ModEq,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add]
  have rem : B%2^L=b := Eq.trans z (Nat.mod_eq_of_lt e.small)
  let t := B/2^L
  have lin : B=b+2^L*t := by
    have he := Nat.mod_add_div B (2^L)
    rw [rem] at he
    exact he.symm
  have ww : W=v+3^d*t := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^L)
    rw [lin,mul_add,hp,mul_left_comm (3^d)] at peak
    rw [mul_add]
    omega
  rw [show B-1=(b-1)+2^L*t by omega,shortcutIterate_add_two_pow_mul,
    e.image,e.count,ww,pow_succ']
  ring

theorem bridge3 : Bridge 3 6 19 8 := ⟨by decide,rfl,rfl,rfl⟩
theorem bridge5 : Bridge 5 12 2107 125 := ⟨by decide,rfl,rfl,rfl⟩
theorem bridge7 : Bridge 7 16 7971 266 := ⟨by decide,rfl,rfl,rfl⟩
theorem bridge9 : Bridge 9 20 481483 9038 := ⟨by decide,rfl,rfl,rfl⟩
theorem bridge11 : Bridge 11 30 272916275 45026 := ⟨by decide,rfl,rfl,rfl⟩
theorem bridge13 : Bridge 13 27 104889435 1245943 := ⟨by decide,rfl,rfl,rfl⟩

/-- Uniformly in the height of the first run. The visitor
    m=2^h*q-1 reaches 3W+2 exactly d steps ahead of Y reaching W. -/
theorem Bridge.shorten {d L b v h q Y W : ℕ} (e : Bridge d L b v)
    (a : Y+1=2^(h+d)*q) (peak : 3^(h+d)*q=2^L*W+1) :
    T^[L+(h+d)] Y=W ∧ T^[L+h] (2^h*q-1)=3*W+2 := by
  rw [iterate_add_apply,iterate_add_apply T L h,show Y=2^(h+d)*q-1 by omega,
    shortcutIterate_two_pow_mul_sub_one,shortcutIterate_two_pow_mul_sub_one,
    peak,Nat.add_sub_cancel,shortcutIterate_two_pow_mul]
  refine ⟨rfl,e.transport ?_⟩
  rwa [←mul_assoc,←pow_add,Nat.add_comm d h]

/-- Without a smaller meeting, bound the entire prefix by a linear
    allowance for rounding at each shortcut step. -/
theorem prefix_bound {n N : ℕ} (hn : 0<n) (hN : N≤3*n) (no : ¬MeetsSmaller n) (f : ℕ) :
    (N-f)*(2^f*T^[f] n) ≤ N*(3^shortcutOddCount f n*n) := by
  induction f with
  | zero => simp [shortcutOddCount]
  | succ f ih =>
    let X := T^[f] n
    have low : n≤X := by
      by_contra! lt
      obtain ⟨i,a⟩ := exists_collatzIterate_eq_shortcutIterate f n
      exact no ⟨X,i,0,shortcutIterate_pos hn f,lt,a⟩
    have step : (N-(f+1))*(2*T X) ≤ (N-f)*(3^(X%2)*X) := by
      by_cases he : X%2=0
      · rw [he,pow_zero,one_mul,shortcutStep_of_mod_two_eq_zero he]
        exact Nat.mul_le_mul (by omega) (by omega)
      have ho : X%2=1 := by omega
      rw [ho,pow_one,shortcutStep_of_mod_two_eq_one ho]
      by_cases hh : N≤f
      · rw [show N-(f+1)=0 by omega,zero_mul]
        exact Nat.zero_le _
      have dif : N-f=N-(f+1)+1 := by omega
      rw [dif,add_mul,one_mul,show 2*((3*X+1)/2)=3*X+1 by omega,mul_add,mul_one]
      omega
    rw [shortcutOddCount_succ_last,iterate_succ_apply',pow_succ,pow_add]
    change (N-(f+1))*(2^f*2*T X) ≤ N*(3^shortcutOddCount f n*3^(X%2)*n)
    calc
      _ = 2^f*((N-(f+1))*(2*T X)) := by ring
      _ ≤ 2^f*((N-f)*(3^(X%2)*X)) := Nat.mul_le_mul_left _ step
      _ = (N-f)*(2^f*T^[f] n)*3^(X%2) := by unfold X; ring
      _ ≤ N*(3^shortcutOddCount f n*n)*3^(X%2) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem height {n H d k : ℕ} (hn : 2048≤n) (no : ¬ MeetsSmaller n)
    (hk : shortcutOddCount H n≤k)
    (budget : 6144*3^k < (6144-H)*2^H*2^d) :
    n ≤ T^[H] n ∧ T^[H] n < 2^d*n := by
  constructor
  · by_contra! lt
    obtain ⟨i,a⟩ := exists_collatzIterate_eq_shortcutIterate H n
    exact no ⟨_,i,0,shortcutIterate_pos (by omega : 0<n) H,lt,a⟩
  have h := prefix_bound (by omega : 0<n) (by omega : 6144≤3*n) no H
  have b := (Nat.mul_le_mul_left 6144
    (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hk)).trans_lt budget
  have g := Nat.mul_lt_mul_of_pos_right b (by omega : 0<n)
  rw [mul_assoc 6144,mul_assoc _ (2^d)] at g
  rw [← mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left (h.trans_lt g)

private theorem use_meeting {n H Y m i j : ℕ} (eqn : T^[H] n=Y)
    (hm : 0 < m) (lt : m < n) (hit : T^[i] Y=T^[j] m) : MeetsSmaller n := by
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate (i+H) n
  obtain ⟨l,hl⟩ := exists_collatzIterate_eq_shortcutIterate j m
  refine ⟨m,k,l,hm,lt,?_⟩
  rw [hk,hl,iterate_add_apply,eqn,hit]

/-- When the height budget allows it, the half-neighbour is below the start.
    Any finite sequence of the reversals can now discharge the branch. -/
theorem half_cover {n H k x j : ℕ} (hn : 2048≤n) (hk : shortcutOddCount H n≤k)
    (budget : 6144*3^k < (6144-H)*2^H*2^1)
    (a : T^[H] n=2*x+1) (hr : Return x j) : MeetsSmaller n := by
  by_contra no
  obtain ⟨lo,hi⟩ := height (d:=1) hn no hk budget
  rw [a] at lo hi
  apply no
  apply use_meeting (m:=x) (i:=j+1) (j:=j) a (by omega) (by omega)
  rw [iterate_succ_apply,shortcutStep_two_mul_add_one,hr.meet]

/-- A test on the first peak alone. The number h+1 of odd steps is
    unrestricted. No later parity or smaller-orbit hypothesis is required. -/
theorem half_peak {n H k h q : ℕ} (hn : 2048≤n) (hk : shortcutOddCount H n≤k)
    (budget : 6144*3^k < (6144-H)*2^H*2^1)
    (a : T^[H] n+1=2^(h+1)*q)
    (b : 3^(h+1)*q % 2048=1175 ∨ 3^(h+1)*q % 4096=2351) :
    MeetsSmaller n := by
  rw [pow_succ',mul_assoc] at a
  simp only [pow_succ' 3,mul_assoc] at b
  let x := 2^h*q-1
  have hx : x+1=2^h*q := by unfold x; omega
  have hy : T^[H] n=2*x+1 := by omega
  rcases b with b|b
  · have eq : 3^h*q ≡ 1757 [MOD 2048] := by
      apply Nat.ModEq.cancel_left_of_coprime (c:=3) (by decide)
      exact b
    let t := (3^h*q)/2048
    have hb : 3^h*q=1757+2048*t := by
      have e := Nat.mod_add_div (3^h*q) 2048
      rw [show 3^h*q%2048=1757 from eq] at e
      exact e.symm
    have ht : 3^h*q=221+512*(3+4*t) := by rw [hb]; ring
    exact half_cover hn hk budget hy (.flipNine hx ht (.stop (h:=0) (q:=35+81*(3+4*t)+1) (u:=69+81*t)
      (by simp) (by ring)))
  · have eq : 3^h*q ≡ 2149 [MOD 4096] := by
      apply Nat.ModEq.cancel_left_of_coprime (c:=3) (by decide)
      exact b
    let t := (3^h*q)/4096
    have hb : 3^h*q=2149+4096*t := by
      have e := Nat.mod_add_div (3^h*q) 4096
      rw [show 3^h*q%4096=2149 from eq] at e
      exact e.symm
    have ht : 3^h*q=101+1024*(2+4*t) := by rw [hb]; ring
    exact half_cover hn hk budget hy (.flipTen hx ht
      (.stop (h:=0) (q:=8+81*(2+4*t)+1) (u:=42+81*t) (by simp) (by ring)))

/-- A general peak rule for any height budget. -/
theorem Bridge.cover {n H d L b v k h q W j : ℕ} (e : Bridge d L b v)
    (hn : 2048≤n) (hk : shortcutOddCount H n≤k)
    (budget : 6144*3^k < (6144-H)*2^H*2^d) (small : 2^d≤n)
    (a : T^[H] n+1=2^(h+d)*q) (peak : 3^(h+d)*q=2^L*W+1)
    (hr : Return W j) : MeetsSmaller n := by
  by_contra no
  obtain ⟨lo,hi⟩ := height hn no hk budget
  obtain ⟨y,m⟩ := e.shorten a peak
  rw [pow_add,mul_comm (2^h),mul_assoc] at a
  have hp : 1 < 2^h*q := by
    by_contra! le
    have := Nat.mul_le_mul_left (2^d) le
    rw [mul_one] at this
    omega
  have lt : 2^h*q ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^d)
    omega
  apply no
  apply use_meeting (H:=H) (Y:=T^[H] n) (m:=2^h*q-1) (i:=j+(L+(h+d))) (j:=j+(L+h))
    rfl (by omega) (by omega)
  rw [iterate_add_apply,iterate_add_apply T j (L+h),y,m,hr.meet]

/-- In particular an exact string of L+1 even inputs after the initial
    run suffices. No test at any subsequent peak is needed. -/
theorem Bridge.exact_exit {n H d L b v k h q u : ℕ} (e : Bridge d L b v)
    (hn : 2048≤n) (hk : shortcutOddCount H n≤k)
    (budget : 6144*3^k < (6144-H)*2^H*2^d) (small : 2^d≤n)
    (a : T^[H] n+1=2^(h+d)*q) (peak : 3^(h+d)*q=2^(L+1)*(2*u+1)+1) :
    MeetsSmaller n := by
  have p : 3^(h+d)*q=2^L*(4*u+2)+1 := by
    rw [peak,pow_succ,mul_assoc,show 2*(2*u+1)=4*u+2 by omega]
  exact e.cover hn hk budget small a p
    (.stop (h:=0) (q:=4*u+3) (u:=u) (by simp) (by simp))

theorem cover37 {n x j : ℕ} (hn : 2048≤n) (hk : shortcutOddCount 58 n≤37)
    (a : T^[58] n=2*x+1) (hr : Return x j) : MeetsSmaller n :=
  half_cover hn hk (by decide) a hr

theorem first_peak37 {n h q : ℕ} (hn : 2048≤n) (hk : shortcutOddCount 58 n≤37)
    (a : T^[58] n+1=2^(h+1)*q)
    (b : 3^(h+1)*q % 2048=1175 ∨ 3^(h+1)*q % 4096=2351) :
    MeetsSmaller n :=
  half_peak hn hk (by decide) a b

theorem first_peak38 {n h q u : ℕ} (hn : 2048≤n) (hk : shortcutOddCount 58 n≤38)
    (a : T^[58] n+1=2^(h+3)*q) (peak : 3^(h+3)*q=2^7*(2*u+1)+1) :
    MeetsSmaller n :=
  bridge3.exact_exit hn hk (by decide) (by omega) a peak

theorem first_peak39 {n h q u : ℕ} (hn : 2048≤n) (hk : shortcutOddCount 58 n≤39)
    (a : T^[58] n+1=2^(h+5)*q) (peak : 3^(h+5)*q=2^13*(2*u+1)+1) :
    MeetsSmaller n :=
  bridge5.exact_exit hn hk (by decide) (by omega) a peak

theorem first_peak41 {n h q u : ℕ} (hn : 2048≤n) (hk : shortcutOddCount 58 n≤41)
    (a : T^[58] n+1=2^(h+7)*q) (peak : 3^(h+7)*q=2^17*(2*u+1)+1) :
    MeetsSmaller n :=
  bridge7.exact_exit hn hk (by decide) (by omega) a peak

theorem first_peak42 {n h q u : ℕ} (hn : 2048≤n) (hk : shortcutOddCount 58 n≤42)
    (a : T^[58] n+1=2^(h+9)*q) (peak : 3^(h+9)*q=2^21*(2*u+1)+1) :
    MeetsSmaller n :=
  bridge9.exact_exit hn hk (by decide) (by omega) a peak

theorem first_peak43 {n h q u : ℕ} (hn : 2048≤n) (hk : shortcutOddCount 58 n≤43)
    (a : T^[58] n+1=2^(h+11)*q) (peak : 3^(h+11)*q=2^31*(2*u+1)+1) :
    MeetsSmaller n :=
  bridge11.exact_exit hn hk (by decide) (by omega) a peak

theorem first_peak44 {n h q u : ℕ} (hn : 8192≤n) (hk : shortcutOddCount 58 n≤44)
    (a : T^[58] n+1=2^(h+13)*q) (peak : 3^(h+13)*q=2^28*(2*u+1)+1) :
    MeetsSmaller n :=
  bridge13.exact_exit (by omega) hk (by decide) (by omega) a peak

/-- Two direct meetings on the B08 residual progression. These are
    statements about the two terminal arms only. -/
theorem plus_progression_400 (j : ℕ) :
    let z := 666755975+3^19*(400+512*j)
    T^[9] z = T^[9] (9*z+2) := by
  intro z
  let t := (z-55)/128
  have e : z=55+128*t := by unfold t z; omega
  obtain ⟨a,b⟩ := plus_seven e
  let w := 35+81*t
  have stop : w=4*(w/4)+2 := by unfold w t z; omega
  rw [show (9:ℕ)=2+7 by rfl,iterate_add_apply,iterate_add_apply T 2 7,a,b]
  change T^[2] (3*w+2) = T^[2] w
  have e' : 3*w+2=12*(w/4)+8 := by omega
  exact (congrArg (T^[2]) e').trans ((finish (w/4)).symm.trans (congrArg (T^[2]) stop.symm))

theorem plus_progression_342 (j : ℕ) :
    let z := 666755975+3^19*(342+1024*j)
    T^[10] z = T^[10] (9*z+2) := by
  intro z
  let t := (z-25)/256
  have e : z=25+256*t := by unfold t z; omega
  obtain ⟨a,b⟩ := plus_eight e
  let w := 8+81*t
  have stop : w=4*(w/4)+2 := by unfold w t z; omega
  rw [show 10=2+8 by rfl,iterate_add_apply,iterate_add_apply T 2 8,a,b]
  change T^[2] (3*w+2) = T^[2] w
  have e' : 3*w+2=12*(w/4)+8 := by omega
  exact (congrArg (T^[2]) e').trans ((finish (w/4)).symm.trans (congrArg (T^[2]) stop.symm))

#print axioms plus_progression_400
#print axioms plus_progression_342
#print axioms first_peak42
#print axioms first_peak43
#print axioms first_peak44
#print axioms Return.meet
#print axioms plus_seven
#print axioms plus_eight
#print axioms Bridge.transport
#print axioms Bridge.shorten
#print axioms prefix_bound
#print axioms cover37
#print axioms Bridge.cover
#print axioms Bridge.exact_exit
#print axioms first_peak37
#print axioms first_peak38
#print axioms first_peak39
#print axioms first_peak41

end CollatzConjecture.RunReversalMeet
