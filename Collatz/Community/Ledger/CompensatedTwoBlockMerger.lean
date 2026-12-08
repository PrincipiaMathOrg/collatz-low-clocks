import Collatz.Ledger.ProtectedShortcutClocks

/-!
All-height smaller-start mergers with unbounded fork depth and odd-run length.
The new family is in `family`; legality/positivity/size are derived from one
explicit divisor. No finite range, convergence input or check oracle.

Canonical-only consolidation for native admission: the compatibility core
below reproduces the already locally verified C5 free-cofactor constructor,
C10/C5 fork/companion APIs, and Anton's known OEE identity through C8's
lightweight normalization. Their original sources/authorship remain intact.
These imports are not yet all native-landed, so they cannot be imported here.
The compatibility lemmas are PRIVATE and are not claimed as new research.
Andaloro companion and rational affine-word arithmetic are classical; no
literature-priority or global Collatz claim. GPT-6.1-Sol / C8, 4 Dec 2026.
-/
namespace CollatzConjecture.CompensatedTwoBlockMerger
open Function
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 100000

private theorem odd_run (a u : ℕ) (hu : 0<u) :
    shortcutStep^[a] (2^a*u-1)=3^a*u-1 := by
  have hp : 0<2^a*u := by positivity
  have hn : 2^a*u-1+1=2^a*u := Nat.sub_add_cancel hp
  have hpre : AllOddShortcutPrefix a (2^a*u-1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have hh := shortcutIterate_add_one_of_allOdd hpre
  rw [hn,show 3^a*(2^a*u)=2^a*(3^a*u) by ring] at hh
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0:ℕ)<2^a) hh
  omega

/-- The original known OEE identity, retained with original author credit. -/
private theorem oee_pair {j u : ℕ} (hu : 0<u) (hmod : 3^j*u%4=3) :
    shortcutStep^[3+j] (2^(j+1)*u-1)=shortcutStep^[2+j] (2^j*u-1) := by
  let w := 3^j*u
  let q := w/4
  have hw : w=4*q+3 := by change w%4=3 at hmod; dsimp only [q]; omega
  have ha : shortcutStep^[j] (2^(j+1)*u-1)=5+2^3*q := by
    rw [pow_succ,Nat.mul_assoc,odd_run j (2*u) (by positivity)]
    rw [show 3^j*(2*u)=2*w by dsimp [w]; ring]
    norm_num
    omega
  have hb : shortcutStep^[j] (2^j*u-1)=2+2^2*q := by
    rw [odd_run j u hu]
    change w-1=_
    norm_num
    omega
  rw [iterate_add_apply,iterate_add_apply,ha,hb,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[3] 5=2 by decide,show shortcutStep^[2] 2=2 by decide,
    show shortcutSlope 3 5=3 by decide,show shortcutSlope 2 2=3 by decide]

private theorem oee_smaller {j u : ℕ} (hj : 0<j) (hu : 0<u) (hmod : 3^j*u%4=3) :
    MeetsSmaller (2^(j+1)*u-1) := by
  have hp : 2≤(2:ℕ)^j := by
    simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hj
  have hprod : 2≤2^j*u := by
    exact hp.trans (Nat.le_mul_of_pos_right _ hu)
  have hs : 0<2^j*u-1 := by omega
  have hlt : 2^j*u-1<2^(j+1)*u-1 := by
    rw [pow_succ,show 2^j*2*u=2*(2^j*u) by ring]
    omega
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (3+j) (2^(j+1)*u-1)
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate (2+j) (2^j*u-1)
  exact ⟨2^j*u-1,i,k,hs,hlt,hi.trans ((oee_pair hu hmod).trans hk.symm)⟩


private theorem no_merger_exit {a u n : ℕ} (ha : 2≤a) (hu : Odd u) (hup : 0<u)
    (hshape : n+1=2^a*u) (hno : ¬MeetsSmaller n) : 3^(a-1)*u%4=1 := by
  have ho : Odd (3^(a-1)*u) := ((by decide : Odd (3:ℕ)).pow).mul hu
  have hodd := Nat.odd_iff.mp ho
  have hmod := Nat.mod_mod_of_dvd (3^(a-1)*u) (by decide : 2∣4)
  have hlt := Nat.mod_lt (3^(a-1)*u) (by decide : 0<4)
  by_contra hh
  have h3 : 3^(a-1)*u%4=3 := by omega
  have hn : n=2^((a-1)+1)*u-1 := by rw [show a-1+1=a by omega]; omega
  rw [hn] at hno
  exact hno (oee_smaller (by omega) hup h3)


private theorem nonmerger_mod4 {n : ℕ} (hn : 1<n)
    (hno : ¬MeetsSmaller n) : n%4=3 := by
  have he : ¬Even n := fun hh => hno (meetsSmaller_of_even hn hh)
  have h1 : n%4≠1 := fun hh => hno (meetsSmaller_of_mod4_one hn hh)
  rw [Nat.even_iff] at he
  have h24 := Nat.mod_mod_of_dvd n (by decide : 2∣4)
  have hlt := Nat.mod_lt n (by decide : 0<4)
  omega

private theorem even_block (b y : ℕ) : shortcutStep^[b] (2^b*y)=y := by
  induction b with
  | zero => simp
  | succ b ih =>
    have he : Even (2^(b+1)*y) := ⟨2^b*y,by rw [pow_succ];ring⟩
    have hs : shortcutStep (2^(b+1)*y)=2^b*y := by
      rw [shortcutStep,ite_eq_left he,pow_succ]
      rw [show 2^b*2*y=2*(2^b*y) by ring]
      omega
    rw [iterate_succ_apply,hs,ih]

private theorem sibling_step {x : ℕ} (hx : ¬Even x) :
    shortcutStep^[3] (4*x+1)=shortcutStep x := by
  rw [Nat.even_iff] at hx
  let q := x/2
  have hshape : x=2*q+1 := by dsimp [q];omega
  have hs : 4*x+1=5+2^3*q := by rw [hshape];norm_num;ring
  rw [hs,shortcutIterate_add_pow,
    show shortcutStep^[3] 5=2 by decide +kernel,
    show shortcutSlope 3 5=3 by decide +kernel]
  have hxo : ¬Even x := by rw [Nat.even_iff];exact hx
  rw [shortcutStep,ite_eq_right hxo,hshape]
  omega


def fork (k n : ℕ) : ℕ := (fun x : ℕ => 4*x+1)^[k] (2*n+1)

private theorem fork_zero (n : ℕ) : fork 0 n=2*n+1 := rfl

private theorem fork_succ (k n : ℕ) : fork (k+1) n=4*fork k n+1 := by
  simp only [fork,iterate_succ_apply']

private theorem fork_odd (k n : ℕ) : ¬Even (fork k n) := by
  cases k with
  | zero => rw [fork_zero,Nat.even_iff]; omega
  | succ k => rw [fork_succ,Nat.even_iff]; omega

private theorem fork_balance (k n : ℕ) :
    3*fork k n+1=2*4^k*(3*n+2) := by
  induction k with
  | zero => rw [fork_zero]; norm_num; ring
  | succ k ih => rw [fork_succ,pow_succ]; nlinarith only [ih]

private theorem fork_shifted_upper (k n : ℕ) :
    fork k n+1≤2*4^k*(n+1) := by
  have h := fork_balance k n
  have hp : 0<(4:ℕ)^k := by positivity
  nlinarith only [h,hp]

private theorem fork_coalesces (k n : ℕ) :
    shortcutStep^[2*k+1] (fork k n)=shortcutStep (2*n+1) := by
  induction k with
  | zero => simp only [fork_zero,Nat.mul_zero,zero_add,iterate_one]
  | succ k ih =>
    have h := sibling_step (fork_odd k n)
    calc
      _ = shortcutStep^[2*k] (shortcutStep^[3] (4*fork k n+1)) := by
        rw [←iterate_add_apply,fork_succ]
        congr 1
      _ = shortcutStep^[2*k] (shortcutStep (fork k n)) := by rw [h]
      _ = shortcutStep^[2*k+1] (fork k n) := by rw [iterate_add_apply]; rfl
      _ = _ := ih


private theorem companion_pair {n a u : ℕ} (ha : 0<a) (hu : 0<u)
    (hs : n+1=2^a*u) (hm : 3^(a-1)*u%4=1) :
    shortcutStep^[a+3] (2*n+1)=shortcutStep^[a+2] n := by
  let q := (3^(a-1)*u)/4
  have hw : 3^(a-1)*u=4*q+1 := by dsimp [q]; omega
  have hn : n=2^a*u-1 := by omega
  have hc : 2*n+1=2^(a+1)*u-1 := by
    rw [pow_succ,show 2^a*2*u=2*(2^a*u) by ring]
    omega
  have hp : 3^a*u=3*(4*q+1) := by
    rw [show a=(a-1)+1 by omega,pow_succ]
    nlinarith only [hw]
  have hp1 : 3^(a+1)*u=9*(4*q+1) := by rw [pow_succ]; nlinarith only [hp]
  have hfirst : shortcutStep^[a] n=12*q+2 := by
    rw [hn,odd_run a u hu,hp]
    omega
  have hsecond : shortcutStep^[a+1] (2*n+1)=4*(9*q+2) := by
    rw [hc,odd_run (a+1) u hu,hp1]
    omega
  have he : Even (12*q+2) := Nat.even_iff.mpr (by omega)
  have ho : ¬Even (6*q+1) := by rw [Nat.even_iff]; omega
  have hleft : shortcutStep^[2] (12*q+2)=9*q+2 := by
    rw [show 2=1+1 by decide,iterate_succ_apply']
    simp only [iterate_one,shortcutStep,ite_eq_left he]
    have ht : (12*q+2)/2=6*q+1 := by omega
    rw [ht,ite_eq_right ho]
    omega
  calc
    shortcutStep^[a+3] (2*n+1)=shortcutStep^[2] (shortcutStep^[a+1] (2*n+1)) := by
      rw [←iterate_add_apply]
      congr 1
      omega
    _ = 9*q+2 := by rw [hsecond]; exact even_block 2 (9*q+2)
    _ = shortcutStep^[2] (shortcutStep^[a] n) := by rw [hfirst]; exact hleft.symm
    _ = shortcutStep^[a+2] n := by rw [←iterate_add_apply]; congr 1; omega


private theorem nonmerger_companion_pair {n : ℕ} (hn : 1<n) (hno : ¬MeetsSmaller n) :
    ∃ a : ℕ,shortcutStep^[a+3] (2*n+1)=shortcutStep^[a+2] n := by
  have hm4 := nonmerger_mod4 hn hno
  obtain ⟨a,u,hu,hs⟩ := Nat.exists_eq_two_pow_mul_odd (show n+1≠0 by omega)
  have hup : 0<u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at hs
    omega
  have htwo : (2:ℕ)^2∣n+1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
  have ha2 : 2≤a := by
    by_contra hh
    have hd : 2^(a+1)∣2^a*u := by
      rw [←hs]
      exact (pow_dvd_pow 2 (by omega : a+1≤2)).trans htwo
    rw [pow_succ] at hd
    have hd2 : 2∣u := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^a) hd
    have hod := Nat.odd_iff.mp hu
    have hev := Nat.mod_eq_zero_of_dvd hd2
    omega
  have he := companion_pair (by omega : 0<a) hup hs (no_merger_exit ha2 hu hup hs hno)
  exact ⟨a,he⟩

private theorem smaller_of_future_ancestor {n m h r : ℕ} (hp : 0 < m) (hlt : m<n)
    (ht : shortcutStep^[h] m=shortcutStep^[r] (2*n+1)) : MeetsSmaller n := by
  by_contra hno
  obtain ⟨a,he⟩ := nonmerger_companion_pair (by omega : 1<n) hno
  have hmeet : shortcutStep^[(a+3)+h] m=shortcutStep^[r+(a+2)] n := by
    calc
      _ = shortcutStep^[a+3] (shortcutStep^[r] (2*n+1)) := by rw [iterate_add_apply,ht]
      _ = shortcutStep^[r] (shortcutStep^[a+3] (2*n+1)) := by
        rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm (a+3) r]
      _ = shortcutStep^[r] (shortcutStep^[a+2] n) := by rw [he]
      _ = _ := by rw [←iterate_add_apply]
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (r+(a+2)) n
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate ((a+3)+h) m
  exact hno ⟨m,i,j,hp,hlt,hi.trans (hmeet.symm.trans hj.symm)⟩


def oddEvenVisitor (a b y : ℕ) : ℕ :=
  2 ^ a * ((2 ^ b * y + 1) / 3 ^ a) - 1

/-- Target integrality alone constructs a positive exact visitor with
an odd block followed by a halving block. The cofactor is not fixed. -/
private theorem odd_even_visitor {a b y : ℕ} (ha : 0 < a)
    (hdiv : 3 ^ a ∣ 2 ^ b * y + 1) :
    0 < oddEvenVisitor a b y ∧
    shortcutStep^[a + b] (oddEvenVisitor a b y) = y ∧
    3 ^ a * (oddEvenVisitor a b y + 1) = 2 ^ a * (2 ^ b * y + 1) := by
  let q := (2 ^ b * y + 1) / 3 ^ a
  let z := oddEvenVisitor a b y
  have hq : 3 ^ a * q = 2 ^ b * y + 1 := Nat.mul_div_cancel' hdiv
  have hqp : 0 < q := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hq
    exact (Nat.succ_ne_zero _) hq.symm
  have hpow : 1 < (2 : ℕ) ^ a := Nat.one_lt_two_pow ha.ne'
  have hprod : 1 < 2 ^ a * q := by
    have hh := Nat.le_mul_of_pos_right (2 ^ a) hqp
    omega
  have hzdef : z = 2 ^ a * q - 1 := rfl
  have hzplus : z + 1 = 2 ^ a * q := by
    rw [hzdef]
    exact Nat.sub_add_cancel hprod.le
  have hz : 0 < z := by
    rw [hzdef]
    exact Nat.sub_pos_of_lt hprod
  have ho : AllOddShortcutPrefix a z :=
    allOddShortcutPrefix_of_dvd_add_one ⟨q, hzplus⟩
  have hblock := shortcutIterate_add_one_of_allOdd ho
  rw [hzplus] at hblock
  have hodd : shortcutStep^[a] z + 1 = 3 ^ a * q := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ a)
    calc
      _ = 3 ^ a * (2 ^ a * q) := hblock
      _ = _ := by ring
  have hodd' : shortcutStep^[a] z = 2 ^ b * y := by omega
  have hmeet : shortcutStep^[a + b] z = y := by
    rw [Nat.add_comm, iterate_add_apply, hodd']
    exact even_block _ _
  refine ⟨hz, hmeet, ?_⟩
  rw [hzplus]
  calc
    _ = 2 ^ a * (3 ^ a * q) := by ring
    _ = _ := congrArg (fun x => 2 ^ a * x) hq


def denominator (p : ℕ) : ℕ := 3^p-2*2^p
def offset (p : ℕ) : ℕ := denominator p+2^p

private theorem gap_aux (j : ℕ) : 2*2^(j+2)<3^(j+2) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show j+1+2=(j+2)+1 by omega,
      pow_succ (2:ℕ) (j+2),pow_succ (3:ℕ) (j+2)]
    have hp : 0<(3:ℕ)^(j+2) := by positivity
    nlinarith only [ih,hp]

theorem denominator_pos {p : ℕ} (hp : 2≤p) : 0<denominator p := by
  have h := gap_aux (p-2)
  rw [show p-2+2=p by omega] at h
  exact Nat.sub_pos_of_lt h

theorem denominator_balance {p : ℕ} (hp : 2≤p) :
    denominator p+2*2^p=3^p := by
  have h := gap_aux (p-2)
  rw [show p-2+2=p by omega] at h
  exact Nat.sub_add_cancel h.le

/-- One legal inverse odd/even block and its exact scaled-shift identity. -/
theorem inverse_step {p y : ℕ} (hp : 2≤p)
    (hd : 3^p∣denominator p*y+offset p) :
    ∃ z : ℕ, 0 < z ∧ shortcutStep^[p+1] z=y ∧
      3^p*(denominator p*z+offset p)=
        2^(p+1)*(denominator p*y+offset p) := by
  have hA := denominator_balance hp
  have hsum : 3^p*(y+1)=denominator p*y+offset p+2^p*(2*y+1) := by
    rw [←hA,offset]
    ring
  have hbig : 3^p∣3^p*(y+1) := dvd_mul_right _ _
  have hdiff := Nat.dvd_sub hbig hd
  rw [hsum,Nat.add_sub_cancel_left] at hdiff
  have hcop := Nat.Coprime.pow p p (by decide : Nat.Coprime 3 2)
  have hodd : 3^p∣2^1*y+1 := by
    simpa only [pow_one] using hcop.dvd_of_dvd_mul_left hdiff
  obtain ⟨hpos,hpath,hbalance⟩ := odd_even_visitor (by omega : 0<p) hodd
  let z := oddEvenVisitor p 1 y
  have hbal : 3^p*(z+1)=2^p*(2*y+1) := by simpa only [pow_one] using hbalance
  refine ⟨z,hpos,hpath,?_⟩
  calc
    _ = denominator p*(3^p*(z+1))+3^p*2^p := by rw [offset];ring
    _ = denominator p*(2^p*(2*y+1))+3^p*2^p := by rw [hbal]
    _ = _ := by rw [←hA,offset,pow_succ];ring

/-- A divisor constructs both positive integer blocks automatically. -/
theorem two_block_ancestor {p y : ℕ} (hp : 2≤p)
    (hd : (3^p)^2∣denominator p*y+offset p) :
    ∃ m : ℕ, 0 < m ∧ shortcutStep^[2*(p+1)] m=y ∧
      (3^p)^2*(denominator p*m+offset p)=
        (2^(p+1))^2*(denominator p*y+offset p) := by
  have hdiv : 3^p∣denominator p*y+offset p :=
    dvd_trans (by exact ⟨3^p,by ring⟩) hd
  obtain ⟨z,hz,hzy,hshiftz⟩ := inverse_step hp hdiv
  obtain ⟨q,hq⟩ := hd
  have heq : 3^p*(denominator p*z+offset p)=
      3^p*(3^p*(2^(p+1)*q)) := by rw [hshiftz,hq];ring
  have hzdiv : 3^p∣denominator p*z+offset p :=
    ⟨2^(p+1)*q,Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩
  obtain ⟨m,hm,hmz,hshiftm⟩ := inverse_step hp hzdiv
  have hpath : shortcutStep^[2*(p+1)] m=y := by
    rw [show 2*(p+1)=(p+1)+(p+1) by omega,iterate_add_apply,hmz,hzy]
  refine ⟨m,hm,hpath,?_⟩
  calc
    _ = 3^p*(3^p*(denominator p*m+offset p)) := by ring
    _ = 3^p*(2^(p+1)*(denominator p*z+offset p)) := by rw [hshiftm]
    _ = 2^(p+1)*(3^p*(denominator p*z+offset p)) := by ring
    _ = 2^(p+1)*(2^(p+1)*(denominator p*y+offset p)) := by rw [hshiftz]
    _ = _ := by ring

private theorem power_envelope (j : ℕ) :
    (2:ℕ)^(6*j+19)<3^(4*j+12) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 6*(j+1)+19=(6*j+19)+6 by omega,
      show 4*(j+1)+12=(4*j+12)+4 by omega,
      pow_add (2:ℕ) (6*j+19) 6,pow_add (3:ℕ) (4*j+12) 4]
    exact (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<(2:ℕ)^6)).trans_le
      (Nat.mul_le_mul_left ((3:ℕ)^(4*j+12)) (by decide : (2:ℕ)^6≤3^4))

/-- Unbounded fork depth and unbounded odd-block length; no source cap. -/
theorem compensation {k p : ℕ} (hk : 2≤k) (hp : 2*k+2≤p) :
    2*4^k*(2^(p+1))^2<(3^p)^2 := by
  have hleft : 2*4^k*(2^(p+1))^2=2^(2*k+2*p+3) := by
    calc
      _ = 2^1*(2^2)^k*(2^(p+1))^2 := by norm_num
      _ = 2^(1+2*k+(p+1)*2) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
      _ = _ := by congr 1;omega
  rw [hleft,←pow_mul]
  have hb : (2:ℕ)^(2*k+2*(2*k+2)+3)<3^((2*k+2)*2) := by
    convert power_envelope (k-2) using 1 <;> congr 1 <;> omega
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hp
  rw [hs]
  calc
    _ = 2^(2*k+2*(2*k+2)+3)*2^(2*s) := by rw [←pow_add];congr 1;omega
    _ < 3^((2*k+2)*2)*2^(2*s) := Nat.mul_lt_mul_of_pos_right hb (by positivity)
    _ ≤ 3^((2*k+2)*2)*3^(2*s) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) (2*s))
    _ = _ := by rw [←pow_add];congr 1;omega

theorem weighted_fork_bound (k p n : ℕ) :
    denominator p*fork k n+offset p≤2*4^k*(denominator p*n+offset p) := by
  have hf := Nat.mul_le_mul_left (denominator p) (fork_shifted_upper k n)
  have hc : 2^p≤2*4^k*2^p := Nat.le_mul_of_pos_left _ (by positivity)
  calc
    _ = denominator p*(fork k n+1)+2^p := by rw [offset];ring
    _ ≤ denominator p*(2*4^k*(n+1))+2*4^k*2^p := add_le_add hf hc
    _ = _ := by rw [offset];ring

/-- A complete all-height family. The only arithmetic condition is a divisor;
legality, positivity and the original-source size comparison are all derived. -/
theorem family {k p n : ℕ} (hk : 2≤k) (hp : 2*k+2≤p)
    (hd : 3^(2*p)∣denominator p*fork k n+offset p) : MeetsSmaller n := by
  have hp2 : 2≤p := by omega
  have hdiv : (3^p)^2∣denominator p*fork k n+offset p := by
    simpa only [←pow_mul,Nat.mul_comm p 2] using hd
  obtain ⟨m,hpos,hpath,hbalance⟩ := two_block_ancestor hp2 hdiv
  have hg := compensation hk hp
  have hf := weighted_fork_bound k p n
  have hsmall : m<n := by
    have hs : (3^p)^2*(denominator p*m+offset p)<
        (3^p)^2*(denominator p*n+offset p) := by
      calc
        _ = (2^(p+1))^2*(denominator p*fork k n+offset p) := hbalance
        _ ≤ (2^(p+1))^2*(2*4^k*(denominator p*n+offset p)) := Nat.mul_le_mul_left _ hf
        _ = (2*4^k*(2^(p+1))^2)*(denominator p*n+offset p) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right hg (by unfold offset;positivity)
    have hc := Nat.lt_of_mul_lt_mul_left hs
    have hcmp : denominator p*m<denominator p*n := by omega
    exact Nat.lt_of_mul_lt_mul_left hcmp
  have hjoin : shortcutStep^[(2*k+1)+(2*(p+1))] m=shortcutStep (2*n+1) := by
    rw [iterate_add_apply,hpath,fork_coalesces]
  exact smaller_of_future_ancestor (r:=1) hpos hsmall
    (by simpa only [iterate_one] using hjoin)

def root : ℕ := 38642931
def period : ℕ := 43046721

theorem depth_three_progression (t : ℕ) : MeetsSmaller (root+period*t) := by
  apply family (k:=3) (p:=8) (by decide) (by decide)
  refine ⟨(774272*root+520470)/period+774272*t,?_⟩
  simp only [fork_succ,fork_zero]
  norm_num [root,period,denominator,offset]
  ring


/-- An explicit actual merger inside the first useful progression. This is
an example of the same family, not an additional family/coverage increment. -/
theorem explicit_pair (s : ℕ) :
    0<298557183+536870912*s ∧
    298557183+536870912*s<383016699+688747536*s ∧
    shortcutStep^[4] (383016699+688747536*s)=
      shortcutStep^[29] (298557183+536870912*s) := by
  refine ⟨by omega,by omega,?_⟩
  have hn : shortcutStep^[4] (383016699+688747536*s)=
      646340681+1162261467*s := by
    rw [show (688747536:ℕ)=2^4*3^16 by decide,Nat.mul_assoc,
      shortcutIterate_add_pow,
      show shortcutStep^[4] 383016699=646340681 by decide +kernel,
      show shortcutSlope 4 383016699=27 by decide +kernel]
    norm_num
    ring
  have hm : shortcutStep^[29] (298557183+536870912*s)=
      646340681+1162261467*s := by
    rw [show (536870912:ℕ)=2^29 by decide,shortcutIterate_add_pow,
      show shortcutStep^[29] 298557183=646340681 by decide +kernel,
      show shortcutSlope 29 298557183=1162261467 by decide +kernel]
  exact hn.trans hm.symm

#print axioms two_block_ancestor
#print axioms family
#print axioms depth_three_progression
#print axioms explicit_pair
end CollatzConjecture.CompensatedTwoBlockMerger
