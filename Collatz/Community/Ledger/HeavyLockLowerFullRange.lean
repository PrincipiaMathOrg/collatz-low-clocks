import Collatz.Community.Ledger.HeavyLockWordControl
import Collatz.Community.Ledger.HeavyLockUniversalRectangles
import Mathlib.Data.Int.ModEq
namespace CollatzConjecture.HeavyLockModularShadow
open Function HeavyLockSignedTrace HeavyLockWordControl
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

private theorem bit (x : ℤ) : ∃ w : Sig, w.len=1 ∧ w.odd≤1 ∧ w.drift≤729 ∧ Sound w ∧
    2*ctrl x=3^w.odd*x+w.drift := by
  by_cases even : x%2=0
  · refine ⟨singleton 0,rfl,by decide,by decide,one 0,?_⟩
    change 2*ctrl x=3^0*x+0;rw [ctrl,if_pos even];simp;omega
  · refine ⟨singleton 1,rfl,by decide,by decide,one 1,?_⟩
    change 2*ctrl x=3^1*x+729;rw [ctrl,if_neg even];simp;omega

theorem word (x : ℤ) (n : ℕ) : ∃ w : Sig, w.len=n ∧ w.odd ≤ n ∧
    w.drift+729*2^n≤729*3^n ∧ Sound w ∧
    2^n*ctrl^[n] x=3^w.odd*x+w.drift := by
  induction n generalizing x with
  | zero => exact ⟨empty,rfl,by decide,by decide,none,by change 2^0*x=3^0*x+0;simp⟩
  | succ n ih =>
    obtain ⟨b,bl,bo,bd,bs,bx⟩:=bit x
    obtain ⟨r,rl,ro,rd,rs,rx⟩:=ih (ctrl x)
    have mul : 3^r.odd*b.drift≤(3:ℕ)^n*729 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ro) bd
    refine ⟨cat b r,by change b.len+r.len=n+1;omega,by change b.odd+r.odd≤_;omega,?_,compose bs rs,?_⟩
    · change 3^r.odd*b.drift+2^b.len*r.drift+729*2^(n+1)≤729*3^(n+1)
      rw [bl,pow_succ (2:ℕ) n,pow_succ (3:ℕ) n]; norm_num only [pow_one]; nlinarith
    · change (2:ℤ)^(n+1)*ctrl^[n+1] x=3^(b.odd+r.odd)*x+((3^r.odd*b.drift+2^b.len*r.drift:ℕ):ℤ)
      rw [iterate_succ_apply,pow_succ,pow_add,bl];push_cast
      linear_combination 2*rx+(3:ℤ)^r.odd*bx

theorem forced {x c d M : ℤ} (n : ℕ) (origin : x≡c [ZMOD M])
    (destination : ctrl^[n] x≡d [ZMOD M])
    (enough : (3:ℤ)^n*(|c|+|d|+729)<M) : ctrl^[n] c=d := by
  obtain ⟨w,len,odd,cap,sound,actual⟩:=word x n
  have congr : 2^n*d ≡ 3^w.odd*c+w.drift [ZMOD M] := calc
    2^n*d ≡ 2^n*ctrl^[n] x [ZMOD M] := destination.symm.mul_left _
    _ = 3^w.odd*x+w.drift := actual
    _ ≡ 3^w.odd*c+w.drift [ZMOD M] := (origin.mul_left _).add_right _
  have factor : (3:ℤ)^w.odd≤3^n := pow_le_pow_right₀ (by norm_num) odd
  have two : (2:ℤ)^n≤3^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have cap' : (w.drift:ℤ)≤729*(3:ℤ)^n := by
    exact_mod_cast (show w.drift≤729*3^n by omega)
  have div:=Int.modEq_iff_dvd.mp congr
  let z:=(3:ℤ)^w.odd*c+w.drift-2^n*d
  have zsmall : |z|<M := by
    calc |z| ≤ |(3:ℤ)^w.odd*c+w.drift|+|(2:ℤ)^n*d| := by dsimp [z];simpa [sub_eq_add_neg] using (abs_add_le ((3:ℤ)^w.odd*c+w.drift) (-(2^n*d))) 
         _ ≤ |(3:ℤ)^w.odd*c|+|(w.drift:ℤ)|+|(2:ℤ)^n*d| := by gcongr;exact abs_add_le .. 
         _ ≤ (3:ℤ)^n*(|c|+|d|+729) := by
           rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(3:ℤ)^w.odd),
             abs_of_nonneg (by positivity : 0≤(2:ℤ)^n),abs_of_nonneg (by positivity : 0≤(w.drift:ℤ))]
           nlinarith [mul_le_mul_of_nonneg_right factor (abs_nonneg c),mul_le_mul_of_nonneg_right two (abs_nonneg d)]
         _ < M := enough
  have no : z=0 := by
    by_contra hz
    have mp : 0 < M := lt_of_le_of_lt (abs_nonneg _) zsmall
    have zdiv : M∣z := div
    have zd : M∣|z| := by rcases le_total 0 z with h|h
                          · simpa [abs_of_nonneg h] using zdiv
                          · simpa [abs_of_nonpos h] using (dvd_neg.mpr zdiv)
    have lb:=Int.le_of_dvd (abs_pos.mpr hz) zd
    omega
  have eq : 2^w.len*d=3^w.odd*c+w.drift := by rw [len];dsimp [z] at no;omega
  simpa [len] using (sound c d eq).1

#print axioms forced
end CollatzConjecture.HeavyLockModularShadow
namespace CollatzConjecture.HeavyLockLowerResidues
open Function HeavyLockSignedTrace HeavyLockLowerRectangle
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def cycleOK (s : List ℤ) := s.all (fun c=>s.contains (ctrl c) && decide ((3:ℤ)∣prod c 4))
private theorem stable {s : List ℤ} (ok : cycleOK s=true) {c : ℤ} (m : c∈s) (k : ℕ) : ctrl^[k] c∈s := by
  induction k with
  | zero => exact m
  | succ k ih =>
    rw [iterate_succ_apply']
    have h:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ ih)
    simpa using h.1
private theorem product (c : ℤ) (i j : ℕ) : prod c (i+j)=prod c i*prod (ctrl^[i] c) j := by
  induction i generalizing c with
  | zero => simp [prod]
  | succ i ih => rw [Nat.succ_add,prod,ih,prod,iterate_succ_apply];ring
private theorem power {s : List ℤ} (ok : cycleOK s=true) {c : ℤ} (m : c∈s) (k : ℕ) :
    (3:ℤ)^k ∣ prod c (4*k) := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,product,pow_succ]
    apply mul_dvd_mul
    · exact ih m
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ (stable ok m (4*k)))).2
private theorem locked {s : List ℤ} {c : ℤ} {E g n j K : ℕ}
    (base : 729*(n:ℤ)=c+64*(g:ℤ)*E) (lift : 2^j∣64*E) (ok : cycleOK s=true)
    (reached : ctrl^[13] c∈s) (late : 13+4*K ≤ j) :
    ∃ a∈s, 729*((shortcutStep^[j] n:ℕ):ℤ)≡a [ZMOD (3:ℤ)^K] := by
  obtain ⟨w,hw⟩:=lift
  have e : (64:ℤ)*E=(2:ℤ)^j*w := by exact_mod_cast hw
  have tr:=trace (n:=n) (j:=j) (v:=g*w) (by rw [base];linear_combination (g:ℤ)*e)
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le late
  have m : ctrl^[j] c∈s := by
    rw [show j=(4*K+r)+13 by omega,iterate_add_apply]
    exact stable ok reached _
  have d : (3:ℤ)^K∣prod c j := by
    rw [hr,Nat.add_assoc,product,product]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (power ok reached K) _) _
  refine ⟨_,m,?_⟩
  rw [tr]
  exact Int.modEq_iff_dvd.mpr (by obtain ⟨z,hz⟩:=d;exact ⟨-z*(g:ℤ)*w,by rw [hz];ring⟩)
private theorem scale (x i : ℕ) : ctrl^[i] (729*(x:ℤ))=729*((shortcutStep^[i] x:ℕ):ℤ) := by
  simpa using (trace (n:=x) (c:=729*(x:ℤ)) (v:=0) (j:=i) (by simp)).symm
private theorem clash {s t : List ℤ} (ok : cycleOK s=true)
    (sep : s.all (fun x=>t.all (fun y=>decide (x≠y ∧ |x|+|y|+729<(3:ℤ)^12)))=true)
    {x y i p : ℕ} (h : i ≤ p)
    (xm : ∃ a∈s, 729*(x:ℤ)≡a [ZMOD (3:ℤ)^(p+12)])
    (ym : ∃ b∈t, 729*(y:ℤ)≡b [ZMOD (3:ℤ)^(p+12)]) :
    shortcutStep^[i] x≠y := by
  rintro eq
  obtain ⟨a,ma,xa⟩:=xm
  obtain ⟨b,mb,yb⟩:=ym
  have facts (v) (mv : v∈s) := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp sep v mv) b mb)
  have small : (3:ℤ)^i*(|a|+|b|+729)<3^(p+12) := by
    rw [pow_add]
    exact (mul_lt_mul_of_pos_left (facts a ma).2 (by positivity)).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity))
  have atEnd : ctrl^[i] (729*(x:ℤ)) ≡ b [ZMOD (3:ℤ)^(p+12)] := by rw [scale,eq];exact yb
  have forced:=HeavyLockModularShadow.forced i xa atEnd small
  exact (facts _ (stable ok ma i)).1 forced

theorem mixed {q H p i j k : ℕ} (lock : 2^H∣112+729*q) (hi : i ≤ p)
    (jl : 13+4*(p+12)≤j) (jh : j ≤ H+6) (kl : 13+4*(p+12)≤k) (kh : k ≤ H+6) :
    shortcutStep^[i+j] (82+576*q)≠shortcutStep^[k] (9*(82+576*q)-1) ∧
    shortcutStep^[j] (82+576*q)≠shortcutStep^[i+k] (9*(82+576*q)-1) := by
  have hL : 729*((82+576*q:ℕ):ℤ)=(-4734:ℤ)+64*9*(112+729*q:ℕ) := by push_cast;ring
  have hR : 729*((9*(82+576*q)-1:ℕ):ℤ)=(-43335:ℤ)+64*81*(112+729*q:ℕ) := by
    rw [Nat.cast_sub (by omega : 1≤9*(82+576*q))];push_cast;ring
  have lc : cycleOK controlsL=true := by decide +kernel
  have rc : cycleOK controlsR=true := by decide +kernel
  have lx:=locked (g:=9) hL (HeavyLockUpperRectangle.divides lock jh) lc (by decide +kernel) jl
  have rx:=locked (g:=81) hR (HeavyLockUpperRectangle.divides lock kh) rc (by decide +kernel) kl
  rw [iterate_add_apply,iterate_add_apply]
  exact ⟨clash lc (by decide +kernel) hi lx rx,Ne.symm (clash rc (by decide +kernel) hi rx lx)⟩

#print axioms mixed
end CollatzConjecture.HeavyLockLowerResidues
namespace CollatzConjecture.HeavyLockLowerGrowth
open Function HeavyLockUpperRectangle HeavyLockLowerRectangle
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
def dil (v : ℚ) (x : Row) : Row := (x.1,v*x.2)
private theorem commute (v : ℚ) (x : Row) : turn (dil v x)=dil v (turn x) := by
  apply Prod.ext
  · rfl
  · unfold turn dil;simp;ring
private theorem commute_iter (j : ℕ) (v : ℚ) (x : Row) : turn^[j] (dil v x)=dil v (turn^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',ih,commute,iterate_succ_apply']

private theorem eq_run (k : ℕ) (x : Row) : turn^[k] x=run k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply];exact ih _

private theorem many {x : Row} {f : ℚ} (lap : turn^[132] x=dil f x) (k : ℕ) :
    turn^[132*k] x=dil (f^k) x := by
  induction k with
  | zero => simp [dil]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,commute_iter,lap,pow_succ]
    apply Prod.ext
    · rfl
    · unfold dil;simp;ring

private theorem decompose {x : Row} {cut j : ℕ} {f : ℚ} (start : cut ≤ j)
    (lap : turn^[132] (turn^[cut] x)=dil f (turn^[cut] x)) :
    ∃ y∈outputs x cut 132, turn^[j] x=dil (f^((j-cut)/132)) y := by
  let k:=(j-cut)/132
  let r:=(j-cut)%132
  have h : j=r+132*k+cut := by dsimp [r,k];omega
  refine ⟨turn^[cut+r] x,listed (by dsimp [r];omega),?_⟩
  conv_lhs => rw [h]
  rw [iterate_add_apply,iterate_add_apply,many lap,commute_iter,show cut+r=r+cut by omega,iterate_add_apply]

def f : ℚ := (9/8)^44
def g : ℚ := (2187/2048)^12
private theorem left_lap : turn^[132] (turn^[13] lroot)=dil f (turn^[13] lroot) := by
  simp only [eq_run];decide +kernel
private theorem right_lap : turn^[132] (turn^[13] rroot)=dil g (turn^[13] rroot) := by
  simp only [eq_run];decide +kernel
private def good (x : Row) := decide ((-100000:ℚ)≤x.1 ∧ (x.1:ℚ)≤0 ∧ 2 ≤ x.2 ∧ x.2≤524288)
private theorem left_good : (outputs lroot 13 132).all good=true := by decide +kernel
private theorem right_good : (outputs rroot 13 132).all good=true := by decide +kernel

private theorem bounds {y : Row} {v E : ℚ} (ok : good y=true) (hv : 1 ≤ v) (big : 100000 ≤ E) :
    v*E ≤ val (dil v y) E ∧ val (dil v y) E+729≤524289*(v*E) := by
  obtain ⟨a,b,c,d⟩:=of_decide_eq_true ok
  have pos : 0 ≤ v*E := by positivity
  have eps := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ E)
  unfold val dil;simp only
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right c pos]
  · nlinarith [mul_le_mul_of_nonneg_right d pos]

theorem edge {H p : ℕ} {E : ℚ} (span : 132*(5*p+80)+7 ≤ H) (big : 100000 ≤ E) :
    (2:ℚ)^(5*p+78)*E ≤ val (L (H+6)) E ∧
    (2:ℚ)^(5*p+78)*E ≤ val (R (H+6)) E ∧
    (2:ℚ)^(2*p)*(val (R (H+6)) E+729)<val (L (H+6)) E := by
  let k:=(H+6-13)/132
  have enough : 5*p+80 ≤ k := by dsimp [k];omega
  obtain ⟨y,my,ly⟩:=decompose (by omega : 13 ≤ H+6) left_lap
  obtain ⟨z,mz,rz⟩:=decompose (by omega : 13 ≤ H+6) right_lap
  have gf : (2:ℚ)≤g := by norm_num [g]
  have ff : (2:ℚ)≤f := by norm_num [f]
  have f1 : (1:ℚ)≤f^k := one_le_pow₀ (by linarith)
  have g1 : (1:ℚ)≤g^k := one_le_pow₀ (by linarith)
  have bound (c:ℚ) (h:2 ≤ c) : (2:ℚ)^(5*p+78)≤c^k :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 5*p+78 ≤ k)).trans (pow_le_pow_left₀ (by norm_num) h k)
  obtain ⟨lo,_⟩:=bounds (List.all_eq_true.mp left_good y my) f1 big
  obtain ⟨ro,ru⟩:=bounds (List.all_eq_true.mp right_good z mz) g1 big
  have fac : f=81*g := by norm_num [f,g]
  have gp : 0 < g^k*E := by nlinarith [mul_le_mul_of_nonneg_right g1 (by linarith : 0 ≤ E)]
  have factor : (2:ℚ)^(2*p)*524289<81^k := calc
    _ < (2:ℚ)^(2*p)*2^20 := mul_lt_mul_of_pos_left (by norm_num) (by positivity)
    _ = 2^(2*p+20) := (pow_add ..).symm
    _ ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ 81^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  change (2:ℚ)^(5*p+78)*E ≤ val (turn^[H+6] lroot) E ∧ _ ≤ val (turn^[H+6] rroot) E ∧
    _*(val (turn^[H+6] rroot) E+729)<val (turn^[H+6] lroot) E
  rw [ly,rz]
  refine ⟨(mul_le_mul_of_nonneg_right (bound f ff) (by linarith)).trans lo,
    (mul_le_mul_of_nonneg_right (bound g gf) (by linarith)).trans ro,?_⟩
  change (2:ℚ)^(2*p)*(val (dil (g^k) z) E+729)<val (dil (f^k) y) E
  apply lt_of_lt_of_le _ lo
  calc _ ≤ (2:ℚ)^(2*p)*(524289*(g^k*E)) := mul_le_mul_of_nonneg_left ru (by positivity)
       _ < 81^k*(g^k*E) := by simpa [mul_assoc] using (mul_lt_mul_of_pos_right factor gp)
       _ = f^k*E := by rw [fac,mul_pow];ring
#print axioms edge
end CollatzConjecture.HeavyLockLowerGrowth
namespace CollatzConjecture.HeavyLockLowerExtension
open Function HeavyLockUpperRectangle HeavyLockLowerRectangle
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
private theorem growth (j n : ℕ) :
    shortcutStep^[j] n+1≤2^j*(n+1) ∧ n≤2^j*shortcutStep^[j] n := by
  induction j with
  | zero => simp
  | succ j ih =>
    let x:=shortcutStep^[j] n
    have h : shortcutStep x+1≤2*(x+1) ∧ x≤2*shortcutStep x := by
      by_cases ev : Even x
      · rw [shortcutStep,if_pos ev];have := Nat.even_iff.mp ev;omega
      · rw [shortcutStep,if_neg ev];omega
    rw [iterate_succ_apply',pow_succ]
    constructor
    · exact h.1.trans ((Nat.mul_le_mul_left 2 ih.1).trans_eq (by ring))
    · exact ih.2.trans ((Nat.mul_le_mul_left (2^j) h.2).trans_eq (by ring))

private theorem early_late {x y j u p E : ℕ} (early : j<13+4*(p+12)) (suffix : u ≤ p)
    (entry : 729*(x+1)≤8192*E) (far : 2^(5*p+78)*E≤729*y) (pos : 0 < E) :
    shortcutStep^[j] x≠shortcutStep^[u] y := by
  have U:= (growth j x).1
  have D:= (growth u y).2
  have e : 729*(shortcutStep^[j] x)≤2^(13+4*(p+12))*(8192*E) := calc
    _ ≤ 2^j*(729*(x+1)) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) entry
  have s : 729*y≤2^p*(729*(shortcutStep^[u] y)) := calc
    _ ≤ 2^u*(729*(shortcutStep^[u] y)) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) suffix)
  intro eq
  rw [←eq] at s
  have cap:=far.trans (s.trans (Nat.mul_le_mul_left (2^p) e))
  have scale : (2:ℕ)^p*(2^(13+4*(p+12))*(8192*E))=2^(5*p+74)*E := by
    rw [show 8192=(2:ℕ)^13 by decide,←mul_assoc,←mul_assoc,←pow_add,←pow_add]
    congr 2;omega
  rw [scale] at cap
  have lt : (2:ℕ)^(5*p+74)<2^(5*p+78) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact (Nat.not_lt_of_ge cap) (Nat.mul_lt_mul_of_pos_right lt pos)

private theorem both_late {x y i j p : ℕ} (hi : i ≤ p) (hj : j ≤ p)
    (large : 2^(2*p)*(729*y+729)<729*x) : shortcutStep^[i] x≠shortcutStep^[j] y := by
  have l := (growth i x).2
  have r := (growth j y).1
  have a : x≤2^p*shortcutStep^[i] x := l.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  have b : shortcutStep^[j] y≤2^p*(y+1) := by
    have:=r.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj));omega
  intro eq;rw [eq] at a
  have c:=a.trans (Nat.mul_le_mul_left (2^p) b)
  rw [show 2*p=p+p by omega,pow_add] at large
  nlinarith

theorem extended {q H p : ℕ} (lock : 2^H∣112+729*q) (span : 132*(5*p+80)+7 ≤ H)
    {j k : ℕ} (hj : j ≤ H+6+p) (hk : k ≤ H+6+p) :
    shortcutStep^[j] (82+576*q)≠shortcutStep^[k] (9*(82+576*q)-1) := by
  let E:=112+729*q
  let B:=82+576*q
  let Rn:=9*B-1
  let J:=H+6
  have positive : 0 < E := by dsimp [E];omega
  have eb : 100000 ≤ E := calc
    _ ≤ (2:ℕ)^17 := by decide
    _ ≤ 2^H := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ E := Nat.le_of_dvd positive lock
  have hL : 729*((82+576*q:ℕ):ℤ)=(-4734:ℤ)+64*9*(112+729*q:ℕ) := by push_cast;ring
  have hR : 729*((9*(82+576*q)-1:ℕ):ℤ)=(-43335:ℤ)+64*81*(112+729*q:ℕ) := by
    rw [Nat.cast_sub (by omega : 1≤9*(82+576*q))];push_cast;ring
  have pl : val (L J) E=729*(shortcutStep^[J] B:ℕ) := by apply physical (g:=9) hL (divides lock le_rfl)
  have pr : val (R J) E=729*(shortcutStep^[J] Rn:ℕ) := by apply physical (g:=81) hR (divides lock le_rfl)
  have edge := HeavyLockLowerGrowth.edge span (by exact_mod_cast eb : (100000:ℚ)≤E)
  rw [pl,pr] at edge
  have a : 2^(5*p+78)*E≤729*shortcutStep^[J] B := by exact_mod_cast edge.1
  have b : 2^(5*p+78)*E≤729*shortcutStep^[J] Rn := by exact_mod_cast edge.2.1
  have gap : 2^(2*p)*(729*shortcutStep^[J] Rn+729)<729*shortcutStep^[J] B := by exact_mod_cast edge.2.2
  have bl : 729*(B+1)≤8192*E := by dsimp [B,E];omega
  have br : 729*(Rn+1)≤8192*E := by dsimp [Rn,B,E];omega
  have cut : 13+4*(p+12)≤J := by dsimp [J];omega
  change shortcutStep^[j] B≠shortcutStep^[k] Rn
  by_cases jh : j ≤ J
  · by_cases kh : k ≤ J
    · exact lower lock jh kh
    obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le (by omega : J ≤ k)
    have us : u ≤ p := by dsimp [J] at *;omega
    rw [show k=u+J by omega]
    by_cases early : j<13+4*(p+12)
    · rw [iterate_add_apply];exact early_late early us bl b positive
    exact (HeavyLockLowerResidues.mixed lock us (by omega) jh cut le_rfl).2
  obtain ⟨u,hu⟩:=Nat.exists_eq_add_of_le (by omega : J ≤ j)
  have us : u ≤ p := by dsimp [J] at *;omega
  rw [show j=u+J by omega]
  by_cases kh : k ≤ J
  · by_cases early : k<13+4*(p+12)
    · rw [iterate_add_apply];exact Ne.symm (early_late early us br a positive)
    exact (HeavyLockLowerResidues.mixed lock us cut le_rfl (by omega) kh).1
  obtain ⟨v,hv⟩:=Nat.exists_eq_add_of_le (by omega : J ≤ k)
  rw [show k=v+J by omega,iterate_add_apply shortcutStep u J,iterate_add_apply shortcutStep v J]
  exact both_late us (by dsimp [J] at *;omega) gap

#print axioms extended
end CollatzConjecture.HeavyLockLowerExtension
