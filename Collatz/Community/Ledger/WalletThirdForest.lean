import Collatz.Community.Ledger.WalletThirdShell

namespace CollatzConjecture.WalletThirdLoop
open WalletPositiveFareFloor (Path)
open WalletPortPumpWords (run run_path)
open WalletChartSignedReplay (shifted)
open WalletPortWordAssembly (append)
def p:ℕ:=2^89
def q:ℕ:=3^43
def Valid (w:ℕ):Prop:=run 89 (-(w:ℤ))=(0,43) ∧ run 89 (-2187*(w:ℤ))=(0,43)
def offset:List ℕ→ℕ
  | []=>0
  | w::l=>p*offset l+q^(l.length+1)*w

theorem symbol {w u:ℕ} (win:Valid w) {x:ℕ} (atx:x+w=p*u):
    Path 89 43 (x:ℤ) (q*u:ℕ) ∧ Path 89 43 (2187*(x:ℤ)) (2187*(q*u:ℕ):ℤ):=by
  obtain ⟨lo,hi⟩:=win
  have pl:=run_path 89 (-(w:ℤ));rw [lo] at pl
  have ph:=run_path 89 (-2187*(w:ℤ));rw [hi] at ph
  have ez:(x:ℤ)+(w:ℤ)=2^89*(u:ℤ):=by exact_mod_cast atx
  constructor
  · convert shifted pl (u:ℤ) using 1 <;> norm_num [q] <;> omega
  · convert shifted ph (2187*(u:ℤ)) using 1 <;> norm_num [q] <;> omega

theorem traverse (l:List ℕ) (ok:∀w∈l,Valid w) (x y:ℕ)
    (line:p^l.length*y=q^l.length*x+offset l):
    Path (89*l.length) (43*l.length) (x:ℤ) (y:ℤ) ∧
    Path (89*l.length) (43*l.length) (2187*(x:ℤ)) (2187*(y:ℤ)):=by
  induction l generalizing x with
  | nil=>simp [offset] at line;subst y; exact ⟨.nil _,.nil _⟩
  | cons w l ih=>
    have ee:p*(p^l.length*y)=q^(l.length+1)*(x+w)+p*offset l:=by
      simpa only [List.length_cons,offset,pow_succ p,mul_add,add_mul,mul_assoc,mul_left_comm,mul_comm,add_assoc,add_left_comm,add_comm] using line
    have div:p∣q^(l.length+1)*(x+w):=by
      apply (Nat.dvd_add_right (dvd_mul_right p (offset l))).mp
      rw [Nat.add_comm,←ee];exact dvd_mul_right _ _
    have cop:p.Coprime (q^(l.length+1)):=((by decide:Nat.Coprime p q).pow_right _)
    obtain ⟨u,eu⟩:=cop.dvd_of_dvd_mul_left div
    have next:p^l.length*y=q^l.length*(q*u)+offset l:=by
      apply Nat.eq_of_mul_eq_mul_left (show 0<p by decide)
      rw [ee,eu,pow_succ];ring
    obtain ⟨a,b⟩:=symbol (ok w (by simp)) eu
    obtain ⟨c,d⟩:=ih (fun i hi=>ok i (by simp [hi])) (q*u) next
    simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm] using And.intro (append a c) (append b d)
#print axioms traverse
end CollatzConjecture.WalletThirdLoop

namespace CollatzConjecture.WalletThirdLoopBook
open WalletThirdLoop
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
def book : List ℕ := [1926949,1927094,1933993,1937174,1937210,1937287,1937293,1937337,1937365,1937366,1940234,1940289,1940477,1940490,1940525,1940557,1940591,1940695,1940698,1940709,1940729,1940731,1940759,1940769,1940921,1940922,1941057,1941092,1941431,1941653,1943574,1946629,1946636,1946644,1946669,1946717,1946733,1946734,1946757,1953168,1954065,1954068,1954297,1954310,1954465,1954769,1954779,1954862,1955430,1957670,1958497,1959133,1980822,1980929,1981001,1990931,1995905]
theorem shape : book.length=57 ∧ book.Nodup :=by decide +kernel
theorem certificates : ∀w∈book,Valid w:=by
  have h : book.all (fun w=>decide (WalletPortPumpWords.run 89 (-(w:ℤ))=(0,43) ∧
      WalletPortPumpWords.run 89 (-2187*(w:ℤ))=(0,43)))=true:=by decide +kernel
  intro w hw
  unfold Valid
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)
theorem portfolio {l:List ℕ} (all:∀w∈l,w∈book) (x y:ℕ)
    (addr:p^l.length*y=q^l.length*x+offset l):
    WalletPositiveFareFloor.Path (89*l.length) (43*l.length) (x:ℤ) (y:ℤ) ∧
    WalletPositiveFareFloor.Path (89*l.length) (43*l.length) (2187*(x:ℤ)) (2187*(y:ℤ)):=
  traverse l (fun w hw=>certificates w (all w hw)) x y addr
#print axioms certificates
#print axioms portfolio
end CollatzConjecture.WalletThirdLoopBook

namespace CollatzConjecture.WalletThirdPorts
open WalletThirdShell (row seed U J)
open WalletPortPumpWords (lc hc run run_path)
open WalletPositiveFareFloor (Path)
open WalletPortWordAssembly (append odd_run)
open WalletChartSignedReplay (shifted)
open WalletChartNaturalPorts (owner slope intercept)
open WalletThirdLoop (p q offset)
def den (b:Bool):ℕ:=if b then 1 else 3
def incoming (b i:Bool) (m u:ℕ):ℕ:=3^((seed b i).hi.h+m+24)*u
theorem rise {d h m:ℕ} {a X f:ℤ} (pre:Path d h a 0) (reg:X=a+2^(d+m)*f):
    Path (d+m) (h+m) X (3^(h+m)*f):=by
  have first:=shifted pre (2^m*f)
  simp only [zero_add] at first
  rw [show 3^h*(2^m*f)=2^m*(3^h*f) by ring] at first
  rw [reg,pow_add,mul_assoc]
  convert append first (odd_run m (3^h*f)) using 1 <;> ring

theorem entry (b i:Bool) (m u n:ℕ) (reg:3*n+WalletThirdShell.q i=2^((seed b i).d+m)*u):
    let a:=seed b i;let x:=incoming b i m u
    Path (a.d+m) (a.lo.h+m) (3199029554+3^19*(n:ℤ)) (2187*(x:ℤ)) ∧
    Path (a.d+m) (a.hi.h+m) (2332092543642+3^25*(n:ℤ)) (x:ℤ):=by
  let a:=seed b i
  have c1:run a.d (lc a)=(0,a.lo.h) ∧ run a.d (hc a)=(0,a.hi.h):=by cases b <;> cases i <;> decide +kernel
  have el:(3199029554:ℤ)=lc a+3^18*(WalletThirdShell.q i:ℤ) ∧
      (2332092543642:ℤ)=hc a+3^24*(WalletThirdShell.q i:ℤ):=by cases b <;> cases i <;> decide +kernel
  have eh:a.lo.h=a.hi.h+13:=by cases b <;> cases i <;> decide
  have rl:=run_path a.d (lc a);rw [c1.1] at rl
  have rh:=run_path a.d (hc a);rw [c1.2] at rh
  have iz:(3:ℤ)*n+(WalletThirdShell.q i:ℤ)=2^(a.d+m)*(u:ℤ):=by exact_mod_cast reg
  constructor
  · have pr:=rise (m:=m) (X:=3199029554+3^19*(n:ℤ)) (f:=3^18*(u:ℤ)) rl (by rw [el.1];linear_combination (3:ℤ)^18*iz)
    have ee:2187*(incoming b i m u:ℤ)=(3:ℤ)^(a.lo.h+m)*(3^18*u):=by
      unfold incoming;push_cast;change 2187*(3^(a.hi.h+m+24)*(u:ℤ))=_
      rw [eh];ring
    change Path _ _ _ (2187*(incoming b i m u:ℤ));rw [ee];exact pr
  · have pr:=rise (m:=m) (X:=2332092543642+3^25*(n:ℤ)) (f:=3^24*(u:ℤ)) rh (by rw [el.2];linear_combination (3:ℤ)^24*iz)
    have ee:(incoming b i m u:ℤ)=(3:ℤ)^(a.hi.h+m)*(3^24*u):=by
      unfold incoming;push_cast;change 3^(a.hi.h+m+24)*(u:ℤ)=_;ring
    change Path _ _ _ (incoming b i m u:ℤ);rw [ee];exact pr

theorem suffix (b i:Bool) (rr:ℕ):
    let a:=seed b i;let R:=den b*rr;let y:=a.hi.w+2^(J b)*rr
    Path a.J a.lo.g (2187*(y:ℤ)) ((owner (row b) a.b R:ℤ)+1) ∧
    Path a.J a.hi.g (y:ℤ) ((owner (row b) (!a.b) R:ℤ)+1):=by
  let a:=seed b i
  have fixed:run a.J a.lo.w=((intercept (row b) a.b:ℤ)+1,a.lo.g) ∧
      run a.J a.hi.w=((intercept (row b) (!a.b):ℤ)+1,a.hi.g):=by cases b <;> cases i <;> decide +kernel
  have shape:a.lo.w=2187*a.hi.w ∧ a.J=J b ∧ 2187*3^a.lo.g=slope (row b) a.b*den b ∧
      3^a.hi.g=slope (row b) (!a.b)*den b:=by cases b <;> cases i <;> decide +kernel
  have pl:=run_path a.J a.lo.w;rw [fixed.1] at pl
  have ph:=run_path a.J a.hi.w;rw [fixed.2] at ph
  obtain ⟨lo,j,ls,hs⟩:=shape
  dsimp only;constructor
  · convert shifted pl (2187*(rr:ℤ)) using 1
    · push_cast;rw [lo,j];push_cast;ring
    · unfold owner;push_cast;exact_mod_cast (show intercept (row b) a.b+slope (row b) a.b*(den b*rr)+1=intercept (row b) a.b+1+3^a.lo.g*(2187*rr) by rw [show 3^a.lo.g*(2187*rr)=(2187*3^a.lo.g)*rr by ring,ls];ring)
  · convert shifted ph (rr:ℤ) using 1
    · push_cast;rw [j]
    · unfold owner;push_cast;exact_mod_cast (show intercept (row b) (!a.b)+slope (row b) (!a.b)*(den b*rr)+1=intercept (row b) (!a.b)+1+3^a.hi.g*rr by rw [hs];ring)
#print axioms entry
#print axioms suffix
end CollatzConjecture.WalletThirdPorts

namespace CollatzConjecture.WalletThirdLoopFunding
open WalletThirdShell (row seed m₀)
open WalletChartNaturalPrice (Fee D W)
open WalletChartNaturalPorts (slope)
open WalletCriticalSampleCheck (S)
def duration (b i:Bool) (r g l:ℕ):ℕ:=m₀ b i+(49*r+(2*g+l))
theorem initial (b i:Bool):let a:=seed b i
    Fee (row b) a.b (a.d+m₀ b i+a.J) (a.lo.h+m₀ b i+a.lo.g) 7:=by
  cases b <;> cases i <;> unfold Fee <;> decide +kernel

theorem budget (b i:Bool) (r g l:ℕ):let a:=seed b i;let m:=duration b i r g l
    Fee (row b) a.b (a.d+m+89*r+a.J) (a.lo.h+m+43*r+a.lo.g) (7+g):=by
  let a:=seed b i
  let M:=m₀ b i
  have base:=initial b i
  change 2^7*D*slope (row b) a.b*2^(a.d+M+a.J)≤(W-1)*S (row b)*3^19*3^(a.lo.h+M+a.lo.g) at base
  have extra:2^g*2^(138*r+(2*g+l))≤3^(92*r+(2*g+l)):=by
    calc
      _=8^(46*r)*8^g*2^l:=by
        rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add,←pow_add];congr 1;omega
      _≤9^(46*r)*9^g*3^l:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _)
      _=_:=by
        rw [show (9:ℕ)=3^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add];congr 1;omega
  let j:=a.d+M+a.J
  let h:=a.lo.h+M+a.lo.g
  have ej:a.d+duration b i r g l+89*r+a.J=j+(138*r+(2*g+l)):=by dsimp [j,M,duration];omega
  have eh:a.lo.h+duration b i r g l+43*r+a.lo.g=h+(92*r+(2*g+l)):=by dsimp [h,M,duration];omega
  change 2^(7+g)*D*slope (row b) a.b*2^(a.d+duration b i r g l+89*r+a.J)≤
    (W-1)*S (row b)*3^19*3^(a.lo.h+duration b i r g l+43*r+a.lo.g)
  rw [ej,eh]
  calc
    _=(2^7*D*slope (row b) a.b*2^j)*(2^g*2^(138*r+(2*g+l))):=by ring
    _≤((W-1)*S (row b)*3^19*3^h)*3^(92*r+(2*g+l)):=Nat.mul_le_mul base extra
    _=_:=by ring
#print axioms budget
end CollatzConjecture.WalletThirdLoopFunding

namespace CollatzConjecture.WalletThirdTree
open WalletThirdShell (row U threshold seed m₀ J v select_digit)
open WalletThirdPorts (den incoming)
open WalletThirdLoop (p q offset)
open WalletThirdLoopBook (book)
open WalletThirdLoopFunding (duration)
open WalletCriticalSampleCheck (axis)
open WalletChartNaturalPrice (W)
open WalletPumpedContacts (clock value)
open WalletLadderWords (C up)
open WalletPortWordAssembly (append)
set_option maxHeartbeats 3000000
def V (b:Bool) (l:List ℕ) (R:ℕ):ℕ:=p^l.length*U b R-den b*offset l
theorem digit_bound {w:ℕ} (hw:w∈book):q*(w+2)≤2*p:=by
  have h:book.all (fun w=>decide (q*(w+2)≤2*p))=true:=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h w hw)

theorem off_bound (l:List ℕ) (ok:∀w∈l,w∈book):offset l+2*q^l.length≤2*p^l.length:=by
  induction l with
  | nil=>simp [offset]
  | cons w l ih=>
    have hb:=digit_bound (ok w (by simp))
    have rest:=ih (fun i hi=>ok i (by simp [hi]))
    calc
      _=p*offset l+q^l.length*(q*(w+2)):=by simp only [List.length_cons,offset,pow_succ];ring
      _≤p*offset l+q^l.length*(2*p):=by gcongr
      _=p*(offset l+2*q^l.length):=by ring
      _≤p*(2*p^l.length):=Nat.mul_le_mul_left _ rest
      _=_:=by simp only [List.length_cons,pow_succ];ring

theorem offset_lt (b:Bool) (l:List ℕ) (R:ℕ) (ok:∀w∈l,w∈book):
    den b*offset l<p^l.length*U b R:=by
  have price:2*den b<v b:=by cases b <;> decide
  have bound:=off_bound l ok
  have le:offset l≤2*p^l.length:=by omega
  have pos:0<p^l.length:=Nat.pow_pos (by decide:p>0)
  calc
    _≤den b*(2*p^l.length):=Nat.mul_le_mul_left _ le
    _=p^l.length*(2*den b):=by ring
    _<p^l.length*v b:=Nat.mul_lt_mul_of_pos_left price pos
    _≤_:=Nat.mul_le_mul_left _ (by unfold U;omega)

theorem composition (b i:Bool) (l:List ℕ) (ok:∀w∈l,w∈book) (rr m u n:ℕ)
    (reg:3*n+WalletThirdShell.q i=2^((seed b i).d+m)*u)
    (addr:p^l.length*((seed b i).hi.w+2^(J b)*rr)=q^l.length*incoming b i m u+offset l):
    let a:=seed b i
    WalletChartNaturalPrice.Match (row b) a.b (den b*rr) (a.d+m+89*l.length+a.J)
      (a.lo.h+m+43*l.length+a.lo.g) (a.hi.h+m+43*l.length+a.hi.g) n:=by
  obtain ⟨startL,startU⟩:=WalletThirdPorts.entry b i m u n reg
  obtain ⟨wordU,wordL⟩:=WalletThirdLoopBook.portfolio ok _ _ addr
  obtain ⟨endL,endU⟩:=WalletThirdPorts.suffix b i rr
  exact ⟨append (append startL wordL) endL,append (append startU wordU) endU⟩

theorem den_dvd (b:Bool) (R:ℕ) (l:List ℕ) {z:ℕ}
    (line:p^l.length*U b R=3^(threshold b)*z+den b*offset l):den b∣R:=by
  cases b with
  | true=>exact one_dvd _
  | false=>
    change 3∣R
    have d:3∣p^l.length*U false R:=by
      rw [line];apply Nat.dvd_add
      · exact dvd_mul_of_dvd_left (by decide:3∣3^(threshold false)) _
      · exact dvd_mul_right _ _
    have dU:3∣U false R:=((by decide:Nat.Coprime 3 p).pow_right _).dvd_of_dvd_mul_left d
    have subtract:3∣2^(J false)*R:=(Nat.dvd_add_right (by decide:3∣v false)).mp dU
    exact ((by decide:Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left subtract

theorem whole (b:Bool) (l:List ℕ) (ok:∀w∈l,w∈book) (R g:ℕ)
    (hit:3^(threshold b+92*l.length+2*g)∣V b l R):
    ∃i:Bool,∃e n:ℕ, 2^(7+g)*C n<W*axis (row b) R ∧
      (let a:=seed b i;let j:=20+(a.d+duration b i l.length g e+89*l.length+a.J)
       shortcutStep^[j] (C n)=shortcutStep^[clock (row b)] (value a.b (axis (row b) R)) ∧
       shortcutStep^[j] (up (C n))=shortcutStep^[clock (row b)] (value (!a.b) (axis (row b) R))) :=by
  obtain ⟨w,hw⟩:=hit
  have lt:=offset_lt b l R ok
  have nz:w≠0:=by intro bad;rw [bad,Nat.mul_zero] at hw;unfold V at hw;omega
  obtain ⟨e,u,unit,form⟩:=Nat.exists_eq_pow_mul_and_not_dvd nz 3 (by decide)
  let r:=l.length
  have big:p^r*U b R=3^(threshold b+92*r+2*g+e)*u+den b*offset l:=by
    unfold V at hw;dsimp [r];rw [form] at hw
    calc
      _=(p^l.length*U b R-den b*offset l)+den b*offset l:=by omega
      _=_:=by rw [hw];ring
  obtain ⟨rr,er⟩:=den_dvd b R l (z:=3^(92*r+2*g+e)*u) (by rw [big];ring)
  obtain ⟨i,n,reg⟩:=select_digit b (49*r+(2*g+e)) u unit
  let a:=seed b i
  let m:=duration b i r g e
  have num:den b*3^(a.hi.h+m₀ b i+24)=3^threshold b:=by cases b <;> cases i <;> decide +kernel
  have vv:den b*a.hi.w=v b:=by cases b <;> cases i <;> decide +kernel
  have dp:0<den b:=by cases b <;> decide
  have registered:3*n+WalletThirdShell.q i=2^(a.d+m)*u:=by simpa [duration,m,Nat.add_assoc] using reg
  have scaled:den b*(q^r*incoming b i m u)=3^(threshold b+92*r+2*g+e)*u:=by
    calc
      _=(den b*3^(a.hi.h+m₀ b i+24))*(3^(43*r+49*r+2*g+e)*u):=by
        rw [show q^r=3^(43*r) by unfold q;rw [pow_mul]]
        dsimp [incoming,m,duration,a];ring
      _=_:=by rw [num,show 43*r+49*r+2*g+e=92*r+2*g+e by omega];ring
  have reduced:p^r*(a.hi.w+2^(J b)*rr)=q^r*incoming b i m u+offset l:=by
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _=p^r*U b R:=by unfold U;rw [←vv,er];ring
      _=_:=by rw [big,←scaled];ring
  have paths:=composition b i l ok rr m u n registered reduced
  rw [←er] at paths
  obtain ⟨out,eq,win,low,high⟩:=WalletChartNaturalPrice.realization paths (WalletThirdLoopFunding.budget b i r g e)
  exact ⟨i,e,out,win,low,high⟩

#print axioms whole
end CollatzConjecture.WalletThirdTree
