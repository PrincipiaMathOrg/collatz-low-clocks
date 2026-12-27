import Collatz.Community.Ledger.WalletChartSignedReplay
import Collatz.Community.Ledger.WalletChartAllMembers
import Collatz.Community.Ledger.WalletPumpedWords
import Collatz.Community.Ledger.WalletTernaryPorts

namespace CollatzConjecture.WalletPortWordAssembly
open WalletPositiveFareFloor (Path)
open WalletChartSignedReplay (shifted)
theorem append {d h x y j g z} (lo:Path d h x y) (hi:Path j g y z):Path (d+j) (h+g) x z:=by
  induction hi with
  | nil => exact lo
  | @odd j g y y' z pr e ih=>exact .odd (ih lo) e
  | @even j g y y' z pr e ih=>exact .even (ih lo) e

theorem odd_run (m:ℕ) (v:ℤ):Path m m (2^m*v) (3^m*v):=by
  induction m generalizing v with
  | zero=>simp;exact .nil _
  | succ m ih=>
    have h:=Path.odd (ih (2*v)) (z:=3^(m+1)*v) (by ring)
    simpa only [pow_succ,mul_assoc] using h

/-- A signed prefix landing at the shifted origin, a freely long odd block, and a
    receiver suffix give an ordinary path from the actual input to the genuine buyer port. -/
theorem assemble {d h j g m:ℕ} {a w y X Y i t b:ℤ}
    (pre:Path d h a 0) (post:Path j g w y)
    (start:X=a+2^d*i) (left:3^h*i=2^m*t)
    (right:3^m*t=w+2^j*b) (result:Y=y+3^g*b) :
    Path (d+m+j) (h+m+g) X Y :=by
  have first:=shifted pre i
  simp only [zero_add] at first
  rw [←start,left] at first
  have last:=shifted post b
  rw [←right,←result] at last
  exact append (append first (odd_run m t)) last

structure Port (d m j:ℕ) (X Y:ℤ) where
  h : ℕ
  g : ℕ
  a : ℤ
  w : ℤ
  y : ℤ
  i : ℤ
  t : ℤ
  b : ℤ
  pre : Path d h a 0
  post : Path j g w y
  start : X=a+2^d*i
  left : 3^h*i=2^m*t
  right : 3^m*t=w+2^j*b
  result : Y=y+3^g*b

theorem Port.path {d m j X Y} (p:Port d m j X Y):Path (d+m+j) (p.h+m+p.g) X Y :=
  assemble p.pre p.post p.start p.left p.right p.result

open WalletChartNaturalPorts (owner)
theorem match_of_ports {z b R d m j n}
    (lo:Port d m j (3199029554+3^19*n) ((owner z b R:ℤ)+1))
    (hi:Port d m j (2332092543642+3^25*n) ((owner z (!b) R:ℤ)+1)):
    WalletChartNaturalPrice.Match z b R (d+m+j) (lo.h+m+lo.g) (hi.h+m+hi.g) n :=
  ⟨lo.path,hi.path⟩

#print axioms assemble
#print axioms match_of_ports
end CollatzConjecture.WalletPortWordAssembly

namespace CollatzConjecture.WalletPortPumpWords
open WalletPositiveFareFloor (Path)
open WalletChartNaturalPorts (owner slope intercept)
open WalletCriticalSampleCheck (Row)
open WalletPortWordAssembly (assemble)
structure Arm where
  h : ℕ
  g : ℕ
  w : ℕ

def run : ℕ→ℤ→ℤ×ℕ
  | 0,x=>(x,0)
  | j+1,x=>
    let (y,h):=run j x
    if y%2=0 then (3*y/2,h+1) else ((y+1)/2,h)

theorem run_path (j:ℕ) (x:ℤ) : Path j (run j x).2 x (run j x).1 :=by
  induction j with
  | zero=>exact .nil _
  | succ j ih=>
    generalize eq:run j x=v at *
    obtain ⟨y,h⟩:=v
    simp only [run,eq]
    split
    · exact .odd ih (by omega)
    · exact .even ih (by omega)

def shape (d J:ℕ) (A:Arm) (a I:ℤ):Bool:=
  decide (run d a=(0,A.h) ∧ run J (A.w:ℤ)=(I,A.g))
def rhs (J:ℕ) (A:Arm) (S R:ℕ):ℕ:=3^A.g*A.w+2^J*S*R

theorem arm {d m J α R S u:ℕ} {a I X:ℤ} {A:Arm}
    (valid:shape d J A a I=true) (start:X=a+2^(d+m)*(α:ℤ)*u)
    (mid:3^(m+A.h+A.g)*α*u=rhs J A S R) :
    Path (d+m+J) (A.h+m+A.g) X (I+(S:ℤ)*R) :=by
  obtain ⟨a0,a1⟩:=of_decide_eq_true valid
  have pre:=run_path d a; rw [a0] at pre
  have post:=run_path J A.w;rw [a1] at post
  have div : 3^A.g ∣ 2^J*(S*R) :=by
    have whole : 3^A.g ∣ 3^A.g*A.w+2^J*(S*R) := by
      use 3^(m+A.h)*α*u
      simpa only [rhs,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using mid.symm
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp whole
  have cop:(3^A.g).Coprime (2^J):=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨b,hb⟩:=cop.dvd_of_dvd_mul_left div
  have teq : 3^m*(3^A.h*α*u)=A.w+2^J*b :=by
    apply Nat.eq_of_mul_eq_mul_left (by positivity:0<3^A.g)
    calc
      _=3^(m+A.h+A.g)*α*u:=by ring
      _=rhs J A S R:=mid
      _=_:=by unfold rhs;rw [Nat.mul_assoc,hb];ring
  apply assemble pre post (i:=(2:ℤ)^m*α*u) (t:=(3:ℤ)^A.h*α*u) (b:=(b:ℤ))
  · rw [start];ring
  · ring
  · exact_mod_cast teq
  · have hc:(S:ℤ)*R=3^A.g*(b:ℤ):=by exact_mod_cast hb
    rw [hc]

structure Seed where
  s : ℕ
  d : ℕ
  J : ℕ
  b : Bool
  lo : Arm
  hi : Arm

def base (a:Seed):ℕ:=3199029553+a.s
def lc (a:Seed):ℤ:=1-(a.s:ℤ)
def hc (a:Seed):ℤ:=1-729*(a.s:ℤ)-496
def A (a:Arm):ℕ:=3^(a.h+a.g)
def valid (z:Row) (a:Seed):Bool:=
  shape a.d a.J a.lo (lc a) ((intercept z a.b:ℤ)+1) &&
  shape a.d a.J a.hi (hc a) ((intercept z (!a.b):ℤ)+1) &&
  decide (A a.lo*(3^a.hi.g*a.hi.w)=729*A a.hi*(3^a.lo.g*a.lo.w) ∧
    A a.lo*slope z (!a.b)=729*A a.hi*slope z a.b)

def licensed (z:Row) (a:Seed) (m R:ℕ) (n:ℤ):Prop:=
  (3:ℤ)^(m+a.lo.h+a.lo.g)*(3^19*n+base a)=2^(a.d+m)*(rhs a.J a.lo (slope z a.b) R:ℕ)

theorem physical {z a m R n} (v:valid z a=true) (lic:licensed z a m R n) :
    WalletChartNaturalPrice.Match z a.b R (a.d+m+a.J) (a.lo.h+m+a.lo.g) (a.hi.h+m+a.hi.g) n :=by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨vl,vh⟩,inter,sl⟩:=v
  let P:=3^(m+a.lo.h+a.lo.g)
  let V:=rhs a.J a.lo (slope z a.b) R
  have eq:(P:ℤ)*(3^19*n+base a)=(2:ℤ)^(a.d+m)*V:=by exact_mod_cast lic
  have dvZ:(P:ℤ)∣((2:ℤ)^(a.d+m)*V):=⟨_,eq.symm⟩
  have dv:P∣2^(a.d+m)*V:=by exact_mod_cast dvZ
  have cop:P.Coprime (2^(a.d+m)):=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨u,hu⟩:=cop.dvd_of_dvd_mul_left dv
  have enter : 3^19*n+base a=(2:ℤ)^(a.d+m)*u :=by
    rw [hu,Nat.cast_mul] at eq
    apply mul_left_cancel₀ (by dsimp [P];positivity:(P:ℤ)≠0)
    calc
      _=_:=eq
      _=_:=by ring
  have low:3^(m+a.lo.h+a.lo.g)*1*u=rhs a.J a.lo (slope z a.b) R:=by
    simpa [P,V] using hu.symm
  have high:3^(m+a.hi.h+a.hi.g)*729*u=rhs a.J a.hi (slope z (!a.b)) R:=by
    have aff:A a.lo*rhs a.J a.hi (slope z (!a.b)) R=729*A a.hi*rhs a.J a.lo (slope z a.b) R:=by
      unfold rhs
      linear_combination inter+2^a.J*R*sl
    apply Nat.eq_of_mul_eq_mul_left (by unfold A;positivity:0<A a.lo)
    rw [aff,←low];unfold A;ring
  constructor
  · convert arm vl (m:=m) (α:=1) (u:=u) (S:=slope z a.b) (R:=R) (X:=3199029554+3^19*n) (by dsimp [base] at enter;dsimp [lc];linear_combination enter) low using 1
    dsimp [owner];push_cast;ring
  · convert arm vh (m:=m) (α:=729) (u:=u) (S:=slope z (!a.b)) (R:=R) (X:=2332092543642+3^25*n) (by dsimp [base] at enter;dsimp [hc];linear_combination 729*enter) high using 1
    dsimp [owner];push_cast;ring

#print axioms physical
end CollatzConjecture.WalletPortPumpWords

namespace CollatzConjecture.WalletPortPumpPrice
open WalletPortPumpWords (Seed valid licensed A)
open WalletCriticalSampleCheck (Row S axis)
open WalletChartNaturalPorts (slope)
open WalletChartNaturalPrice (D W)
open WalletPumpedContacts (clock value)
open WalletLadderWords (C up)

def priced (z:Row) (a:Seed) (m g:ℕ):Prop:=
  2^g*D*2^(a.d+m+a.J)*slope z a.b<W*S z*3^19*3^m*A a.lo

theorem funding {z a m g} (v:valid z a=true) (pay:priced z a m g) :
    WalletChartAllMembers.Funded z a.b (a.d+m+a.J) (a.lo.h+m+a.lo.g) (a.hi.h+m+a.hi.g) g:=by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨_,_,sl⟩:=v
  let L:=2^g*D*2^(a.d+m+a.J)
  let K:=W*S z*3^19*3^m
  change L*slope z a.b<K*A a.lo at pay
  have pos:0<729*A a.hi:=by unfold A;positivity
  have upper:L*slope z (!a.b)<K*(729*A a.hi):=by
    apply Nat.lt_of_mul_lt_mul_left (a:=A a.lo)
    calc
      _=L*(A a.lo*slope z (!a.b)):=by ring
      _=729*A a.hi*(L*slope z a.b):=by rw [sl];ring
      _<729*A a.hi*(K*A a.lo):=Nat.mul_lt_mul_of_pos_left pay pos
      _=_:=by ring
  constructor
  · unfold WalletChartSurplus.Strict WalletChartSurplus.factor
    change 2^g*D*slope z a.b*2^(a.d+m+a.J)<W*S z*3^19*3^(a.lo.h+m+a.lo.g)
    calc
      _=L*slope z a.b:=by dsimp [L];ring
      _<K*A a.lo:=pay
      _=_:=by dsimp [A,K];ring
  · unfold WalletChartSurplus.Strict WalletChartSurplus.factor
    change 2^g*D*slope z (!a.b)*2^(a.d+m+a.J)<W*S z*3^25*3^(a.hi.h+m+a.hi.g)
    calc
      _=L*slope z (!a.b):=by dsimp [L];ring
      _<K*(729*A a.hi):=upper
      _=_:=by dsimp [A,K];ring

theorem all_members {z a m R n g} (v:valid z a=true) (lic:licensed z a m R n)
    (pay:priced z a m g) (big:7≤g) :
    ∃u:ℕ,(u:ℤ)=n ∧ 2^g*C u<W*axis z R ∧
    shortcutStep^[20+(a.d+m+a.J)] (C u)=shortcutStep^[clock z] (value a.b (axis z R)) ∧
    shortcutStep^[20+(a.d+m+a.J)] (up (C u))=shortcutStep^[clock z] (value (!a.b) (axis z R)) :=
  WalletChartAllMembers.buy (WalletPortPumpWords.physical v lic) (funding v pay)
    (fun _ h=>((Nat.not_lt.mpr big) (WalletChartFaultTables.digits h).1).elim)

#print axioms funding
#print axioms all_members
end CollatzConjecture.WalletPortPumpPrice

namespace CollatzConjecture.WalletPortPumpSeries
open WalletPortPumpWords (Seed base rhs valid licensed)
open WalletTernaryPorts (Cell)
open WalletCriticalSampleCheck (Row S axis)
open WalletChartNaturalPorts (slope)
open WalletChartNaturalPrice (D W)

structure Sheet where
  seed : Seed
  cell : Cell
  level : ℕ
  depth : ℕ
  bits : ℕ
  rebate : ℕ

def P (f:Sheet):ℕ:=3^(f.level+f.seed.lo.h+f.seed.lo.g)
def H (f:Sheet):ℕ:=2^(f.seed.d+f.level)
def B (f:Sheet):ℕ:=base f.seed
def I (f:Sheet):ℕ:=3^f.seed.lo.g*f.seed.lo.w
def V (z:Row) (f:Sheet):ℕ:=2^f.seed.J*slope z f.seed.b
def checked (z:Row) (f:Sheet):Bool:=
  valid z f.seed && decide (f.cell.m=3^f.depth ∧ f.cell.s=2^f.bits ∧
    f.cell.m*B f=3^19*f.rebate ∧
    P f*(3^19*f.cell.n+B f)=H f*(I f+V z f*f.cell.r) ∧
    P f*3^19*f.cell.s=H f*V z f*f.cell.m)
def line (f:Sheet) (e R:ℕ) (n:ℤ):Prop:=
  (f.cell.m:ℤ)*3^e*n+(3^e-2^e)*(f.rebate:ℤ)=
  2^e*((f.cell.m:ℤ)*f.cell.n+(f.cell.s:ℤ)*((R:ℤ)-f.cell.r))
def fits (z:Row) (f:Sheet) (e g:ℕ):Prop:=
  2^g*D*f.cell.s*2^e<W*S z*f.cell.m*3^e

theorem license {z f e R n} (ok:checked z f=true) (ln:line f e R n):
    licensed z f.seed (f.level+e) R n :=by
  obtain ⟨_,modulus,_,reb,at0,rate⟩:=show _ from (by simpa only [checked,Bool.and_eq_true,decide_eq_true_eq] using ok)
  have zero:(P f:ℤ)*(3^19*(f.cell.n:ℤ)+B f)=(H f:ℤ)*(I f+(V z f:ℤ)*f.cell.r):=by exact_mod_cast at0
  have inc:(P f:ℤ)*3^19*f.cell.s=(H f:ℤ)*V z f*f.cell.m:=by exact_mod_cast rate
  have re:(f.cell.m:ℤ)*B f=3^19*(f.rebate:ℤ):=by exact_mod_cast reb
  have positive:0<f.cell.m:=by rw [modulus];positivity
  have goal:(P f:ℤ)*3^e*(3^19*n+B f)=(H f:ℤ)*2^e*((I f:ℤ)+(V z f:ℤ)*R):=by
    apply mul_left_cancel₀ (by positivity:(f.cell.m:ℤ)≠0)
    unfold line at ln
    linear_combination (P f:ℤ)*3^19*ln + (P f:ℤ)*(3^e-2^e)*re +
      2^e*(f.cell.m:ℤ)*zero + 2^e*((R:ℤ)-f.cell.r)*inc
  unfold licensed rhs
  dsimp [P,B,H,I,V] at goal
  push_cast at goal ⊢
  convert goal using 1 <;> ring

theorem price {z f e g} (ok:checked z f=true) (fit:fits z f e g):
    WalletPortPumpPrice.priced z f.seed (f.level+e) g :=by
  obtain ⟨_,m,_,_,_,rate⟩:=show _ from (by simpa only [checked,Bool.and_eq_true,decide_eq_true_eq] using ok)
  let Q:=P f*3^19
  have qp:0<Q:=by dsimp [Q,P];positivity
  have win: (2^g*D*f.cell.s*2^e)*Q<(W*S z*f.cell.m*3^e)*Q:=Nat.mul_lt_mul_of_pos_right fit qp
  unfold WalletPortPumpPrice.priced
  apply Nat.lt_of_mul_lt_mul_left (a:=f.cell.m)
  calc
    _=2^g*D*2^e*(H f*V z f*f.cell.m):=by dsimp [H,V];ring
    _=(2^g*D*f.cell.s*2^e)*Q:=by rw [←rate];dsimp [Q];ring
    _<(W*S z*f.cell.m*3^e)*Q:=win
    _=_:=by dsimp [Q,P,WalletPortPumpWords.A];ring

theorem cofinal {z f} (ok:checked z f=true) (e:ℕ):∃R₀ n₀:ℕ,∀t:ℕ,
    line f e (R₀+3^(f.depth+e)*t) (n₀+2^(f.bits+e)*t) :=by
  obtain ⟨_,M,S,_,_,_⟩:=show _ from (by simpa only [checked,Bool.and_eq_true,decide_eq_true_eq] using ok)
  let A:=3^(f.depth+e)
  let B:=2^(f.bits+e)
  have ca:A.Coprime B:=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨n,R,work⟩:=WalletPumpedWords.progressions A B
    ((3^e-2^e)*f.rebate+2^e*f.cell.s*f.cell.r) (2^e*f.cell.m*f.cell.n) (by dsimp [A];positivity) (by dsimp [B];positivity) ca
  refine ⟨R,n,fun t=>?_⟩
  have hh:=congrArg (fun v:ℕ=>(v:ℤ)) (work t)
  unfold line
  dsimp [A,B] at hh
  rw [M,S] at hh ⊢
  push_cast [Nat.cast_sub (Nat.pow_le_pow_left (by decide:2≤3) e)] at hh ⊢
  linear_combination hh

#print axioms license
#print axioms price
#print axioms cofinal
end CollatzConjecture.WalletPortPumpSeries

namespace CollatzConjecture.WalletPortPumpAddresses
open WalletPortPumpSeries (Sheet checked line)
theorem difference {z f e R₁ R₂ n₁ n₂} (ok:checked z f=true)
    (h₁:line f e R₁ n₁) (h₂:line f e R₂ n₂):
    (3:ℤ)^(f.depth+e)*(n₂-n₁)=(2:ℤ)^(f.bits+e)*((R₂:ℤ)-R₁):=by
  obtain ⟨_,M,S,_,_,_⟩:=show _ from (by simpa only [checked,Bool.and_eq_true,decide_eq_true_eq] using ok)
  unfold line at h₁ h₂;rw [M,S] at h₁ h₂;push_cast at h₁ h₂
  linear_combination h₂-h₁

theorem advance {z f} {e R₁ R₂:ℕ} {n:ℤ} (ok:checked z f=true) (h:line f e R₁ n)
    {t:ℤ} (dif:(R₂:ℤ)-R₁=3^(f.depth+e)*t) : line f e R₂ (n+2^(f.bits+e)*t) :=by
  obtain ⟨_,M,S,_,_,_⟩:=show _ from (by simpa only [checked,Bool.and_eq_true,decide_eq_true_eq] using ok)
  unfold line at h ⊢;rw [M,S] at h ⊢;push_cast at h ⊢
  linear_combination h-2^(f.bits+e)*dif

theorem unique_class {z f} (ok:checked z f=true) (e:ℕ):
    ∃r<3^(f.depth+e),∀R:ℕ,(∃n:ℤ,line f e R n) ↔ R%3^(f.depth+e)=r :=by
  obtain ⟨R₀,n₀,h₀⟩:=WalletPortPumpSeries.cofinal ok e
  have h:line f e R₀ (n₀:ℤ):=by simpa using h₀ 0
  let A:=3^(f.depth+e)
  let B:=2^(f.bits+e)
  have cp:A.Coprime B:=((by decide:Nat.Coprime 3 2).pow_left _).pow_right _
  refine ⟨R₀%A,Nat.mod_lt _ (by dsimp [A];positivity),fun R=>?_⟩
  constructor
  · rintro ⟨n,hn⟩
    have d:(A:ℤ)∣(B:ℤ)*((R:ℤ)-R₀):=⟨n-n₀,by exact_mod_cast (difference ok h hn).symm⟩
    exact (Nat.modEq_iff_dvd.mpr (cp.isCoprime.dvd_of_dvd_mul_left d)).symm
  · intro eq
    have hmod:R₀≡R [MOD A]:=Nat.ModEq.symm eq
    obtain ⟨t,dif⟩:=Nat.modEq_iff_dvd.mp hmod
    exact ⟨_,advance ok h (R₂:=R) (t:=t) (by exact_mod_cast dif)⟩

/-- For any gain at which the slope pays, every natural member, including the
    least nonnegative representative, has an actual positive affordable donor. -/
theorem complete {z f} (ok:checked z f=true) (e g:ℕ) (fit:WalletPortPumpSeries.fits z f e g)
    (big:7≤g):∃r<3^(f.depth+e),∀R:ℕ,R%3^(f.depth+e)=r →
    ∃u:ℕ,2^g*WalletLadderWords.C u<WalletChartNaturalPrice.W*WalletCriticalSampleCheck.axis z R ∧
      shortcutStep^[20+(f.seed.d+(f.level+e)+f.seed.J)] (WalletLadderWords.C u)=
        shortcutStep^[WalletPumpedContacts.clock z] (WalletPumpedContacts.value f.seed.b (WalletCriticalSampleCheck.axis z R)) ∧
      shortcutStep^[20+(f.seed.d+(f.level+e)+f.seed.J)] (WalletLadderWords.up (WalletLadderWords.C u))=
        shortcutStep^[WalletPumpedContacts.clock z] (WalletPumpedContacts.value (!f.seed.b) (WalletCriticalSampleCheck.axis z R)) :=by
  obtain ⟨r,small,eq⟩:=unique_class ok e
  refine ⟨r,small,fun R hit=>?_⟩
  obtain ⟨n,hn⟩:=(eq R).mpr hit
  have v:WalletPortPumpWords.valid z f.seed=true:=by
    simp only [checked,Bool.and_eq_true] at ok
    exact ok.1
  obtain ⟨u,_,paid⟩:=WalletPortPumpPrice.all_members v (WalletPortPumpSeries.license ok hn)
    (WalletPortPumpSeries.price ok fit) big
  exact ⟨u,paid⟩

#print axioms unique_class
#print axioms complete
end CollatzConjecture.WalletPortPumpAddresses
