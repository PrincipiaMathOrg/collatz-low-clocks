import Collatz.Community.Ledger.WalletDenseTritConsensus

namespace CollatzConjecture.WalletAllParentPreimage
open WalletDenseTritUpper (C)
open private solve from Collatz.Community.Ledger.WalletDenseTritDynamics
local notation "T" => shortcutStep
def Q : ℕ := 2332092543642
def Y (a m O:ℕ) := 2^m*(2^a*(9*O-1)+1)
def Line (a m O n : ℕ) := Y a m O=3^m*Q+3^(m+25)*n
theorem contact {a m O n:ℕ} (positive:0<O) (line:Line a m O n) :
    T^[20+m+a] (9*C n-1)=9*O-1 :=by
  have src:=congrArg ((2:ℕ)^20*·) line
  change 2^20*Y a m O=2^20*(3^m*Q+3^(m+25)*n) at src
  have id:3^(m+15)*C n+11650842*3^m=2^(20+m)*(2^a*(9*O-1)+1) :=by
    rw [pow_add (2:ℕ) 20 m, Nat.mul_assoc]
    change _=2^20*Y a m O
    rw [src]
    unfold C Q
    rw [pow_add,pow_add];ring
  simpa using WalletDenseTritUpper.upper (k:=0) (V:=9*O) (by omega) (by simpa using id)

theorem gain (g a:ℕ) (large:6*g≤a) :
    2^g*9*2^(20+(2*a+256)+a)<3^((2*a+256)+15) :=by
  obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le large
  have ratio:2^g*8^a≤9^a :=by
    rw [hr,pow_add,pow_add (9:ℕ),pow_mul (8:ℕ) 6 g,pow_mul (9:ℕ) 6 g]
    calc
      _=(2*8^6)^g*8^r:=by rw [mul_pow];ring
      _≤(9^6)^g*9^r:=Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  have u:(2:ℕ)^(20+(2*a+256)+a)=2^276*8^a:=by
    rw [show 20+(2*a+256)+a=276+3*a by omega,pow_add,pow_mul];rfl
  have v:(3:ℕ)^((2*a+256)+15)=3^271*9^a:=by
    rw [show 2*a+256+15=271+2*a by omega,pow_add,pow_mul];rfl
  rw [u,v,show (2:ℕ)^g*9*(2^276*8^a)=(9*2^276)*(2^g*8^a) by ring]
  exact Nat.mul_lt_mul_of_lt_of_le (by decide +kernel) ratio (by positivity)

theorem cheap {g a m O n:ℕ} (positive:0<O) (large:6*g≤a) (grade:m=2*a+256)
    (line:Line a m O n) : 2^g*C n<O :=by
  have prev:9*O-1+1=9*O:=by omega
  have pos:0<(2:ℕ)^a:=by positivity
  have bound:2^a*(9*O-1)+1≤2^a*(9*O):=by
    calc
      _≤2^a*(9*O-1)+2^a:=by omega
      _=2^a*((9*O-1)+1):=by ring
      _=_:=by rw [prev]
  have eq:3^(m+15)*C n+11650842*3^m=2^20*Y a m O:=by
    unfold Line at line
    rw [line];unfold C Q;rw [pow_add,pow_add];ring
  have c:3^(m+15)*C n≤2^(20+m+a)*9*O:=by
    calc
      _≤2^20*Y a m O:=(Nat.le_add_right (3^(m+15)*C n) _).trans_eq eq
      _≤2^20*(2^m*(2^a*(9*O))):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
      _=_:=by rw [pow_add,pow_add];ring
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(m+15))
  calc
    _=2^g*(3^(m+15)*C n):=by ring
    _≤2^g*(2^(20+m+a)*9*O):=Nat.mul_le_mul_left _ c
    _=(2^g*9*2^(20+m+a))*O:=by ring
    _<3^(m+15)*O:=Nat.mul_lt_mul_of_pos_right (grade ▸ gain g a large) positive

theorem vary (a m A s t:ℕ) (positive:0<A) :
    Y a m (A+s*t)=Y a m A+2^(m+a)*9*s*t :=by
  unfold Y
  rw [show 9*(A+s*t)-1=9*A-1+9*s*t by rw [Nat.mul_add,Nat.mul_assoc 9 s t];omega,pow_add];ring

theorem select (A i j l g H:ℕ) (positive:0<A) (pl:0<l) (unit:l.Coprime 3) :
    ∃ a≥H, 6*g≤a ∧ ∃ m, m = 2*a+256 ∧ j+2 ≤ m ∧
      ∃ t n, Line a m (A+2^i*3^j*l*t) n :=by
  have ru : ¬3∣9*A-1 :=by omega
  obtain ⟨a,hA,dvd⟩:=WalletDenseTritPower.negative (k:=j+2) (b:=9*A-1) (t:=1)
    (H:=H+6*g+j+2) (by omega) ru (by decide)
  let m:=2*a+256
  have depth:j+2 ≤ m :=by dsimp [m];omega
  let p:=3^(j+2)
  let q:=3^(m+25-(j+2))
  let c:=2^(m+a+i)*l
  have ha:p∣Y a m A:=dvd_mul_of_dvd_right dvd _
  have hb:p∣3^m*Q:=dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 depth) _
  have cp:c.Coprime q:=(((by decide:Nat.Coprime 2 3).pow_left _).mul_left unit).pow_right _
  obtain ⟨t,ok⟩:=solve cp (by dsimp [c,q];positivity) ha hb
  have mod:p*q=3^(m+25):=by dsimp [p,q];rw [←pow_add];congr 1;omega
  have inc:p*c=2^(m+a)*9*(2^i*3^j*l):=by dsimp [p,c];rw [pow_add (3:ℕ),pow_add (2:ℕ) (m+a) i];ring
  rw [inc,mod] at ok
  let z:=3^m*Q
  let T0:=t+3^(m+25)*z
  have grow: Y a m (A+2^i*3^j*l*T0)=Y a m (A+2^i*3^j*l*t)+3^(m+25)*(2^(m+a)*9*(2^i*3^j*l)*z) :=by
    rw [vary a m A _ T0 positive,vary a m A _ t positive];dsimp [T0];ring
  have license:Y a m (A+2^i*3^j*l*T0)≡z [MOD 3^(m+25)] :=by
    rw [grow];apply (Nat.modEq_iff_exists_eq_add (Nat.le_add_right ..)).mpr _ |>.symm.trans
      (show Y a m (A+2^i*3^j*l*t)≡z [MOD 3^(m+25)] by rw [vary a m A _ t positive];exact ok)
    exact ⟨_,rfl⟩
  have size:z≤Y a m (A+2^i*3^j*l*T0):=by
    rw [grow]
    have :0<3^(m+25)*(2^(m+a)*9*(2^i*3^j*l)):=by positivity
    rw [←Nat.mul_assoc];exact (Nat.le_mul_of_pos_left _ this).trans (Nat.le_add_left ..)
  obtain ⟨n,hn⟩:=(Nat.modEq_iff_exists_eq_add size).mp license.symm
  exact ⟨a,by omega,by omega,m,rfl,depth,T0,n,hn⟩

#print axioms contact
#print axioms cheap
#print axioms select
end CollatzConjecture.WalletAllParentPreimage

namespace CollatzConjecture.WalletAllParentDensity
open WalletAllParentPreimage (Y Line select contact cheap)
open WalletDenseTritUpper (C)
open PairedWalk (Sparse)
local notation "T" => shortcutStep

def sourceStep (i j m l:ℕ) := 2^i*3^(j+(m+25))*l
def donorStep (i j m a l:ℕ) := 2^(m+a+i)*3^(j+2)*l

theorem extend {O n a m:ℕ} (positive:0<O) (line:Line a m O n) (i j l t:ℕ) :
    Line a m (O+sourceStep i j m l*t) (n+donorStep i j m a l*t) :=by
  unfold Line at *
  rw [WalletAllParentPreimage.vary a m O _ t positive,line]
  unfold sourceStep donorStep
  rw [pow_add (3:ℕ) j (m+25), pow_add (3:ℕ) j 2, pow_add (2:ℕ) (m+a) i];ring

def Joined (O n delay:ℕ) :=∃ k,T^[k] O=T^[k+delay] (C n) ∧
    T^[k] (9*O-1)=T^[k+delay] (9*C n-1)

theorem almost {O n a m:ℕ} (positive:0<O) (line:Line a m O n)
    (i j l:ℕ) (odd:Odd l) :
    Sparse (fun t=>¬Joined (O+sourceStep i j m l*t) (n+donorStep i j m a l*t) (20+m+a)) :=by
  let z:=20+m+a
  apply WalletZerothLowerDensity.fixed_delay O (C n) i (i+z) (j+(m+25)) (j+12) l odd
  intro t missed k lower
  let X:=O+sourceStep i j m l*t
  let N:=n+donorStep i j m a l*t
  have pX:0<X:=positive.trans_le (Nat.le_add_right ..)
  have upper:=contact pX (extend positive line i j l t)
  have lx:O+2^i*(3^(j+(m+25))*l)*t=X:=by dsimp [X,sourceStep];ring
  have ln:C n+2^(i+z)*(3^(j+12)*l)*t=C N:=by
    unfold C;dsimp [N,donorStep,z]
    rw [show i+(20+m+a)=20+(m+a+i) by omega,pow_add (2:ℕ) 20 _,show j+12=10+(j+2) by omega,pow_add (3:ℕ) 10 _];ring
  rw [lx,ln] at lower
  apply missed
  refine ⟨k+i,?_,?_⟩
  · simpa only [z,Nat.add_assoc] using lower
  · rw [Function.iterate_add_apply _ (k+i) (20+m+a)];exact congrArg (T^[k+i]) upper.symm

theorem profile (A i j l g H:ℕ) (positive:0<A) (pl:0<l) (unit:l.Coprime 3) (odd:Odd l) :
    ∃ a≥H, ∃ m t0 n, m=2*a+256 ∧
      (∀ t, 2^g*C (n+donorStep i j m a l*t)<A+2^i*3^j*l*(t0+3^(m+25)*t) ∧
        T^[20+m+a] (9*C (n+donorStep i j m a l*t)-1)=9*(A+2^i*3^j*l*(t0+3^(m+25)*t))-1) ∧
      Sparse (fun t=>¬Joined (A+2^i*3^j*l*(t0+3^(m+25)*t)) (n+donorStep i j m a l*t) (20+m+a)) :=by
  obtain ⟨a,large,gain,m,grade,_,t0,n,line⟩:=select A i j l g H positive pl unit
  let O:=A+2^i*3^j*l*t0
  have pos:0<O:=positive.trans_le (Nat.le_add_right ..)
  have val (t:ℕ) : A+2^i*3^j*l*(t0+3^(m+25)*t)=O+sourceStep i j m l*t:=by
    unfold sourceStep;dsimp [O];rw [pow_add (3:ℕ) j _];ring
  refine ⟨a,large,m,t0,n,grade,?_,?_⟩
  · intro t;rw [val]
    have p:=pos.trans_le (Nat.le_add_right O (sourceStep i j m l*t))
    have next:=extend pos line i j l t
    exact ⟨cheap p gain grade next,contact p next⟩
  · simpa only [val] using almost pos line i j l odd
#print axioms profile
end CollatzConjecture.WalletAllParentDensity

namespace CollatzConjecture.WalletAllParentProfiles
open WalletAllParentDensity (Joined profile)
open WalletDenseTritUpper (C)
open PairedWalk (Sparse)
local notation "T" => shortcutStep
theorem factor (s:ℕ) (pos:0<s) :∃ i j l, s=2^i*3^j*l ∧ 0<l ∧ l.Coprime 3 ∧ Odd l :=by
  obtain ⟨i,o,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd pos.ne'
  have po:0<o:=by rcases odd with ⟨y,hy⟩;omega
  obtain ⟨j,l,nd,form⟩:=Nat.exists_eq_pow_mul_and_not_dvd po.ne' 3 (by decide)
  have pl:0<l:=by
    by_contra! z
    have zero:l=0:=by omega
    rw [zero,Nat.mul_zero] at form
    omega
  have ol:Odd l:=by
    by_contra! h
    have even:Even l:=h
    have evenO:Even o:=form ▸ even.mul_left _
    exact (Nat.not_even_iff_odd.mpr odd) evenO
  exact ⟨i,j,l,by rw [eq,form];ring,pl,((by decide:Nat.Prime 3).coprime_iff_not_dvd.mpr nd).symm,ol⟩

theorem all (A s g H:ℕ) (pos:0<A) (spos:0<s) :
    ∃ a≥H, ∃ m t0 n d, m=2*a+256 ∧
      (∀ t, 2^g*C (n+d*t)<A+s*(t0+3^(m+25)*t) ∧
        T^[20+m+a] (9*C (n+d*t)-1)=9*(A+s*(t0+3^(m+25)*t))-1) ∧
      Sparse (fun t=>¬Joined (A+s*(t0+3^(m+25)*t)) (n+d*t) (20+m+a)) :=by
  obtain ⟨i,j,l,rfl,pl,unit,odd⟩:=factor s spos
  obtain ⟨a,h,m,t,n,grade,whole,sparse⟩:=profile A i j l g H pos pl unit odd
  exact ⟨a,h,m,t,n,_,grade,whole,sparse⟩

def Won (g O:ℕ) := ∃ n delay, 2^g*C n<O ∧ Joined O n delay

theorem most (A s g:ℕ) (pos:0<A) (spos:0<s) :
    ∃ b d, 0<d ∧ Sparse (fun t=>¬Won g (A+s*(b+d*t))) :=by
  obtain ⟨a,_,m,b,n,e,_,all,sparse⟩:=all A s g 0 pos spos
  refine ⟨b,3^(m+25),by positivity,sparse.subset ?_⟩
  intro t failed pair;exact failed ⟨_,_,(all t).1,pair⟩
#print axioms all
#print axioms most
end CollatzConjecture.WalletAllParentProfiles
