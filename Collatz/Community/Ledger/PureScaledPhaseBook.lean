import Collatz.Community.Ledger.PureOddPhaseBook
import Collatz.Community.Ledger.ScaledLapTransfer
import Collatz.Community.Ledger.ScaledLapPhase

namespace CollatzConjecture.PureScaledPhaseBook
open Function TriplingNineStackedThree
open PureOddPhaseBook (Guard payPort rate)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private guard_add priceTransfer shortcut_mul_first from Collatz.Community.Ledger.PureOddPhaseBook
open private mulSub from Collatz.Community.Ledger.PureVariableOddContacts
open private pureRow from Collatz.Community.Ledger.PureVariableOddPayment

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

structure Seed where
  r : ℕ
  k : ℕ
  o : ℕ
  u : ℕ
  e : ℕ
  d : ℕ
  s : ℕ
  v : ℕ
  L : ℕ
  J : ℕ
  crossed : Bool
  pl : ℕ
  pu : ℕ
  sl : ℕ
  su : ℕ
  bl : ℕ
  bu : ℕ
  gl : ℕ
  gu : ℕ
  zl : ℕ
  zu : ℕ
  rl : ℕ
  ru : ℕ
  ml : ℕ
  mu : ℕ
  rb : ℕ
  rc : ℕ
  n₀ : ℕ
  x₀ : ℕ
  w₀ : ℕ

abbrev H (w : Seed) := w.u*3^(w.e-w.v)
abbrev Q (w : Seed) := w.u*2^(w.d-w.s)
abbrev c₀ (w : Seed) := 1+9*w.n₀
abbrev cStep (w : Seed) := 9*2^w.rc
abbrev xStep (w : Seed) := 2^w.rb*3^w.v
abbrev wStep (w : Seed) := Q w*2^w.rb
abbrev mStep (w : Seed) (g : ℕ) := g*2^(w.d-w.s)*2^w.rb

private theorem port_add (f : Bool) (c d q : ℕ) (cp : 0<c) :
    payPort f (c+d*q)=payPort f c+rate f*d*q := by
  cases f
  · simp [payPort,rate]
  · simp only [payPort,rate,ite_true]
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega

def Prefix (w : Seed) (f : Bool) (p g shift : ℕ) : Prop :=
  let c := payPort f (c₀ w)
  let slope := rate f*cStep w
  2^p*(slope/2^p)=slope ∧
  2^w.s*(w.u*(shortcutStep^[p] c)+shift)=g*(H w*c₀ w+w.L) ∧
  2^w.s*(w.u*(shortcutSlope p c*(slope/2^p)))=g*H w*cStep w

instance (w : Seed) (f : Bool) (p g shift : ℕ) : Decidable (Prefix w f p g shift) := by
  unfold Prefix
  infer_instance

def Side (w : Seed) (f : Bool) (p s j g shift res mid b bs : ℕ) : Prop :=
  Prefix w f p g shift ∧ ScaledLapTransfer.Lap w.k w.o w.u shift res ∧
  w.u*mid+shift=g*w.w₀ ∧
  Original54HeightOneBook.pair s j mid b (mStep w g) bs

instance (w : Seed) (f : Bool) (p s j g shift res mid b bs : ℕ) :
    Decidable (Side w f p s j g shift res mid b bs) := by
  unfold Side
  infer_instance

def Good (w : Seed) : Prop :=
  0<w.u ∧ 0<w.o ∧ w.s≤w.d ∧ w.v≤w.e ∧ 4≤w.e ∧ 16≤w.rc ∧ w.rb≤812 ∧ w.rc≤w.s+w.k*16 ∧
  w.n₀<2^w.rc ∧ 2^w.rc∣H w*c₀ w+w.L ∧
  Nat.Coprime (2^w.rc) (9*H w) ∧ Nat.Coprime (wStep w) (3^w.v) ∧
  2^w.rb∣w.x₀ ∧ 12<w.x₀ ∧ w.x₀≤2^812 ∧
  Q w*w.x₀=w.J+3^w.v*w.w₀ ∧
  12*Q w*2^(w.s+w.k*10)<w.J*2^(w.s+w.k*10)+w.L*3^(w.v+w.o*10) ∧
  2≤Q w ∧ (H w+w.L)*3^w.v≤2^812 ∧ w.J≤2^812 ∧
  2^w.d≤3^w.e ∧ 2^w.k≤3^w.o ∧ 3^w.o≤2^66 ∧
  2*(2^w.k)^16≤(3^w.o)^16 ∧ Guard (c₀ w) ∧
  Nat.Coprime w.u 3 ∧ (2:ℕ)^w.k ≡ 3^w.o [MOD w.u] ∧
  w.u∣w.J*2^w.s+w.L*3^w.v ∧
  (w.u*Nat.powMod 2 (812+w.d) 9)%9 = (w.J*2^w.s)%9 ∧
  (w.u*Nat.powMod 2 (812+w.d+66*w.r) 729)%729 = (w.J*2^w.s)%729 ∧
  Side w w.crossed w.pl w.sl w.bl w.gl w.zl w.rl w.ml (w.x₀-12) (xStep w) ∧
  Side w (!w.crossed) w.pu w.su w.bu w.gu w.zu w.ru w.mu (9*(w.x₀-12)-1) (9*xStep w)

instance (w : Seed) : Decidable (Good w) := by unfold Good; infer_instance

private theorem prefixEval {w : Seed} {f : Bool} {p g shift c : ℕ}
    (hp : Prefix w f p g shift) (form : ∃ q, c=c₀ w+cStep w*q) :
    2^w.s*(w.u*(shortcutStep^[p] (payPort f c))+shift)=g*(H w*c+w.L) := by
  obtain ⟨q,rfl⟩ := form
  obtain ⟨a,b,d⟩ := hp
  rw [port_add f _ _ _ (by unfold c₀;omega),
    show rate f*cStep w*q=2^p*((rate f*cStep w/2^p)*q) by
      calc
        _ = (2^p*(rate f*cStep w/2^p))*q := congrArg (fun x : ℕ => x*q) a.symm
        _ = _ := Nat.mul_assoc ..,
    shortcutIterate_add_pow]
  calc
    _ = 2^w.s*(w.u*(shortcutStep^[p] (payPort f (c₀ w)))+shift) +
        (2^w.s*(w.u*(shortcutSlope p (payPort f (c₀ w))*(rate f*cStep w/2^p))))*q := by ring
    _ = _ := by rw [b,d];ring

private theorem contact {w : Seed} {p k j g c z h q target stride shift res mid : ℕ}
    (flip : Bool) (hp : Side w flip p k j g shift res mid target stride)
    (up : 0<w.u)
    (cForm : ∃ n, c=c₀ w+cStep w*n) (ce : H w*c+w.L=2^(w.s+w.k*h)*z)
    (we : 3^(w.o*h)*z=w.w₀+wStep w*q) :
    shortcutStep^[p+w.k*h+k] (payPort flip c)=shortcutStep^[j] (target+stride*q) := by
  obtain ⟨pref,lap,me,pair⟩ := hp
  have pp := prefixEval pref cForm
  rw [ce] at pp
  have p1 := shortcut_mul_first pp
  rw [pow_mul] at p1
  have lp := ScaledLapTransfer.repeatLap lap h _ _ p1
  rw [←pow_mul,show 3^(w.o*h)*(g*z)=g*(3^(w.o*h)*z) by ring,we] at lp
  have scale : w.u*(mid+mStep w g*q)+shift=g*(w.w₀+wStep w*q) := by
    calc
      _ = (w.u*mid+shift)+g*wStep w*q := by unfold mStep wStep Q; ring
      _ = _ := by rw [me];ring
  have eq := Nat.eq_of_mul_eq_mul_left up (Nat.add_right_cancel (lp.trans scale.symm))
  rw [show p+w.k*h+k=k+(w.k*h+p) by omega,Function.iterate_add_apply,
    Function.iterate_add_apply,eq]
  exact lift pair q

private theorem witness (a d x v J : ℕ) (cop : d.Coprime a) (dp : 0<d)
    (hx : J≤x) (e : x*a=J*a+v*d) :
    ∃ z, x=J+d*z ∧ v=a*z := by
  have eq : a*(x-J)=d*v := by
    rw [Nat.mul_sub_left_distrib, mul_comm a x, mul_comm a J,mul_comm d v]
    omega
  have hm : a*(x-J) ≡ a*0 [MOD d] := by
    rw [eq,mul_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime cop hm)
  rw [hz,mul_left_comm a d] at eq
  exact ⟨z,by omega,(Nat.eq_of_mul_eq_mul_left dp eq).symm⟩



private theorem splitBuyer {d x w x₀ w₀ Q J R : ℕ} (dp : 0<d) (qp : 0<Q) (cop : Nat.Coprime (Q*R) d)
    (xl : x₀≤x) (a : R∣x) (b : R∣x₀)
    (hm : Q*x=J+d*w) (h0 : Q*x₀=J+d*w₀) :
    ∃ q, x=x₀+R*d*q ∧ w=w₀+(Q*R)*q := by
  have xl' := Nat.mul_le_mul_left Q xl
  have hle : d*w₀≤d*w := by omega
  have wl : w₀≤w := Nat.le_of_mul_le_mul_left hle dp
  have diff : Q*(x-x₀)=d*(w-w₀) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    omega
  have mod : d*(w-w₀) ≡ d*0 [MOD (Q*R)] := by
    rw [←diff,mul_zero]
    apply Nat.modEq_zero_iff_dvd.mpr
    obtain ⟨q,hq⟩ := Nat.dvd_sub a b
    rw [hq]
    exact ⟨q, by ring⟩
  obtain ⟨q,qe⟩ := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime cop mod)
  rw [qe,show d*((Q*R)*q)=Q*(R*d*q) by ring] at diff
  have dx := Nat.eq_of_mul_eq_mul_left qp diff
  exact ⟨q,by omega,by omega⟩



private theorem addr (H L n n₀ R : ℕ) (cop : Nat.Coprime R (9*H))
    (hn₀ : n₀<R) (d : R∣H*(1+9*n)+L) (b : R∣H*(1+9*n₀)+L) :
    ∃ q, 1+9*n=(1+9*n₀)+9*R*q := by
  have hs := (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  have hh : (9*H)*n+(H+L) ≡ (9*H)*n₀+(H+L) [MOD R] := by
    convert hs using 1 <;> ring
  have he : (9*H)*n ≡ (9*H)*n₀ [MOD R] := by
    first
    | exact Nat.ModEq.add_right_cancel' _ hh
    | exact Nat.ModEq.add_right_cancel hh
    | exact Nat.ModEq.add_right_cancel' hh
  have nn₁ : n%R=n₀%R := Nat.ModEq.cancel_left_of_coprime cop he
  have nn : n%R=n₀ := nn₁.trans (Nat.mod_eq_of_lt hn₀)
  have dec := Nat.mod_add_div n R
  rw [nn] at dec
  refine ⟨n/R,?_⟩
  calc
    1+9*n = 1+9*(n₀+R*(n/R)) := by rw [dec]
    _ = _ := by ring



def raw (w : Seed) (h t n : ℕ) : Prop :=
  let X := (2:ℕ)^(812+66*t)
  Q w*X*2^(w.s+w.k*h)=w.J*2^(w.s+w.k*h)+(H w*(1+9*n)+w.L)*3^(w.v+w.o*h)

def Receipt (w : Seed) (h t : ℕ) : Prop :=
  let B := (2:ℕ)^(812+66*t)-12
  ∃ C, 0<C ∧ 3^(w.e+w.o*h)*C<2^(w.d+w.k*h)*B ∧
    ∀ {P : ℕ → Prop}, (∀ n,P n ↔ P (shortcutStep n)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1)))

private theorem fromRaw (w : Seed) (h t n : ℕ)
    (ok : Good w) (largeH : 16≤h) (e : raw w h t n) : Receipt w h t := by
  obtain ⟨up,op,sd,ve,_,rcl,rbu,rcbase,nb,ad0,cp1,cp2,xb,xl,xu,xval,Jbig,
    qp,Lcap,Jcap,ratebd,rateLap,_,_,guard,_,_,_,_,_,certL,certU⟩ := ok
  let X := (2:ℕ)^(812+66*t)
  let C := 1+9*n
  let Y := (2:ℕ)^(w.s+w.k*h)
  let D := (3:ℕ)^(w.v+w.o*h)
  change Q w*X*Y=w.J*Y+(H w*C+w.L)*D at e
  have hpow : (2:ℕ)^812≤X := Nat.pow_le_pow_right (by decide) (by omega)
  have large : w.x₀≤X := xu.trans hpow
  have mult : 2^w.rb∣X := pow_dvd_pow 2 (by omega)
  have hx : w.J≤Q w*X := (Jcap.trans hpow).trans (by
    have pp : 1≤Q w := by omega
    simpa using Nat.mul_le_mul_right X pp)
  have cp : Nat.Coprime D Y :=
    (((by decide : Nat.Coprime 3 2).pow_left (w.v+w.o*h)).pow_right (w.s+w.k*h))
  obtain ⟨z,xz,cz⟩ := witness Y D (Q w*X) (H w*C+w.L) w.J cp
    (by unfold D;positivity) hx e
  have rcReady := rcbase.trans (Nat.add_le_add_left (Nat.mul_le_mul_left w.k largeH) w.s)
  have ca := addr (H w) w.L n w.n₀ (2^w.rc) cp1 nb
    (by rw [cz]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 rcReady) _) ad0
  have hxw : Q w*X=w.J+3^w.v*(3^(w.o*h)*z) := by
    rw [xz]
    unfold D
    rw [pow_add,mul_assoc]
  obtain ⟨q,xq,zq⟩ := splitBuyer (by positivity : 0<(3:ℕ)^w.v) (by omega : 0<Q w) cp2 large mult xb hxw xval
  have l := contact w.crossed certL up ca cz zq
  have u := contact (!w.crossed) certU up ca cz zq
  have bq : X-12=(w.x₀-12)+xStep w*q := by
    have shift (x y a : ℕ) (ha : a≤x) : x+y-a=x-a+y := by omega
    rw [xq,shift _ _ _ xl.le]
  have buq : 9*(X-12)-1=(9*(w.x₀-12)-1)+(9*xStep w)*q := by
    rw [bq]
    exact mulSub _ _ _ _ (Nat.mul_pos (by decide) (by omega))
  rw [←bq] at l
  rw [←buq] at u
  have dy : Q w*Y=w.u*2^(w.d+w.k*h) := by
    unfold Q Y
    rw [mul_assoc,←pow_add,show w.d-w.s+(w.s+w.k*h)=w.d+w.k*h by omega]
  have tri : H w*D=w.u*3^(w.e+w.o*h) := by
    unfold H D
    rw [mul_assoc,←pow_add,show w.e-w.v+(w.v+w.o*h)=w.e+w.o*h by omega]
  have cut : (Q w*Y)*(X-12)=(Q w*Y)*X-(12*Q w)*Y := by
    rw [Nat.mul_sub_left_distrib,show Q w*Y*12=(12*Q w)*Y by ring]
  have bal : (Q w*Y)*X=w.J*Y+(H w*D)*C+w.L*D := by
    calc
      _ = Q w*X*Y := by ring
      _ = _ := e.trans (by ring)
  have cap : (12*Q w)*Y<w.J*Y+w.L*D := by
    let a:=h-10
    have ha : h=10+a := by unfold a;omega
    have yf : Y=2^(w.s+w.k*10)*2^(w.k*a) := by
      unfold Y
      conv_lhs => rw [ha,Nat.mul_add,←Nat.add_assoc,pow_add 2 (w.s+w.k*10) (w.k*a)]
    have df : D=3^(w.v+w.o*10)*3^(w.o*a) := by
      unfold D
      conv_lhs => rw [ha,Nat.mul_add,←Nat.add_assoc,pow_add 3 (w.v+w.o*10) (w.o*a)]
    have le : 2^(w.k*a)≤3^(w.o*a) := by
      rw [pow_mul,pow_mul]
      exact Nat.pow_le_pow_left rateLap a
    rw [yf,df]
    calc
      _ = (12*Q w*2^(w.s+w.k*10))*2^(w.k*a) := by ring
      _ < (w.J*2^(w.s+w.k*10)+w.L*3^(w.v+w.o*10))*2^(w.k*a) :=
        Nat.mul_lt_mul_of_pos_right Jbig (by positivity)
      _ = w.J*(2^(w.s+w.k*10)*2^(w.k*a))+(w.L*3^(w.v+w.o*10))*2^(w.k*a) := by ring
      _ ≤ w.J*(2^(w.s+w.k*10)*2^(w.k*a))+(w.L*3^(w.v+w.o*10))*3^(w.o*a) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
      _ = _ := by ring
  have sm : (H w*D)*C<(Q w*Y)*(X-12) := by rw [cut];omega
  rw [tri,dy,show w.u*3^(w.e+w.o*h)*C=w.u*(3^(w.e+w.o*h)*C) by ring,
    show w.u*2^(w.d+w.k*h)*(X-12)=w.u*(2^(w.d+w.k*h)*(X-12)) by ring] at sm
  have rs := Nat.lt_of_mul_lt_mul_left sm
  have st : 2^(w.d+w.k*h)≤3^(w.e+w.o*h) := by
    rw [pow_add 2 w.d (w.k*h),pow_add 3 w.e (w.o*h),pow_mul,pow_mul]
    exact Nat.mul_le_mul ratebd (Nat.pow_le_pow_left rateLap h)
  have less : C<X-12 := Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right C st).trans_lt rs)
  have cp0 : 0<C := by unfold C;omega
  have cg : Guard C := by
    obtain ⟨i,hi⟩ := ca
    obtain ⟨m,hm⟩ := (pow_dvd_pow 2 rcl : 65536∣2^w.rc)
    change Guard (1+9*n)
    rw [hi]
    rw [hm,show 9*((2:ℕ)^16*m)*i=589824*(m*i) by ring]
    exact guard_add guard _
  refine ⟨C,cp0,rs,?_⟩
  intro P inv
  exact priceTransfer inv (pureRow t) cg cp0 less l u

private def cell : Fin 81 → Seed := ![⟨0, 1, 1, 1, 18, 28, 14, 12, 1181, 208177, true, 10, 8, 23, 24, 5, 4, 16, 64, 1, 1, 1, 1, 18459631, 73838527, 6, 16, 36938, 37422976, 1153727⟩,
⟨1, 1, 1, 1, 18, 28, 16, 12, 1181, 51637, true, 10, 8, 23, 24, 5, 4, 64, 256, 1, 1, 1, 1, 24673983, 98695935, 6, 16, 36938, 50021248, 385531⟩,
⟨2, 1, 1, 1, 18, 28, 13, 12, 1181, 402467, true, 10, 8, 23, 20, 5, 0, 8, 32, 1, 1, 1, 1, 25482599, 101930399, 6, 16, 36938, 51660544, 3185325⟩,
⟨3, 1, 1, 1, 18, 28, 10, 12, 1181, 3543025, true, 10, 8, 23, 24, 5, 4, 1, 4, 1, 1, 1, 1, 24038398, 96153595, 6, 16, 36938, 48732736, 24038399⟩,
⟨4, 1, 1, 1, 18, 28, 17, 12, 1181, 24995, true, 10, 8, 23, 20, 5, 0, 128, 512, 1, 1, 1, 1, 25335423, 101341695, 6, 16, 36938, 51362176, 197933⟩,
⟨5, 1, 1, 1, 18, 28, 16, 12, 1181, 50089, true, 10, 8, 23, 20, 5, 0, 64, 256, 1, 1, 1, 1, 24195519, 96782079, 6, 16, 36938, 49051264, 378055⟩,
⟨6, 1, 1, 1, 18, 28, 11, 12, 1181, 1715771, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 21884457, 87537831, 6, 16, 36938, 44366080, 10942229⟩,
⟨7, 1, 1, 1, 21, 33, 15, 15, 1181, 3292969, false, 8, 10, 30, 31, 5, 8, 128, 32, 1, 1, 1, 1, 9376309887, 2344077471, 8, 16, 36938, 4009598464, 73252421⟩,
⟨8, 1, 1, 1, 18, 28, 15, 12, 1181, 103931, true, 10, 8, 23, 24, 5, 4, 32, 128, 1, 1, 1, 1, 30042783, 120171135, 6, 16, 36938, 60905344, 938837⟩,
⟨9, 1, 1, 1, 18, 28, 19, 9, 32015, 6503, true, 14, 12, 19, 20, 5, 4, 32, 128, 1, 1, 1, 1, 1993311, 7973247, 6, 16, 63178, 2394688, 62291⟩,
⟨10, 1, 1, 1, 21, 33, 17, 15, 1181, 835345, false, 8, 10, 30, 27, 5, 4, 512, 128, 1, 1, 1, 1, 3026786815, 756696703, 6, 16, 36938, 1294347136, 5911693⟩,
⟨11, 3, 2, 1, 21, 33, 12, 13, 16165, 15365831, false, 10, 11, 29, 70, 6, 48, 4, 2, 5, 7, 3, 1, 3700495240494283853063, 1850247620247141926527, 48, 16, 33706, 703309139407940878336, 925123810123570963267⟩,
⟨12, 1, 1, 1, 18, 28, 11, 12, 1181, 1688123, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 18105897, 72423591, 6, 16, 36938, 36705856, 9052949⟩,
⟨13, 1, 1, 1, 18, 28, 14, 12, 1181, 207169, true, 10, 8, 23, 24, 5, 4, 16, 64, 1, 1, 1, 1, 32037615, 128150463, 6, 16, 36938, 64949440, 2002351⟩,
⟨14, 1, 1, 1, 18, 28, 16, 12, 1181, 50251, true, 10, 8, 23, 20, 5, 0, 64, 256, 1, 1, 1, 1, 23855423, 95421695, 6, 16, 36938, 48361792, 372741⟩,
⟨15, 1, 1, 1, 18, 28, 15, 12, 1181, 104507, true, 10, 8, 23, 24, 5, 4, 32, 128, 1, 1, 1, 1, 31302303, 125209215, 6, 16, 36938, 63458752, 978197⟩,
⟨16, 1, 1, 1, 21, 33, 18, 15, 1181, 407723, false, 8, 10, 30, 31, 5, 8, 1024, 256, 1, 1, 1, 1, 15442705407, 3860676351, 8, 16, 36938, 6603775744, 15080767⟩,
⟨17, 1, 1, 1, 18, 28, 12, 12, 1181, 852265, true, 10, 8, 23, 24, 5, 4, 4, 16, 1, 1, 1, 1, 29932827, 119731311, 6, 16, 36938, 60682432, 7483207⟩,
⟨18, 1, 1, 1, 18, 28, 19, 12, 1181, 6341, true, 10, 8, 23, 24, 5, 4, 512, 2048, 1, 1, 1, 1, 27514367, 110057471, 6, 16, 36938, 55779520, 53739⟩,
⟨19, 1, 1, 1, 18, 28, 21, 8, 104237, 1601, true, 17, 14, 16, 18, 5, 4, 48, 128, 1, 1, 1, 1, 680399, 1814399, 6, 17, 54986, 726592, 14175⟩,
⟨20, 1, 1, 1, 18, 28, 13, 12, 1181, 405059, true, 10, 8, 23, 20, 5, 0, 8, 32, 1, 1, 1, 1, 24802407, 99209631, 6, 16, 36938, 50281600, 3100301⟩,
⟨21, 1, 1, 1, 18, 28, 19, 12, 1181, 6287, true, 10, 8, 23, 28, 5, 8, 512, 2048, 1, 1, 1, 1, 67568127, 270272511, 8, 16, 36938, 136979968, 131969⟩,
⟨22, 1, 1, 1, 18, 28, 14, 12, 1181, 158245, true, 10, 8, 24, 68, 6, 48, 16, 64, 1, 1, 1, 1, 94087103716493666479, 376348414865974665919, 48, 16, 36938, 190741517967976038400, 5880443982280854155⟩,
⟨23, 9, 6, 217, 21, 33, 26, 4, 86238577303, 306575, false, 24, 23, 14, 31, 5, 21, 4, 24, 1607, 745, 481, 367, 1855849989, 11135099975, 21, 24, 10816586, 293601280, 100679862305⟩,
⟨24, 1, 1, 1, 18, 28, 15, 12, 1181, 104831, true, 10, 8, 23, 24, 5, 4, 32, 128, 1, 1, 1, 1, 30962207, 123848831, 6, 16, 36938, 62769280, 967569⟩,
⟨25, 1, 1, 1, 18, 28, 11, 12, 1181, 1664507, true, 10, 8, 23, 28, 5, 8, 2, 8, 1, 1, 1, 1, 83035817, 332143271, 8, 16, 36938, 168337408, 41517909⟩,
⟨26, 1, 1, 1, 18, 28, 11, 12, 1181, 1722107, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 19604649, 78418599, 6, 16, 36938, 39744256, 9802325⟩,
⟨27, 1, 1, 1, 18, 28, 11, 12, 1181, 1671491, true, 10, 8, 24, 24, 6, 4, 2, 8, 1, 1, 1, 1, 24090393, 96361575, 6, 16, 36938, 48838144, 12045197⟩,
⟨28, 1, 1, 1, 18, 28, 12, 12, 1181, 811369, true, 10, 8, 23, 20, 5, 0, 4, 16, 1, 1, 1, 1, 33434651, 133738607, 6, 16, 36938, 67781632, 8358663⟩,
⟨29, 1, 1, 1, 18, 28, 16, 12, 1181, 51979, true, 10, 8, 23, 24, 5, 4, 64, 256, 1, 1, 1, 1, 31412543, 125650175, 6, 16, 36938, 63682240, 490821⟩,
⟨30, 1, 1, 1, 18, 28, 12, 12, 1181, 843049, true, 10, 8, 23, 24, 5, 4, 4, 16, 1, 1, 1, 1, 27413787, 109655151, 6, 16, 36938, 55575616, 6853447⟩,
⟨31, 1, 1, 1, 18, 28, 18, 12, 1181, 12619, true, 10, 8, 23, 28, 5, 8, 256, 1024, 1, 1, 1, 1, 108201215, 432804863, 8, 16, 36938, 219354880, 422661⟩,
⟨32, 1, 1, 1, 18, 28, 19, 12, 1181, 6413, true, 10, 8, 23, 24, 5, 4, 512, 2048, 1, 1, 1, 1, 30033407, 120133631, 6, 16, 36938, 60886336, 58659⟩,
⟨33, 1, 1, 1, 18, 28, 13, 12, 1181, 408227, true, 10, 8, 23, 28, 5, 8, 8, 32, 1, 1, 1, 1, 120906087, 483624351, 8, 16, 36938, 245111296, 15113261⟩,
⟨34, 1, 1, 1, 18, 28, 15, 12, 1181, 101303, true, 10, 8, 23, 28, 5, 8, 32, 128, 1, 1, 1, 1, 109230879, 436923519, 8, 16, 36938, 221442304, 3413465⟩,
⟨35, 1, 1, 1, 18, 28, 18, 12, 1181, 12475, true, 10, 8, 23, 20, 5, 0, 256, 1024, 1, 1, 1, 1, 21796095, 87184383, 6, 16, 36938, 44186944, 85141⟩,
⟨36, 1, 1, 1, 18, 28, 16, 12, 1181, 51781, true, 10, 8, 23, 24, 5, 4, 64, 256, 1, 1, 1, 1, 16915135, 67660543, 6, 16, 36938, 34291840, 264299⟩,
⟨37, 1, 1, 1, 18, 28, 18, 9, 32015, 12889, true, 14, 12, 19, 20, 5, 4, 16, 64, 1, 1, 1, 1, 1554127, 6216511, 6, 16, 63178, 1867072, 97133⟩,
⟨38, 1, 1, 1, 18, 28, 14, 12, 1181, 200545, true, 10, 8, 23, 20, 5, 0, 16, 64, 1, 1, 1, 1, 20601071, 82404287, 6, 16, 36938, 41764288, 1287567⟩,
⟨39, 1, 1, 1, 18, 28, 11, 12, 1181, 1703675, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 17085609, 68342439, 6, 16, 36938, 34637440, 8542805⟩,
⟨40, 1, 1, 1, 18, 28, 17, 12, 1181, 25319, true, 10, 8, 23, 28, 5, 8, 128, 512, 1, 1, 1, 1, 124638335, 498553343, 8, 16, 36938, 252677632, 973737⟩,
⟨41, 1, 1, 1, 18, 28, 16, 12, 1181, 50737, true, 10, 8, 23, 24, 5, 4, 64, 256, 1, 1, 1, 1, 22835135, 91340543, 6, 16, 36938, 46293376, 356799⟩,
⟨42, 1, 1, 1, 18, 28, 13, 12, 1181, 421187, true, 10, 8, 23, 24, 5, 4, 8, 32, 1, 1, 1, 1, 16841831, 67367327, 6, 16, 36938, 34143232, 2105229⟩,
⟨43, 1, 1, 1, 18, 28, 19, 12, 1181, 6215, true, 10, 8, 23, 28, 5, 8, 512, 2048, 1, 1, 1, 1, 98603519, 394414079, 8, 16, 36938, 199897600, 192585⟩,
⟨44, 1, 1, 1, 18, 28, 11, 12, 1181, 1732475, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 18924457, 75697831, 6, 16, 36938, 38365312, 9462229⟩,
⟨45, 1, 1, 1, 18, 28, 15, 12, 1181, 101699, true, 10, 8, 23, 24, 5, 4, 32, 128, 1, 1, 1, 1, 23064991, 92259967, 6, 16, 36938, 46759360, 720781⟩,
⟨46, 1, 1, 1, 18, 28, 11, 12, 1181, 1692155, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 19705513, 78822055, 6, 16, 36938, 39948736, 9852757⟩,
⟨47, 1, 1, 1, 18, 28, 12, 12, 1181, 814249, true, 10, 8, 23, 20, 5, 0, 4, 16, 1, 1, 1, 1, 23736091, 94944367, 6, 16, 36938, 48119872, 5934023⟩,
⟨48, 1, 1, 1, 18, 28, 10, 12, 1181, 3501553, true, 10, 8, 23, 24, 5, 4, 1, 4, 1, 1, 1, 1, 25398782, 101595131, 6, 16, 36938, 51490624, 25398783⟩,
⟨49, 1, 1, 1, 18, 28, 16, 12, 1181, 51529, true, 10, 8, 23, 24, 5, 4, 64, 256, 1, 1, 1, 1, 30493119, 121972479, 6, 16, 36938, 61818304, 476455⟩,
⟨50, 1, 1, 1, 18, 28, 14, 12, 1181, 201409, true, 10, 8, 23, 20, 5, 0, 16, 64, 1, 1, 1, 1, 25740015, 102960063, 6, 16, 36938, 52182400, 1608751⟩,
⟨51, 1, 1, 1, 18, 28, 15, 12, 1181, 99971, true, 10, 8, 23, 20, 5, 0, 32, 128, 1, 1, 1, 1, 19286431, 77145727, 6, 16, 36938, 39099136, 602701⟩,
⟨52, 1, 1, 1, 18, 28, 18, 12, 1181, 12835, true, 10, 8, 23, 24, 5, 4, 256, 1024, 1, 1, 1, 1, 28093695, 112374783, 6, 16, 36938, 56953984, 109741⟩,
⟨53, 1, 1, 1, 18, 28, 16, 12, 1181, 52411, true, 10, 8, 23, 24, 5, 4, 64, 256, 1, 1, 1, 1, 24913215, 99652863, 6, 16, 36938, 50506240, 389269⟩,
⟨54, 1, 1, 1, 18, 28, 17, 12, 1181, 24959, true, 10, 8, 23, 20, 5, 0, 128, 512, 1, 1, 1, 1, 29214847, 116859391, 6, 16, 36938, 59226880, 228241⟩,
⟨55, 1, 1, 1, 18, 28, 17, 12, 1181, 25211, true, 10, 8, 23, 28, 5, 8, 128, 512, 1, 1, 1, 1, 102722175, 410888703, 8, 16, 36938, 208247296, 802517⟩,
⟨56, 1, 1, 1, 18, 28, 19, 9, 32015, 6467, true, 14, 12, 19, 20, 5, 4, 32, 128, 1, 1, 1, 1, 1965023, 7860095, 6, 16, 63178, 2360704, 61407⟩,
⟨57, 1, 1, 1, 18, 28, 11, 12, 1181, 1714043, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 33182633, 132730535, 6, 16, 36938, 67270720, 16591317⟩,
⟨58, 1, 1, 1, 18, 28, 15, 12, 1181, 101195, true, 10, 8, 23, 28, 5, 8, 32, 128, 1, 1, 1, 1, 103751839, 415007359, 8, 16, 36938, 210334720, 3242245⟩,
⟨59, 1, 1, 1, 18, 28, 15, 12, 1181, 102851, true, 10, 8, 23, 24, 5, 4, 32, 128, 1, 1, 1, 1, 25584031, 102336127, 6, 16, 36938, 51866176, 799501⟩,
⟨60, 1, 1, 1, 18, 28, 12, 12, 1181, 820585, true, 10, 8, 23, 28, 5, 8, 4, 16, 1, 1, 1, 1, 69508123, 278032495, 8, 16, 36938, 140912896, 17377031⟩,
⟨61, 1, 1, 1, 18, 28, 14, 12, 1181, 200905, true, 10, 8, 23, 20, 5, 0, 16, 64, 1, 1, 1, 1, 24140399, 96561599, 6, 16, 36938, 48939520, 1508775⟩,
⟨62, 1, 1, 1, 18, 28, 14, 12, 1181, 208105, true, 10, 8, 23, 24, 5, 4, 16, 64, 1, 1, 1, 1, 27818095, 111272383, 6, 16, 36938, 56395264, 1738631⟩,
⟨63, 1, 1, 1, 18, 28, 17, 12, 1181, 25769, true, 10, 8, 23, 24, 5, 4, 128, 512, 1, 1, 1, 1, 25813887, 103255551, 6, 16, 36938, 52332160, 201671⟩,
⟨64, 1, 1, 1, 18, 28, 15, 12, 1181, 103355, true, 10, 8, 23, 24, 5, 4, 32, 128, 1, 1, 1, 1, 28783263, 115133055, 6, 16, 36938, 58351936, 899477⟩,
⟨65, 1, 1, 1, 18, 28, 19, 12, 1181, 6305, true, 10, 8, 23, 28, 5, 8, 512, 2048, 1, 1, 1, 1, 126918143, 507672575, 8, 16, 36938, 257299456, 247887⟩,
⟨66, 1, 1, 1, 18, 28, 15, 12, 1181, 101483, true, 10, 8, 23, 28, 5, 8, 32, 128, 1, 1, 1, 1, 95992991, 383971967, 8, 16, 36938, 194605312, 2999781⟩,
⟨67, 11, 7, 1, 18, 28, 22, 4, 13414877, 571, true, 22, 17, 11, 59, 5, 48, 9, 32, 25, 17, 2023, 2031, 170135985922885316, 604927949948036751, 48, 22, 1606186, 23925373020405760, 18903998435876149⟩,
⟨68, 1, 1, 1, 18, 28, 15, 12, 1181, 100259, true, 10, 8, 23, 20, 5, 0, 32, 128, 1, 1, 1, 1, 28304799, 113219199, 6, 16, 36938, 57381952, 884525⟩,
⟨69, 1, 1, 1, 18, 28, 18, 9, 32015, 13033, true, 14, 12, 19, 20, 5, 4, 16, 64, 1, 1, 1, 1, 1610703, 6442815, 6, 16, 63178, 1935040, 100669⟩,
⟨70, 1, 1, 1, 18, 28, 20, 9, 32015, 3229, true, 14, 12, 19, 20, 5, 4, 64, 256, 1, 1, 1, 1, 1171519, 4686079, 6, 16, 63178, 1407424, 18305⟩,
⟨71, 1, 1, 1, 18, 28, 11, 12, 1181, 1701371, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 20965033, 83860135, 6, 16, 36938, 42502144, 10482517⟩,
⟨72, 1, 1, 1, 18, 28, 12, 12, 1181, 839593, true, 10, 8, 23, 24, 5, 4, 4, 16, 1, 1, 1, 1, 22274843, 89099375, 6, 16, 36938, 45157504, 5568711⟩,
⟨73, 1, 1, 1, 21, 33, 18, 15, 1181, 408155, false, 8, 10, 30, 31, 5, 8, 1024, 256, 1, 1, 1, 1, 13877951487, 3469487871, 8, 16, 36938, 5934638848, 13552687⟩,
⟨74, 1, 1, 1, 18, 28, 18, 12, 1181, 13015, true, 10, 8, 23, 24, 5, 4, 256, 1024, 1, 1, 1, 1, 22853887, 91415551, 6, 16, 36938, 46331392, 89273⟩,
⟨75, 1, 1, 1, 18, 28, 11, 12, 1181, 1724411, true, 10, 8, 23, 24, 5, 4, 2, 8, 1, 1, 1, 1, 32502441, 130009767, 6, 16, 36938, 65891776, 16251221⟩,
⟨76, 1, 1, 1, 18, 28, 16, 12, 1181, 47641, true, 10, 8, 23, 31, 5, 11, 64, 256, 1, 1, 1, 1, 592303551, 2369214207, 11, 16, 36938, 1200769024, 9254743⟩,
⟨77, 1, 1, 1, 18, 28, 16, 12, 1181, 51385, true, 10, 8, 23, 24, 5, 4, 64, 256, 1, 1, 1, 1, 21474751, 85899007, 6, 16, 36938, 43535488, 335543⟩,
⟨78, 1, 1, 1, 18, 28, 12, 12, 1181, 849097, true, 10, 8, 23, 24, 5, 4, 4, 16, 1, 1, 1, 1, 32212635, 128850543, 6, 16, 36938, 65304256, 8053159⟩,
⟨79, 1, 1, 1, 18, 28, 12, 12, 1181, 818281, true, 10, 8, 23, 28, 5, 8, 4, 16, 1, 1, 1, 1, 77266971, 309067887, 8, 16, 36938, 156642304, 19316743⟩,
⟨80, 1, 1, 1, 18, 28, 16, 12, 1181, 49981, true, 10, 8, 23, 20, 5, 0, 64, 256, 1, 1, 1, 1, 30014655, 120058623, 6, 16, 36938, 60848320, 468979⟩]

private theorem allGood : ∀ i, Good (cell i) := by decide +kernel

#print axioms fromRaw
#print axioms allGood
private theorem mulModReduce (u x m : ℕ) : (u*x)%m=(u*(x%m))%m := by
  rw [Nat.mul_mod u x m,Nat.mul_mod u (x%m) m,Nat.mod_mod]

private theorem phaseFound (w : Seed) (h : ℕ) (ok : Good w) (hl : 16≤h) :
    ∃ t₀<3^(w.e+w.o*h), t₀ ≡ w.r [MOD 81] ∧
      ∀ t, t ≡ t₀ [MOD 3^(w.e+w.o*h)] → h≤t → ∃ n, raw w h t n := by
  obtain ⟨up,op,sd,ve,eh,_,_,_,_,_,_,_,_,_,_,_,_,qp,Lcap,Jcap,_,_,powerCap,_,_,
    copU,lap,modU,mod9,mod729,_⟩ := ok
  let D := (3:ℕ)^(w.v+w.o*h)
  let Y := (2:ℕ)^(w.s+w.k*h)
  let E := w.e+w.o*h
  let target := w.J*Y+(H w+w.L)*D
  have a9 : w.u*2^(812+w.d) ≡ w.J*2^w.s [MOD 9] := by
    change (w.u*2^(812+w.d))%9=(w.J*2^w.s)%9
    rw [Nat.powMod_def] at mod9
    exact (mulModReduce ..).trans mod9
  have a729 : w.u*2^(812+w.d+66*w.r) ≡ w.J*2^w.s [MOD 3^(4+2)] := by
    change (w.u*2^(812+w.d+66*w.r))%729=(w.J*2^w.s)%729
    rw [Nat.powMod_def] at mod729
    exact (mulModReduce ..).trans mod729
  have changey : (w.J*2^w.s)*2^(w.k*h)+(w.u*3^w.e+w.L*3^w.v)*3^(w.o*h)=target := by
    have he : (3:ℕ)^w.e=3^(w.e-w.v)*3^w.v := by rw [←pow_add,Nat.sub_add_cancel ve]
    unfold target D Y H
    rw [pow_add 2 w.s (w.k*h),pow_add 3 w.v (w.o*h),he]
    ring
  have minheight : 4+2≤w.o*h := by
    have hp := Nat.mul_le_mul_right h (Nat.succ_le_of_lt op)
    omega
  obtain ⟨t₀,b,cl,modt,all⟩ := ScaledLapPhase.phases w.e 4 (812+w.d) w.k w.o w.u
    (w.J*2^w.s) (w.L*3^w.v) w.r h copU lap modU a9 eh a729 minheight
  rw [changey] at modt all
  refine ⟨t₀,b,cl,?_⟩
  intro t mt ht
  let X := (2:ℕ)^(812+66*t)
  have bx : (3:ℕ)^(w.o*h)≤2^(66*t) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left powerCap h).trans
      (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega))
  have bX : (2:ℕ)^812*3^(w.o*h)≤X := by
    unfold X
    rw [pow_add]
    exact Nat.mul_le_mul_left _ bx
  have huge : w.J≤X := Jcap.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  have yp : 1≤Y := Nat.succ_le_of_lt (by unfold Y; positivity : 0<Y)
  have first : (H w+w.L)*D≤X := by
    unfold D
    rw [pow_add,←mul_assoc]
    exact (Nat.mul_le_mul_right _ Lcap).trans bX
  have enough : target≤Q w*X*Y := by
    unfold target
    calc
      _ ≤ X*Y+X := Nat.add_le_add (Nat.mul_le_mul_right _ huge) first
      _ ≤ X*Y+X*Y := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left X yp) _
      _ = 2*(X*Y) := by ring
      _ ≤ Q w*(X*Y) := Nat.mul_le_mul_right _ qp
      _ = _ := by ring
  have ep : (2:ℕ)^(812+w.d+w.k*h+66*t) =
      (2:ℕ)^(w.d-w.s)*X*Y := by
    unfold X Y
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have hphase := (all t mt).symm
  rw [ep,←mul_assoc,←mul_assoc] at hphase
  change target ≡ Q w*X*Y [MOD 3^(E+2)] at hphase
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_exists_eq_add enough).mp hphase
  have exactn : Q w*X*Y=target+(3^(E+2))*n := by first | exact hn | exact hn.symm | simpa [mul_comm] using hn
  have leftMod : Q w*X*Y ≡ 0 [MOD w.u] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    unfold Q
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have modn : target+3^(E+2)*n ≡ target+3^(E+2)*0 [MOD w.u] := by
    rw [←exactn,mul_zero,add_zero]
    exact leftMod.trans modt.symm
  have mn := Nat.ModEq.add_left_cancel' _ modn
  have unit := Nat.ModEq.cancel_left_of_coprime (copU.pow_right (E+2)) mn
  obtain ⟨q,hq⟩ := Nat.modEq_zero_iff_dvd.mp unit
  have em : w.u*3^(E+2)=9*H w*D := by
    unfold E H D
    rw [show w.e+w.o*h+2=(w.e-w.v)+(w.v+w.o*h)+2 by omega,
      pow_add 3 (w.e-w.v+(w.v+w.o*h)) 2,pow_add 3 (w.e-w.v) (w.v+w.o*h)]
    ring
  refine ⟨q,?_⟩
  change Q w*X*Y=w.J*Y+(H w*(1+9*q)+w.L)*D
  calc
    _ = target+3^(E+2)*(w.u*q) := by rw [exactn,hq]
    _ = target+(w.u*3^(E+2))*q := by ring
    _ = _ := by rw [em];unfold target;ring

def Cofinal (M r : ℕ) : Prop :=
  ∃ D t₀ : ℕ, 0<D ∧ t₀<D ∧ 81∣D ∧ t₀ ≡ r [MOD 81] ∧
    ∀ t, t ≡ t₀ [MOD D] → 16*(M+1)≤t → PureVariableOddPayment.SmallReceipt M t

private theorem amplitude (A B M : ℕ) (h : 2*A≤B) : M*A^(M+1)≤B^(M+1) := by
  have hm : M<(2:ℕ)^M := Nat.lt_pow_self (by decide)
  have a : M*A^M≤B^M := by
    calc
      _ ≤ (2:ℕ)^M*A^M := Nat.mul_le_mul_right _ hm.le
      _ = (2*A)^M := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left h M
  rw [pow_succ' A,pow_succ' B,show M*(A*A^M)=A*(M*A^M) by ring]
  exact Nat.mul_le_mul (le_trans (by omega : A≤2*A) h) a

private theorem margin (w : Seed) (ok : Good w) (M : ℕ) : Cofinal M w.r := by
  let h:=16*(M+1)
  have low : 16≤h := by unfold h;omega
  have bk := ok
  obtain ⟨_,_,_,_,eh,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,db,_,_,amp,_⟩ := bk
  obtain ⟨t₀,b,cl,all⟩ := phaseFound w h ok low
  refine ⟨3^(w.e+w.o*h),t₀,by positivity,b,pow_dvd_pow 3 (by omega : 4≤w.e+w.o*h),cl,?_⟩
  intro t ht large
  obtain ⟨n,eq⟩ := all t ht large
  obtain ⟨C,cp,small,pay⟩ := fromRaw w h t n ok low eq
  have gain : M*2^(w.k*h)≤3^(w.o*h) := by
    change M*2^(w.k*(16*(M+1)))≤3^(w.o*(16*(M+1)))
    rw [←mul_assoc w.k 16 (M+1),←mul_assoc w.o 16 (M+1),
      pow_mul 2 (w.k*16) (M+1),pow_mul 3 (w.o*16) (M+1),pow_mul 2 w.k 16,pow_mul 3 w.o 16]
    exact amplitude _ _ M amp
  have le : M*2^(w.d+w.k*h)≤3^(w.e+w.o*h) := by
    rw [pow_add 2 w.d,pow_add 3 w.e,show M*(2^w.d*2^(w.k*h))=2^w.d*(M*2^(w.k*h)) by ring]
    exact Nat.mul_le_mul db gain
  have lt := (Nat.mul_le_mul_right C le).trans_lt small
  rw [show M*2^(w.d+w.k*h)*C=2^(w.d+w.k*h)*(M*C) by ring] at lt
  exact ⟨C,cp,Nat.lt_of_mul_lt_mul_left lt,pay⟩

private theorem labels : ∀ i : Fin 81, (cell i).r=i.val := by decide +kernel

theorem mod81 (M r : ℕ) (hr : r<81) : Cofinal M r := by
  let i : Fin 81 := ⟨r,hr⟩
  have ll : (cell i).r=r := labels i
  have m := margin (cell i) (allGood i) M
  rwa [ll] at m

#print axioms mod81
end CollatzConjecture.PureScaledPhaseBook
