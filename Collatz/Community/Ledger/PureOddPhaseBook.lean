import Collatz.Community.Ledger.PureVariableOddResidual
import Collatz.Community.Ledger.PureVariableOddCoarse

namespace CollatzConjecture.PureOddPhaseBook
open Function TriplingNineStackedThree
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private oddBridge mulSub from Collatz.Community.Ledger.PureVariableOddContacts
open private pureRow from Collatz.Community.Ledger.PureVariableOddPayment
open private ordinary from Collatz.Community.Ledger.PureGradeReversal

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

structure Seed where
  r : ℕ
  m : ℕ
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
  n₀ : ℕ
  x₀ : ℕ
  w₀ : ℕ

abbrev den (w : Seed) := (3:ℕ)^(w.e-w.v)
abbrev ratio (w : Seed) := (2:ℕ)^(w.d-w.s)
abbrev c₀ (w : Seed) := 1+9*w.n₀
abbrev xStep (w : Seed) := 65536*3^w.v
abbrev wStep (w : Seed) := ratio w*65536
abbrev payPort (flip : Bool) (x : ℕ) := if flip then 9*x-1 else x
abbrev rate (flip : Bool) : ℕ := if flip then 9 else 1

private theorem port_add (f : Bool) (c q : ℕ) (cp : 0<c) :
    payPort f (c+589824*q)=payPort f c+rate f*589824*q := by
  cases f
  · simp [payPort,rate]
  · simp only [payPort,rate,ite_true]
    rw [Nat.mul_add,←Nat.mul_assoc]
    omega

def Prefix (w : Seed) (f : Bool) (k g : ℕ) : Prop :=
  let c := payPort f (c₀ w)
  let slope := rate f*589824
  2^k*(slope/2^k)=slope ∧
  2^w.s*(shortcutStep^[k] c+1)=g*(den w*c₀ w+w.L) ∧
  2^w.s*(shortcutSlope k c*(slope/2^k))=g*den w*589824

instance (w : Seed) (f : Bool) (k g : ℕ) : Decidable (Prefix w f k g) := by
  unfold Prefix
  infer_instance

def Guard (c : ℕ) : Prop :=
  c%144=91 ∧ (3*c-1)%64≠0 ∧ c/144%8≠5 ∧ c%9216≠1819

instance (c : ℕ) : Decidable (Guard c) := by unfold Guard; infer_instance

def Good (w : Seed) : Prop :=
  w.s < w.d ∧ w.v ≤ w.e ∧ 2 ≤ w.v ∧ w.m≤w.e ∧ w.m+2≤16 ∧
  w.n₀<65536 ∧ 65536∣den w*c₀ w+w.L ∧
  Nat.Coprime 65536 (9*den w) ∧ Nat.Coprime (wStep w) (3^w.v) ∧
  65536∣w.x₀ ∧ 12<w.x₀ ∧ w.x₀≤2^812 ∧
  ratio w*w.x₀=w.J+3^w.v*w.w₀ ∧ 0<w.w₀ ∧ 0<w.gl ∧ 0<w.gu ∧
  12*ratio w<w.J ∧ (den w+w.L)*3^w.v≤2^812 ∧ w.J≤2^812 ∧
  2^w.d≤3^w.e ∧ Guard (c₀ w) ∧
  Nat.powMod 2 (812+w.d) 9 = (w.J*2^w.s)%9 ∧
  Nat.powMod 2 (812+w.d+66*w.r) (3^(w.m+2)) = (w.J*2^w.s)%(3^(w.m+2)) ∧
  Prefix w w.crossed w.pl w.gl ∧ Prefix w (!w.crossed) w.pu w.gu ∧
  Original54HeightOneBook.pair w.sl w.bl (w.gl*w.w₀-1) (w.x₀-12) (w.gl*wStep w) (xStep w) ∧
  Original54HeightOneBook.pair w.su w.bu (w.gu*w.w₀-1) (9*(w.x₀-12)-1)
    (w.gu*wStep w) (9*xStep w)

instance (w : Seed) : Decidable (Good w) := by
  unfold Good
  infer_instance

private theorem prefixEval {w : Seed} {f : Bool} {k g c : ℕ} (hp : Prefix w f k g)
    (form : ∃ q, c=c₀ w+589824*q) :
    2^w.s*(shortcutStep^[k] (payPort f c)+1)=g*(den w*c+w.L) := by
  obtain ⟨q,rfl⟩ := form
  obtain ⟨a,b,d⟩ := hp
  rw [port_add f _ _ (by unfold c₀;omega),
    show rate f*589824*q=2^k*((rate f*589824/2^k)*q) by rw [←mul_assoc,a],
    shortcutIterate_add_pow]
  calc
    _ = 2^w.s*(shortcutStep^[k] (payPort f (c₀ w))+1) +
        (2^w.s*(shortcutSlope k (payPort f (c₀ w))*(rate f*589824/2^k)))*q := by ring
    _ = _ := by rw [b,d];ring

private theorem shortcut_mul_first {a b s h z : ℕ} (e : 2^s*a=b*(2^(s+h)*z)) :
    a=2^h*(b*z) := by
  rw [pow_add,show b*(2^s*2^h*z)=2^s*(2^h*(b*z)) by ring] at e
  exact Nat.eq_of_mul_eq_mul_left (by positivity) e

private theorem contact {w : Seed} {p k j g c z h q target stride : ℕ}
    (flip : Bool) (hp : Prefix w flip p g)
    (pair : Original54HeightOneBook.pair k j (g*w.w₀-1) target (g*wStep w) stride)
    (cForm : ∃ n, c=c₀ w+589824*n) (ce : den w*c+w.L=2^(w.s+h)*z)
    (we : 3^h*z=w.w₀+wStep w*q) (gp : 0<g) (wp : 0<w.w₀) :
    shortcutStep^[p+h+k] (payPort flip c)=shortcutStep^[j] (target+stride*q) := by
  have pp := prefixEval hp cForm
  rw [ce] at pp
  have p1 := shortcut_mul_first pp
  have zp : 0<z := by
    by_contra no
    have z0 : z=0 := by omega
    rw [z0,mul_zero] at we
    omega
  rw [oddBridge p1 (Nat.mul_pos gp zp),
      show 3^h*(g*z)=g*(3^h*z) by ring,we,mulSub _ _ _ _ (Nat.mul_pos gp wp)]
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


private theorem splitBuyer {d x w x₀ w₀ Q J : ℕ} (dp : 0<d) (qp : 0<Q) (cop : Nat.Coprime (Q*65536) d)
    (xl : x₀≤x) (a : 65536∣x) (b : 65536∣x₀)
    (hm : Q*x=J+d*w) (h0 : Q*x₀=J+d*w₀) :
    ∃ q, x=x₀+65536*d*q ∧ w=w₀+(Q*65536)*q := by
  have xl' := Nat.mul_le_mul_left Q xl
  have hle : d*w₀≤d*w := by omega
  have wl : w₀≤w := Nat.le_of_mul_le_mul_left hle dp
  have diff : Q*(x-x₀)=d*(w-w₀) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    omega
  have mod : d*(w-w₀) ≡ d*0 [MOD (Q*65536)] := by
    rw [←diff,mul_zero]
    apply Nat.modEq_zero_iff_dvd.mpr
    obtain ⟨q,hq⟩ := Nat.dvd_sub a b
    rw [hq]
    exact ⟨q, by ring⟩
  obtain ⟨q,qe⟩ := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime cop mod)
  rw [qe,show d*((Q*65536)*q)=Q*(65536*d*q) by ring] at diff
  have dx := Nat.eq_of_mul_eq_mul_left qp diff
  exact ⟨q,by omega,by omega⟩


private theorem addr (H L n n₀ : ℕ) (cop : Nat.Coprime 65536 (9*H))
    (hn₀ : n₀<65536) (d : 65536∣H*(1+9*n)+L) (b : 65536∣H*(1+9*n₀)+L) :
    ∃ q, 1+9*n=(1+9*n₀)+589824*q := by
  have hs := (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  have hh : (9*H)*n+(H+L) ≡ (9*H)*n₀+(H+L) [MOD 65536] := by
    convert hs using 1 <;> ring
  have he : (9*H)*n ≡ (9*H)*n₀ [MOD 65536] := by
    first
    | exact Nat.ModEq.add_right_cancel' _ hh
    | exact Nat.ModEq.add_right_cancel hh
    | exact Nat.ModEq.add_right_cancel' hh
  have nn₁ : n%65536=n₀%65536 := Nat.ModEq.cancel_left_of_coprime cop he
  have nn : n%65536=n₀ := nn₁.trans (Nat.mod_eq_of_lt hn₀)
  have dec := Nat.mod_add_div n 65536
  rw [nn] at dec
  exact ⟨n/65536, by omega⟩


private theorem guard_add {c : ℕ} (g : Guard c) (q : ℕ) : Guard (c+589824*q) := by
  obtain ⟨r,d,i,m⟩ := g
  unfold Guard
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem priceTransfer {f : Bool} {b c l li u ui : ℕ} {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n))
    (br : b%576=244) (cg : Guard c)
    (pos : 0<c) (small : c<b)
    (ll : shortcutStep^[l] (payPort f c)=shortcutStep^[li] b)
    (uu : shortcutStep^[u] (payPort (!f) c)=shortcutStep^[ui] (9*b-1)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P b → (P b ↔ P (9*b-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P b → (P b ↔ P (9*b-1))) := by
  obtain ⟨row,dv,idx,mark⟩ := cg
  have dv64 : ¬64∣3*c-1 := by rintro ⟨q,hq⟩;omega
  have oC : MersenneFiveWords.normal c :=
    Or.inr ⟨row,fun hh => dv64 ((by decide : 64∣2^23).trans hh),idx⟩
  have eqB : b=HeightThreeNormalForm.source (b/576) := by unfold HeightThreeNormalForm.source;omega
  have bot : Bottom b := Or.inl (by omega)
  have bp : EvenCoverActualParent.W b=81000*b := by
    rw [eqB]
    exact HeightThreeNormalForm.price _
  have curC := Zero81MarkedLiftTransfer.price81 _ row dv64 idx
    (Zero81LiveClasses.safe_of_residue _ mark)
  have unit : c%9=1 := by omega
  have lo := ordinary inv li b
  rw [←ll] at lo
  have lo' := lo.trans (ordinary inv l (payPort f c)).symm
  have up := ordinary inv ui (9*b-1)
  rw [←uu] at up
  have up' := (ordinary inv u (payPort (!f) c)).trans up.symm
  have pay (q : P c ↔ P (9*c-1)) : P b ↔ P (9*b-1) := by
    cases f
    · exact lo'.trans (q.trans up')
    · exact lo'.trans (q.symm.trans up')
  constructor
  · intro below
    apply pay
    apply below _ pos unit
    rw [MersenneAdjacentPrice.exact_fee oC,bp]
    exact Nat.mul_lt_mul_of_pos_left small (by decide)
  · intro below
    apply pay
    apply below _ pos unit
    rw [curC]
    exact (Nat.mul_lt_mul_of_pos_left small (by decide : 0<81)).trans_le
      (Zero81RankPurchases.floor _ bot)

def raw (w : Seed) (h t n : ℕ) : Prop :=
  let X := (2:ℕ)^(812+66*t)
  ratio w*X*2^(w.s+h)=w.J*2^(w.s+h)+(den w*(1+9*n)+w.L)*3^(w.v+h)

def Receipt (w : Seed) (h t : ℕ) : Prop :=
  let B := (2:ℕ)^(812+66*t)-12
  ∃ C, 0<C ∧ 3^(w.e+h)*C<2^(w.d+h)*B ∧
    ∀ {P : ℕ → Prop}, (∀ n,P n ↔ P (shortcutStep n)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1)))

private theorem fromRaw (w : Seed) (h t n : ℕ)
    (ok : Good w) (largeH : 16≤h) (e : raw w h t n) : Receipt w h t := by
  obtain ⟨sd,ve,v₂,me,m16,nb,ad0,cp1,cp2,xb,xl,xu,xval,wp,glp,gup,Jbig,Lcap,Jcap,
    ratebd,guard,_,_,preL,preU,sufL,sufU⟩ := ok
  let X := (2:ℕ)^(812+66*t)
  let C := 1+9*n
  let Y := (2:ℕ)^(w.s+h)
  let D := (3:ℕ)^(w.v+h)
  change ratio w*X*Y=w.J*Y+(den w*C+w.L)*D at e
  have hpow : (2:ℕ)^812≤X := Nat.pow_le_pow_right (by decide) (by omega)
  have large : w.x₀≤X := xu.trans hpow
  have mult : 65536∣X := pow_dvd_pow 2 (by omega : 16≤812+66*t)
  have hx : w.J≤ratio w*X := (Jcap.trans hpow).trans
    (by simpa using Nat.mul_le_mul_right X (show 1≤ratio w from Nat.succ_le_of_lt (by unfold ratio;positivity)))
  have cp : Nat.Coprime D Y :=
    (((by decide : Nat.Coprime 3 2).pow_left (w.v+h)).pow_right (w.s+h))
  obtain ⟨z, xz, cz⟩ := witness Y D (ratio w*X) (den w*C+w.L) w.J cp
    (by unfold D;positivity) hx e
  have hdv : 65536∣den w*C+w.L := by
    rw [cz]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 16≤w.s+h)) _
  have ca := addr (den w) w.L n w.n₀ cp1 nb hdv ad0
  have hxw : ratio w*X=w.J+3^w.v*(3^h*z) := by
    rw [xz]
    unfold D
    rw [pow_add,mul_assoc]
  obtain ⟨q,xq,zq⟩ := splitBuyer (by positivity : 0<(3:ℕ)^w.v) (by unfold ratio; positivity : 0<ratio w) cp2 large mult xb hxw xval
  have l := contact w.crossed preL sufL ca cz zq glp wp
  have u := contact (!w.crossed) preU sufU ca cz zq gup wp
  have bq : X-12=(w.x₀-12)+xStep w*q := by
    have shift (x y a : ℕ) (ha : a≤x) : x+y-a=x-a+y := by omega
    rw [xq,shift _ _ _ xl.le]
  have buq : 9*(X-12)-1=(9*(w.x₀-12)-1)+(9*xStep w)*q := by
    rw [bq]
    exact mulSub _ _ _ _ (Nat.mul_pos (by decide) (by omega))
  rw [←bq] at l
  rw [←buq] at u
  have dy : ratio w*Y=(2:ℕ)^(w.d+h) := by
    unfold ratio Y
    rw [←pow_add,show w.d-w.s+(w.s+h)=w.d+h by omega]
  have tri : den w*D=(3:ℕ)^(w.e+h) := by
    unfold den D
    rw [←pow_add,show w.e-w.v+(w.v+h)=w.e+h by omega]
  have cut : (ratio w*Y)*(X-12)=(ratio w*Y)*X-(12*ratio w)*Y := by
    rw [Nat.mul_sub_left_distrib,show ratio w*Y*12=(12*ratio w)*Y by ring]
  have bal : (ratio w*Y)*X=w.J*Y+(den w*D)*C+w.L*D := by
    calc
      _ = ratio w*X*Y := by ring
      _ = _ := e.trans (by ring)
  have sm : (den w*D)*C<(ratio w*Y)*(X-12) := by
    rw [cut]
    have hjY := Nat.mul_lt_mul_of_pos_right Jbig (by unfold Y;positivity : 0<Y)
    omega
  have st : ratio w*Y≤den w*D := by
    rw [dy,tri,pow_add,pow_add]
    exact Nat.mul_le_mul ratebd (Nat.pow_le_pow_left (by decide) h)
  have less : C<X-12 := Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right C st).trans_lt sm)
  have cp0 : 0<C := by unfold C;omega
  have cg : Guard C := by
    obtain ⟨i,hi⟩ := ca
    change Guard (1+9*n)
    rw [hi]
    exact guard_add guard i
  rw [tri,dy] at sm
  refine ⟨C,cp0,sm,?_⟩
  intro P inv
  exact priceTransfer inv (pureRow t) cg cp0 less l u

private def cell : Fin 28 → Seed := ![⟨0, 3, 12, 19, 11, 6, 1181, 3211, true, 10, 8, 14, 15, 5, 4, 2, 8, 36938, 73596928, 25844733⟩,
⟨1, 3, 14, 22, 14, 8, 1181, 3121, true, 10, 8, 17, 14, 5, 0, 16, 64, 36938, 502988800, 19625839⟩,
⟨2, 3, 12, 19, 14, 7, 415, 389, true, 10, 7, 14, 12, 5, 0, 48, 128, 63498, 173277184, 2535377⟩,
⟨3, 3, 16, 25, 10, 11, 415, 435497, true, 10, 7, 20, 22, 5, 4, 3, 8, 63498, 13831241728, 2558452181⟩,
⟨4, 3, 16, 25, 13, 11, 415, 51691, true, 10, 7, 20, 22, 5, 4, 24, 64, 63498, 13416595456, 310219055⟩,
⟨5, 3, 16, 25, 16, 10, 1181, 6413, true, 10, 8, 20, 21, 5, 4, 64, 256, 36938, 7146766336, 61967931⟩,
⟨6, 3, 14, 22, 10, 9, 415, 53185, true, 10, 7, 17, 19, 5, 4, 3, 8, 63498, 2522546176, 524937717⟩,
⟨7, 3, 18, 28, 16, 11, 3415, 51745, true, 13, 9, 20, 23, 5, 4, 24, 128, 62922, 14561443840, 336690285⟩,
⟨8, 3, 14, 22, 12, 8, 1181, 12961, true, 10, 8, 17, 18, 5, 4, 4, 16, 36938, 536018944, 83658495⟩,
⟨9, 3, 14, 22, 13, 9, 415, 6503, true, 10, 7, 17, 19, 5, 4, 24, 64, 63498, 1772290048, 46101331⟩,
⟨10, 3, 14, 22, 12, 8, 1181, 12889, true, 10, 8, 17, 18, 5, 4, 4, 16, 36938, 449904640, 70218311⟩,
⟨11, 3, 16, 25, 16, 11, 415, 6305, true, 10, 7, 20, 26, 5, 8, 192, 512, 63498, 12048203776, 34822381⟩,
⟨12, 3, 14, 22, 10, 9, 415, 52321, true, 10, 7, 17, 19, 5, 4, 3, 8, 63498, 2264203264, 471176981⟩,
⟨13, 3, 18, 28, 14, 13, 415, 207169, true, 10, 7, 23, 25, 5, 4, 48, 128, 63498, 118597550080, 1218763237⟩,
⟨14, 3, 14, 22, 11, 9, 415, 26219, true, 10, 7, 17, 19, 5, 4, 6, 16, 63498, 1519845376, 158138663⟩,
⟨15, 3, 14, 22, 12, 8, 1181, 13033, true, 10, 8, 17, 18, 5, 4, 4, 16, 36938, 622133248, 97098679⟩,
⟨16, 3, 14, 22, 14, 9, 415, 3229, true, 10, 7, 17, 19, 5, 4, 48, 128, 63498, 1879638016, 24446849⟩,
⟨17, 3, 16, 25, 11, 10, 1181, 210211, true, 10, 8, 20, 21, 5, 4, 2, 8, 36938, 4113891328, 1141458709⟩,
⟨18, 3, 16, 25, 16, 10, 1181, 6341, true, 10, 8, 20, 21, 5, 4, 64, 256, 36938, 6544556032, 56746307⟩,
⟨19, 3, 12, 19, 12, 6, 1181, 1601, true, 10, 8, 14, 15, 5, 4, 4, 16, 36938, 78315520, 13750871⟩,
⟨20, 3, 16, 25, 12, 11, 415, 100961, true, 10, 7, 20, 18, 5, 0, 12, 32, 63498, 21613969408, 999518125⟩,
⟨21, 3, 16, 25, 11, 10, 1181, 213091, true, 10, 8, 20, 21, 5, 4, 2, 8, 36938, 3899195392, 1081888213⟩,
⟨22, 3, 18, 28, 15, 13, 415, 103787, true, 10, 7, 23, 25, 5, 4, 96, 256, 63498, 177340481536, 911216375⟩,
⟨23, 3, 14, 22, 15, 8, 1181, 1583, true, 10, 8, 17, 18, 5, 4, 32, 128, 36938, 718274560, 14012977⟩,
⟨24, 3, 11, 17, 10, 6, 415, 1619, true, 10, 7, 12, 14, 5, 4, 3, 8, 63498, 59441152, 10436853⟩,
⟨25, 3, 12, 19, 13, 7, 415, 787, true, 10, 7, 14, 20, 5, 8, 24, 64, 63498, 202178560, 5916519⟩,
⟨26, 3, 12, 19, 10, 6, 1181, 6521, true, 10, 8, 14, 15, 5, 4, 1, 4, 36938, 95420416, 67016799⟩,
⟨20, 8, 21, 33, 10, 16, 415, 111512171, false, 7, 10, 31, 38, 5, 15, 8, 3, 63498, 5062496419840, 986539670869⟩]

private theorem allGood : ∀ i, Good (cell i) := by decide +kernel

#print axioms fromRaw
#print axioms allGood
private theorem phaseFound (w : Seed) (h : ℕ) (ok : Good w) (hl : 16≤h) :
    ∃ t₀<3^(w.e+h), t₀ ≡ w.r [MOD 3^w.m] ∧
      ∀ t, t ≡ t₀ [MOD 3^(w.e+h)] → h≤t → ∃ n, raw w h t n := by
  obtain ⟨sd,ve,v₂,me,m16,_,_,_,_,_,_,_,_,_,_,_,_,Lc,Jc,_,_,r9,rm,_⟩ := ok
  let Y := (2:ℕ)^(w.s+h)
  let D := (3:ℕ)^(w.v+h)
  let target := w.J*Y+(den w+w.L)*D
  have c9 : (2:ℕ)^(812+w.d) ≡ w.J*2^w.s [MOD 9] :=
    (Nat.powMod_def ..).symm.trans r9
  have cm : (2:ℕ)^(812+w.d+66*w.r) ≡ w.J*2^w.s [MOD 3^(w.m+2)] :=
    (Nat.powMod_def ..).symm.trans rm
  have vanish : (den w+w.L)*D ≡ 0 [MOD 3^(w.m+2)] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : w.m+2≤w.v+h)) _
  have d9 : (den w+w.L)*D ≡ 0 [MOD 9] :=
    vanish.of_dvd (pow_dvd_pow 3 (by omega : 2≤w.m+2))
  have c9h := c9.mul_right (2^h)
  rw [←pow_add,mul_assoc,←pow_add] at c9h
  have bg : (2:ℕ)^(812+w.d+h) ≡ target [MOD 9] := by
    exact c9h.trans (by simpa [target,Y] using (d9.add_left (w.J*Y)).symm)
  obtain ⟨t₀,bt,all⟩ := PureVariableOddPhase.phase (w.e+h) (812+w.d+h) target bg
  have base := (all t₀ (Nat.ModEq.refl _)).of_dvd
    (pow_dvd_pow 3 (by omega : w.m+2≤w.e+h+2))
  have hs : (2:ℕ)^(812+w.d+66*t₀)*2^h ≡ (w.J*2^w.s)*2^h [MOD 3^(w.m+2)] := by
    rw [←pow_add,mul_assoc,←pow_add,show 812+w.d+66*t₀+h=812+w.d+h+66*t₀ by omega]
    exact base.trans (by simpa [target,Y] using vanish.add_left (w.J*Y))
  rw [mul_comm ((2:ℕ)^(812+w.d+66*t₀)),mul_comm (w.J*2^w.s)] at hs
  have cp := (((by decide : Nat.Coprime 3 2).pow_left (w.m+2)).pow_right h)
  have cls := PureVariableOddCoarse.gradeMod w.m (812+w.d) t₀ w.r
    ((Nat.ModEq.cancel_left_of_coprime cp hs).trans cm.symm)
  refine ⟨t₀,bt,cls,?_⟩
  intro t mt ht
  let X := (2:ℕ)^(812+66*t)
  have bx : (3:ℕ)^h≤2^(66*t) := by
    calc
      3^h ≤ 4^h := Nat.pow_le_pow_left (by decide) h
      _ = 2^(2*h) := by rw [pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have bX : (2:ℕ)^812*3^h≤X := by
    unfold X
    rw [pow_add]
    exact Nat.mul_le_mul_left _ bx
  have huge : w.J≤X := Jc.trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  have yp : 1≤Y := Nat.succ_le_of_lt (by unfold Y; positivity : 0<Y)
  have ratPos : 2≤ratio w := by
    change (2:ℕ)^1≤2^(w.d-w.s)
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
  have first : (den w+w.L)*D≤X := by
    unfold D
    rw [pow_add,←mul_assoc]
    exact (Nat.mul_le_mul_right _ Lc).trans bX
  have stronger : target≤ratio w*X*Y := by
    unfold target
    calc
      _ ≤ X*Y+(den w+w.L)*D := Nat.add_le_add (Nat.mul_le_mul_right _ huge) le_rfl
      _ ≤ X*Y+X := Nat.add_le_add_left first _
      _ ≤ X*Y+X*Y := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left X yp) _
      _ = 2*(X*Y) := by ring
      _ ≤ ratio w*(X*Y) := Nat.mul_le_mul_right _ ratPos
      _ = _ := by ring
  have ep : (2:ℕ)^(812+w.d+h+66*t)=ratio w*X*Y := by
    unfold ratio X Y
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have em : (3:ℕ)^(w.e+h+2)=9*den w*D := by
    unfold den D
    calc
      _ = (3:ℕ)^2 * 3^(w.e+h) := by rw [←pow_add]; congr 1; omega
      _ = _ := by
        rw [show w.e+h=(w.e-w.v)+(w.v+h) by omega,pow_add]
        ring
  have hphase := (all t mt).symm
  rw [ep,em] at hphase
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_exists_eq_add stronger).mp hphase
  refine ⟨n,?_⟩
  change ratio w*X*Y=w.J*Y+(den w*(1+9*n)+w.L)*D
  calc
    _ = target+(9*den w*D)*n := by first | exact hn | exact hn.symm | simpa [mul_comm] using hn
    _ = _ := by unfold target; ring
def Cofinal (M r m : ℕ) : Prop :=
  ∃ D t₀ : ℕ, 0<D ∧ t₀<D ∧ 3^m∣D ∧ t₀ ≡ r [MOD 3^m] ∧
    ∀ t, t ≡ t₀ [MOD D] → 16+2*M≤t → PureVariableOddPayment.SmallReceipt M t

private theorem marginPower (M : ℕ) : M*2^(16+2*M)≤3^(16+2*M) := by
  have hr : M<(2:ℕ)^M := Nat.lt_pow_self (by decide)
  have p : (2:ℕ)^M*2^(2*M)=8^M := by
    rw [←pow_add,show M+2*M=3*M by omega,pow_mul]
    rfl
  have q : (3:ℕ)^(2*M)=9^M := by rw [pow_mul];rfl
  have lo : M*2^(2*M)≤3^(2*M) := by
    refine (Nat.mul_le_mul_right _ hr.le).trans ?_
    rw [p,q]
    exact Nat.pow_le_pow_left (by decide) M
  calc
    _ = 2^16*(M*2^(2*M)) := by rw [pow_add];ring
    _ ≤ 3^16*(3^(2*M)) := Nat.mul_le_mul (by decide +kernel) lo
    _ = _ := (pow_add ..).symm

private theorem margin (w : Seed) (ok : Good w) (M : ℕ) :
    Cofinal M w.r w.m := by
  let h := 16+2*M
  have hv : 16≤h := by unfold h;omega
  have me : w.m≤w.e := ok.2.2.2.1
  have rb : 2^w.d≤3^w.e := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rb,_⟩ := ok
    exact rb
  obtain ⟨t₀,b,cl,all⟩ := phaseFound w h ok hv
  refine ⟨3^(w.e+h),t₀,by positivity,b,pow_dvd_pow 3 (by omega),cl,?_⟩
  intro t ht large
  obtain ⟨n,eq⟩ := all t ht large
  obtain ⟨c,cp,small,pay⟩ := fromRaw w h t n ok hv eq
  have le : M*2^(w.d+h)≤3^(w.e+h) := by
    rw [pow_add 2 w.d h,pow_add 3 w.e h,show M*(2^w.d*2^h)=2^w.d*(M*2^h) by ring]
    exact Nat.mul_le_mul rb (marginPower M)
  have lt := (Nat.mul_le_mul_right c le).trans_lt small
  rw [show (M*2^(w.d+h))*c=2^(w.d+h)*(M*c) by ring] at lt
  exact ⟨c,cp,Nat.lt_of_mul_lt_mul_left lt,pay⟩

private theorem labels : ∀ i : Fin 27,
    (cell (Fin.castAdd 1 i)).r=i.val ∧ (cell (Fin.castAdd 1 i)).m=3 := by decide +kernel

theorem mod27 (M r : ℕ) (hr : r<27) : Cofinal M r 3 := by
  let i : Fin 27 := ⟨r,hr⟩
  let j := Fin.castAdd 1 i
  have ll := labels i
  have hh := margin (cell j) (allGood j) M
  change (cell j).r=r ∧ (cell j).m=3 at ll
  rw [ll.1,ll.2] at hh
  exact hh

theorem phase20mod6561 (M : ℕ) : Cofinal M 20 8 :=
  margin (cell 27) (allGood 27) M

#print axioms mod27
#print axioms phase20mod6561

def covered (b : ℕ) : Prop :=
  ∃ i : Fin 28, ∃ h t n : ℕ, 16≤h ∧ b=(2:ℕ)^(812+66*t)-12 ∧ raw (cell i) h t n

theorem pay {b : ℕ} {P : ℕ→Prop} (hit : covered b)
    (inv : ∀ j,P j ↔ P (shortcutStep j))
    (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨i,h,t,n,h₁,rfl,cert⟩ := hit
  obtain ⟨_,_,_,bill⟩ := fromRaw (cell i) h t n (allGood i) h₁ cert
  exact (bill inv).2 below

theorem criterion {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔
    ((∀ k, ¬2^8 ∣ 56 + 72 * k → ¬HeightThreeResidualRank.covered k →
        ¬PureCurrentResidualRank.covered k → ¬PureGradeBookAffordability.BookRow (244 + 288 * k) →
        ¬PureVariableOddResidual.covered (244 + 288 * k) →
        ¬covered (244 + 288 * k) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
    (∀ i, ¬2^6 ∣ 272 + 432 * i → i % 576 ≠ 76 →
        ¬ThreeHeightFourNineRank.Nine (91 + 144 * i) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
    (∀ h, ¬ (2^6 ∣ 46 + 162 * h ∨ 2^7 ∣ 56 + 216 * h ∨
        ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧
          (3 ^ (g + 8) * w) % 32 = 19) →
        TriplingAgreementBelowWith ThreeHeightSixRank.W P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  rw [PureVariableOddResidual.criterion inv]
  constructor
  · rintro ⟨row,rest⟩
    exact ⟨fun k a b c d e _ below => row k a b c d e below,rest⟩
  · rintro ⟨row,rest⟩
    refine ⟨?_,rest⟩
    intro k a b c d e below
    by_cases hit : covered (244+288*k)
    · exact pay hit inv below
    · exact row k a b c d e hit below


#print axioms criterion

end CollatzConjecture.PureOddPhaseBook
