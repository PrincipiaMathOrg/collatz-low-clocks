import Collatz.Community.Ledger.OriginalPositiveCenterUnrestrictedBarrier
import Collatz.Community.Ledger.OriginalPositiveCenterClocks
import Collatz.Community.Ledger.OriginalSignedWallInversePrice

/-! # The two-block donor price across the first thirty parent clocks

On the physical binary phase, every advanced endpoint has a positive
rational center. The full interval price first forces the odd block past
that center's ternary precision. A common primitive-root period then
separates the remaining halving exponents for all 62 choices jointly.
-/
namespace CollatzConjecture.OriginalPositiveCenterAdvancedDonorBarrier

open Function
open OriginalPositiveCenterReverse (arm base)
open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff clock_bound)
open OriginalPositiveCenterUnrestrictedBarrier (bounded_realization)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route)
open private exponent_eq from Collatz.Community.Ledger.OriginalPositiveCenterTwoBlockSparseBarrier
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks
local notation "T" => shortcutStep

abbrev Slot := Bool × Fin 31
private abbrev anchor : ℕ := 328092159
private def scale (a : Bool) : ℕ := if a then 9 else 1
private def den (z : Slot) := 2^z.2.val
/-- The endpoint and the slope on the binary reference. Successive
entries are verified against the ordinary shortcut step in `sample_eq`. -/
private def sample (a : Bool) (j : ℕ) : ℕ × ℕ := (if a then
  [
    (2952829430,9),(1476414715,9),(2214622073,27),(3321933110,81),
    (1660966555,81),(2491449833,243),(3737174750,729),(1868587375,729),
    (2802881063,2187),(4204321595,6561),(6306482393,19683),(9459723590,59049),
    (4729861795,59049),(7094792693,177147),(10642189040,531441),(5321094520,531441),
    (2660547260,531441),(1330273630,531441),(665136815,531441),(997705223,1594323),
    (1496557835,4782969),(2244836753,14348907),(3367255130,43046721),(1683627565,43046721),
    (2525441348,129140163),(1262720674,129140163),(631360337,129140163),(947040506,387420489),
    (473520253,387420489),(710280380,1162261467),(355140190,1162261467)]
  else
  [
    (328092159,1),(492138239,3),(738207359,9),(1107311039,27),
    (1660966559,81),(2491449839,243),(3737174759,729),(5605762139,2187),
    (8408643209,6561),(12612964814,19683),(6306482407,19683),(9459723611,59049),
    (14189585417,177147),(21284378126,531441),(10642189063,531441),(15963283595,1594323),
    (23944925393,4782969),(35917388090,14348907),(17958694045,14348907),(26938041068,43046721),
    (13469020534,43046721),(6734510267,43046721),(10101765401,129140163),(15152648102,387420489),
    (7576324051,387420489),(11364486077,1162261467),(17046729116,3486784401),(8523364558,3486784401),
    (4261682279,3486784401),(6392523419,10460353203),(9588785129,31381059609)] : List (ℕ × ℕ)).getD j (0,0)

private theorem sample_eq (a : Bool) {j : ℕ} (bound : j≤30) :
    T^[j] (arm a anchor)=(sample a j).1 ∧
    scale a*shortcutSlope j (arm a anchor)=(sample a j).2 := by
  have next : ∀ side : Bool, ∀ i : Fin 30, sample side (i.val+1)=
      (T (sample side i).1,(sample side i).2*shortcutSlope 1 (sample side i).1) := by decide +kernel
  induction j with
  | zero => cases a <;> decide +kernel
  | succ j ih =>
    obtain ⟨x,s⟩:=ih (by omega)
    have eqn:=next a ⟨j,by omega⟩
    change sample a (j+1)=(T (sample a j).1,(sample a j).2*shortcutSlope 1 (sample a j).1) at eqn
    rw [eqn]
    constructor
    · rw [iterate_succ_apply',x]
    · rw [shortcutSlope_add,←Nat.mul_assoc,s,x]

private def coeff (z : Slot) := (sample z.1 z.2.val).2
private def ref (z : Slot) := (sample z.1 z.2.val).1
private def num (b : ℕ) (z : Slot) := den z*ref z+coeff z*b-coeff z*anchor

private def Table (b : ℕ) (z : Slot) : Prop :=
  den z*ref z+coeff z*b=coeff z*anchor+num b z ∧ den z≤coeff z ∧
    den z*b≤num b z ∧ num b z≤21*coeff z ∧ 0<num b z ∧ num b z≤2^40

private instance (b : ℕ) (z : Slot) : Decidable (Table b z) := by unfold Table;infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem table {b : ℕ} (sector : b=1 ∨ b=19) (z : Slot) : Table b z := by
  have checks : ∀ s a : Bool, ∀ j : Fin 31, Table (base s) (a,j) := by decide +kernel
  rcases sector with rfl|rfl
  · exact checks false z.1 z.2
  · exact checks true z.1 z.2

private theorem chart_arith {D V A b anchor R X S F G t P Y : ℕ}
    (center : D*V+A*b=A*anchor+R) (step : X=V+S*(F*(G*t)))
    (span : D*F=P) (slope : G*S=A) (input : Y=anchor+P*t) :
    D*X+A*b=A*Y+R := calc
  _=(D*V+A*b)+A*(P*t) := by rw [step,←span,←slope];ring
  _=(A*anchor+R)+A*(P*t) := congrArg (·+A*(P*t)) center
  _=_ := by rw [input];ring

private theorem arm_shift (a : Bool) {v P t : ℕ} (positive : 0<v) :
    arm a (v+P*t)=arm a v+P*(scale a*t) := by
  cases a with
  | false => change v+P*t=v+P*(1*t);rw [Nat.one_mul]
  | true =>
    change 9*(v+P*t)-1=9*v-1+P*(9*t)
    rw [Nat.mul_add,show P*(9*t)=9*(P*t) by ring]
    omega

private theorem geometric (a : Bool) {j p v Y : ℕ} (bound : j≤p) (positive : 0<v)
    (rem : Y%2^p=v) :
    2^j*T^[j] (arm a Y)+(scale a*shortcutSlope j (arm a v))*v=
      (scale a*shortcutSlope j (arm a v))*Y+2^j*T^[j] (arm a v) := by
  let t:=Y/2^p
  have input : Y=v+2^p*t := by
    have e:=Nat.mod_add_div Y (2^p)
    rw [rem] at e
    exact e.symm
  have first : arm a Y=arm a v+2^p*(scale a*t) :=
    (congrArg (arm a) input).trans (arm_shift a positive)
  have span : 2^j*2^(p-j)=(2:ℕ)^p := by rw [←pow_add,Nat.add_sub_of_le bound]
  let u:=2^(p-j)*(scale a*t)
  have mult : 2^p*(scale a*t)=2^j*u :=
    (congrArg (·*(scale a*t)) span.symm).trans (Nat.mul_assoc ..)
  have shifted : arm a Y=arm a v+2^j*u := first.trans (congrArg (arm a v+·) mult)
  have proj := (congrArg (T^[j]) shifted).trans (shortcutIterate_add_pow j (arm a v) u)
  exact chart_arith (D:=2^j) (V:=T^[j] (arm a v)) (A:=scale a*shortcutSlope j (arm a v))
    (b:=v) (anchor:=v) (R:=2^j*T^[j] (arm a v)) (X:=T^[j] (arm a Y))
    (S:=shortcutSlope j (arm a v)) (F:=2^(p-j)) (G:=scale a) (t:=t) (P:=2^p) (Y:=Y)
    (Nat.add_comm ..) proj span rfl input

private theorem adjust {x u y v p r : ℕ} (one : x+u=y+v) (two : v+p=u+r) : x+p=y+r := by omega

private theorem chart {b Y : ℕ} (sector : b=1 ∨ b=19) (binary : Y ≡ anchor [MOD 2^30]) (z : Slot) :
    den z*T^[z.2.val] (arm z.1 Y)+coeff z*b=coeff z*Y+num b z := by
  have bound : z.2.val≤30 := by have h:=z.2.isLt;omega
  have rem : Y%2^30=anchor := (show Y%2^30=anchor%2^30 from binary).trans
    (Nat.mod_eq_of_lt (by decide : anchor<(2:ℕ)^30))
  have eqn:=geometric z.1 (j:=z.2.val) bound (by decide : 0<anchor) rem
  obtain ⟨v,s⟩:=sample_eq z.1 bound
  change T^[z.2.val] (arm z.1 anchor)=ref z at v
  change scale z.1*shortcutSlope z.2.val (arm z.1 anchor)=coeff z at s
  rw [v,s] at eqn
  change den z*T^[z.2.val] (arm z.1 Y)+coeff z*anchor=coeff z*Y+den z*ref z at eqn
  exact adjust eqn (table sector z).1

/-- For zero optional repetitions of the earlier two rules, the initial
sparse parent is at most twice its physical terminal. -/
theorem original_size {d w B C Z Y : ℕ} (start : ExactChain d 0 w B C Z)
    (term : TerminalRun 0 Z Y) : B≤2*Y := by
  have bal:=OriginalSignedWallInversePrice.whole_balance (word:=[]) start term (.nil Y)
  change 328256967394537077627*Y+1843970207727240736123=295147905179352825856*B at bal
  have minY : 8≤Y := calc
    _≤127 := by decide
    _=Y%144 := term.profile.symm
    _≤_ := Nat.mod_le _ _
  have budget : 1843970207727240736123≤262038842964168574085*Y :=
    (by decide : 1843970207727240736123≤262038842964168574085*8).trans (Nat.mul_le_mul_left _ minY)
  have paid : 295147905179352825856*B≤295147905179352825856*(2*Y) := calc
    _=328256967394537077627*Y+1843970207727240736123 := bal.symm
    _≤328256967394537077627*Y+262038842964168574085*Y := Nat.add_le_add_left budget _
    _=_ := by ring
  exact Nat.le_of_mul_le_mul_left paid (by decide)

private theorem small_rate {n : ℕ} (small : n≤25) : 3^n≤32768*2^n := by interval_cases n <;> decide

/-- For a paid word, its projected positive numerator is strictly below
the full ternary denominator of the odd block. -/
private theorem projection_price {b Y c n m : ℕ} (sector : b=1 ∨ b=19)
    (scope : b≤Y) (binary : Y ≡ anchor [MOD 2^30]) (z : Slot)
    (price : 32768*(c+1)≤Y) (path : Route (word n m) c (T^[z.2.val] (arm z.1 Y))) :
    0<2^m*num b z+den z ∧ 2^m*num b z+den z<3^n ∧ 3*m<2*n ∧ 2^n≤Y := by
  let X:=T^[z.2.val] (arm z.1 Y)
  let D:=den z
  let A:=coeff z
  let R:=num b z
  obtain ⟨_,da,support,cap,_,_⟩:=table sector z
  change D≤A at da
  change D*b≤R at support
  change R≤21*A at cap
  have dp : 0<D := by dsimp only [D,den];positivity
  have bal:=chart sector binary z
  change D*X+A*b=A*Y+R at bal
  obtain ⟨t,ety⟩:=Nat.exists_eq_add_of_le scope
  have physical : D*X=A*t+R := by rw [ety,Nat.mul_add] at bal;omega
  have covered : D*Y≤D*X := by
    rw [physical,ety,Nat.mul_add];exact (Nat.add_le_add support (Nat.mul_le_mul_right t da)).trans_eq (Nat.add_comm ..)
  have xy : Y≤X := Nat.le_of_mul_le_mul_left covered dp
  obtain ⟨v,vp,ec,ex⟩:=block_iff.mp path
  change 3^n*v=2^m*X+1 at ex
  have grow:=Nat.le_mul_of_pos_left X (by positivity : 0<(2:ℕ)^m)
  have long : 26≤n := by
    by_contra! early
    have cheap:=Nat.mul_le_mul_right v (small_rate (by omega : n≤25))
    rw [Nat.mul_assoc,←ec] at cheap
    omega
  have jlo : z.2.val≤30 := by have :=z.2.isLt;omega
  have ds : D≤16*2^n := calc
    _≤2^(4+n) := Nat.pow_le_pow_right (by decide) (by omega)
    _=_ := pow_add (2:ℕ) 4 n
  have raw : 2^m*R+D≤22*(2^m*A) := by
    have up:=Nat.mul_le_mul_left (2^m) cap
    have aux:=da.trans (Nat.le_mul_of_pos_left A (by positivity : 0<(2:ℕ)^m))
    calc
      _≤2^m*(21*A)+(2^m*A) := Nat.add_le_add up aux
      _=_ := by ring
  have dv : D*v≤16*(c+1) := (Nat.mul_le_mul_right v ds).trans_eq (by rw [Nat.mul_assoc,←ec])
  have slack : 22*(D*v)≤t := (Nat.mul_le_mul_left 22 dv).trans (by omega)
  have cut : 2^m*R+D<3^n := Nat.lt_of_mul_lt_mul_right <| calc
    (2^m*R+D)*(D*v)≤(22*(2^m*A))*(D*v) := Nat.mul_le_mul_right _ raw
    _=(2^m*A)*(22*(D*v)) := by ring
    _≤(2^m*A)*t := Nat.mul_le_mul_left _ slack
    _≤2^m*(D*X) := by rw [physical,Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    _<D*(2^m*X+1) := by rw [Nat.mul_add,Nat.mul_one,show 2^m*(D*X)=D*(2^m*X) by ring];omega
    _=3^n*(D*v) := by rw [←ex];ring
  have cp : c<X := by omega
  have source : 2^n≤c+1 := ec ▸ Nat.le_mul_of_pos_right _ vp
  exact ⟨by change 0<2^m*R+D;omega,cut,clock_bound cp path,by omega⟩

private def Possible (b : ℕ) (z : Slot) (H : ℕ) :=
  ∃ m≤12*H, 3^(H+1)∣num b z*2^m+den z

private theorem shadow {b Y c n m H : ℕ} (sector : b=1 ∨ b=19) (scope : b≤Y)
    (binary : Y ≡ anchor [MOD 2^30]) (near : Y ≡ b [MOD 3^(H+2)]) (z : Slot)
    (price : 32768*(c+1)≤Y) (path : Route (word n m) c (T^[z.2.val] (arm z.1 Y)))
    (size : Y≤2^(12*H)) : Possible b z H := by
  let X:=T^[z.2.val] (arm z.1 Y)
  have aff:=chart sector binary z
  have refMod : den z*X ≡ num b z [MOD 3^(H+2)] := by
    apply Nat.ModEq.add_right_cancel' (coeff z*b)
    change den z*T^[z.2.val] (arm z.1 Y)+coeff z*b ≡ _ [MOD _]
    rw [aff,Nat.add_comm (num b z)]
    exact (near.mul_left (coeff z)).add_right (num b z)
  obtain ⟨v,vp,_,eqn⟩:=block_iff.mp path
  change 3^n*v=2^m*X+1 at eqn
  have proj : num b z*2^m+den z ≡ den z*(3^n*v) [MOD 3^(H+2)] := by
    rw [eqn,Nat.mul_add,Nat.mul_one,Nat.mul_comm (num b z),
      show den z*(2^m*X)=2^m*(den z*X) by ring]
    exact (refMod.symm.mul_left (2^m)).add_right (den z)
  have div {s : ℕ} (one : s≤n) (two : s≤H+2) : 3^s∣num b z*2^m+den z :=
    Nat.modEq_zero_iff_dvd.mp ((proj.of_dvd (pow_dvd_pow 3 two)).trans
      (Nat.modEq_zero_iff_dvd.mpr (((pow_dvd_pow 3 one).trans (dvd_mul_right _ _)).mul_left (den z))))
  obtain ⟨pos,small,clock,lower⟩:=projection_price sector scope binary z price path
  rw [Nat.mul_comm (2^m)] at pos small
  have k : H<n := by by_contra! low;exact small.not_ge (Nat.le_of_dvd pos (div (by omega) (by omega)))
  have nb:=(Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (lower.trans size)
  exact ⟨m,by omega,div (by omega) (by omega)⟩

private theorem exp_floor {b H m : ℕ} (sector : b=1 ∨ b=19) (z : Slot) (deep : 100≤H)
    (dv : 3^(H+1)∣num b z*2^m+den z) : H < m := by
  have limit : (2^40+2^30)*2^H<3^(H+1) := by
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le deep
    calc
      _=((2^40+2^30)*2^100)*2^t := by rw [pow_add];ring
      _<3^101*2^t := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
      _≤3^101*3^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _=_ := by rw [←pow_add,show 101+t=100+t+1 by omega]
  obtain ⟨_,_,_,_,_,cap⟩:=table sector z
  have denom : den z≤2^30 := Nat.pow_le_pow_right (by decide) (by have :=z.2.isLt;omega)
  have dp : 0<den z := by dsimp only [den];positivity
  have size:=Nat.le_of_dvd (by omega : 0<num b z*2^m+den z) dv
  by_contra! small
  have contradiction : num b z*2^m+den z≤(2^40+2^30)*2^H := calc
    _≤2^40*2^H+2^30*2^H := Nat.add_le_add
      (Nat.mul_le_mul cap (Nat.pow_le_pow_right (by decide) small))
      (denom.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    _=_ := (Nat.add_mul ..).symm
  exact limit.not_ge (size.trans contradiction)

private theorem exclusive {b h u v : ℕ} (sector : b=1 ∨ b=19) (z : Slot) (start : 100≤h)
    (baseLo : h≤u) (gap : 12*u≤v) (period : 12*v<2*3^h) :
    ¬(Possible b z u ∧ Possible b z v) := by
  rintro ⟨⟨i,ic,iD⟩,⟨j,jc,jD⟩⟩
  have reduce {m n : ℕ} (hn : h≤n) (cond : 3^(n+1)∣num b z*2^m+den z) :
      num b z*2^m+den z ≡ 0 [MOD 3^(h+1)] :=
    Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 3 (by omega)).trans cond)
  have mod:=Nat.ModEq.add_right_cancel' (den z) ((reduce baseLo iD).trans (reduce (by omega) jD).symm)
  have unit : ¬3∣num b z := by
    intro bad
    have div : 3∣num b z*2^i+den z := (show 3^1∣3^(u+1) from pow_dvd_pow 3 (by omega)).trans iD
    have dd : 3∣den z := (Nat.dvd_add_iff_right (bad.mul_right (2^i))).mpr div
    exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow dd)
  have powers:=Nat.ModEq.cancel_left_of_coprime (Nat.prime_three.coprime_iff_not_dvd.mpr unit |>.pow_left _) mod
  have same:=exponent_eq powers (by omega) (by omega)
  have later:=exp_floor sector z (by omega) jD
  omega

private def level (h : ℕ) (i : Fin 63) := 32^i.val*h

private theorem period_bound {h : ℕ} (deep : 512≤h) : 12*(32^62*h)<2*3^h := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le deep
  have enough : t+1≤2^t := Nat.lt_two_pow_self (n:=t)
  have linear : 512+t≤512*2^t := by have :=Nat.mul_le_mul_left 512 enough;omega
  calc
    _≤12*(32^62*(512*2^t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ linear)
    _=(12*(32^62*512))*2^t := by ring
    _<(2*3^512)*2^t := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
    _≤(2*3^512)*3^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _=_ := by rw [pow_add,Nat.mul_assoc]

/-- Among 63 separated depths, the 62 committed parent advances cannot
each occupy a different depth and still cover all of them. -/
private theorem clear {h b : ℕ} (deep : 512≤h) (sector : b=1 ∨ b=19) :
    ∃ i : Fin 63, ∀ z : Slot, ¬Possible b z (level h i) := by
  classical
  by_contra none
  have every (i : Fin 63) : ∃ z : Slot, Possible b z (level h i) := by
    by_contra! no
    exact none ⟨i,no⟩
  choose f good using every
  obtain ⟨i,j,distinct,equal⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by simp [Slot])
  have conflict {i j : Fin 63} (before : i<j) (same : f i=f j) : False := by
    have start : h≤level h i := Nat.le_mul_of_pos_left _ (by positivity : 0<(32:ℕ)^i.val)
    have grow : 12*level h i≤level h j := calc
      _≤32*(32^i.val*h) := Nat.mul_le_mul_right _ (by decide : 12≤32)
      _=32^(i.val+1)*h := by rw [pow_succ',Nat.mul_assoc]
      _≤_ := Nat.mul_le_mul_right h (Nat.pow_le_pow_right (by decide) (show i.val+1≤j.val from before))
    have hi : 12*level h j<2*3^h := calc
      _≤12*(32^62*h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right h
        (Nat.pow_le_pow_right (by decide) (by have :=j.isLt;omega)))
      _<_ := period_bound deep
    exact exclusive sector (f j) (by omega) start grow hi ⟨same ▸ good i,good j⟩
  rcases lt_or_gt_of_ne distinct with one|two
  · exact conflict one equal
  · exact conflict two equal.symm

/-- For any fixed physical grade and prescribed ordinary separation, one
genuine original sparse history has no interval-priced positive two-block
donor into any of the first 31 points of either terminal arm. -/
theorem genuine (d N L h₀ b : ℕ) (deep : 244≤d) (sector : b=1 ∨ b=19) :
    ∃ H≥h₀, ∃ w B C Z Y, Odd w ∧ L<w ∧ L<B ∧ L<Y ∧ 3^(H+2)≤Y ∧ B≤2^(12*H) ∧ S B ∧ S C ∧
      ExactChain d 0 w B C Z ∧ Apart B (N+52) ∧ TerminalRun 0 Z Y ∧ Apart Y N ∧
      Y ≡ 328092159 [MOD 2^30] ∧ Y ≡ b [MOD 3^(H+2)] ∧
      ∀ (a : Bool) {j c n m : ℕ}, j≤30 → 0<c → 196609*c≤B →
        ¬Route (word n m) c (T^[j] (arm a Y)) := by
  let h:=1024+2*(d+N+L+h₀)
  obtain ⟨i,none⟩:=clear (h:=h) (by dsimp only [h];omega) sector
  let H:=level h i
  have large : 1024+2*(d+N+L+h₀)≤H := Nat.le_mul_of_pos_left _ (by positivity : 0<(32:ℕ)^i.val)
  obtain ⟨w,B,C,Z,Y,odd,far,minY,ysmall,size,sB,sC,first,late,last,binary,near⟩:=
    bounded_realization d 0 0 H b deep sector (by omega)
  have HL : H<3^(H+2) := (H.lt_pow_self (by decide : 1<(3:ℕ))).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have delayed : Apart B (N+52) := fun i hi j hj=>late i (by omega) j (by omega)
  refine ⟨H,by omega,w,B,C,Z,Y,odd,by omega,by omega,by omega,minY,size,sB,sC,first,delayed,last,
    (prefix_replay first last).apart delayed,binary,near,?_⟩
  intro a j c n m before positive fee path
  have price:=original_size first last
  exact none (a,⟨j,by omega⟩) (shadow sector (by omega) binary near (a,⟨j,by omega⟩)
    (by omega : 32768*(c+1)≤Y) path (ysmall.le.trans size))

#print axioms original_size
#print axioms genuine
end CollatzConjecture.OriginalPositiveCenterAdvancedDonorBarrier
