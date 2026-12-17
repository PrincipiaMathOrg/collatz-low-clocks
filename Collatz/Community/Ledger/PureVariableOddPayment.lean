import Collatz.Community.Ledger.PureVariableOddContacts
import Collatz.Community.Ledger.PureVariableOddPhase
import Collatz.Community.Ledger.PureUpperWalletTransfer

namespace CollatzConjecture.PureVariableOddPayment
open Function TriplingNineStackedThree
open private ordinary from Collatz.Community.Ledger.PureGradeReversal
open private parent_eq from Collatz.Community.Ledger.PureUpperWalletTransfer

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem witness (a d x v : ℕ) (cop : d.Coprime a) (dp : 0<d)
    (hx : 1619≤128*x) (e : 128*x*a=1619*a+v*d) :
    ∃ z, 128*x=1619+d*z ∧ v=a*z := by
  have eq : a*(128*x-1619)=d*v := by
    rw [Nat.mul_sub_left_distrib, mul_comm a (128*x), mul_comm a 1619,mul_comm d v]
    omega
  have hm : a*(128*x-1619) ≡ a*0 [MOD d] := by
    rw [eq,mul_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  obtain ⟨z,hz⟩ := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime cop hm)
  rw [hz,mul_left_comm a d] at eq
  exact ⟨z,by omega,(Nat.eq_of_mul_eq_mul_left dp eq).symm⟩

private theorem splitBuyer {d x w x₀ w₀ : ℕ} (dp : 0<d) (cop : Nat.Coprime 4096 d)
    (xl : x₀≤x) (a : 32∣x) (b : 32∣x₀)
    (hm : 128*x=1619+d*w) (h0 : 128*x₀=1619+d*w₀) :
    ∃ q, x=x₀+32*d*q ∧ w=w₀+4096*q := by
  have hle : d*w₀≤d*w := by omega
  have wl : w₀≤w := Nat.le_of_mul_le_mul_left hle dp
  have diff : 128*(x-x₀)=d*(w-w₀) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    omega
  have mod : d*(w-w₀) ≡ d*0 [MOD 4096] := by
    rw [←diff,mul_zero]
    apply Nat.modEq_zero_iff_dvd.mpr
    obtain ⟨q,hq⟩ := Nat.dvd_sub a b
    rw [hq]
    exact ⟨q, by ring⟩
  obtain ⟨q,qe⟩ := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime cop mod)
  rw [qe,show d*(4096*q)=128*(32*d*q) by ring] at diff
  exact ⟨q,by omega,by omega⟩

private theorem pureRow (t : ℕ) : (2^(812+66*t)-12)%576=244 := by
  have e := parent_eq t
  change MixedBundleHeight.parent t 0 = _ at e
  unfold MixedBundleTrajectory.B MixedBundleTrajectory.a MixedBundleHeight.grade at e
  have n : 11*(73+6*t)+9=812+66*t := by omega
  rw [n,mul_one] at e
  rw [←e]
  exact MixedBundleHeight.row t 0

private theorem priceTransfer {h b c : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (br : b%576=244) (cr : c%9216=667 ∨ c%9216=91)
    (pos : 0<c) (small : c<b)
    (l : shortcutStep^[32+h] (9*c-1)=shortcutStep^[5] b)
    (u : shortcutStep^[31+h] c=shortcutStep^[4] (9*b-1)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P b → (P b ↔ P (9*b-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P b → (P b ↔ P (9*b-1))) := by
  have row : c%144=91 := by rcases cr with hh|hh <;> omega
  have idx : c/144%8≠5 := by rcases cr with hh|hh <;> omega
  have mark : c%9216≠1819 := by rcases cr with hh|hh <;> omega
  have dv64 : ¬64∣3*c-1 := by
    rintro ⟨q,hq⟩
    rcases cr with hh|hh <;> omega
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
  have lo := ordinary inv 5 b
  rw [←l] at lo
  have lo' := lo.trans (ordinary inv (32+h) (9*c-1)).symm
  have up := ordinary inv 4 (9*b-1)
  rw [←u] at up
  have up' := (ordinary inv (31+h) c).trans up.symm
  have pay (q : P c ↔ P (9*c-1)) := lo'.trans (q.symm.trans up')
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

private theorem smallRank {D A L Y x c : ℕ} (xl : 12≤x)
    (bound : A≤D) (eq : A*x=1619*Y+D*c+L) (eA : A=128*Y) (yp : 0<Y) :
    D*c<A*(x-12) ∧ c<x-12 := by
  have cut : A*(x-12)=A*x-1536*Y := by
    rw [Nat.mul_sub_left_distrib,eA,show 128*Y*12=1536*Y by ring]
  have h : D*c<A*(x-12) := by rw [cut];omega
  have hc : A*c<A*(x-12) := (Nat.mul_le_mul_right c bound).trans_lt h
  exact ⟨h,Nat.lt_of_mul_lt_mul_left hc⟩

private theorem addr (H L n n₀ : ℕ) (cop : Nat.Coprime 1024 (9*H))
    (hn₀ : n₀<1024) (d : 1024∣H*(1+9*n)+L) (b : 1024∣H*(1+9*n₀)+L) :
    (1+9*n)%9216=1+9*n₀ := by
  have hs := (Nat.modEq_zero_iff_dvd.mpr d).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  have hh : (9*H)*n+(H+L) ≡ (9*H)*n₀+(H+L) [MOD 1024] := by
    convert hs using 1 <;> ring
  have he : (9*H)*n ≡ (9*H)*n₀ [MOD 1024] := by
    first
    | exact Nat.ModEq.add_right_cancel' _ hh
    | exact Nat.ModEq.add_right_cancel hh
    | exact Nat.ModEq.add_right_cancel' hh
  have nn₁ : n%1024=n₀%1024 := Nat.ModEq.cancel_left_of_coprime cop he
  have nn : n%1024=n₀ := nn₁.trans (Nat.mod_eq_of_lt hn₀)
  have dec := Nat.mod_add_div n 1024
  rw [nn] at dec
  omega

def raw (H L v h t n : ℕ) : Prop :=
  let X := 2^(812+66*t)
  128*X*2^(20+h)=1619*2^(20+h)+(H*(1+9*n)+L)*3^(v+h)

def Receipt (h t : ℕ) : Prop :=
  let B := (2:ℕ)^(812+66*t)-12
  ∃ C, 0<C ∧ 3^(21+h)*C<2^(27+h)*B ∧
    ∀ {P : ℕ → Prop}, (∀ n,P n ↔ P (shortcutStep n)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1)))

private theorem fromRaw (H L v w₀ n₀ h t n : ℕ)
    (hd : H*3^v=3^21) (hw : 128*294937312=1619+3^v*w₀)
    (copq : Nat.Coprime 4096 (3^v)) (copc : Nat.Coprime 1024 (9*H))
    (hn : n₀<1024) (hd0 : 1024∣H*(1+9*n₀)+L)
    (ad : 1+9*n₀=667 ∨ 1+9*n₀=91)
    (contacts : ∀ c z q : ℕ, c%9216=1+9*n₀ →
      H*c+L=2^(20+h)*z → 3^h*z=w₀+4096*q →
      let b := 294937300+32*3^v*q
      shortcutStep^[32+h] (9*c-1)=shortcutStep^[5] b ∧
      shortcutStep^[31+h] c=shortcutStep^[4] (9*b-1))
    (e : raw H L v h t n) : Receipt h t := by
  let X := (2:ℕ)^(812+66*t)
  let C := 1+9*n
  let Y := (2:ℕ)^(20+h)
  let D := (3:ℕ)^(v+h)
  change 128*X*Y=1619*Y+(H*C+L)*D at e
  have large : 294937312≤X := (by decide +kernel : 294937312≤(2:ℕ)^812).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  have mult : 32∣X := pow_dvd_pow 2 (by omega : 5≤812+66*t)
  have hx : 1619≤128*X := by omega
  have dp : 0<D := by unfold D; positivity
  have yp : 0<Y := by unfold Y; positivity
  have cp : Nat.Coprime D Y :=
    (((by decide : Nat.Coprime 3 2).pow_left (v+h)).pow_right (20+h))
  obtain ⟨z, xz, cz⟩ := witness Y D X (H*C+L) cp dp hx e
  have hdv : 1024∣H*C+L := by
    rw [cz]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 10≤20+h)) _
  have ca := addr H L n n₀ copc hn hdv hd0
  have hxw : 128*X=1619+3^v*(3^h*z) := by
    rw [xz]
    unfold D
    rw [pow_add,mul_assoc]
  obtain ⟨q,xq,zq⟩ := splitBuyer (by positivity : 0<(3:ℕ)^v) copq large mult
    (by decide : 32∣294937312) hxw hw
  obtain ⟨l,u⟩ := contacts C z q ca cz zq
  have bq : X-12=294937300+32*3^v*q := by rw [xq];omega
  rw [←bq] at l u
  have dy : 128*Y=(2:ℕ)^(27+h) := by
    unfold Y
    rw [show 27+h=7+(20+h) by omega,pow_add 2 7 (20+h)]
    rfl
  have tri : H*D=(3:ℕ)^(21+h) := by
    unfold D
    rw [pow_add,←mul_assoc,hd,←pow_add]
  have paidEq : (128*Y)*X=1619*Y+(H*D)*C+L*D := by
    calc
      _ = 128*X*Y := by ring
      _ = _ := e.trans (by ring)
  have st : 128*Y≤H*D := by
    rw [dy,tri,pow_add,pow_add]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) h)
  obtain ⟨rs,cs⟩ := smallRank (by omega : 12≤X) st
    paidEq rfl yp
  rw [tri,dy] at rs
  unfold Receipt
  refine ⟨C,by unfold C;omega,rs,?_⟩
  intro P inv
  refine priceTransfer inv (pureRow t) ?_ (by unfold C;omega) cs l u
  rw [ca]
  exact ad

private theorem rawProgressions (H L v h : ℕ) (hd : H*3^v=3^21)
    (hb : (H+L)*3^v≤2^812) (high : 2≤v) :
    ∃ t₀<3^(21+h), ∀ t, t ≡ t₀ [MOD 3^(21+h)] → h≤t →
      ∃ n, raw H L v h t n := by
  let Y := (2:ℕ)^(20+h)
  let D := (3:ℕ)^(v+h)
  let target := 1619*Y+(H+L)*D
  have dy : (2:ℕ)^839 ≡ 1619*2^20 [MOD 9] := by decide +kernel
  have dym := dy.mul_right (2^h)
  rw [←pow_add,mul_assoc,←pow_add] at dym
  have dis : (H+L)*D ≡ 0 [MOD 9] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 2≤v+h)) _
  have bg : (2:ℕ)^(839+h) ≡ target [MOD 9] := by
    exact dym.trans (by simpa [target,Y] using (dis.add_left (1619*Y)).symm)
  obtain ⟨t₀,bt,all⟩ := PureVariableOddPhase.phase (21+h) (839+h) target bg
  refine ⟨t₀,bt,?_⟩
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
  have huge : 1619≤X := (by decide +kernel : 1619≤(2:ℕ)^812).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  have yp : 1≤Y := Nat.succ_le_of_lt (by unfold Y; positivity : 0<Y)
  have first : (H+L)*D≤X := by
    unfold D
    rw [pow_add,←mul_assoc]
    exact (Nat.mul_le_mul_right _ hb).trans bX
  have enough : target≤128*X*Y := by
    unfold target
    calc
      _ ≤ X*Y+X*Y := Nat.add_le_add (Nat.mul_le_mul_right _ huge)
        (first.trans (by simpa using Nat.mul_le_mul_left X yp))
      _ = 2*(X*Y) := by ring
      _ ≤ 128*(X*Y) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  have ep : (2:ℕ)^(839+h+66*t)=128*X*Y := by
    unfold X Y
    rw [show 839+h+66*t=(7+(812+66*t))+(20+h) by omega,pow_add,pow_add]
    rfl
  have em : (3:ℕ)^(21+h+2)=9*H*D := by
    unfold D
    calc
      (3:ℕ)^(21+h+2)=3^21*3^h*9 := by rw [pow_add,pow_add]; rfl
      _ = 9*H*3^(v+h) := by rw [←hd,pow_add];ring
  have m := (all t mt).symm
  rw [ep,em] at m
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_exists_eq_add enough).mp m
  refine ⟨n,?_⟩
  change 128*X*Y=1619*Y+(H*(1+9*n)+L)*D
  calc
    _ = target+(9*H*D)*n := by first | exact hn | exact hn.symm | simpa [mul_comm] using hn
    _ = _ := by unfold target; ring

theorem progressions667 (h : ℕ) :
    ∃ t₀<3^(21+h), ∀ t, t ≡ t₀ [MOD 3^(21+h)] → h≤t → Receipt h t := by
  obtain ⟨t₀,h₀,all⟩ := rawProgressions 729 1181 15 h (by decide +kernel)
    (by decide +kernel) (by decide)
  refine ⟨t₀,h₀,?_⟩
  intro t mt ht
  obtain ⟨n,he⟩ := all t mt ht
  exact fromRaw 729 1181 15 2631 74 h t n (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun c z q ca ez sp => PureVariableOddContacts.crossed667 h c z q ca ez sp) he

theorem progressions91 (h : ℕ) :
    ∃ t₀<3^(21+h), ∀ t, t ≡ t₀ [MOD 3^(21+h)] → h≤t → Receipt h t := by
  obtain ⟨t₀,h₀,all⟩ := rawProgressions 243 415 16 h (by decide +kernel)
    (by decide +kernel) (by decide)
  refine ⟨t₀,h₀,?_⟩
  intro t mt ht
  obtain ⟨n,he⟩ := all t mt ht
  exact fromRaw 243 415 16 877 10 h t n (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun c z q ca ez sp => PureVariableOddContacts.crossed91 h c z q ca ez sp) he

#print axioms progressions667
#print axioms progressions91

def SmallReceipt (M t : ℕ) : Prop :=
  let B := (2:ℕ)^(812+66*t)-12
  ∃ C, 0<C ∧ M*C<B ∧
    ∀ {P : ℕ → Prop}, (∀ n,P n ↔ P (shortcutStep n)) →
      (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1)))

private theorem shrink (M : ℕ) : M*2^(27+2*M) ≤ 3^(21+2*M) := by
  have hM : M<(2:ℕ)^M := Nat.lt_pow_self (by decide)
  have e : (2:ℕ)^M*2^(2*M)=8^M := by
    rw [←pow_add,show M+2*M=3*M by omega,pow_mul]
    rfl
  have f : (3:ℕ)^(2*M)=9^M := by rw [pow_mul];rfl
  have reach : M*2^(2*M)≤3^(2*M) := by
    refine (Nat.mul_le_mul_right _ hM.le).trans ?_
    rw [e,f]
    exact Nat.pow_le_pow_left (by decide) M
  calc
    _ = 2^27*(M*2^(2*M)) := by rw [pow_add];ring
    _ ≤ 3^21*(3^(2*M)) := Nat.mul_le_mul (by decide +kernel) reach
    _ = _ := (pow_add ..).symm

private theorem atMargin (M t : ℕ) (h : Receipt (2*M) t) : SmallReceipt M t := by
  obtain ⟨C,pos,small,pay⟩ := h
  refine ⟨C,pos,?_,pay⟩
  have le := Nat.mul_le_mul_right C (shrink M)
  have lt := le.trans_lt small
  rw [show (M*2^(27+2*M))*C=2^(27+2*M)*(M*C) by ring] at lt
  exact Nat.lt_of_mul_lt_mul_left lt

theorem margin667 (M : ℕ) :
    ∃ t₀<3^(21+2*M), ∀ t, t ≡ t₀ [MOD 3^(21+2*M)] → 2*M≤t → SmallReceipt M t := by
  obtain ⟨t₀, ht₀, all⟩ := progressions667 (2*M)
  exact ⟨t₀, ht₀, fun t ht hl => atMargin M t (all t ht hl)⟩

theorem margin91 (M : ℕ) :
    ∃ t₀<3^(21+2*M), ∀ t, t ≡ t₀ [MOD 3^(21+2*M)] → 2*M≤t → SmallReceipt M t := by
  obtain ⟨t₀, ht₀, all⟩ := progressions91 (2*M)
  exact ⟨t₀, ht₀, fun t ht hl => atMargin M t (all t ht hl)⟩

#print axioms margin667
#print axioms margin91

end CollatzConjecture.PureVariableOddPayment
