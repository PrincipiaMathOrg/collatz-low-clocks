import Collatz.Community.Ledger.PureSparseJointDonors

namespace CollatzConjecture.PureSparseJointResidues
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (C)
open PureSparseJointDonors (nested_joint)
open PureEvenLowerDonor (lower_donor)
open PureMersenneUpperDonor (upper_contact)
open private affine from Collatz.Community.Ledger.PureIntegerRelayTail
open private power_shape from Collatz.Community.Ledger.PureMersenneMergePackets
open private fold_cert from Collatz.Community.Ledger.PureUpperMersenneEntry
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
abbrev W := EvenCoverActualParent.W

/-- A short equal-clock pair of prepared contacts with sufficient
room to buy the upper donor below the lower donor's own wallet. -/
def Ready (t : ℕ) : Prop :=
  ∃ n H J h : ℕ, 20≤n ∧ n≤24 ∧ n%2=0 ∧ n+64≤a t ∧
    H≤49 ∧ 2≤J ∧ J≤30 ∧ h%2=1 ∧ 64≤h+1 ∧
    h+1+18+n≤a t ∧ h≤b t+4 ∧
    shortcutStep^[H] (3^(a t-n)-1)=shortcutStep^[H] (3^(a t-4)-1) ∧
    shortcutStep^[J] (3^(b t)-17)=shortcutStep^[J] (3^h-1)

theorem Ready.receipt {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (p : Ready t) (below : TriplingAgreementBelowWith W P (B t)) :
    ∃ l u : ℕ, W u<W l ∧ W l<W (B t) ∧ (P (B t) ↔ P (9*B t-1)) := by
  obtain ⟨n,H,J,h,hn,_,even,lowroom,_,hj,_,odd,he,room,_,lo,hi⟩ := p
  exact ⟨C (a t-n),C (h+1),nested_joint inv t n H J h hn even lowroom hj odd he room lo hi below⟩

/-- Real physical contacts, not merely comparison of labels.
Both donors have the exact original tariff; the upper donor is
smaller by at least 2^(272+24*t). -/
theorem Ready.physical {t : ℕ} (p : Ready t) :
    ∃ l u cl pl cu pu : ℕ, 0<l ∧ 0<u ∧ l%9=1 ∧ u%9=1 ∧
      W l=81000*l ∧ W u=81000*u ∧ 4*l<B t ∧
      2^(272+24*t)*u<B t ∧ cl≤a t+45 ∧ pl≤a t+49 ∧
      shortcutStep^[cl] l=shortcutStep^[pl] (B t) ∧
      shortcutStep^[cu] u=shortcutStep^[pu] (9*B t-1) := by
  obtain ⟨n,H,J,h,hn,_,even,lowroom,hH,hj,_,odd,he,room,hb,lo,hi⟩ := p
  let e := a t-n
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  obtain ⟨lp,lu,lf,ls,clock,lc⟩ := lower_donor t n H hn even lowroom lo
  obtain ⟨up,uu,uf,us,cu,pu,uc⟩ := upper_contact t J h hj odd he (by omega) hi
  have lpw : (2:ℕ)^2≤2^(n-18) := Nat.pow_le_pow_right (by decide) (by omega)
  have ls' : 4*C e<B t := (Nat.mul_le_mul_right (C e) lpw).trans_lt ls
  have upw : (2:ℕ)^(272+24*t)≤2^(a t-(h+1)-18) := by
    apply Nat.pow_le_pow_right (by decide)
    unfold a b at *
    omega
  have us' : 2^(272+24*t)*C (h+1)<B t :=
    (Nat.mul_le_mul_right _ upw).trans_lt us
  have clk : cl+e+H-pl≤a t+H-4 := clock
  exact ⟨C e,C (h+1),cl+e+H-pl,a t+H,cu,pu,lp,up,lu,uu,lf,uf,ls',us',
    by omega,by omega,lc,uc⟩

private theorem lower_11996833040 (t : ℕ) (phase : t%34359738368=11996833040) :
    shortcutStep^[38] (3^(a t-20)-1)=shortcutStep^[38] (3^(a t-4)-1) := by
  have ph : (a t-20)%68719476736=35876737336 := by unfold a;omega
  have base : (3:ℕ)^35876737336 ≡ 242113272673 [MOD 2^38] :=
    fold_cert 38 [true,false,false,false,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,false,false,true,false,false,false,true,false,false,true,true,true,false,false,false] 35876737336 242113272673 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^68719476736 ≡ 1 [MOD 2^38] :=
    fold_cert 38 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 68719476736 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 38 68719476736 35876737336 242113272673 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=242113272672+2^38*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=10422182499151555232+2^38*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 38 242113272672 1 1023723335 1162261467 (by decide +kernel) (by decide +kernel) z,
    affine 38 10422182499151555232 43046721 1023723335 1162261467 (by decide +kernel) (by decide +kernel) z]

private theorem upper_11996833040 (t : ℕ) (phase : t%34359738368=11996833040) :
    shortcutStep^[30] (3^(b t)-17)=shortcutStep^[30] (3^(b t+4)-1) := by
  have ph : (b t)%268435456=13637285 := by unfold b;omega
  have base : (3:ℕ)^13637285 ≡ 1064405619 [MOD 2^30] :=
    fold_cert 30 [true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true] 13637285 1064405619 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^268435456 ≡ 1 [MOD 2^30] :=
    fold_cert 30 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 268435456 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 30 268435456 13637285 1064405619 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1064405602+2^30*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+4)-1=86216855138+2^30*(81*z) := by
    rw [show b t+4=(b t)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 30 1064405602 1 4741382 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 30 86216855138 81 4741382 4782969 (by decide +kernel) (by decide +kernel) z]

private theorem ready_0 (t : ℕ) (phase : t%34359738368=11996833040) : Ready t := by
  refine ⟨20,38,30,(b t+4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_11996833040 t phase,upper_11996833040 t phase⟩

private theorem lower_595522077393 (t : ℕ) (phase : t%1099511627776=595522077393) :
    shortcutStep^[43] (3^(a t-20)-1)=shortcutStep^[43] (3^(a t-4)-1) := by
  have ph : (a t-20)%2199023255552=1921061764346 := by unfold a;omega
  have base : (3:ℕ)^1921061764346 ≡ 507547689321 [MOD 2^43] :=
    fold_cert 43 [true,true,false,true,true,true,true,true,true,false,true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true,true,true,true,true,false,true,false] 1921061764346 507547689321 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2199023255552 ≡ 1 [MOD 2^43] :=
    fold_cert 43 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 2199023255552 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 43 2199023255552 1921061764346 507547689321 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=507547689320+2^43*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=21848263776395766440+2^43*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 43 507547689320 1 201192662 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 43 21848263776395766440 43046721 201192662 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_595522077393 (t : ℕ) (phase : t%1099511627776=595522077393) :
    shortcutStep^[28] (3^(b t)-17)=shortcutStep^[28] (3^(b t-4)-1) := by
  have ph : (b t-4)%67108864=50985035 := by unfold b;omega
  have base : (3:ℕ)^50985035 ≡ 122364667 [MOD 2^28] :=
    fold_cert 28 [true,true,false,false,false,false,true,false,false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,false,true,true] 50985035 122364667 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^67108864 ≡ 1 [MOD 2^28] :=
    fold_cert 28 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 67108864 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 28 67108864 50985035 122364667 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=9911538010+2^28*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=122364666+2^28*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 28 9911538010 81 2180288 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 28 122364666 1 2180288 4782969 (by decide +kernel) (by decide +kernel) z]

private theorem ready_1 (t : ℕ) (phase : t%1099511627776=595522077393) : Ready t := by
  refine ⟨20,43,28,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_595522077393 t phase,upper_595522077393 t phase⟩

private theorem ready_2 (t : ℕ) (phase : t%70368744177664=2592684709378) : Ready t := by
  refine ⟨24,49,29,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,PureSparseJointDonors.lower_2592684709378 t phase,PureSparseJointDonors.upper_2592684709378 t phase⟩

private theorem ready_3 (t : ℕ) (phase : t%70368744177664=70084682970419) : Ready t := by
  refine ⟨22,49,12,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,PureSparseJointDonors.lower_70084682970419 t phase,PureSparseJointDonors.upper_70084682970419 t phase⟩

private theorem lower_7770590220 (t : ℕ) (phase : t%34359738368=7770590220) :
    shortcutStep^[38] (3^(a t-22)-1)=shortcutStep^[38] (3^(a t-4)-1) := by
  have ph : (a t-22)%68719476736=31822618158 := by unfold a;omega
  have base : (3:ℕ)^31822618158 ≡ 101939797497 [MOD 2^38] :=
    fold_cert 38 [true,true,true,false,true,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,false,true,false,true,true,true,false] 31822618158 101939797497 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^68719476736 ≡ 1 [MOD 2^38] :=
    fold_cert 38 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 68719476736 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 38 68719476736 31822618158 101939797497 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=101939797496+2^38*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=39493566194848716032+2^38*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 38 101939797496 1 1293090812 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 38 39493566194848716032 387420489 1293090812 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_7770590220 (t : ℕ) (phase : t%34359738368=7770590220) :
    shortcutStep^[27] (3^(b t)-17)=shortcutStep^[27] (3^(b t)-1) := by
  have ph : (b t)%33554432=14384125 := by unfold b;omega
  have base : (3:ℕ)^14384125 ≡ 8743443 [MOD 2^27] :=
    fold_cert 27 [true,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true] 14384125 8743443 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^33554432 ≡ 1 [MOD 2^27] :=
    fold_cert 27 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 33554432 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 27 33554432 14384125 8743443 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=8743426+2^27*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=8743442+2^27*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 27 8743426 1 103862 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 27 8743442 1 103862 1594323 (by decide +kernel) (by decide +kernel) z]

private theorem ready_4 (t : ℕ) (phase : t%34359738368=7770590220) : Ready t := by
  refine ⟨22,38,27,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_7770590220 t phase,upper_7770590220 t phase⟩

private theorem lower_20469181053 (t : ℕ) (phase : t%34359738368=20469181053) :
    shortcutStep^[38] (3^(a t-20)-1)=shortcutStep^[38] (3^(a t-4)-1) := by
  have ph : (a t-20)%68719476736=45295892306 := by unfold a;omega
  have base : (3:ℕ)^45295892306 ≡ 38435045961 [MOD 2^38] :=
    fold_cert 38 [true,false,true,false,true,false,false,false,true,false,true,true,true,true,false,true,true,false,false,false,false,true,true,true,false,true,true,true,false,true,false,true,false,false,true,false] 45295892306 38435045961 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^68719476736 ≡ 1 [MOD 2^38] :=
    fold_cert 38 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 68719476736 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 38 68719476736 45295892306 38435045961 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=38435045960+2^38*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1654502700105343880+2^38*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 38 38435045960 1 487542707 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 38 1654502700105343880 43046721 487542707 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_20469181053 (t : ℕ) (phase : t%34359738368=20469181053) :
    shortcutStep^[26] (3^(b t)-17)=shortcutStep^[26] (3^(b t)-1) := by
  have ph : (b t)%16777216=7502471 := by unfold b;omega
  have base : (3:ℕ)^7502471 ≡ 7298699 [MOD 2^26] :=
    fold_cert 26 [true,true,true,false,false,true,false,false,true,true,true,true,false,true,false,true,false,false,false,false,true,true,true] 7502471 7298699 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^16777216 ≡ 1 [MOD 2^26] :=
    fold_cert 26 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 16777216 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 26 16777216 7502471 7298699 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=7298682+2^26*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=7298698+2^26*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 26 7298682 1 57800 531441 (by decide +kernel) (by decide +kernel) z,
    affine 26 7298698 1 57800 531441 (by decide +kernel) (by decide +kernel) z]

private theorem ready_5 (t : ℕ) (phase : t%34359738368=20469181053) : Ready t := by
  refine ⟨20,38,26,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_20469181053 t phase,upper_20469181053 t phase⟩

private theorem lower_45054994894 (t : ℕ) (phase : t%137438953472=45054994894) :
    shortcutStep^[40] (3^(a t-20)-1)=shortcutStep^[40] (3^(a t-4)-1) := by
  have ph : (a t-20)%274877906944=224850594356 := by unfold a;omega
  have base : (3:ℕ)^224850594356 ≡ 373606713873 [MOD 2^40] :=
    fold_cert 40 [true,true,false,true,false,false,false,true,false,true,true,false,true,false,false,false,true,false,false,false,true,true,true,true,false,false,true,false,true,false,false,false,true,true,false,true,false,false] 224850594356 373606713873 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^274877906944 ≡ 1 [MOD 2^40] :=
    fold_cert 40 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 274877906944 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 40 274877906944 224850594356 373606713873 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=373606713872+2^40*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=16082543975817860432+2^40*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 40 373606713872 1 1184786072 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 40 16082543975817860432 43046721 1184786072 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_45054994894 (t : ℕ) (phase : t%137438953472=45054994894) :
    shortcutStep^[25] (3^(b t)-17)=shortcutStep^[25] (3^(b t+4)-1) := by
  have ph : (b t)%8388608=7593425 := by unfold b;omega
  have base : (3:ℕ)^7593425 ≡ 26433219 [MOD 2^25] :=
    fold_cert 25 [true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,true,true,false,true,false,false,false,true] 7593425 26433219 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8388608 ≡ 1 [MOD 2^25] :=
    fold_cert 25 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 8388608 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 25 8388608 7593425 26433219 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=26433202+2^25*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+4)-1=2141090738+2^25*(81*z) := by
    rw [show b t+4=(b t)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 25 26433202 1 418655 531441 (by decide +kernel) (by decide +kernel) z,
    affine 25 2141090738 81 418655 531441 (by decide +kernel) (by decide +kernel) z]

private theorem ready_6 (t : ℕ) (phase : t%137438953472=45054994894) : Ready t := by
  refine ⟨20,40,25,(b t+4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_45054994894 t phase,upper_45054994894 t phase⟩

private theorem lower_15109618292215 (t : ℕ) (phase : t%35184372088832=15109618292215) :
    shortcutStep^[48] (3^(a t-20)-1)=shortcutStep^[48] (3^(a t-4)-1) := by
  have ph : (a t-20)%70368744177664=12072388799686 := by unfold a;omega
  have base : (3:ℕ)^12072388799686 ≡ 101880808083929 [MOD 2^48] :=
    fold_cert 48 [true,false,true,false,true,true,true,true,true,false,true,false,true,true,false,true,false,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,false,true,true,false] 12072388799686 101880808083929 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^70368744177664 ≡ 1 [MOD 2^48] :=
    fold_cert 48 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 70368744177664 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 48 70368744177664 12072388799686 101880808083929 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=101880808083928+2^48*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=4385634720843436246808+2^48*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 48 101880808083928 1 1262053262 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 48 4385634720843436246808 43046721 1262053262 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_15109618292215 (t : ℕ) (phase : t%35184372088832=15109618292215) :
    shortcutStep^[30] (3^(b t)-17)=shortcutStep^[30] (3^(b t-4)-1) := by
  have ph : (b t-4)%268435456=1711239 := by unfold b;omega
  have base : (3:ℕ)^1711239 ≡ 44684939 [MOD 2^30] :=
    fold_cert 30 [true,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,false,true,true,true] 1711239 44684939 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^268435456 ≡ 1 [MOD 2^30] :=
    fold_cert 30 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 268435456 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 30 268435456 1711239 44684939 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3619480042+2^30*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=44684938+2^30*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 30 3619480042 81 66350 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 30 44684938 1 66350 1594323 (by decide +kernel) (by decide +kernel) z]

private theorem ready_7 (t : ℕ) (phase : t%35184372088832=15109618292215) : Ready t := by
  refine ⟨20,48,30,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_15109618292215 t phase,upper_15109618292215 t phase⟩

/-- Each of eight grade residues contains a whole progression of
actual paired donor certificates with a common period 2^46. -/
theorem every_mod8 (i : ℕ) (hi : i<8) :
    ∃ r : ℕ, r%8=i ∧ ∀ v : ℕ, Ready (r+70368744177664*v) := by
  interval_cases i
  · refine ⟨11996833040,by decide,?_⟩
    intro v
    exact ready_0 _ (by omega)
  · refine ⟨595522077393,by decide,?_⟩
    intro v
    exact ready_1 _ (by omega)
  · refine ⟨2592684709378,by decide,?_⟩
    intro v
    exact ready_2 _ (by omega)
  · refine ⟨70084682970419,by decide,?_⟩
    intro v
    exact ready_3 _ (by omega)
  · refine ⟨7770590220,by decide,?_⟩
    intro v
    exact ready_4 _ (by omega)
  · refine ⟨20469181053,by decide,?_⟩
    intro v
    exact ready_5 _ (by omega)
  · refine ⟨45054994894,by decide,?_⟩
    intro v
    exact ready_6 _ (by omega)
  · refine ⟨15109618292215,by decide,?_⟩
    intro v
    exact ready_7 _ (by omega)

private theorem select_grade (N r R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 2) :
    ∃ q : ℕ, (r+2^46*q)%N=R%N := by
  let e (i : Fin N) : Fin N := ⟨(2^46*(i:ℕ)+r)%N,Nat.mod_lt _ hN⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hm : Nat.ModEq N (2^46*(x:ℕ)+r) (2^46*(y:ℕ)+r) := congrArg Fin.val hxy
    have he := (Nat.ModEq.add_right_cancel' r hm).cancel_left_of_coprime (hc.pow_right 46)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2
    (⟨R%N,Nat.mod_lt _ hN⟩ : Fin N)
  have hm : (2^46*(i:ℕ)+r)%N=R%N := congrArg Fin.val he
  exact ⟨i,by rw [add_comm];exact hm⟩

/-- Every grade residue modulo 8N, with N odd, contains a cofinal
progression of genuine lower and upper physical receipts. No
all-grade pointwise assertion is made. -/
theorem every_residue (N R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 2) :
    ∃ r : ℕ, r%8=R%8 ∧ r%N=R%N ∧ ∀ v : ℕ, Ready (r+2^46*N*v) := by
  obtain ⟨r,hr,hp⟩ := every_mod8 (R%8) (Nat.mod_lt _ (by decide))
  obtain ⟨q,hq⟩ := select_grade N r R hN hc
  have h8 : (r+2^46*q)%8=R%8 := by
    change (r+70368744177664*q)%8=R%8
    omega
  refine ⟨r+2^46*q,h8,hq,?_⟩
  intro v
  have eq : r+70368744177664*(q+N*v)=(r+2^46*q)+2^46*N*v := by
    change r+70368744177664*(q+N*v)=r+70368744177664*q+70368744177664*N*v
    ring
  rw [←eq]
  exact hp (q+N*v)

#print axioms Ready.receipt
#print axioms Ready.physical
#print axioms every_mod8
#print axioms every_residue
end CollatzConjecture.PureSparseJointResidues
