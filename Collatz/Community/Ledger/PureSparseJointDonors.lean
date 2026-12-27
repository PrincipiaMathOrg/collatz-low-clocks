import Collatz.Community.Ledger.PureEvenLowerDonor

namespace CollatzConjecture.PureSparseJointDonors
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B parent_fee)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (M C K D)
open PureEvenLowerDonor (lower_donor lower_ready lower_paid)
open PureMersenneUpperDonor (upper_contact)
open private affine from Collatz.Community.Ledger.PureIntegerRelayTail
open private power_shape from Collatz.Community.Ledger.PureMersenneMergePackets
open private fold_cert from Collatz.Community.Ledger.PureUpperMersenneEntry
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
abbrev W := EvenCoverActualParent.W

private theorem donor_floor (e : ℕ) (he : 64≤e) : 2^e≤C e := by
  have bounds : 1024≤K e ∧ D e≤2741 := by
    have cases : e%6=0 ∨ e%6=1 ∨ e%6=2 ∨ e%6=3 ∨ e%6=4 ∨ e%6=5 := by omega
    rcases cases with h|h|h|h|h|h <;> norm_num [K,D,h]
  have head : 4≤(2:ℕ)^e := (by decide : 4≤(2:ℕ)^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have prod := Nat.mul_le_mul_right ((2:ℕ)^e) bounds.1
  change 2^e≤K e*2^e-D e
  omega

/-- The much smaller upper receipt is payable even at the physical
lower donor's own wallet. This holds for arbitrary fixed windows
satisfying the indicated actual prepared contacts. -/
theorem nested_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t n H J h : ℕ) (hn : 20≤n) (even : n%2=0)
    (lowroom : n+64≤a t) (hj : 2≤J) (odd : h%2=1)
    (he : 64≤h+1) (room : h+1+18+n≤a t)
    (lo : shortcutStep^[H] (3^(a t-n)-1)=shortcutStep^[H] (3^(a t-4)-1))
    (hi : shortcutStep^[J] (3^(b t)-17)=shortcutStep^[J] (3^h-1))
    (below : TriplingAgreementBelowWith W P (B t)) :
    W (C (h+1))<W (C (a t-n)) ∧ W (C (a t-n))<W (B t) ∧
    (P (B t) ↔ P (9*B t-1)) := by
  let l := C (a t-n)
  let u := C (h+1)
  obtain ⟨lp,lu,lf,ls,_,lc⟩ := lower_donor t n H hn even lowroom lo
  obtain ⟨up,uu,uf,us,cl,pl,uc⟩ := upper_contact t J h hj odd he (by omega) hi
  change 0<l at lp
  change l%9=1 at lu
  change W l=81000*l at lf
  change 2^(n-18)*l<B t at ls
  change 0<u at up
  change u%9=1 at uu
  change W u=81000*u at uf
  change 2^(a t-(h+1)-18)*u<B t at us
  have ll : W l<W (B t) := by
    have feeB : W (B t)=81000*B t := parent_fee t
    rw [lf,feeB]
    have p : 1≤(2:ℕ)^(n-18) := by
      have hp : 0<(2:ℕ)^(n-18) := by positivity
      omega
    have le : l≤2^(n-18)*l := by simpa only [one_mul] using Nat.mul_le_mul_right l p
    omega
  have floor : (2:ℕ)^(a t-n)≤l := donor_floor (a t-n) (by omega)
  have pw : (2:ℕ)^n*2^(a t-n)=2^a t := by rw [←pow_add,show n+(a t-n)=a t by omega]
  have big : (2:ℕ)^a t≤2^n*l := by rw [←pw];exact Nat.mul_le_mul_left _ floor
  have small : 2^n*u<B t :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : n≤a t-(h+1)-18))).trans_lt us
  have ul : W u<W l := by
    have bb : B t≤2^n*l := by
      change 2^a t-12≤2^n*l
      exact (Nat.sub_le _ _).trans big
    have less : 2^n*u<2^n*l := small.trans_le bb
    have C_lt : u<l := by
      by_contra! hbad
      exact (not_le_of_gt less) (Nat.mul_le_mul_left _ hbad)
    rw [uf,lf]
    omega
  have ownL : TriplingAgreementBelowWith W P l := by
    intro x hx hu hw
    exact below x hx hu (hw.trans ll)
  have ownU : TriplingAgreementBelowWith W P u := by
    intro x hx hu hw
    exact ownL x hx hu (hw.trans ul)
  have lowerArm : P (9*l-1) ↔ P 1 := lower_ready inv t n lowroom ownL
  have upperArm : P (9*u-1) ↔ P 1 := UniversalIntegerRelay.upper_paid inv (h+1) he ownU
  have originalUpper : P (9*B t-1) ↔ P 1 :=
    (invariantLabel_of_meet inv uc).symm.trans ((ownL u up uu ul).trans upperArm)
  exact ⟨ul,ll,(invariantLabel_of_meet inv lc).symm.trans
    ((below l lp lu ll).trans (lowerArm.trans originalUpper.symm))⟩

theorem lower_4845760748 (t : ℕ) (phase : t%1099511627776=4845760748) :
    shortcutStep^[43] (3^(a t-22)-1)=shortcutStep^[43] (3^(a t-4)-1) := by
  have ph : (a t-22)%2199023255552=319820210158 := by unfold a;omega
  have base : (3:ℕ)^319820210158 ≡ 6300355571961 [MOD 2^43] :=
    fold_cert 43 [true,false,false,true,false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,true,true,true,false,true,true,true,false] 319820210158 6300355571961 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2199023255552 ≡ 1 [MOD 2^43] :=
    fold_cert 43 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 2199023255552 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 43 2199023255552 319820210158 6300355571961 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=6300355571960+2^43*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=2440886836563005308928+2^43*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 43 6300355571960 1 22477233161 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 43 2440886836563005308928 387420489 22477233161 31381059609 (by decide +kernel) (by decide +kernel) z]

theorem upper_4845760748 (t : ℕ) (phase : t%1099511627776=4845760748) :
    shortcutStep^[24] (3^(b t)-17)=shortcutStep^[24] (3^(b t)-1) := by
  have ph : (b t)%4194304=1738941 := by unfold b;omega
  have base : (3:ℕ)^1738941 ≡ 7458579 [MOD 2^24] :=
    fold_cert 24 [true,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,true,true,true,false,true] 1738941 7458579 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4194304 ≡ 1 [MOD 2^24] :=
    fold_cert 24 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4194304 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 24 4194304 1738941 7458579 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=7458562+2^24*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=7458578+2^24*(1*z) := by rw [hz];omega
  rw [e0,e1,affine 24 7458562 1 236261 531441 (by decide +kernel) (by decide +kernel) z,
    affine 24 7458578 1 236261 531441 (by decide +kernel) (by decide +kernel) z]

theorem joint_4845760748 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%1099511627776=4845760748) (below : TriplingAgreementBelowWith W P (B t)) :
    W (C (b t+1))<W (C (a t-22)) ∧ W (C (a t-22))<W (B t) ∧
    (P (B t) ↔ P (9*B t-1)) :=
  nested_joint inv t 22 43 24 (b t) (by decide) (by decide) (by unfold a;omega)
    (by decide) (by unfold b;omega) (by unfold b;omega) (by unfold a b;omega)
    (lower_4845760748 t phase) (upper_4845760748 t phase) below

theorem lower_234939134088170508 (t : ℕ) (phase : t%576460752303423488=234939134088170508) :
    shortcutStep^[62] (3^(a t-34)-1)=shortcutStep^[62] (3^(a t-4)-1) := by
  have ph : (a t-34)%1152921504606846976=518003289930243618 := by unfold a;omega
  have base : (3:ℕ)^518003289930243618 ≡ 4000227673012931209 [MOD 2^62] :=
    fold_cert 62 [true,true,true,false,false,true,true,false,false,false,false,false,true,false,true,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,false,true,false,false,false,true,false] 518003289930243618 4000227673012931209 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1152921504606846976 ≡ 1 [MOD 2^62] :=
    fold_cert 62 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1152921504606846976 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 62 1152921504606846976 518003289930243618 4000227673012931209 (a t-34) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-34)-1=4000227673012931208+2^62*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=823611404232975806282139514000640+2^62*(205891132094649*z) := by
    rw [show a t-4=(a t-34)+30 by unfold a;omega,pow_add,hz,show (3:ℕ)^30=205891132094649 by decide]
    omega
  rw [e0,e1,affine 62 4000227673012931208 1 14465972634802316 16677181699666569 (by decide +kernel) (by decide +kernel) z,
    affine 62 823611404232975806282139514000640 205891132094649 14465972634802316 16677181699666569 (by decide +kernel) (by decide +kernel) z]

theorem upper_234939134088170508 (t : ℕ) (phase : t%576460752303423488=234939134088170508) :
    shortcutStep^[27] (3^(b t)-17)=shortcutStep^[27] (3^(b t)-1) := by
  have ph : (b t)%33554432=14384125 := by unfold b;omega
  have base : (3:ℕ)^14384125 ≡ 8743443 [MOD 2^27] :=
    fold_cert 27 [true,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true,true,true,false,true] 14384125 8743443 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^33554432 ≡ 1 [MOD 2^27] :=
    fold_cert 27 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 33554432 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 27 33554432 14384125 8743443 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=8743426+2^27*(1*z) := by rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=8743442+2^27*(1*z) := by rw [hz];omega
  rw [e0,e1,affine 27 8743426 1 103862 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 27 8743442 1 103862 1594323 (by decide +kernel) (by decide +kernel) z]

theorem joint_234939134088170508 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%576460752303423488=234939134088170508) (below : TriplingAgreementBelowWith W P (B t)) :
    W (C (b t+1))<W (C (a t-34)) ∧ W (C (a t-34))<W (B t) ∧
    (P (B t) ↔ P (9*B t-1)) :=
  nested_joint inv t 34 62 27 (b t) (by decide) (by decide) (by unfold a;omega)
    (by decide) (by unfold b;omega) (by unfold b;omega) (by unfold a b;omega)
    (lower_234939134088170508 t phase) (upper_234939134088170508 t phase) below

theorem lower_2592684709378 (t : ℕ) (phase : t%70368744177664=2592684709378) :
    shortcutStep^[49] (3^(a t-24)-1)=shortcutStep^[49] (3^(a t-4)-1) := by
  have ph : (a t-24)%140737488355328=30379702464408 := by unfold a;omega
  have base : (3:ℕ)^30379702464408 ≡ 234585616760545 [MOD 2^49] :=
    fold_cert 49 [true,true,false,true,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,true,true,false,false,true,true,false,false,false] 30379702464408 234585616760545 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^140737488355328 ≡ 1 [MOD 2^49] :=
    fold_cert 49 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 140737488355328 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨w,hw⟩ := power_shape 49 140737488355328 30379702464408 234585616760545 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=234585616760544+2^49*(1*w) := by rw [hw];omega
  have e1 : (3:ℕ)^(a t-4)-1=817949469219632458258544+2^49*(3486784401*w) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hw,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 49 234585616760544 1 353071742546 847288609443 (by decide +kernel) (by decide +kernel) w,
    affine 49 817949469219632458258544 3486784401 353071742546 847288609443 (by decide +kernel) (by decide +kernel) w]

theorem upper_2592684709378 (t : ℕ) (phase : t%70368744177664=2592684709378) :
    shortcutStep^[29] (3^(b t)-17)=shortcutStep^[29] (3^(b t)-1) := by
  have ph : (b t)%134217728=36019801 := by unfold b;omega
  have base : (3:ℕ)^36019801 ≡ 12667299 [MOD 2^29] :=
    fold_cert 29 [true,false,false,false,true,false,false,true,false,true,true,false,false,true,true,true,true,false,false,true,false,true,true,false,false,true] 36019801 12667299 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^134217728 ≡ 1 [MOD 2^29] :=
    fold_cert 29 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 134217728 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨w,hw⟩ := power_shape 29 134217728 36019801 12667299 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=12667282+2^29*(1*w) := by rw [hw];omega
  have e1 : (3:ℕ)^(b t)-1=12667298+2^29*(1*w) := by rw [hw];omega
  rw [e0,e1,affine 29 12667282 1 1015679 43046721 (by decide +kernel) (by decide +kernel) w,
    affine 29 12667298 1 1015679 43046721 (by decide +kernel) (by decide +kernel) w]

theorem joint_2592684709378 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%70368744177664=2592684709378) (below : TriplingAgreementBelowWith W P (B t)) :
    W (C (b t+1))<W (C (a t-24)) ∧ W (C (a t-24))<W (B t) ∧
    (P (B t) ↔ P (9*B t-1)) :=
  nested_joint inv t 24 49 29 (b t) (by decide) (by decide) (by unfold a;omega)
    (by decide) (by unfold b;omega) (by unfold b;omega) (by unfold a b;omega)
    (lower_2592684709378 t phase) (upper_2592684709378 t phase) below

theorem lower_70084682970419 (t : ℕ) (phase : t%70368744177664=70084682970419) :
    shortcutStep^[49] (3^(a t-22)-1)=shortcutStep^[49] (3^(a t-4)-1) := by
  have ph : (a t-22)%140737488355328=121989448677948 := by unfold a;omega
  have base : (3:ℕ)^121989448677948 ≡ 14196685585841 [MOD 2^49] :=
    fold_cert 49 [true,true,false,true,true,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,false,false,false,false,true,false,false,true,true,true,false,true,false,false,false,true,true,true,true,false,false] 121989448677948 14196685585841 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^140737488355328 ≡ 1 [MOD 2^49] :=
    fold_cert 49 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 140737488355328 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨w,hw⟩ := power_shape 49 140737488355328 121989448677948 14196685585841 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=14196685585840+2^49*(1*w) := by rw [hw];omega
  have e1 : (3:ℕ)^(a t-4)-1=5500086871845771696248+2^49*(387420489*w) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hw,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 49 14196685585840 1 2374138415 94143178827 (by decide +kernel) (by decide +kernel) w,
    affine 49 5500086871845771696248 387420489 2374138415 94143178827 (by decide +kernel) (by decide +kernel) w]

theorem upper_70084682970419 (t : ℕ) (phase : t%70368744177664=70084682970419) :
    shortcutStep^[12] (3^(b t)-17)=shortcutStep^[12] (3^(b t)-1) := by
  have ph : (b t)%1024=99 := by unfold b;omega
  have base : (3:ℕ)^99 ≡ 1691 [MOD 2^12] :=
    fold_cert 12 [true,true,false,false,false,true,true] 99 1691 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1024 ≡ 1 [MOD 2^12] :=
    fold_cert 12 [true,false,false,false,false,false,false,false,false,false,false] 1024 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨w,hw⟩ := power_shape 12 1024 99 1691 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1674+2^12*(1*w) := by rw [hw];omega
  have e1 : (3:ℕ)^(b t)-1=1690+2^12*(1*w) := by rw [hw];omega
  rw [e0,e1,affine 12 1674 1 101 243 (by decide +kernel) (by decide +kernel) w,
    affine 12 1690 1 101 243 (by decide +kernel) (by decide +kernel) w]

theorem joint_70084682970419 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (phase : t%70368744177664=70084682970419) (below : TriplingAgreementBelowWith W P (B t)) :
    W (C (b t+1))<W (C (a t-22)) ∧ W (C (a t-22))<W (B t) ∧
    (P (B t) ↔ P (9*B t-1)) :=
  nested_joint inv t 22 49 12 (b t) (by decide) (by decide) (by unfold a;omega)
    (by decide) (by unfold b;omega) (by unfold b;omega) (by unfold a b;omega)
    (lower_70084682970419 t phase) (upper_70084682970419 t phase) below

#print axioms lower_70084682970419
#print axioms upper_70084682970419
#print axioms joint_70084682970419
#print axioms lower_2592684709378
#print axioms upper_2592684709378
#print axioms joint_2592684709378
#print axioms lower_4845760748
#print axioms upper_4845760748
#print axioms joint_4845760748
#print axioms lower_234939134088170508
#print axioms upper_234939134088170508
#print axioms joint_234939134088170508
#print axioms nested_joint
end CollatzConjecture.PureSparseJointDonors
