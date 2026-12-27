import Collatz.Community.Ledger.PureSparseJointResidues16

import Collatz.Community.Ledger.PurePreparedLowerAnyClock

namespace CollatzConjecture.PureSparseJointResidues32
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (C)
open PureSparseJointDonors (nested_joint)
open PureEvenLowerDonor (lower_donor)
open PureMersenneUpperDonor (upper_contact)
open private phase16_0 phase16_1 phase16_2 phase16_3 phase16_4 phase16_5 phase16_6 phase16_7 phase16_8 phase16_9 phase16_10 phase16_11 phase16_12 phase16_13 phase16_14 phase16_15 from Collatz.Community.Ledger.PureSparseJointResidues16
open private affine from Collatz.Community.Ledger.PureIntegerRelayTail
open private power_shape from Collatz.Community.Ledger.PureMersenneMergePackets
open private fold_cert from Collatz.Community.Ledger.PureUpperMersenneEntry
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
abbrev W := EvenCoverActualParent.W

/-- A short equal-clock pair of prepared contacts with sufficient
room to buy the upper donor below the lower donor's own wallet. -/
def Ready (t : ℕ) : Prop :=
  ∃ n H J h : ℕ, 20≤n ∧ n≤30 ∧ n%2=0 ∧ n+64≤a t ∧
    H≤62 ∧ 2≤J ∧ J≤64 ∧ h%2=1 ∧ 64≤h+1 ∧
    h+1+18+n≤a t ∧ h≤b t+8 ∧
    shortcutStep^[H] (3^(a t-n)-1)=shortcutStep^[H] (3^(a t-4)-1) ∧
    shortcutStep^[J] (3^(b t)-17)=shortcutStep^[J] (3^h-1)

theorem Ready.receipt {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (p : Ready t) (below : TriplingAgreementBelowWith W P (B t)) :
    ∃ l u : ℕ, W u<W l ∧ W l<W (B t) ∧ (P (B t) ↔ P (9*B t-1)) := by
  obtain ⟨n,H,J,h,hn,_,even,lowroom,_,hj,_,odd,he,room,_,lo,hi⟩ := p
  exact ⟨C (a t-n),C (h+1),nested_joint inv t n H J h hn even lowroom hj odd he room lo hi below⟩

/-- Real physical contacts, not merely comparison of labels.
Both donors have the exact original tariff; the upper donor is
smaller by at least 2^(268+24*t). -/
theorem Ready.physical {t : ℕ} (p : Ready t) :
    ∃ l u cl pl cu pu : ℕ, 0<l ∧ 0<u ∧ l%9=1 ∧ u%9=1 ∧
      W l=81000*l ∧ W u=81000*u ∧ 4*l<B t ∧
      2^(268+24*t)*u<B t ∧ cl≤a t+58 ∧ pl≤a t+62 ∧
      cu≤b t+89 ∧ pu≤a t+64 ∧
      shortcutStep^[cl] l=shortcutStep^[pl] (B t) ∧
      shortcutStep^[cu] u=shortcutStep^[pu] (9*B t-1) := by
  obtain ⟨n,H,J,h,hn,_,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ := p
  let e := a t-n
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  obtain ⟨lp,lu,lf,ls,clock,lc⟩ := lower_donor t n H hn even lowroom lo
  have upRoom : h+h%2+18+(268+24*t)≤a t := by
    rw [odd]
    unfold b at hb
    unfold a
    omega
  have upFloor : 64≤h+h%2 := by rw [odd];exact he
  obtain ⟨up,uu,uf,us,_,uc⟩ :=
    PurePreparedLowerAnyClock.any_clock_upper_short t h J J (268+24*t)
      (by omega) upFloor upRoom hi
  have noDelay : 2-J=0 := by omega
  have oneNe : (1:ℕ)≠0 := by decide
  simp only [odd,noDelay,if_neg oneNe,add_zero] at up uu uf us uc
  let ucl := if (h+1)%6=0 then 21 else 28
  let upl := if (h+1)%6=0 then 8 else 12
  change shortcutStep^[ucl+(h+1)+J-upl] (C (h+1))=
      shortcutStep^[a t+J] (9*B t-1) at uc
  have uOver : ucl≤upl+16 := by dsimp [ucl,upl];split_ifs <;> decide
  have uClock : ucl+(h+1)+J-upl≤b t+89 := by omega
  have lpw : (2:ℕ)^2≤2^(n-18) := Nat.pow_le_pow_right (by decide) (by omega)
  have ls' : 4*C e<B t := (Nat.mul_le_mul_right (C e) lpw).trans_lt ls
  have clk : cl+e+H-pl≤a t+H-4 := clock
  exact ⟨C e,C (h+1),cl+e+H-pl,a t+H,ucl+(h+1)+J-upl,a t+J,
    lp,up,lu,uu,lf,uf,ls',us,by omega,by omega,uClock,by omega,lc,uc⟩

private theorem lower_336527401592886848 (t : ℕ) (phase : t%576460752303423488=336527401592886848) :
    shortcutStep^[62] (3^(a t-30)-1)=shortcutStep^[62] (3^(a t-4)-1) := by
  have ph : (a t-30)%1152921504606846976=305299917600440206 := by unfold a;omega
  have base : (3:ℕ)^305299917600440206 ≡ 506297820490912121 [MOD 2^62] :=
    fold_cert 62 [true,false,false,false,false,true,true,true,true,false,false,true,false,true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,false,true,false,true,false,false,false,false,true,true,true,true,false,true,true,true,true,true,true,true,false,false,false,true,true,true,false] 305299917600440206 506297820490912121 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1152921504606846976 ≡ 1 [MOD 2^62] :=
    fold_cert 62 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1152921504606846976 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 62 1152921504606846976 305299917600440206 506297820490912121 (a t-30) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-30)-1=506297820490912120+2^62*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1286941128863299687862411275808+2^62*(2541865828329*z) := by
    rw [show a t-4=(a t-30)+26 by unfold a;omega,pow_add,hz,show (3:ℕ)^26=2541865828329 by decide]
    omega
  rw [e0,e1,affine 62 506297820490912120 1 22603930757948 205891132094649 (by decide +kernel) (by decide +kernel) z,
    affine 62 1286941128863299687862411275808 2541865828329 22603930757948 205891132094649 (by decide +kernel) (by decide +kernel) z]

private theorem upper_336527401592886848 (t : ℕ) (phase : t%576460752303423488=336527401592886848) :
    shortcutStep^[25] (3^(b t)-17)=shortcutStep^[25] (3^(b t-2)-1) := by
  have ph : (b t-2)%8388608=7186563 := by unfold b;omega
  have base : (3:ℕ)^7186563 ≡ 10370587 [MOD 2^25] :=
    fold_cert 25 [true,true,false,true,true,false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,true] 7186563 10370587 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8388608 ≡ 1 [MOD 2^25] :=
    fold_cert 25 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 8388608 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 25 8388608 7186563 10370587 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=93335266+2^25*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=10370586+2^25*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 25 93335266 9 164252 531441 (by decide +kernel) (by decide +kernel) z,
    affine 25 10370586 1 164252 531441 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_0 (t : ℕ) (phase : t%576460752303423488=336527401592886848) : Ready t := by
  refine ⟨30,62,25,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_336527401592886848 t phase,upper_336527401592886848 t phase⟩

private theorem lower_4639255872129 (t : ℕ) (phase : t%8796093022208=4639255872129) :
    shortcutStep^[46] (3^(a t-20)-1)=shortcutStep^[46] (3^(a t-4)-1) := by
  have ph : (a t-20)%17592186044416=7123724806234 := by unfold a;omega
  have base : (3:ℕ)^7123724806234 ≡ 35545657550057 [MOD 2^46] :=
    fold_cert 46 [true,true,false,false,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,false,false,true,false,true,true,false,false,false,true,false,true,false,false,false,false,true,false,true,true,false,true,false] 7123724806234 35545657550057 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^17592186044416 ≡ 1 [MOD 2^46] :=
    fold_cert 46 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 17592186044416 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 46 17592186044416 7123724806234 35545657550057 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=35545657550056+2^46*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1530124003318847213096+2^46*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 46 35545657550056 1 1761293963 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 46 1530124003318847213096 43046721 1761293963 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_4639255872129 (t : ℕ) (phase : t%8796093022208=4639255872129) :
    shortcutStep^[26] (3^(b t)-17)=shortcutStep^[26] (3^(b t)-1) := by
  have ph : (b t)%16777216=5499695 := by unfold b;omega
  have base : (3:ℕ)^5499695 ≡ 10511851 [MOD 2^26] :=
    fold_cert 26 [true,false,true,false,false,true,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,true] 5499695 10511851 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^16777216 ≡ 1 [MOD 2^26] :=
    fold_cert 26 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 16777216 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 26 16777216 5499695 10511851 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=10511834+2^26*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=10511850+2^26*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 26 10511834 1 27749 177147 (by decide +kernel) (by decide +kernel) z,
    affine 26 10511850 1 27749 177147 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_1 (t : ℕ) (phase : t%8796093022208=4639255872129) : Ready t := by
  refine ⟨20,46,26,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_4639255872129 t phase,upper_4639255872129 t phase⟩

private theorem phase32_2 (t : ℕ) (phase : t%70368744177664=2592684709378) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_2 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_8701646535635523 (t : ℕ) (phase : t%9007199254740992=8701646535635523) :
    shortcutStep^[56] (3^(a t-24)-1)=shortcutStep^[56] (3^(a t-4)-1) := by
  have ph : (a t-24)%18014398509481984=15862317558003802 := by unfold a;omega
  have base : (3:ℕ)^15862317558003802 ≡ 39123665352058089 [MOD 2^56] :=
    fold_cert 56 [true,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true,true,false,false,false,true,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,true,false] 15862317558003802 39123665352058089 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^18014398509481984 ≡ 1 [MOD 2^56] :=
    fold_cert 56 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 18014398509481984 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 56 18014398509481984 15862317558003802 39123665352058089 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=39123665352058088+2^56*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=136415786059500317971069688+2^56*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 56 39123665352058088 1 1380105863444 2541865828329 (by decide +kernel) (by decide +kernel) z,
    affine 56 136415786059500317971069688 3486784401 1380105863444 2541865828329 (by decide +kernel) (by decide +kernel) z]

private theorem upper_8701646535635523 (t : ℕ) (phase : t%9007199254740992=8701646535635523) :
    shortcutStep^[45] (3^(b t)-17)=shortcutStep^[45] (3^(b t)-1) := by
  have ph : (b t)%8796093022208=285516972291 := by unfold b;omega
  have base : (3:ℕ)^285516972291 ≡ 34951492582427 [MOD 2^45] :=
    fold_cert 45 [true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,false,false,false,false,false,false,true,true] 285516972291 34951492582427 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8796093022208 ≡ 1 [MOD 2^45] :=
    fold_cert 45 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 8796093022208 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 45 8796093022208 285516972291 34951492582427 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=34951492582410+2^45*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=34951492582426+2^45*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 45 34951492582410 1 31173353597 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 45 34951492582426 1 31173353597 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_3 (t : ℕ) (phase : t%9007199254740992=8701646535635523) : Ready t := by
  refine ⟨24,56,45,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_8701646535635523 t phase,upper_8701646535635523 t phase⟩

private theorem lower_13403975897572 (t : ℕ) (phase : t%1125899906842624=13403975897572) :
    shortcutStep^[53] (3^(a t-22)-1)=shortcutStep^[53] (3^(a t-4)-1) := by
  have ph : (a t-22)%2251799813685248=884662409240542 := by unfold a;omega
  have base : (3:ℕ)^884662409240542 ≡ 6766291991880633 [MOD 2^53] :=
    fold_cert 53 [true,true,false,false,true,false,false,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,true,true,false,true,true,true,true,false] 884662409240542 6766291991880633 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2251799813685248 ≡ 1 [MOD 2^53] :=
    fold_cert 53 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 2251799813685248 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 53 2251799813685248 884662409240542 6766291991880633 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=6766291991880632+2^53*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=2621400152211178866489536+2^53*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 53 6766291991880632 1 23573744327 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 53 2621400152211178866489536 387420489 23573744327 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem upper_13403975897572 (t : ℕ) (phase : t%1125899906842624=13403975897572) :
    shortcutStep^[31] (3^(b t)-17)=shortcutStep^[31] (3^(b t-2)-1) := by
  have ph : (b t-2)%536870912=391278955 := by unfold b;omega
  have base : (3:ℕ)^391278955 ≡ 1956693627 [MOD 2^31] :=
    fold_cert 31 [true,false,true,true,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,false,true,false,true,true,false,true,false,true,true] 391278955 1956693627 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^536870912 ≡ 1 [MOD 2^31] :=
    fold_cert 31 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 536870912 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 31 536870912 391278955 1956693627 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=17610242626+2^31*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=1956693626+2^31*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 31 17610242626 9 1059002066 1162261467 (by decide +kernel) (by decide +kernel) z,
    affine 31 1956693626 1 1059002066 1162261467 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_4 (t : ℕ) (phase : t%1125899906842624=13403975897572) : Ready t := by
  refine ⟨22,53,31,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_13403975897572 t phase,upper_13403975897572 t phase⟩

private theorem phase32_5 (t : ℕ) (phase : t%70368744177664=29273634681285) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_5 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem phase32_6 (t : ℕ) (phase : t%8796093022208=6208639456486) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_6 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_261940736391 (t : ℕ) (phase : t%2199023255552=261940736391) :
    shortcutStep^[44] (3^(a t-22)-1)=shortcutStep^[44] (3^(a t-4)-1) := by
  have ph : (a t-22)%4398046511104=4093949069284 := by unfold a;omega
  have base : (3:ℕ)^4093949069284 ≡ 9428214421969 [MOD 2^44] :=
    fold_cert 44 [true,true,true,false,true,true,true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,true,true,false,false,true,false,false] 4093949069284 9428214421969 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4398046511104 ≡ 1 [MOD 2^44] :=
    fold_cert 44 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4398046511104 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 44 4398046511104 4093949069284 9428214421969 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=9428214421968+2^44*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=3652683441756082322840+2^44*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 44 9428214421968 1 50454336608 94143178827 (by decide +kernel) (by decide +kernel) z,
    affine 44 3652683441756082322840 387420489 50454336608 94143178827 (by decide +kernel) (by decide +kernel) z]

private theorem upper_261940736391 (t : ℕ) (phase : t%2199023255552=261940736391) :
    shortcutStep^[44] (3^(b t)-17)=shortcutStep^[44] (3^(b t+8)-1) := by
  have ph : (b t)%4398046511104=2205417906731 := by unfold b;omega
  have base : (3:ℕ)^2205417906731 ≡ 8392361735035 [MOD 2^44] :=
    fold_cert 44 [true,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false,true,false,true,false,false,false,true,false,false,false,true,false,true,false,true,true] 2205417906731 8392361735035 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4398046511104 ≡ 1 [MOD 2^44] :=
    fold_cert 44 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4398046511104 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 44 4398046511104 2205417906731 8392361735035 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=8392361735018+2^44*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+8)-1=55062285343564634+2^44*(6561*z) := by
    rw [show b t+8=(b t)+8 by unfold b;omega,pow_add,hz,show (3:ℕ)^8=6561 by decide]
    omega
  rw [e0,e1,affine 44 8392361735018 1 14970351224 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 44 55062285343564634 6561 14970351224 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_7 (t : ℕ) (phase : t%2199023255552=261940736391) : Ready t := by
  refine ⟨22,44,44,(b t+8),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_261940736391 t phase,upper_261940736391 t phase⟩

private theorem phase32_8 (t : ℕ) (phase : t%274877906944=98431770792) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_8 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem phase32_9 (t : ℕ) (phase : t%140737488355328=35814011066281) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_9 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_23960708587178 (t : ℕ) (phase : t%35184372088832=23960708587178) :
    shortcutStep^[48] (3^(a t-20)-1)=shortcutStep^[48] (3^(a t-4)-1) := by
  have ph : (a t-20)%70368744177664=33294394845932 := by unfold a;omega
  have base : (3:ℕ)^33294394845932 ≡ 30850156347761 [MOD 2^48] :=
    fold_cert 48 [true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,true,false,true,true,false,false] 33294394845932 30850156347761 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^70368744177664 ≡ 1 [MOD 2^48] :=
    fold_cert 48 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 70368744177664 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 48 70368744177664 33294394845932 30850156347761 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=30850156347760+2^48*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1327998073108446741680+2^48*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 48 30850156347760 1 1146473252 10460353203 (by decide +kernel) (by decide +kernel) z,
    affine 48 1327998073108446741680 43046721 1146473252 10460353203 (by decide +kernel) (by decide +kernel) z]

private theorem upper_23960708587178 (t : ℕ) (phase : t%35184372088832=23960708587178) :
    shortcutStep^[43] (3^(b t)-17)=shortcutStep^[43] (3^(b t+2)-1) := by
  have ph : (b t)%2199023255552=1396132874729 := by unfold b;omega
  have base : (3:ℕ)^1396132874729 ≡ 2384942283107 [MOD 2^43] :=
    fold_cert 43 [true,false,true,false,false,false,true,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,true,true,true,false,true,false,false,true] 1396132874729 2384942283107 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2199023255552 ≡ 1 [MOD 2^43] :=
    fold_cert 43 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 2199023255552 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 43 2199023255552 1396132874729 2384942283107 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=2384942283090+2^43*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=21464480547962+2^43*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 43 2384942283090 1 76576969100 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 43 21464480547962 9 76576969100 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_10 (t : ℕ) (phase : t%35184372088832=23960708587178) : Ready t := by
  refine ⟨20,48,43,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_23960708587178 t phase,upper_23960708587178 t phase⟩

private theorem lower_427231427926475 (t : ℕ) (phase : t%144115188075855872=427231427926475) :
    shortcutStep^[48] (3^(a t-22)-1)=shortcutStep^[48] (3^(a t-4)-1) := by
  have ph : (a t-22)%70368744177664=49776572082540 := by unfold a;omega
  have base : (3:ℕ)^49776572082540 ≡ 115327600800625 [MOD 2^48] :=
    fold_cert 48 [true,false,true,true,false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,false,true,false,true,true,true,false,false,true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,true,true,false,false] 49776572082540 115327600800625 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^70368744177664 ≡ 1 [MOD 2^48] :=
    fold_cert 48 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 70368744177664 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 48 70368744177664 49776572082540 115327600800625 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=115327600800624+2^48*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=44680275497374929005624+2^48*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 48 115327600800624 1 38572902902 94143178827 (by decide +kernel) (by decide +kernel) z,
    affine 48 44680275497374929005624 387420489 38572902902 94143178827 (by decide +kernel) (by decide +kernel) z]

private theorem upper_427231427926475 (t : ℕ) (phase : t%144115188075855872=427231427926475) :
    shortcutStep^[60] (3^(b t)-17)=shortcutStep^[60] (3^(b t+6)-1) := by
  have ph : (b t)%288230376151711744=17943719972912467 := by unfold b;omega
  have base : (3:ℕ)^17943719972912467 ≡ 758778324428402395 [MOD 2^60] :=
    fold_cert 60 [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,true,true,true,false,true,true,true,true,false,true,true,true,false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,false,true,true] 17943719972912467 758778324428402395 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^288230376151711744 ≡ 1 [MOD 2^60] :=
    fold_cert 60 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 288230376151711744 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 60 288230376151711744 17943719972912467 758778324428402395 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=758778324428402378+2^60*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+6)-1=553149398508305345954+2^60*(729*z) := by
    rw [show b t+6=(b t)+6 by unfold b;omega,pow_add,hz,show (3:ℕ)^6=729 by decide]
    omega
  rw [e0,e1,affine 60 758778324428402378 1 45168073050710 68630377364883 (by decide +kernel) (by decide +kernel) z,
    affine 60 553149398508305345954 729 45168073050710 68630377364883 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_11 (t : ℕ) (phase : t%144115188075855872=427231427926475) : Ready t := by
  refine ⟨22,48,60,(b t+6),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_427231427926475 t phase,upper_427231427926475 t phase⟩

private theorem phase32_12 (t : ℕ) (phase : t%34359738368=7770590220) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_12 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_8509343721229 (t : ℕ) (phase : t%2251799813685248=8509343721229) :
    shortcutStep^[48] (3^(a t-24)-1)=shortcutStep^[48] (3^(a t-4)-1) := by
  have ph : (a t-24)%70368744177664=69035476358254 := by unfold a;omega
  have base : (3:ℕ)^69035476358254 ≡ 124829447711481 [MOD 2^48] :=
    fold_cert 48 [true,true,true,true,true,false,true,true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,true,false,false,false,true,true,false,true,true,true,false] 69035476358254 124829447711481 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^70368744177664 ≡ 1 [MOD 2^48] :=
    fold_cert 48 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 70368744177664 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 48 70368744177664 69035476358254 124829447711481 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=124829447711480+2^48*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=435253371065837099407880+2^48*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 48 124829447711480 1 125252779016 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 48 435253371065837099407880 3486784401 125252779016 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem upper_8509343721229 (t : ℕ) (phase : t%2251799813685248=8509343721229) :
    shortcutStep^[54] (3^(b t)-17)=shortcutStep^[54] (3^(b t+2)-1) := by
  have ph : (b t)%4503599627370496=357392436292135 := by unfold b;omega
  have base : (3:ℕ)^357392436292135 ≡ 1756236478500875 [MOD 2^54] :=
    fold_cert 54 [true,false,true,false,false,false,true,false,true,false,false,false,false,true,false,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,true,false,true,false,false,false,true,false,false,true,true,true] 357392436292135 1756236478500875 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4503599627370496 ≡ 1 [MOD 2^54] :=
    fold_cert 54 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4503599627370496 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 54 4503599627370496 357392436292135 1756236478500875 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1756236478500858+2^54*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=15806128306507874+2^54*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 54 1756236478500858 1 20072472394466 205891132094649 (by decide +kernel) (by decide +kernel) z,
    affine 54 15806128306507874 9 20072472394466 205891132094649 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_13 (t : ℕ) (phase : t%2251799813685248=8509343721229) : Ready t := by
  refine ⟨24,48,54,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_8509343721229 t phase,upper_8509343721229 t phase⟩

private theorem phase32_14 (t : ℕ) (phase : t%137438953472=45054994894) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_14 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_221231444764143 (t : ℕ) (phase : t%562949953421312=221231444764143) :
    shortcutStep^[50] (3^(a t-24)-1)=shortcutStep^[50] (3^(a t-4)-1) := by
  have ph : (a t-24)%281474976710656=246051542190770 := by unfold a;omega
  have base : (3:ℕ)^246051542190770 ≡ 256413061641673 [MOD 2^50] :=
    fold_cert 50 [true,true,false,true,true,true,true,true,true,true,false,false,true,false,false,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,false,false,true,true,false,false,true,false,true,false,true,false,true,true,false,false,true,false] 246051542190770 256413061641673 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^281474976710656 ≡ 1 [MOD 2^50] :=
    fold_cert 50 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 281474976710656 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 50 281474976710656 246051542190770 256413061641673 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=256413061641672+2^50*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=894057063544836867942872+2^50*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 50 256413061641672 1 192961972127 847288609443 (by decide +kernel) (by decide +kernel) z,
    affine 50 894057063544836867942872 3486784401 192961972127 847288609443 (by decide +kernel) (by decide +kernel) z]

private theorem upper_221231444764143 (t : ℕ) (phase : t%562949953421312=221231444764143) :
    shortcutStep^[52] (3^(b t)-17)=shortcutStep^[52] (3^(b t-8)-1) := by
  have ph : (b t-8)%1125899906842624=284521425353523 := by unfold b;omega
  have base : (3:ℕ)^284521425353523 ≡ 3537930642980699 [MOD 2^52] :=
    fold_cert 52 [true,false,false,false,false,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,false,true,true,false,false,true,true] 284521425353523 3537930642980699 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1125899906842624 ≡ 1 [MOD 2^52] :=
    fold_cert 52 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1125899906842624 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 52 1125899906842624 284521425353523 3537930642980699 (b t-8) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=23212362948596366122+2^52*(6561*z) := by
    rw [show b t=(b t-8)+8 by unfold b;omega,pow_add,hz,show (3:ℕ)^8=6561 by decide]
    omega
  have e1 : (3:ℕ)^(b t-8)-1=3537930642980698+2^52*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 52 23212362948596366122 6561 5990504761838 7625597484987 (by decide +kernel) (by decide +kernel) z,
    affine 52 3537930642980698 1 5990504761838 7625597484987 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_15 (t : ℕ) (phase : t%562949953421312=221231444764143) : Ready t := by
  refine ⟨24,50,52,(b t-8),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_221231444764143 t phase,upper_221231444764143 t phase⟩

private theorem phase32_16 (t : ℕ) (phase : t%34359738368=11996833040) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_0 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem phase32_17 (t : ℕ) (phase : t%1099511627776=595522077393) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_1 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_1722810268859730 (t : ℕ) (phase : t%2251799813685248=1722810268859730) :
    shortcutStep^[54] (3^(a t-24)-1)=shortcutStep^[54] (3^(a t-4)-1) := by
  have ph : (a t-24)%4503599627370496=1115487060480568 := by unfold a;omega
  have base : (3:ℕ)^1115487060480568 ≡ 6529661557329761 [MOD 2^54] :=
    fold_cert 54 [true,true,true,true,true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,true,false,true,true,true,false,true,false,false,true,false,false,false,true,true,true,false,false,false] 1115487060480568 6529661557329761 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4503599627370496 ≡ 1 [MOD 2^54] :=
    fold_cert 54 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4503599627370496 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 54 4503599627370496 1115487060480568 6529661557329761 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=6529661557329760+2^54*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=22767522061906777867858160+2^54*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 54 6529661557329760 1 307115880563 847288609443 (by decide +kernel) (by decide +kernel) z,
    affine 54 22767522061906777867858160 3486784401 307115880563 847288609443 (by decide +kernel) (by decide +kernel) z]

private theorem upper_1722810268859730 (t : ℕ) (phase : t%2251799813685248=1722810268859730) :
    shortcutStep^[34] (3^(b t)-17)=shortcutStep^[34] (3^(b t+2)-1) := by
  have ph : (b t)%4294967296=4291826041 := by unfold b;omega
  have base : (3:ℕ)^4291826041 ≡ 14754900259 [MOD 2^34] :=
    fold_cert 34 [true,true,true,true,true,true,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,true,true,true,false,false,true] 4291826041 14754900259 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4294967296 ≡ 1 [MOD 2^34] :=
    fold_cert 34 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4294967296 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 34 4294967296 4291826041 14754900259 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=14754900242+2^34*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=132794102330+2^34*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 34 14754900242 1 332735402 387420489 (by decide +kernel) (by decide +kernel) z,
    affine 34 132794102330 9 332735402 387420489 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_18 (t : ℕ) (phase : t%2251799813685248=1722810268859730) : Ready t := by
  refine ⟨24,54,34,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_1722810268859730 t phase,upper_1722810268859730 t phase⟩

private theorem phase32_19 (t : ℕ) (phase : t%70368744177664=70084682970419) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_3 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem phase32_20 (t : ℕ) (phase : t%1099511627776=377129562804) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_4 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_46316471114828277 (t : ℕ) (phase : t%576460752303423488=46316471114828277) :
    shortcutStep^[62] (3^(a t-28)-1)=shortcutStep^[62] (3^(a t-4)-1) := by
  have ph : (a t-28)%1152921504606846976=751044084364973114 := by unfold a;omega
  have base : (3:ℕ)^751044084364973114 ≡ 432472838818132585 [MOD 2^62] :=
    fold_cert 62 [true,false,true,false,false,true,true,false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,true,false,false,true,true,true,false,true,true,true,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false] 751044084364973114 432472838818132585 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1152921504606846976 ≡ 1 [MOD 2^62] :=
    fold_cert 62 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1152921504606846976 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 62 1152921504606846976 751044084364973114 432472838818132585 (a t-28) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-28)-1=432472838818132584+2^62*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=122143103408027409839552333384+2^62*(282429536481*z) := by
    rw [show a t-4=(a t-28)+24 by unfold a;omega,pow_add,hz,show (3:ℕ)^24=282429536481 by decide]
    omega
  rw [e0,e1,affine 62 432472838818132584 1 6435991958159 68630377364883 (by decide +kernel) (by decide +kernel) z,
    affine 62 122143103408027409839552333384 282429536481 6435991958159 68630377364883 (by decide +kernel) (by decide +kernel) z]

private theorem upper_46316471114828277 (t : ℕ) (phase : t%576460752303423488=46316471114828277) :
    shortcutStep^[62] (3^(b t)-17)=shortcutStep^[62] (3^(b t+2)-1) := by
  have ph : (b t)%1152921504606846976=792370282215941175 := by unfold b;omega
  have base : (3:ℕ)^792370282215941175 ≡ 3198411704298547147 [MOD 2^62] :=
    fold_cert 62 [true,false,true,false,true,true,true,true,true,true,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,false,false,false,false,true,true,true,false,true,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true] 792370282215941175 3198411704298547147 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1152921504606846976 ≡ 1 [MOD 2^62] :=
    fold_cert 62 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1152921504606846976 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 62 1152921504606846976 792370282215941175 3198411704298547147 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3198411704298547130+2^62*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=28785705338686924322+2^62*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 62 3198411704298547130 1 428384285533406 617673396283947 (by decide +kernel) (by decide +kernel) z,
    affine 62 28785705338686924322 9 428384285533406 617673396283947 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_21 (t : ℕ) (phase : t%576460752303423488=46316471114828277) : Ready t := by
  refine ⟨28,62,62,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_46316471114828277 t phase,upper_46316471114828277 t phase⟩

private theorem lower_193610073199862 (t : ℕ) (phase : t%281474976710656=193610073199862) :
    shortcutStep^[51] (3^(a t-22)-1)=shortcutStep^[51] (3^(a t-4)-1) := by
  have ph : (a t-22)%562949953421312=393365855922818 := by unfold a;omega
  have base : (3:ℕ)^393365855922818 ≡ 147936527618569 [MOD 2^51] :=
    fold_cert 51 [true,false,true,true,false,false,true,false,true,true,true,false,false,false,false,true,true,true,false,true,false,false,false,false,false,false,false,false,true,true,false,true,true,true,true,true,false,true,false,true,false,true,false,false,false,false,false,true,false] 393365855922818 147936527618569 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^562949953421312 ≡ 1 [MOD 2^51] :=
    fold_cert 51 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 562949953421312 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 51 562949953421312 393365855922818 147936527618569 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=147936527618568+2^51*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=57313641870948007460240+2^51*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 51 147936527618568 1 6184925894 94143178827 (by decide +kernel) (by decide +kernel) z,
    affine 51 57313641870948007460240 387420489 6184925894 94143178827 (by decide +kernel) (by decide +kernel) z]

private theorem upper_193610073199862 (t : ℕ) (phase : t%281474976710656=193610073199862) :
    shortcutStep^[42] (3^(b t)-17)=shortcutStep^[42] (3^(b t-2)-1) := by
  have ph : (b t-2)%1099511627776=734586991199 := by unfold b;omega
  have base : (3:ℕ)^734586991199 ≡ 2977103700267 [MOD 2^42] :=
    fold_cert 42 [true,false,true,false,true,false,true,true,false,false,false,false,true,false,false,false,true,true,false,false,true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true,true,true,true,true] 734586991199 2977103700267 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1099511627776 ≡ 1 [MOD 2^42] :=
    fold_cert 42 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1099511627776 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 42 1099511627776 734586991199 2977103700267 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=26793933302386+2^42*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=2977103700266+2^42*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 42 26793933302386 9 7080770099 10460353203 (by decide +kernel) (by decide +kernel) z,
    affine 42 2977103700266 1 7080770099 10460353203 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_22 (t : ℕ) (phase : t%281474976710656=193610073199862) : Ready t := by
  refine ⟨22,51,42,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_193610073199862 t phase,upper_193610073199862 t phase⟩

private theorem phase32_23 (t : ℕ) (phase : t%35184372088832=15109618292215) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_7 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_2728931732544440 (t : ℕ) (phase : t%9007199254740992=2728931732544440) :
    shortcutStep^[56] (3^(a t-26)-1)=shortcutStep^[56] (3^(a t-4)-1) := by
  have ph : (a t-26)%18014398509481984=17979907762595970 := by unfold a;omega
  have base : (3:ℕ)^17979907762595970 ≡ 56172704729623049 [MOD 2^56] :=
    fold_cert 56 [true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,false,true,false,false,false,false,true,false,true,true,true,true,true,true,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,false,false,true,false,false,false,false,false,true,false] 17979907762595970 56172704729623049 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^18014398509481984 ≡ 1 [MOD 2^56] :=
    fold_cert 56 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 18014398509481984 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 56 18014398509481984 17979907762595970 56172704729623049 (a t-26) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-26)-1=56172704729623048+2^56*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1762758995519057128769327840+2^56*(31381059609*z) := by
    rw [show a t-4=(a t-26)+22 by unfold a;omega,pow_add,hz,show (3:ℕ)^22=31381059609 by decide]
    omega
  rw [e0,e1,affine 56 56172704729623048 1 1981518818987 2541865828329 (by decide +kernel) (by decide +kernel) z,
    affine 56 1762758995519057128769327840 31381059609 1981518818987 2541865828329 (by decide +kernel) (by decide +kernel) z]

private theorem upper_2728931732544440 (t : ℕ) (phase : t%9007199254740992=2728931732544440) :
    shortcutStep^[42] (3^(b t)-17)=shortcutStep^[42] (3^(b t+4)-1) := by
  have ph : (b t)%1099511627776=941175868981 := by unfold b;omega
  have base : (3:ℕ)^941175868981 ≡ 2084141239859 [MOD 2^42] :=
    fold_cert 42 [true,true,false,true,true,false,true,true,false,false,true,false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,false,false,true,true,true,false,false,false,true,true,false,true,false,true] 941175868981 2084141239859 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1099511627776 ≡ 1 [MOD 2^42] :=
    fold_cert 42 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1099511627776 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 42 1099511627776 941175868981 2084141239859 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=2084141239842+2^42*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+4)-1=168815440428578+2^42*(81*z) := by
    rw [show b t+4=(b t)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 42 2084141239842 1 133837385042 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 42 168815440428578 81 133837385042 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_24 (t : ℕ) (phase : t%9007199254740992=2728931732544440) : Ready t := by
  refine ⟨26,56,42,(b t+4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_2728931732544440 t phase,upper_2728931732544440 t phase⟩

private theorem lower_963383049571897 (t : ℕ) (phase : t%2305843009213693952=963383049571897) :
    shortcutStep^[50] (3^(a t-20)-1)=shortcutStep^[50] (3^(a t-4)-1) := by
  have ph : (a t-20)%281474976710656=251411511848394 := by unfold a;omega
  have base : (3:ℕ)^251411511848394 ≡ 62869751118249 [MOD 2^50] :=
    fold_cert 50 [true,true,true,false,false,true,false,false,true,false,true,false,true,false,false,false,false,true,false,false,true,true,false,true,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false] 251411511848394 62869751118249 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^281474976710656 ≡ 1 [MOD 2^50] :=
    fold_cert 50 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 281474976710656 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 50 281474976710656 251411511848394 62869751118249 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=62869751118248+2^50*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=2706336635726702711528+2^50*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 50 62869751118248 1 194700494 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 50 2706336635726702711528 43046721 194700494 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_963383049571897 (t : ℕ) (phase : t%2305843009213693952=963383049571897) :
    shortcutStep^[64] (3^(b t)-17)=shortcutStep^[64] (3^(b t+4)-1) := by
  have ph : (b t)%4611686018427387904=40462088082020191 := by unfold b;omega
  have base : (3:ℕ)^40462088082020191 ≡ 3030756050283711787 [MOD 2^64] :=
    fold_cert 64 [true,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,true,true,true,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,true,false,true,true,true,true,true] 40462088082020191 3030756050283711787 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4611686018427387904 ≡ 1 [MOD 2^64] :=
    fold_cert 64 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4611686018427387904 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 64 4611686018427387904 40462088082020191 3030756050283711787 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3030756050283711770+2^64*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+4)-1=245491240072980654746+2^64*(81*z) := by
    rw [show b t+4=(b t)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 64 3030756050283711770 1 913340391055454 5559060566555523 (by decide +kernel) (by decide +kernel) z,
    affine 64 245491240072980654746 81 913340391055454 5559060566555523 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_25 (t : ℕ) (phase : t%2305843009213693952=963383049571897) : Ready t := by
  refine ⟨20,50,64,(b t+4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_963383049571897 t phase,upper_963383049571897 t phase⟩

private theorem phase32_26 (t : ℕ) (phase : t%2199023255552=835611902106) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_10 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem phase32_27 (t : ℕ) (phase : t%4503599627370496=3661882951323) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_11 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_18608243708 (t : ℕ) (phase : t%68719476736=18608243708) :
    shortcutStep^[39] (3^(a t-22)-1)=shortcutStep^[39] (3^(a t-4)-1) := by
  have ph : (a t-22)%137438953472=128632457742 := by unfold a;omega
  have base : (3:ℕ)^128632457742 ≡ 539371258745 [MOD 2^39] :=
    fold_cert 39 [true,true,true,false,true,true,true,true,true,false,false,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true,true,true,false] 128632457742 539371258745 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^137438953472 ≡ 1 [MOD 2^39] :=
    fold_cert 39 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 137438953472 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 39 137438953472 128632457742 539371258745 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=539371258744+2^39*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=208963476815533426304+2^39*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 39 539371258744 1 10262763452 10460353203 (by decide +kernel) (by decide +kernel) z,
    affine 39 208963476815533426304 387420489 10262763452 10460353203 (by decide +kernel) (by decide +kernel) z]

private theorem upper_18608243708 (t : ℕ) (phase : t%68719476736=18608243708) :
    shortcutStep^[29] (3^(b t)-17)=shortcutStep^[29] (3^(b t)-1) := by
  have ph : (b t)%134217728=130623837 := by unfold b;omega
  have base : (3:ℕ)^130623837 ≡ 501186707 [MOD 2^29] :=
    fold_cert 29 [true,true,true,true,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,true,false,true] 130623837 501186707 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^134217728 ≡ 1 [MOD 2^29] :=
    fold_cert 29 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 134217728 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 29 134217728 130623837 501186707 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=501186690+2^29*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=501186706+2^29*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 29 501186690 1 13395179 14348907 (by decide +kernel) (by decide +kernel) z,
    affine 29 501186706 1 13395179 14348907 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_28 (t : ℕ) (phase : t%68719476736=18608243708) : Ready t := by
  refine ⟨22,39,29,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_18608243708 t phase,upper_18608243708 t phase⟩

private theorem phase32_29 (t : ℕ) (phase : t%34359738368=20469181053) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_13 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

private theorem lower_171465541118 (t : ℕ) (phase : t%549755813888=171465541118) :
    shortcutStep^[42] (3^(a t-22)-1)=shortcutStep^[42] (3^(a t-4)-1) := by
  have ph : (a t-22)%1099511627776=321609436818 := by unfold a;omega
  have base : (3:ℕ)^321609436818 ≡ 51221001033 [MOD 2^42] :=
    fold_cert 42 [true,false,false,true,false,true,false,true,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,false,false,true,false] 321609436818 51221001033 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1099511627776 ≡ 1 [MOD 2^42] :=
    fold_cert 42 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1099511627776 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 42 1099511627776 321609436818 51221001033 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=51221001032+2^42*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=19844065267274365136+2^42*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 42 51221001032 1 121824488 10460353203 (by decide +kernel) (by decide +kernel) z,
    affine 42 19844065267274365136 387420489 121824488 10460353203 (by decide +kernel) (by decide +kernel) z]

private theorem upper_171465541118 (t : ℕ) (phase : t%549755813888=171465541118) :
    shortcutStep^[28] (3^(b t)-17)=shortcutStep^[28] (3^(b t)-1) := by
  have ph : (b t)%67108864=33422769 := by unfold b;omega
  have base : (3:ℕ)^33422769 ≡ 3472195 [MOD 2^28] :=
    fold_cert 28 [true,true,true,true,true,true,true,false,true,true,true,true,true,true,true,false,true,true,false,true,true,false,false,false,true] 33422769 3472195 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^67108864 ≡ 1 [MOD 2^28] :=
    fold_cert 28 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 67108864 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 28 67108864 33422769 3472195 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3472178+2^28*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=3472194+2^28*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 28 3472178 1 61868 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 28 3472194 1 61868 4782969 (by decide +kernel) (by decide +kernel) z]

private theorem phase32_30 (t : ℕ) (phase : t%549755813888=171465541118) : Ready t := by
  refine ⟨22,42,28,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_171465541118 t phase,upper_171465541118 t phase⟩

private theorem phase32_31 (t : ℕ) (phase : t%18014398509481984=11426916979781823) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    phase16_15 t phase
  exact ⟨n,H,J,h,hn,by omega,even,lowroom,by omega,hj,by omega,odd,he,room,by omega,lo,hi⟩

/-- Each of thirty-two grade residues contains a whole progression of
actual paired donor certificates with a common period 2^61. -/
theorem every_mod32 (i : ℕ) (hi : i<32) :
    ∃ r : ℕ, r%32=i ∧ ∀ v : ℕ, Ready (r+2305843009213693952*v) := by
  interval_cases i
  · refine ⟨336527401592886848,by decide,?_⟩
    intro v
    exact phase32_0 _ (by omega)
  · refine ⟨4639255872129,by decide,?_⟩
    intro v
    exact phase32_1 _ (by omega)
  · refine ⟨2592684709378,by decide,?_⟩
    intro v
    exact phase32_2 _ (by omega)
  · refine ⟨8701646535635523,by decide,?_⟩
    intro v
    exact phase32_3 _ (by omega)
  · refine ⟨13403975897572,by decide,?_⟩
    intro v
    exact phase32_4 _ (by omega)
  · refine ⟨29273634681285,by decide,?_⟩
    intro v
    exact phase32_5 _ (by omega)
  · refine ⟨6208639456486,by decide,?_⟩
    intro v
    exact phase32_6 _ (by omega)
  · refine ⟨261940736391,by decide,?_⟩
    intro v
    exact phase32_7 _ (by omega)
  · refine ⟨98431770792,by decide,?_⟩
    intro v
    exact phase32_8 _ (by omega)
  · refine ⟨35814011066281,by decide,?_⟩
    intro v
    exact phase32_9 _ (by omega)
  · refine ⟨23960708587178,by decide,?_⟩
    intro v
    exact phase32_10 _ (by omega)
  · refine ⟨427231427926475,by decide,?_⟩
    intro v
    exact phase32_11 _ (by omega)
  · refine ⟨7770590220,by decide,?_⟩
    intro v
    exact phase32_12 _ (by omega)
  · refine ⟨8509343721229,by decide,?_⟩
    intro v
    exact phase32_13 _ (by omega)
  · refine ⟨45054994894,by decide,?_⟩
    intro v
    exact phase32_14 _ (by omega)
  · refine ⟨221231444764143,by decide,?_⟩
    intro v
    exact phase32_15 _ (by omega)
  · refine ⟨11996833040,by decide,?_⟩
    intro v
    exact phase32_16 _ (by omega)
  · refine ⟨595522077393,by decide,?_⟩
    intro v
    exact phase32_17 _ (by omega)
  · refine ⟨1722810268859730,by decide,?_⟩
    intro v
    exact phase32_18 _ (by omega)
  · refine ⟨70084682970419,by decide,?_⟩
    intro v
    exact phase32_19 _ (by omega)
  · refine ⟨377129562804,by decide,?_⟩
    intro v
    exact phase32_20 _ (by omega)
  · refine ⟨46316471114828277,by decide,?_⟩
    intro v
    exact phase32_21 _ (by omega)
  · refine ⟨193610073199862,by decide,?_⟩
    intro v
    exact phase32_22 _ (by omega)
  · refine ⟨15109618292215,by decide,?_⟩
    intro v
    exact phase32_23 _ (by omega)
  · refine ⟨2728931732544440,by decide,?_⟩
    intro v
    exact phase32_24 _ (by omega)
  · refine ⟨963383049571897,by decide,?_⟩
    intro v
    exact phase32_25 _ (by omega)
  · refine ⟨835611902106,by decide,?_⟩
    intro v
    exact phase32_26 _ (by omega)
  · refine ⟨3661882951323,by decide,?_⟩
    intro v
    exact phase32_27 _ (by omega)
  · refine ⟨18608243708,by decide,?_⟩
    intro v
    exact phase32_28 _ (by omega)
  · refine ⟨20469181053,by decide,?_⟩
    intro v
    exact phase32_29 _ (by omega)
  · refine ⟨171465541118,by decide,?_⟩
    intro v
    exact phase32_30 _ (by omega)
  · refine ⟨11426916979781823,by decide,?_⟩
    intro v
    exact phase32_31 _ (by omega)

private theorem select_grade (N r R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 2) :
    ∃ q : ℕ, (r+2^61*q)%N=R%N := by
  let e (i : Fin N) : Fin N := ⟨(2^61*(i:ℕ)+r)%N,Nat.mod_lt _ hN⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hm : Nat.ModEq N (2^61*(x:ℕ)+r) (2^61*(y:ℕ)+r) := congrArg Fin.val hxy
    have he := (Nat.ModEq.add_right_cancel' r hm).cancel_left_of_coprime (hc.pow_right 61)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2
    (⟨R%N,Nat.mod_lt _ hN⟩ : Fin N)
  have hm : (2^61*(i:ℕ)+r)%N=R%N := congrArg Fin.val he
  exact ⟨i,by rw [add_comm];exact hm⟩

/-- Every grade residue modulo 32N, with N odd, contains a cofinal
progression of genuine lower and upper physical receipts. No
all-grade pointwise assertion is made. -/
theorem every_residue (N R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 2) :
    ∃ r : ℕ, r%32=R%32 ∧ r%N=R%N ∧ ∀ v : ℕ, Ready (r+2^61*N*v) := by
  obtain ⟨r,hr,hp⟩ := every_mod32 (R%32) (Nat.mod_lt _ (by decide))
  obtain ⟨q,hq⟩ := select_grade N r R hN hc
  have h8 : (r+2^61*q)%32=R%32 := by
    change (r+2305843009213693952*q)%32=R%32
    omega
  refine ⟨r+2^61*q,h8,hq,?_⟩
  intro v
  have eq : r+2305843009213693952*(q+N*v)=(r+2^61*q)+2^61*N*v := by
    change r+2305843009213693952*(q+N*v)=r+2305843009213693952*q+2305843009213693952*N*v
    ring
  rw [←eq]
  exact hp (q+N*v)

#print axioms Ready.receipt
#print axioms Ready.physical
#print axioms every_mod32
#print axioms every_residue
end CollatzConjecture.PureSparseJointResidues32
