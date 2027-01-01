import Collatz.Community.Ledger.PureSparseJointResidues

namespace CollatzConjecture.PureSparseJointResidues16
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (C)
open PureSparseJointDonors (nested_joint)
open PureEvenLowerDonor (lower_donor)
open PureMersenneUpperDonor (upper_contact)
open private ready_0 ready_1 ready_2 ready_3 ready_4 ready_5 ready_6 ready_7 from Collatz.Community.Ledger.PureSparseJointResidues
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
    H≤53 ∧ 2≤J ∧ J≤57 ∧ h%2=1 ∧ 64≤h+1 ∧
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
      2^(272+24*t)*u<B t ∧ cl≤a t+49 ∧ pl≤a t+53 ∧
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

private theorem phase16_0 (t : ℕ) (phase : t%34359738368=11996833040) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    ready_0 t phase
  exact ⟨n,H,J,h,hn,hnmax,even,lowroom,by omega,hj,by omega,odd,he,room,hb,lo,hi⟩

private theorem phase16_1 (t : ℕ) (phase : t%1099511627776=595522077393) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    ready_1 t phase
  exact ⟨n,H,J,h,hn,hnmax,even,lowroom,by omega,hj,by omega,odd,he,room,hb,lo,hi⟩

private theorem phase16_2 (t : ℕ) (phase : t%70368744177664=2592684709378) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    ready_2 t phase
  exact ⟨n,H,J,h,hn,hnmax,even,lowroom,by omega,hj,by omega,odd,he,room,hb,lo,hi⟩

private theorem phase16_3 (t : ℕ) (phase : t%70368744177664=70084682970419) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    ready_3 t phase
  exact ⟨n,H,J,h,hn,hnmax,even,lowroom,by omega,hj,by omega,odd,he,room,hb,lo,hi⟩

private theorem lower_377129562804 (t : ℕ) (phase : t%1099511627776=377129562804) :
    shortcutStep^[43] (3^(a t-22)-1)=shortcutStep^[43] (3^(a t-4)-1) := by
  have ph : (a t-22)%2199023255552=701295334782 := by unfold a;omega
  have base : (3:ℕ)^701295334782 ≡ 5269554961465 [MOD 2^43] :=
    fold_cert 43 [true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,false,false,true,true,true,false,true,false,true,true,false,false,true,false,true,false,true,false,true,true,true,true,true,true,false] 701295334782 5269554961465 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2199023255552 ≡ 1 [MOD 2^43] :=
    fold_cert 43 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 2199023255552 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 43 2199023255552 701295334782 5269554961465 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=5269554961464+2^43*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=2041533559983146456384+2^43*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 43 5269554961464 1 18799735058 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 43 2041533559983146456384 387420489 18799735058 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem upper_377129562804 (t : ℕ) (phase : t%1099511627776=377129562804) :
    shortcutStep^[27] (3^(b t)-17)=shortcutStep^[27] (3^(b t-2)-1) := by
  have ph : (b t-2)%33554432=4903819 := by unfold b;omega
  have base : (3:ℕ)^4903819 ≡ 97306107 [MOD 2^27] :=
    fold_cert 27 [true,false,false,true,false,true,false,true,true,false,true,false,false,true,true,true,false,false,false,true,false,true,true] 4903819 97306107 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^33554432 ≡ 1 [MOD 2^27] :=
    fold_cert 27 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 33554432 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 27 33554432 4903819 97306107 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=875754946+2^27*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=97306106+2^27*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 27 875754946 9 3467591 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 27 97306106 1 3467591 4782969 (by decide +kernel) (by decide +kernel) z]

private theorem phase16_4 (t : ℕ) (phase : t%1099511627776=377129562804) : Ready t := by
  refine ⟨22,43,27,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_377129562804 t phase,upper_377129562804 t phase⟩

private theorem lower_29273634681285 (t : ℕ) (phase : t%70368744177664=29273634681285) :
    shortcutStep^[45] (3^(a t-20)-1)=shortcutStep^[45] (3^(a t-4)-1) := by
  have ph : (a t-20)%8796093022208=5715517102050 := by unfold a;omega
  have base : (3:ℕ)^5715517102050 ≡ 33885290556809 [MOD 2^45] :=
    fold_cert 45 [true,false,true,false,false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,true,true,true,false,true,true,true,false,true,false,true,true,true,true,true,true,false,false,false,true,false] 5715517102050 33885290556809 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8796093022208 ≡ 1 [MOD 2^45] :=
    fold_cert 45 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 8796093022208 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 45 8796093022208 5715517102050 33885290556809 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=33885290556808+2^45*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1458650648602891673288+2^45*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 45 33885290556808 1 10074134810 10460353203 (by decide +kernel) (by decide +kernel) z,
    affine 45 1458650648602891673288 43046721 10074134810 10460353203 (by decide +kernel) (by decide +kernel) z]

private theorem upper_29273634681285 (t : ℕ) (phase : t%70368744177664=29273634681285) :
    shortcutStep^[49] (3^(b t)-17)=shortcutStep^[49] (3^(b t+2)-1) := by
  have ph : (b t)%140737488355328=103592749771863 := by unfold b;omega
  have base : (3:ℕ)^103592749771863 ≡ 345336846325579 [MOD 2^49] :=
    fold_cert 49 [true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true,true,true] 103592749771863 345336846325579 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^140737488355328 ≡ 1 [MOD 2^49] :=
    fold_cert 49 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 140737488355328 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 49 140737488355328 103592749771863 345336846325579 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=345336846325562+2^49*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=3108031616930210+2^49*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 49 345336846325562 1 173253989711 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 49 3108031616930210 9 173253989711 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase16_5 (t : ℕ) (phase : t%70368744177664=29273634681285) : Ready t := by
  refine ⟨20,45,49,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_29273634681285 t phase,upper_29273634681285 t phase⟩

private theorem lower_6208639456486 (t : ℕ) (phase : t%8796093022208=6208639456486) :
    shortcutStep^[46] (3^(a t-20)-1)=shortcutStep^[46] (3^(a t-4)-1) := by
  have ph : (a t-20)%17592186044416=5149925107300 := by unfold a;omega
  have base : (3:ℕ)^5149925107300 ≡ 31343974599633 [MOD 2^46] :=
    fold_cert 46 [true,false,false,true,false,true,false,true,true,true,true,false,false,false,false,true,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,true,true,false,false,true,true,false,false,true,false,false] 5149925107300 31343974599633 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^17592186044416 ≡ 1 [MOD 2^46] :=
    fold_cert 46 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 17592186044416 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 46 17592186044416 5149925107300 31343974599633 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=31343974599632+2^46*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1349255329621488453392+2^46*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 46 31343974599632 1 1553099789 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 46 1349255329621488453392 43046721 1553099789 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_6208639456486 (t : ℕ) (phase : t%8796093022208=6208639456486) :
    shortcutStep^[25] (3^(b t)-17)=shortcutStep^[25] (3^(b t+4)-1) := by
  have ph : (b t)%8388608=7925697 := by unfold b;omega
  have base : (3:ℕ)^7925697 ≡ 2951427 [MOD 2^25] :=
    fold_cert 25 [true,true,true,true,false,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,false,false,true] 7925697 2951427 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8388608 ≡ 1 [MOD 2^25] :=
    fold_cert 25 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 8388608 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 25 8388608 7925697 2951427 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=2951410+2^25*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+4)-1=239065586+2^25*(81*z) := by
    rw [show b t+4=(b t)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 25 2951410 1 420707 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 25 239065586 81 420707 4782969 (by decide +kernel) (by decide +kernel) z]

private theorem phase16_6 (t : ℕ) (phase : t%8796093022208=6208639456486) : Ready t := by
  refine ⟨20,46,25,(b t+4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_6208639456486 t phase,upper_6208639456486 t phase⟩

private theorem phase16_7 (t : ℕ) (phase : t%35184372088832=15109618292215) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    ready_7 t phase
  exact ⟨n,H,J,h,hn,hnmax,even,lowroom,by omega,hj,by omega,odd,he,room,hb,lo,hi⟩

private theorem lower_98431770792 (t : ℕ) (phase : t%274877906944=98431770792) :
    shortcutStep^[41] (3^(a t-20)-1)=shortcutStep^[41] (3^(a t-4)-1) := by
  have ph : (a t-20)%549755813888=449182920296 := by unfold a;omega
  have base : (3:ℕ)^449182920296 ≡ 1628449414433 [MOD 2^41] :=
    fold_cert 41 [true,true,false,true,false,false,false,true,false,false,true,false,true,false,true,false,true,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false,false] 449182920296 1628449414433 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^549755813888 ≡ 1 [MOD 2^41] :=
    fold_cert 41 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 549755813888 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 41 549755813888 449182920296 1628449414433 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=1628449414432+2^41*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=70099407605710724192+2^41*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 41 1628449414432 1 2582079113 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 41 70099407605710724192 43046721 2582079113 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_98431770792 (t : ℕ) (phase : t%274877906944=98431770792) :
    shortcutStep^[24] (3^(b t)-17)=shortcutStep^[24] (3^(b t-4)-1) := by
  have ph : (b t-4)%4194304=1858961 := by unfold b;omega
  have base : (3:ℕ)^1858961 ≡ 3432387 [MOD 2^24] :=
    fold_cert 24 [true,true,true,false,false,false,true,false,true,true,true,false,true,true,false,false,true,false,false,false,true] 1858961 3432387 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4194304 ≡ 1 [MOD 2^24] :=
    fold_cert 24 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4194304 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 24 4194304 1858961 3432387 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=278023330+2^24*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=3432386+2^24*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 24 278023330 81 326177 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 24 3432386 1 326177 1594323 (by decide +kernel) (by decide +kernel) z]

private theorem phase16_8 (t : ℕ) (phase : t%274877906944=98431770792) : Ready t := by
  refine ⟨20,41,24,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_98431770792 t phase,upper_98431770792 t phase⟩

private theorem lower_35814011066281 (t : ℕ) (phase : t%140737488355328=35814011066281) :
    shortcutStep^[50] (3^(a t-24)-1)=shortcutStep^[50] (3^(a t-4)-1) := by
  have ph : (a t-24)%281474976710656=111924916690086 := by unfold a;omega
  have base : (3:ℕ)^111924916690086 ≡ 98451543791449 [MOD 2^50] :=
    fold_cert 50 [true,true,false,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,false,true,true,true,false,false,true,true,false,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,false] 111924916690086 98451543791449 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^281474976710656 ≡ 1 [MOD 2^50] :=
    fold_cert 50 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 281474976710656 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 50 281474976710656 111924916690086 98451543791449 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=98451543791448+2^50*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=343279307146392770387048+2^50*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 50 98451543791448 1 24696355076 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 50 343279307146392770387048 3486784401 24696355076 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem upper_35814011066281 (t : ℕ) (phase : t%140737488355328=35814011066281) :
    shortcutStep^[23] (3^(b t)-17)=shortcutStep^[23] (3^(b t-4)-1) := by
  have ph : (b t-4)%2097152=1991611 := by unfold b;omega
  have base : (3:ℕ)^1991611 ≡ 522555 [MOD 2^23] :=
    fold_cert 23 [true,true,true,true,false,false,true,true,false,false,false,true,true,true,false,true,true,true,false,true,true] 1991611 522555 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2097152 ≡ 1 [MOD 2^23] :=
    fold_cert 23 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 2097152 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 23 2097152 1991611 522555 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=42326938+2^23*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=522554+2^23*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 23 42326938 81 11036 177147 (by decide +kernel) (by decide +kernel) z,
    affine 23 522554 1 11036 177147 (by decide +kernel) (by decide +kernel) z]

private theorem phase16_9 (t : ℕ) (phase : t%140737488355328=35814011066281) : Ready t := by
  refine ⟨24,50,23,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_35814011066281 t phase,upper_35814011066281 t phase⟩

private theorem lower_835611902106 (t : ℕ) (phase : t%2199023255552=835611902106) :
    shortcutStep^[40] (3^(a t-20)-1)=shortcutStep^[40] (3^(a t-4)-1) := by
  have ph : (a t-20)%274877906944=174804150988 := by unfold a;omega
  have base : (3:ℕ)^174804150988 ≡ 225805953777 [MOD 2^40] :=
    fold_cert 40 [true,false,true,false,false,false,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,false,true,true,false,false,true,true,false,false] 174804150988 225805953777 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^274877906944 ≡ 1 [MOD 2^40] :=
    fold_cert 40 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 274877906944 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 40 274877906944 174804150988 225805953777 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=225805953776+2^40*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=9720205892377415216+2^40*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 40 225805953776 1 716078537 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 40 9720205892377415216 43046721 716078537 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_835611902106 (t : ℕ) (phase : t%2199023255552=835611902106) :
    shortcutStep^[44] (3^(b t)-17)=shortcutStep^[44] (3^(b t+2)-1) := by
  have ph : (b t)%4398046511104=4309374311241 := by unfold b;omega
  have base : (3:ℕ)^4309374311241 ≡ 3692383016931 [MOD 2^44] :=
    fold_cert 44 [true,true,true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,false,true,false,true,true,true,false,false,true,true,false,false,true,true,false,true,true,false,true,false,false,true,false,false,true] 4309374311241 3692383016931 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4398046511104 ≡ 1 [MOD 2^44] :=
    fold_cert 44 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 4398046511104 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 44 4398046511104 4309374311241 3692383016931 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3692383016914+2^44*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=33231447152378+2^44*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 44 3692383016914 1 6586497623 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 44 33231447152378 9 6586497623 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem phase16_10 (t : ℕ) (phase : t%2199023255552=835611902106) : Ready t := by
  refine ⟨20,40,44,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_835611902106 t phase,upper_835611902106 t phase⟩

private theorem lower_3661882951323 (t : ℕ) (phase : t%4503599627370496=3661882951323) :
    shortcutStep^[42] (3^(a t-22)-1)=shortcutStep^[42] (3^(a t-4)-1) := by
  have ph : (a t-22)%1099511627776=891228305164 := by unfold a;omega
  have base : (3:ℕ)^891228305164 ≡ 3225723848689 [MOD 2^42] :=
    fold_cert 42 [true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,true,false,false,false,false,true,true,false,false] 891228305164 3225723848689 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1099511627776 ≡ 1 [MOD 2^42] :=
    fold_cert 42 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 1099511627776 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 42 1099511627776 891228305164 3225723848689 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=3225723848688+2^42*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1249711510838054388920+2^42*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 42 3225723848688 1 23016271457 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 42 1249711510838054388920 387420489 23016271457 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem upper_3661882951323 (t : ℕ) (phase : t%4503599627370496=3661882951323) :
    shortcutStep^[55] (3^(b t)-17)=shortcutStep^[55] (3^(b t)-1) := by
  have ph : (b t)%9007199254740992=153799083956083 := by unfold b;omega
  have base : (3:ℕ)^153799083956083 ≡ 6582220382322267 [MOD 2^55] :=
    fold_cert 55 [true,false,false,false,true,false,true,true,true,true,true,false,false,false,false,true,false,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,false,false,false,true,false,true,true,true,false,true,true,true,false,false,true,true] 153799083956083 6582220382322267 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^9007199254740992 ≡ 1 [MOD 2^55] :=
    fold_cert 55 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 9007199254740992 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 55 9007199254740992 153799083956083 6582220382322267 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=6582220382322250+2^55*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=6582220382322266+2^55*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 55 6582220382322250 1 51597988427 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 55 6582220382322266 1 51597988427 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase16_11 (t : ℕ) (phase : t%4503599627370496=3661882951323) : Ready t := by
  refine ⟨22,42,55,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_3661882951323 t phase,upper_3661882951323 t phase⟩

private theorem phase16_12 (t : ℕ) (phase : t%34359738368=7770590220) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    ready_4 t phase
  exact ⟨n,H,J,h,hn,hnmax,even,lowroom,by omega,hj,by omega,odd,he,room,hb,lo,hi⟩

private theorem phase16_13 (t : ℕ) (phase : t%34359738368=20469181053) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    ready_5 t phase
  exact ⟨n,H,J,h,hn,hnmax,even,lowroom,by omega,hj,by omega,odd,he,room,hb,lo,hi⟩

private theorem phase16_14 (t : ℕ) (phase : t%137438953472=45054994894) : Ready t := by
  obtain ⟨n,H,J,h,hn,hnmax,even,lowroom,hH,hj,hJ,odd,he,room,hb,lo,hi⟩ :=
    ready_6 t phase
  exact ⟨n,H,J,h,hn,hnmax,even,lowroom,by omega,hj,by omega,odd,he,room,hb,lo,hi⟩

private theorem lower_11426916979781823 (t : ℕ) (phase : t%18014398509481984=11426916979781823) :
    shortcutStep^[53] (3^(a t-24)-1)=shortcutStep^[53] (3^(a t-4)-1) := by
  have ph : (a t-24)%2251799813685248=2075382894728274 := by unfold a;omega
  have base : (3:ℕ)^2075382894728274 ≡ 2892314304972361 [MOD 2^53] :=
    fold_cert 53 [true,true,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,true,true,false,true,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false] 2075382894728274 2892314304972361 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2251799813685248 ≡ 1 [MOD 2^53] :=
    fold_cert 53 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 2251799813685248 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 53 2251799813685248 2075382894728274 2892314304972361 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=2892314304972360+2^53*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=10084876401366785070940760+2^53*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 53 2892314304972360 1 90691342049 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 53 10084876401366785070940760 3486784401 90691342049 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem upper_11426916979781823 (t : ℕ) (phase : t%18014398509481984=11426916979781823) :
    shortcutStep^[57] (3^(b t)-17)=shortcutStep^[57] (3^(b t-2)-1) := by
  have ph : (b t-2)%36028797018963968=11556151904305497 := by unfold b;omega
  have base : (3:ℕ)^11556151904305497 ≡ 50212939281587619 [MOD 2^57] :=
    fold_cert 57 [true,false,true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,true,false,true,false,false,false,false,false,false,false,false,true,false,true,false,true,true,false,false,true] 11556151904305497 50212939281587619 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^36028797018963968 ≡ 1 [MOD 2^57] :=
    fold_cert 57 [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] 36028797018963968 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 57 36028797018963968 11556151904305497 50212939281587619 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=451916453534288554+2^57*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=50212939281587618+2^57*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 57 451916453534288554 9 98404736906 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 57 50212939281587618 1 98404736906 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase16_15 (t : ℕ) (phase : t%18014398509481984=11426916979781823) : Ready t := by
  refine ⟨24,53,57,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_11426916979781823 t phase,upper_11426916979781823 t phase⟩

/-- Each of sixteen grade residues contains a whole progression of
actual paired donor certificates with a common period 2^54. -/
theorem every_mod16 (i : ℕ) (hi : i<16) :
    ∃ r : ℕ, r%16=i ∧ ∀ v : ℕ, Ready (r+18014398509481984*v) := by
  interval_cases i
  · refine ⟨11996833040,by decide,?_⟩
    intro v
    exact phase16_0 _ (by omega)
  · refine ⟨595522077393,by decide,?_⟩
    intro v
    exact phase16_1 _ (by omega)
  · refine ⟨2592684709378,by decide,?_⟩
    intro v
    exact phase16_2 _ (by omega)
  · refine ⟨70084682970419,by decide,?_⟩
    intro v
    exact phase16_3 _ (by omega)
  · refine ⟨377129562804,by decide,?_⟩
    intro v
    exact phase16_4 _ (by omega)
  · refine ⟨29273634681285,by decide,?_⟩
    intro v
    exact phase16_5 _ (by omega)
  · refine ⟨6208639456486,by decide,?_⟩
    intro v
    exact phase16_6 _ (by omega)
  · refine ⟨15109618292215,by decide,?_⟩
    intro v
    exact phase16_7 _ (by omega)
  · refine ⟨98431770792,by decide,?_⟩
    intro v
    exact phase16_8 _ (by omega)
  · refine ⟨35814011066281,by decide,?_⟩
    intro v
    exact phase16_9 _ (by omega)
  · refine ⟨835611902106,by decide,?_⟩
    intro v
    exact phase16_10 _ (by omega)
  · refine ⟨3661882951323,by decide,?_⟩
    intro v
    exact phase16_11 _ (by omega)
  · refine ⟨7770590220,by decide,?_⟩
    intro v
    exact phase16_12 _ (by omega)
  · refine ⟨20469181053,by decide,?_⟩
    intro v
    exact phase16_13 _ (by omega)
  · refine ⟨45054994894,by decide,?_⟩
    intro v
    exact phase16_14 _ (by omega)
  · refine ⟨11426916979781823,by decide,?_⟩
    intro v
    exact phase16_15 _ (by omega)

private theorem select_grade (N r R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 2) :
    ∃ q : ℕ, (r+2^54*q)%N=R%N := by
  let e (i : Fin N) : Fin N := ⟨(2^54*(i:ℕ)+r)%N,Nat.mod_lt _ hN⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hm : Nat.ModEq N (2^54*(x:ℕ)+r) (2^54*(y:ℕ)+r) := congrArg Fin.val hxy
    have he := (Nat.ModEq.add_right_cancel' r hm).cancel_left_of_coprime (hc.pow_right 54)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2
    (⟨R%N,Nat.mod_lt _ hN⟩ : Fin N)
  have hm : (2^54*(i:ℕ)+r)%N=R%N := congrArg Fin.val he
  exact ⟨i,by rw [add_comm];exact hm⟩

/-- Every grade residue modulo 16N, with N odd, contains a cofinal
progression of genuine lower and upper physical receipts. No
all-grade pointwise assertion is made. -/
theorem every_residue (N R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 2) :
    ∃ r : ℕ, r%16=R%16 ∧ r%N=R%N ∧ ∀ v : ℕ, Ready (r+2^54*N*v) := by
  obtain ⟨r,hr,hp⟩ := every_mod16 (R%16) (Nat.mod_lt _ (by decide))
  obtain ⟨q,hq⟩ := select_grade N r R hN hc
  have h8 : (r+2^54*q)%16=R%16 := by
    change (r+18014398509481984*q)%16=R%16
    omega
  refine ⟨r+2^54*q,h8,hq,?_⟩
  intro v
  have eq : r+18014398509481984*(q+N*v)=(r+2^54*q)+2^54*N*v := by
    change r+18014398509481984*(q+N*v)=r+18014398509481984*q+18014398509481984*N*v
    ring
  rw [←eq]
  exact hp (q+N*v)

#print axioms Ready.receipt
#print axioms Ready.physical
#print axioms every_mod16
#print axioms every_residue
end CollatzConjecture.PureSparseJointResidues16
