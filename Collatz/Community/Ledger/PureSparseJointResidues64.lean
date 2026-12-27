import Collatz.Community.Ledger.PureSparseJointResidues32

namespace CollatzConjecture.PureSparseJointResidues64
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open PureSparseJointResidues32 (Ready)
open private phase32_0 phase32_1 phase32_2 phase32_3 phase32_4 phase32_5 phase32_6 phase32_7 phase32_8 phase32_9 phase32_10 phase32_11 phase32_12 phase32_13 phase32_14 phase32_15 phase32_16 phase32_17 phase32_18 phase32_19 phase32_20 phase32_21 phase32_22 phase32_23 phase32_24 phase32_25 phase32_26 phase32_27 phase32_28 phase32_29 phase32_30 phase32_31 from Collatz.Community.Ledger.PureSparseJointResidues32
open private affine from Collatz.Community.Ledger.PureIntegerRelayTail
open private power_shape from Collatz.Community.Ledger.PureMersenneMergePackets
open private fold_cert from Collatz.Community.Ledger.PureUpperMersenneEntry
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private def certBits (r n : ℕ) : List Bool :=
  (List.range n).reverse.map (fun i => r.testBit i)

private theorem phase64_0 (t : ℕ) (phase : t%576460752303423488=336527401592886848) : Ready t := by
  exact phase32_0 t phase

private theorem phase64_1 (t : ℕ) (phase : t%8796093022208=4639255872129) : Ready t := by
  exact phase32_1 t phase

private theorem phase64_2 (t : ℕ) (phase : t%70368744177664=2592684709378) : Ready t := by
  exact phase32_2 t phase

private theorem phase64_3 (t : ℕ) (phase : t%9007199254740992=8701646535635523) : Ready t := by
  exact phase32_3 t phase

private theorem lower_11065155598668804 (t : ℕ) (phase : t%18014398509481984=11065155598668804) :
    shortcutStep^[57] (3^(a t-30)-1)=shortcutStep^[57] (3^(a t-4)-1) := by
  have ph : (a t-30)%36028797018963968=9724329132862486 := by unfold a;omega
  have base : (3:ℕ)^9724329132862486 ≡ 13807001774024729 [MOD 2^57] :=
    fold_cert 57 (certBits 9724329132862486 54) 9724329132862486 13807001774024729 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^36028797018963968 ≡ 1 [MOD 2^57] :=
    fold_cert 57 (certBits 36028797018963968 56) 36028797018963968 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 57 36028797018963968 9724329132862486 13807001774024729 (a t-30) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-30)-1=13807001774024728+2^57*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=35095546001071340255714747840+2^57*(2541865828329*z) := by
    rw [show a t-4=(a t-30)+26 by unfold a;omega,pow_add,hz,show (3:ℕ)^26=2541865828329 by decide]
    omega
  rw [e0,e1,affine 57 13807001774024728 1 19725465886292 205891132094649 (by decide +kernel) (by decide +kernel) z,
    affine 57 35095546001071340255714747840 2541865828329 19725465886292 205891132094649 (by decide +kernel) (by decide +kernel) z]

private theorem upper_11065155598668804 (t : ℕ) (phase : t%18014398509481984=11065155598668804) :
    shortcutStep^[39] (3^(b t)-17)=shortcutStep^[39] (3^(b t-6)-1) := by
  have ph : (b t-6)%137438953472=45557009063 := by unfold b;omega
  have base : (3:ℕ)^45557009063 ≡ 537722162699 [MOD 2^39] :=
    fold_cert 39 (certBits 45557009063 36) 45557009063 537722162699 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^137438953472 ≡ 1 [MOD 2^39] :=
    fold_cert 39 (certBits 137438953472 38) 137438953472 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 39 137438953472 45557009063 537722162699 (b t-6) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=391999456607554+2^39*(729*z) := by
    rw [show b t=(b t-6)+6 by unfold b;omega,pow_add,hz,show (3:ℕ)^6=729 by decide]
    omega
  have e1 : (3:ℕ)^(b t-6)-1=537722162698+2^39*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 39 391999456607554 729 1136820629 1162261467 (by decide +kernel) (by decide +kernel) z,
    affine 39 537722162698 1 1136820629 1162261467 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_4 (t : ℕ) (phase : t%18014398509481984=11065155598668804) : Ready t := by
  refine ⟨30,57,39,(b t-6),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_11065155598668804 t phase,upper_11065155598668804 t phase⟩

private theorem phase64_5 (t : ℕ) (phase : t%70368744177664=29273634681285) : Ready t := by
  exact phase32_5 t phase

private theorem lower_33933245119750 (t : ℕ) (phase : t%70368744177664=33933245119750) :
    shortcutStep^[49] (3^(a t-22)-1)=shortcutStep^[49] (3^(a t-4)-1) := by
  have ph : (a t-22)%140737488355328=128531852574370 := by unfold a;omega
  have base : (3:ℕ)^128531852574370 ≡ 87958735770761 [MOD 2^49] :=
    fold_cert 49 (certBits 128531852574370 47) 128531852574370 87958735770761 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^140737488355328 ≡ 1 [MOD 2^49] :=
    fold_cert 49 (certBits 140737488355328 48) 140737488355328 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 49 140737488355328 128531852574370 87958735770761 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=87958735770760+2^49*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=34077016424130018522128+2^49*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 49 87958735770760 1 14709504710 94143178827 (by decide +kernel) (by decide +kernel) z,
    affine 49 34077016424130018522128 387420489 14709504710 94143178827 (by decide +kernel) (by decide +kernel) z]

private theorem upper_33933245119750 (t : ℕ) (phase : t%70368744177664=33933245119750) :
    shortcutStep^[45] (3^(b t)-17)=shortcutStep^[45] (3^(b t+4)-1) := by
  have ph : (b t)%8796093022208=229225432321 := by unfold b;omega
  have base : (3:ℕ)^229225432321 ≡ 17055513594883 [MOD 2^45] :=
    fold_cert 45 (certBits 229225432321 38) 229225432321 17055513594883 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8796093022208 ≡ 1 [MOD 2^45] :=
    fold_cert 45 (certBits 8796093022208 44) 8796093022208 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 45 8796093022208 229225432321 17055513594883 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=17055513594866+2^45*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+4)-1=1381496601185522+2^45*(81*z) := by
    rw [show b t+4=(b t)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 45 17055513594866 1 136906828604 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 45 1381496601185522 81 136906828604 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_6 (t : ℕ) (phase : t%70368744177664=33933245119750) : Ready t := by
  refine ⟨22,49,45,(b t+4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_33933245119750 t phase,upper_33933245119750 t phase⟩

private theorem phase64_7 (t : ℕ) (phase : t%2199023255552=261940736391) : Ready t := by
  exact phase32_7 t phase

private theorem lower_6490441454210760 (t : ℕ) (phase : t%18014398509481984=6490441454210760) :
    shortcutStep^[57] (3^(a t-26)-1)=shortcutStep^[57] (3^(a t-4)-1) := by
  have ph : (a t-26)%36028797018963968=32052368769307298 := by unfold a;omega
  have base : (3:ℕ)^32052368769307298 ≡ 111026116370556041 [MOD 2^57] :=
    fold_cert 57 (certBits 32052368769307298 55) 32052368769307298 111026116370556041 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^36028797018963968 ≡ 1 [MOD 2^57] :=
    fold_cert 57 (certBits 36028797018963968 56) 36028797018963968 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 57 36028797018963968 32052368769307298 111026116370556041 (a t-26) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-26)-1=111026116370556040+2^57*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=3484117175980189855096047968+2^57*(31381059609*z) := by
    rw [show a t-4=(a t-26)+22 by unfold a;omega,pow_add,hz,show (3:ℕ)^22=31381059609 by decide]
    omega
  rw [e0,e1,affine 57 111026116370556040 1 1958249474066 2541865828329 (by decide +kernel) (by decide +kernel) z,
    affine 57 3484117175980189855096047968 31381059609 1958249474066 2541865828329 (by decide +kernel) (by decide +kernel) z]

private theorem upper_6490441454210760 (t : ℕ) (phase : t%18014398509481984=6490441454210760) :
    shortcutStep^[28] (3^(b t)-17)=shortcutStep^[28] (3^(b t-2)-1) := by
  have ph : (b t-2)%67108864=53276371 := by unfold b;omega
  have base : (3:ℕ)^53276371 ≡ 48662747 [MOD 2^28] :=
    fold_cert 28 (certBits 53276371 26) 53276371 48662747 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^67108864 ≡ 1 [MOD 2^28] :=
    fold_cert 28 (certBits 67108864 27) 67108864 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 28 67108864 53276371 48662747 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=437964706+2^28*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=48662746+2^28*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 28 437964706 9 867071 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 28 48662746 1 867071 4782969 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_8 (t : ℕ) (phase : t%18014398509481984=6490441454210760) : Ready t := by
  refine ⟨26,57,28,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_6490441454210760 t phase,upper_6490441454210760 t phase⟩

private theorem lower_29304791653577 (t : ℕ) (phase : t%70368744177664=29304791653577) :
    shortcutStep^[49] (3^(a t-20)-1)=shortcutStep^[49] (3^(a t-4)-1) := by
  have ph : (a t-20)%140737488355328=104528900517610 := by unfold a;omega
  have base : (3:ℕ)^104528900517610 ≡ 457389591924777 [MOD 2^49] :=
    fold_cert 49 (certBits 104528900517610 47) 104528900517610 457389591924777 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^140737488355328 ≡ 1 [MOD 2^49] :=
    fold_cert 49 (certBits 140737488355328 48) 140737488355328 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 49 140737488355328 104528900517610 457389591924777 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=457389591924776+2^49*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=19689122151889728506216+2^49*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 49 457389591924776 1 2832967451 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 49 19689122151889728506216 43046721 2832967451 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_29304791653577 (t : ℕ) (phase : t%70368744177664=29304791653577) :
    shortcutStep^[45] (3^(b t)-17)=shortcutStep^[45] (3^(b t)-1) := by
  have ph : (b t)%8796093022208=8144319363839 := by unfold b;omega
  have base : (3:ℕ)^8144319363839 ≡ 12037845860011 [MOD 2^45] :=
    fold_cert 45 (certBits 8144319363839 43) 8144319363839 12037845860011 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8796093022208 ≡ 1 [MOD 2^45] :=
    fold_cert 45 (certBits 8796093022208 44) 8796093022208 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 45 8796093022208 8144319363839 12037845860011 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=12037845859994+2^45*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=12037845860010+2^45*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 45 12037845859994 1 397651673 1162261467 (by decide +kernel) (by decide +kernel) z,
    affine 45 12037845860010 1 397651673 1162261467 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_9 (t : ℕ) (phase : t%70368744177664=29304791653577) : Ready t := by
  refine ⟨20,49,45,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_29304791653577 t phase,upper_29304791653577 t phase⟩

private theorem lower_202555118366949386 (t : ℕ) (phase : t%288230376151711744=202555118366949386) :
    shortcutStep^[61] (3^(a t-26)-1)=shortcutStep^[61] (3^(a t-4)-1) := by
  have ph : (a t-26)%576460752303423488=110040509239920038 := by unfold a;omega
  have base : (3:ℕ)^110040509239920038 ≡ 1354482186090089305 [MOD 2^61] :=
    fold_cert 61 (certBits 110040509239920038 57) 110040509239920038 1354482186090089305 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^576460752303423488 ≡ 1 [MOD 2^61] :=
    fold_cert 61 (certBits 576460752303423488 60) 576460752303423488 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 61 576460752303423488 110040509239920038 1354482186090089305 (a t-26) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-26)-1=1354482186090089304+2^61*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=42505086221021723124338381744+2^61*(31381059609*z) := by
    rw [show a t-4=(a t-26)+22 by unfold a;omega,pow_add,hz,show (3:ℕ)^22=31381059609 by decide]
    omega
  rw [e0,e1,affine 61 1354482186090089304 1 4479375183149 7625597484987 (by decide +kernel) (by decide +kernel) z,
    affine 61 42505086221021723124338381744 31381059609 4479375183149 7625597484987 (by decide +kernel) (by decide +kernel) z]

private theorem upper_202555118366949386 (t : ℕ) (phase : t%288230376151711744=202555118366949386) :
    shortcutStep^[61] (3^(b t)-17)=shortcutStep^[61] (3^(b t+4)-1) := by
  have ph : (b t)%576460752303423488=436864439163945897 := by unfold b;omega
  have base : (3:ℕ)^436864439163945897 ≡ 1279685442448128611 [MOD 2^61] :=
    fold_cert 61 (certBits 436864439163945897 59) 436864439163945897 1279685442448128611 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^576460752303423488 ≡ 1 [MOD 2^61] :=
    fold_cert 61 (certBits 576460752303423488 60) 576460752303423488 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 61 576460752303423488 436864439163945897 1279685442448128611 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1279685442448128594+2^61*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+4)-1=103654520838298417490+2^61*(81*z) := by
    rw [show b t+4=(b t)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 61 1279685442448128594 1 27766261480312019 50031545098999707 (by decide +kernel) (by decide +kernel) z,
    affine 61 103654520838298417490 81 27766261480312019 50031545098999707 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_10 (t : ℕ) (phase : t%288230376151711744=202555118366949386) : Ready t := by
  refine ⟨26,61,61,(b t+4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_202555118366949386 t phase,upper_202555118366949386 t phase⟩

private theorem phase64_11 (t : ℕ) (phase : t%144115188075855872=427231427926475) : Ready t := by
  exact phase32_11 t phase

private theorem phase64_12 (t : ℕ) (phase : t%34359738368=7770590220) : Ready t := by
  exact phase32_12 t phase

private theorem phase64_13 (t : ℕ) (phase : t%2251799813685248=8509343721229) : Ready t := by
  exact phase32_13 t phase

private theorem phase64_14 (t : ℕ) (phase : t%137438953472=45054994894) : Ready t := by
  exact phase32_14 t phase

private theorem lower_38592154820963343 (t : ℕ) (phase : t%72057594037927936=38592154820963343) :
    shortcutStep^[57] (3^(a t-22)-1)=shortcutStep^[57] (3^(a t-4)-1) := by
  have ph : (a t-22)%36028797018963968=25066426856103668 := by unfold a;omega
  have base : (3:ℕ)^25066426856103668 ≡ 39972555669815569 [MOD 2^57] :=
    fold_cert 57 (certBits 25066426856103668 55) 25066426856103668 39972555669815569 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^36028797018963968 ≡ 1 [MOD 2^57] :=
    fold_cert 57 (certBits 36028797018963968 56) 36028797018963968 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 57 36028797018963968 25066426856103668 39972555669815569 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=39972555669815568+2^57*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=15486187064179670281793240+2^57*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 57 39972555669815568 1 78336159572 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 57 15486187064179670281793240 387420489 78336159572 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem upper_38592154820963343 (t : ℕ) (phase : t%72057594037927936=38592154820963343) :
    shortcutStep^[59] (3^(b t)-17)=shortcutStep^[59] (3^(b t-4)-1) := by
  have ph : (b t-4)%144115188075855872=35603433646046327 := by unfold b;omega
  have base : (3:ℕ)^35603433646046327 ≡ 285937904730842827 [MOD 2^59] :=
    fold_cert 59 (certBits 35603433646046327 55) 35603433646046327 285937904730842827 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^144115188075855872 ≡ 1 [MOD 2^59] :=
    fold_cert 59 (certBits 144115188075855872 58) 144115188075855872 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 59 144115188075855872 35603433646046327 285937904730842827 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=23160970283198268970+2^59*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=285937904730842826+2^59*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 59 23160970283198268970 81 420274803998 847288609443 (by decide +kernel) (by decide +kernel) z,
    affine 59 285937904730842826 1 420274803998 847288609443 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_15 (t : ℕ) (phase : t%72057594037927936=38592154820963343) : Ready t := by
  refine ⟨22,57,59,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_38592154820963343 t phase,upper_38592154820963343 t phase⟩

private theorem phase64_16 (t : ℕ) (phase : t%34359738368=11996833040) : Ready t := by
  exact phase32_16 t phase

private theorem phase64_17 (t : ℕ) (phase : t%1099511627776=595522077393) : Ready t := by
  exact phase32_17 t phase

private theorem phase64_18 (t : ℕ) (phase : t%2251799813685248=1722810268859730) : Ready t := by
  exact phase32_18 t phase

private theorem lower_4517547575123 (t : ℕ) (phase : t%17592186044416=4517547575123) :
    shortcutStep^[47] (3^(a t-20)-1)=shortcutStep^[47] (3^(a t-4)-1) := by
  have ph : (a t-20)%35184372088832=16683163248254 := by unfold a;omega
  have base : (3:ℕ)^16683163248254 ≡ 139437504737337 [MOD 2^47] :=
    fold_cert 47 (certBits 16683163248254 44) 16683163248254 139437504737337 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^35184372088832 ≡ 1 [MOD 2^47] :=
    fold_cert 47 (certBits 35184372088832 46) 35184372088832 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 47 35184372088832 16683163248254 139437504737337 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=139437504737336+2^47*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=6002327363364324121976+2^47*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 47 139437504737336 1 93273584012 94143178827 (by decide +kernel) (by decide +kernel) z,
    affine 47 6002327363364324121976 43046721 93273584012 94143178827 (by decide +kernel) (by decide +kernel) z]

private theorem upper_4517547575123 (t : ℕ) (phase : t%17592186044416=4517547575123) :
    shortcutStep^[38] (3^(b t)-17)=shortcutStep^[38] (3^(b t-4)-1) := by
  have ph : (b t-4)%68719476736=2522887583 := by unfold b;omega
  have base : (3:ℕ)^2522887583 ≡ 76735190059 [MOD 2^38] :=
    fold_cert 38 (certBits 2522887583 32) 2522887583 76735190059 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^68719476736 ≡ 1 [MOD 2^38] :=
    fold_cert 38 (certBits 68719476736 37) 68719476736 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 38 68719476736 2522887583 76735190059 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=6215550394762+2^38*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=76735190058+2^38*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 38 6215550394762 81 36050897 129140163 (by decide +kernel) (by decide +kernel) z,
    affine 38 76735190058 1 36050897 129140163 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_19 (t : ℕ) (phase : t%17592186044416=4517547575123) : Ready t := by
  refine ⟨20,47,38,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_4517547575123 t phase,upper_4517547575123 t phase⟩

private theorem lower_11053044955412 (t : ℕ) (phase : t%17592186044416=11053044955412) :
    shortcutStep^[47] (3^(a t-20)-1)=shortcutStep^[47] (3^(a t-4)-1) := by
  have ph : (a t-20)%35184372088832=25813525281344 := by unfold a;omega
  have base : (3:ℕ)^25813525281344 ≡ 127315606635777 [MOD 2^47] :=
    fold_cert 47 (certBits 25813525281344 45) 25813525281344 127315606635777 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^35184372088832 ≡ 1 [MOD 2^47] :=
    fold_cert 47 (certBits 35184372088832 46) 35184372088832 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 47 35184372088832 25813525281344 127315606635777 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=127315606635776+2^47*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=5480519397796041137216+2^47*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 47 127315606635776 1 3154256030 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 47 5480519397796041137216 43046721 3154256030 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_11053044955412 (t : ℕ) (phase : t%17592186044416=11053044955412) :
    shortcutStep^[32] (3^(b t)-17)=shortcutStep^[32] (3^(b t)-1) := by
  have ph : (b t)%1073741824=979230541 := by unfold b;omega
  have base : (3:ℕ)^979230541 ≡ 2223537875 [MOD 2^32] :=
    fold_cert 32 (certBits 979230541 30) 979230541 2223537875 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1073741824 ≡ 1 [MOD 2^32] :=
    fold_cert 32 (certBits 1073741824 31) 1073741824 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 32 1073741824 979230541 2223537875 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=2223537858+2^32*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=2223537874+2^32*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 32 2223537858 1 22285622 43046721 (by decide +kernel) (by decide +kernel) z,
    affine 32 2223537874 1 22285622 43046721 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_20 (t : ℕ) (phase : t%17592186044416=11053044955412) : Ready t := by
  refine ⟨20,47,32,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_11053044955412 t phase,upper_11053044955412 t phase⟩

private theorem lower_515859159994901 (t : ℕ) (phase : t%2251799813685248=515859159994901) :
    shortcutStep^[54] (3^(a t-24)-1)=shortcutStep^[54] (3^(a t-4)-1) := by
  have ph : (a t-24)%4503599627370496=2521507168070782 := by unfold a;omega
  have base : (3:ℕ)^2521507168070782 ≡ 9260263559342137 [MOD 2^54] :=
    fold_cert 54 (certBits 2521507168070782 52) 2521507168070782 9260263559342137 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4503599627370496 ≡ 1 [MOD 2^54] :=
    fold_cert 54 (certBits 4503599627370496 53) 4503599627370496 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 54 4503599627370496 2521507168070782 9260263559342137 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=9260263559342136+2^54*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=32288542527862901113604936+2^54*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 54 9260263559342136 1 3919922303888 7625597484987 (by decide +kernel) (by decide +kernel) z,
    affine 54 32288542527862901113604936 3486784401 3919922303888 7625597484987 (by decide +kernel) (by decide +kernel) z]

private theorem upper_515859159994901 (t : ℕ) (phase : t%2251799813685248=515859159994901) :
    shortcutStep^[53] (3^(b t)-17)=shortcutStep^[53] (3^(b t+2)-1) := by
  have ph : (b t)%2251799813685248=1399886396619127 := by unfold b;omega
  have base : (3:ℕ)^1399886396619127 ≡ 6990443093013195 [MOD 2^53] :=
    fold_cert 53 (certBits 1399886396619127 51) 1399886396619127 6990443093013195 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2251799813685248 ≡ 1 [MOD 2^53] :=
    fold_cert 53 (certBits 2251799813685248 52) 2251799813685248 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 53 2251799813685248 1399886396619127 6990443093013195 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=6990443093013178+2^53*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=62913987837118754+2^53*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 53 6990443093013178 1 1972729582247 2541865828329 (by decide +kernel) (by decide +kernel) z,
    affine 53 62913987837118754 9 1972729582247 2541865828329 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_21 (t : ℕ) (phase : t%2251799813685248=515859159994901) : Ready t := by
  refine ⟨24,54,53,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_515859159994901 t phase,upper_515859159994901 t phase⟩

private theorem lower_26223747220054 (t : ℕ) (phase : t%1125899906842624=26223747220054) :
    shortcutStep^[50] (3^(a t-26)-1)=shortcutStep^[50] (3^(a t-4)-1) := by
  have ph : (a t-26)%281474976710656=41917456260414 := by unfold a;omega
  have base : (3:ℕ)^41917456260414 ≡ 916803071059769 [MOD 2^50] :=
    fold_cert 50 (certBits 41917456260414 46) 41917456260414 916803071059769 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^281474976710656 ≡ 1 [MOD 2^50] :=
    fold_cert 50 (certBits 281474976710656 49) 281474976710656 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 50 281474976710656 41917456260414 916803071059769 (a t-26) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-26)-1=916803071059768+2^50*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=28770251822640873790770320+2^50*(31381059609*z) := by
    rw [show a t-4=(a t-26)+22 by unfold a;omega,pow_add,hz,show (3:ℕ)^22=31381059609 by decide]
    omega
  rw [e0,e1,affine 50 916803071059768 1 18628222145894 22876792454961 (by decide +kernel) (by decide +kernel) z,
    affine 50 28770251822640873790770320 31381059609 18628222145894 22876792454961 (by decide +kernel) (by decide +kernel) z]

private theorem upper_26223747220054 (t : ℕ) (phase : t%1125899906842624=26223747220054) :
    shortcutStep^[53] (3^(b t)-17)=shortcutStep^[53] (3^(b t-2)-1) := by
  have ph : (b t-2)%2251799813685248=1101397383242783 := by unfold b;omega
  have base : (3:ℕ)^1101397383242783 ≡ 900241154890283 [MOD 2^53] :=
    fold_cert 53 (certBits 1101397383242783 50) 1101397383242783 900241154890283 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2251799813685248 ≡ 1 [MOD 2^53] :=
    fold_cert 53 (certBits 2251799813685248 52) 2251799813685248 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 53 2251799813685248 1101397383242783 900241154890283 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=8102170394012530+2^53*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=900241154890282+2^53*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 53 8102170394012530 9 84683823986 847288609443 (by decide +kernel) (by decide +kernel) z,
    affine 53 900241154890282 1 84683823986 847288609443 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_22 (t : ℕ) (phase : t%1125899906842624=26223747220054) : Ready t := by
  refine ⟨26,50,53,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_26223747220054 t phase,upper_26223747220054 t phase⟩

private theorem lower_8764783011095 (t : ℕ) (phase : t%8796093022208=8764783011095) :
    shortcutStep^[46] (3^(a t-20)-1)=shortcutStep^[46] (3^(a t-4)-1) := by
  have ph : (a t-20)%17592186044416=15525725311750 := by unfold a;omega
  have base : (3:ℕ)^15525725311750 ≡ 62276149690073 [MOD 2^46] :=
    fold_cert 46 (certBits 15525725311750 44) 15525725311750 62276149690073 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^17592186044416 ≡ 1 [MOD 2^46] :=
    fold_cert 46 (certBits 17592186044416 45) 17592186044416 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 46 17592186044416 15525725311750 62276149690073 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=62276149690072+2^46*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=2680784040662808900632+2^46*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 46 62276149690072 1 9257384504 10460353203 (by decide +kernel) (by decide +kernel) z,
    affine 46 2680784040662808900632 43046721 9257384504 10460353203 (by decide +kernel) (by decide +kernel) z]

private theorem upper_8764783011095 (t : ℕ) (phase : t%8796093022208=8764783011095) :
    shortcutStep^[33] (3^(b t)-17)=shortcutStep^[33] (3^(b t+2)-1) := by
  have ph : (b t)%2147483648=1387009995 := by unfold b;omega
  have base : (3:ℕ)^1387009995 ≡ 6768100603 [MOD 2^33] :=
    fold_cert 33 (certBits 1387009995 31) 1387009995 6768100603 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2147483648 ≡ 1 [MOD 2^33] :=
    fold_cert 33 (certBits 2147483648 32) 2147483648 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 33 2147483648 1387009995 6768100603 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=6768100586+2^33*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=60912905426+2^33*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 33 6768100586 1 101750906 129140163 (by decide +kernel) (by decide +kernel) z,
    affine 33 60912905426 9 101750906 129140163 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_23 (t : ℕ) (phase : t%8796093022208=8764783011095) : Ready t := by
  refine ⟨20,46,33,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_8764783011095 t phase,upper_8764783011095 t phase⟩

private theorem lower_7047366474520 (t : ℕ) (phase : t%140737488355328=7047366474520) :
    shortcutStep^[50] (3^(a t-22)-1)=shortcutStep^[50] (3^(a t-4)-1) := by
  have ph : (a t-22)%281474976710656=183651210608454 := by unfold a;omega
  have base : (3:ℕ)^183651210608454 ≡ 368251213734873 [MOD 2^50] :=
    fold_cert 50 (certBits 183651210608454 48) 183651210608454 368251213734873 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^281474976710656 ≡ 1 [MOD 2^50] :=
    fold_cert 50 (certBits 281474976710656 49) 281474976710656 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 50 281474976710656 183651210608454 368251213734873 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=368251213734872+2^50*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=142668065300008014012896+2^50*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 50 368251213734872 1 92375013953 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 50 142668065300008014012896 387420489 92375013953 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem upper_7047366474520 (t : ℕ) (phase : t%140737488355328=7047366474520) :
    shortcutStep^[46] (3^(b t)-17)=shortcutStep^[46] (3^(b t-2)-1) := by
  have ph : (b t-2)%17592186044416=14514415219699 := by unfold b;omega
  have base : (3:ℕ)^14514415219699 ≡ 44834916052059 [MOD 2^46] :=
    fold_cert 46 (certBits 14514415219699 44) 14514415219699 44834916052059 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^17592186044416 ≡ 1 [MOD 2^46] :=
    fold_cert 46 (certBits 17592186044416 45) 17592186044416 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 46 17592186044416 14514415219699 44834916052059 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=403514244468514+2^46*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=44834916052058+2^46*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 46 403514244468514 9 19994206088 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 46 44834916052058 1 19994206088 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_24 (t : ℕ) (phase : t%140737488355328=7047366474520) : Ready t := by
  refine ⟨22,50,46,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_7047366474520 t phase,upper_7047366474520 t phase⟩

private theorem lower_1899158119492249 (t : ℕ) (phase : t%36028797018963968=1899158119492249) :
    shortcutStep^[51] (3^(a t-24)-1)=shortcutStep^[51] (3^(a t-4)-1) := by
  have ph : (a t-24)%562949953421312=369546226957958 := by unfold a;omega
  have base : (3:ℕ)^369546226957958 ≡ 462723208692953 [MOD 2^51] :=
    fold_cert 51 (certBits 369546226957958 49) 369546226957958 462723208692953 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^562949953421312 ≡ 1 [MOD 2^51] :=
    fold_cert 51 (certBits 562949953421312 50) 562949953421312 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 51 562949953421312 369546226957958 462723208692953 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=462723208692952+2^51*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1613416066051256119026152+2^51*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 51 462723208692952 1 174109661822 847288609443 (by decide +kernel) (by decide +kernel) z,
    affine 51 1613416066051256119026152 3486784401 174109661822 847288609443 (by decide +kernel) (by decide +kernel) z]

private theorem upper_1899158119492249 (t : ℕ) (phase : t%36028797018963968=1899158119492249) :
    shortcutStep^[58] (3^(b t)-17)=shortcutStep^[58] (3^(b t+6)-1) := by
  have ph : (b t)%72057594037927936=7707046980747039 := by unfold b;omega
  have base : (3:ℕ)^7707046980747039 ≡ 247089210791980587 [MOD 2^58] :=
    fold_cert 58 (certBits 7707046980747039 53) 7707046980747039 247089210791980587 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^72057594037927936 ≡ 1 [MOD 2^58] :=
    fold_cert 58 (certBits 72057594037927936 57) 72057594037927936 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 58 72057594037927936 7707046980747039 247089210791980587 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=247089210791980570+2^58*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+6)-1=180128034667353847922+2^58*(729*z) := by
    rw [show b t+6=(b t)+6 by unfold b;omega,pow_add,hz,show (3:ℕ)^6=729 by decide]
    omega
  rw [e0,e1,affine 58 247089210791980570 1 4765576433942657 5559060566555523 (by decide +kernel) (by decide +kernel) z,
    affine 58 180128034667353847922 729 4765576433942657 5559060566555523 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_25 (t : ℕ) (phase : t%36028797018963968=1899158119492249) : Ready t := by
  refine ⟨24,51,58,(b t+6),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_1899158119492249 t phase,upper_1899158119492249 t phase⟩

private theorem phase64_26 (t : ℕ) (phase : t%2199023255552=835611902106) : Ready t := by
  exact phase32_26 t phase

private theorem phase64_27 (t : ℕ) (phase : t%4503599627370496=3661882951323) : Ready t := by
  exact phase32_27 t phase

private theorem lower_199136905436 (t : ℕ) (phase : t%4398046511104=199136905436) :
    shortcutStep^[45] (3^(a t-24)-1)=shortcutStep^[45] (3^(a t-4)-1) := by
  have ph : (a t-24)%8796093022208=4346942737356 := by unfold a;omega
  have base : (3:ℕ)^4346942737356 ≡ 31525818834673 [MOD 2^45] :=
    fold_cert 45 (certBits 4346942737356 42) 4346942737356 31525818834673 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8796093022208 ≡ 1 [MOD 2^45] :=
    fold_cert 45 (certBits 8796093022208 44) 8796093022208 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 45 8796093022208 4346942737356 31525818834673 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=31525818834672+2^45*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=109923733341489814335872+2^45*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 45 31525818834672 1 253061853092 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 45 109923733341489814335872 3486784401 253061853092 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem upper_199136905436 (t : ℕ) (phase : t%4398046511104=199136905436) :
    shortcutStep^[30] (3^(b t)-17)=shortcutStep^[30] (3^(b t-4)-1) := by
  have ph : (b t-4)%268435456=106526233 := by unfold b;omega
  have base : (3:ℕ)^106526233 ≡ 533631651 [MOD 2^30] :=
    fold_cert 30 (certBits 106526233 27) 106526233 533631651 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^268435456 ≡ 1 [MOD 2^30] :=
    fold_cert 30 (certBits 268435456 29) 268435456 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 30 268435456 106526233 533631651 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=43224163714+2^30*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=533631650+2^30*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 30 43224163714 81 64180493 129140163 (by decide +kernel) (by decide +kernel) z,
    affine 30 533631650 1 64180493 129140163 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_28 (t : ℕ) (phase : t%4398046511104=199136905436) : Ready t := by
  refine ⟨24,45,30,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_199136905436 t phase,upper_199136905436 t phase⟩

private theorem lower_102579553181 (t : ℕ) (phase : t%17592186044416=102579553181) :
    shortcutStep^[39] (3^(a t-20)-1)=shortcutStep^[39] (3^(a t-4)-1) := by
  have ph : (a t-20)%137438953472=35741790610 := by unfold a;omega
  have base : (3:ℕ)^35741790610 ≡ 146379943753 [MOD 2^39] :=
    fold_cert 39 (certBits 35741790610 36) 35741790610 146379943753 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^137438953472 ≡ 1 [MOD 2^39] :=
    fold_cert 39 (certBits 137438953472 38) 137438953472 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 39 137438953472 35741790610 146379943753 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=146379943752+2^39*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=6301176598731083912+2^39*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 39 146379943752 1 928403651 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 39 6301176598731083912 43046721 928403651 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_102579553181 (t : ℕ) (phase : t%17592186044416=102579553181) :
    shortcutStep^[47] (3^(b t)-17)=shortcutStep^[47] (3^(b t+2)-1) := by
  have ph : (b t)%35184372088832=4308341234119 := by unfold b;omega
  have base : (3:ℕ)^4308341234119 ≡ 63460610081163 [MOD 2^47] :=
    fold_cert 47 (certBits 4308341234119 42) 4308341234119 63460610081163 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^35184372088832 ≡ 1 [MOD 2^47] :=
    fold_cert 47 (certBits 35184372088832 46) 35184372088832 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 47 35184372088832 4308341234119 63460610081163 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=63460610081146+2^47*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=571145490730466+2^47*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 47 63460610081146 1 382054935743 847288609443 (by decide +kernel) (by decide +kernel) z,
    affine 47 571145490730466 9 382054935743 847288609443 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_29 (t : ℕ) (phase : t%17592186044416=102579553181) : Ready t := by
  refine ⟨20,39,47,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_102579553181 t phase,upper_102579553181 t phase⟩

private theorem lower_344188783298078 (t : ℕ) (phase : t%9007199254740992=344188783298078) :
    shortcutStep^[49] (3^(a t-26)-1)=shortcutStep^[49] (3^(a t-4)-1) := by
  have ph : (a t-26)%140737488355328=57724072466126 := by unfold a;omega
  have base : (3:ℕ)^57724072466126 ≡ 147331612029561 [MOD 2^49] :=
    fold_cert 49 (certBits 57724072466126 46) 57724072466126 147331612029561 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^140737488355328 ≡ 1 [MOD 2^49] :=
    fold_cert 49 (certBits 140737488355328 48) 140737488355328 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 49 140737488355328 57724072466126 147331612029561 (a t-26) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-26)-1=147331612029560+2^49*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=4623422099389715211101648+2^49*(31381059609*z) := by
    rw [show a t-4=(a t-26)+22 by unfold a;omega,pow_add,hz,show (3:ℕ)^22=31381059609 by decide]
    omega
  rw [e0,e1,affine 49 147331612029560 1 665240644883 2541865828329 (by decide +kernel) (by decide +kernel) z,
    affine 49 4623422099389715211101648 31381059609 665240644883 2541865828329 (by decide +kernel) (by decide +kernel) z]

private theorem upper_344188783298078 (t : ℕ) (phase : t%9007199254740992=344188783298078) :
    shortcutStep^[56] (3^(b t)-17)=shortcutStep^[56] (3^(b t-4)-1) := by
  have ph : (b t-4)%18014398509481984=14455928898519789 := by unfold b;omega
  have base : (3:ℕ)^14455928898519789 ≡ 45954290276852819 [MOD 2^56] :=
    fold_cert 56 (certBits 14455928898519789 54) 14455928898519789 45954290276852819 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^18014398509481984 ≡ 1 [MOD 2^56] :=
    fold_cert 56 (certBits 18014398509481984 55) 18014398509481984 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 56 18014398509481984 14455928898519789 45954290276852819 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3722297512425078322+2^56*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=45954290276852818+2^56*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 56 3722297512425078322 81 3545256906685424 5559060566555523 (by decide +kernel) (by decide +kernel) z,
    affine 56 45954290276852818 1 3545256906685424 5559060566555523 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_30 (t : ℕ) (phase : t%9007199254740992=344188783298078) : Ready t := by
  refine ⟨26,49,56,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_344188783298078 t phase,upper_344188783298078 t phase⟩

private theorem lower_271900701946655 (t : ℕ) (phase : t%2251799813685248=271900701946655) :
    shortcutStep^[48] (3^(a t-22)-1)=shortcutStep^[48] (3^(a t-4)-1) := by
  have ph : (a t-22)%70368744177664=1416563175700 := by unfold a;omega
  have base : (3:ℕ)^1416563175700 ≡ 117442083164049 [MOD 2^48] :=
    fold_cert 48 (certBits 1416563175700 41) 1416563175700 117442083164049 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^70368744177664 ≡ 1 [MOD 2^48] :=
    fold_cert 48 (certBits 70368744177664 47) 70368744177664 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 48 70368744177664 1416563175700 117442083164049 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=117442083164048+2^48*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=45499469288594530799960+2^48*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 48 117442083164048 1 39280120622 94143178827 (by decide +kernel) (by decide +kernel) z,
    affine 48 45499469288594530799960 387420489 39280120622 94143178827 (by decide +kernel) (by decide +kernel) z]

private theorem upper_271900701946655 (t : ℕ) (phase : t%2251799813685248=271900701946655) :
    shortcutStep^[54] (3^(b t)-17)=shortcutStep^[54] (3^(b t-2)-1) := by
  have ph : (b t-2)%4503599627370496=2412630227019033 := by unfold b;omega
  have base : (3:ℕ)^2412630227019033 ≡ 1222165410838179 [MOD 2^54] :=
    fold_cert 54 (certBits 2412630227019033 52) 2412630227019033 1222165410838179 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4503599627370496 ≡ 1 [MOD 2^54] :=
    fold_cert 54 (certBits 4503599627370496 53) 4503599627370496 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 54 4503599627370496 2412630227019033 1222165410838179 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=10999488697543594+2^54*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=1222165410838178+2^54*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 54 10999488697543594 9 19161095516 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 54 1222165410838178 1 19161095516 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_31 (t : ℕ) (phase : t%2251799813685248=271900701946655) : Ready t := by
  refine ⟨22,48,54,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_271900701946655 t phase,upper_271900701946655 t phase⟩

private theorem lower_23219701241964640 (t : ℕ) (phase : t%36028797018963968=23219701241964640) :
    shortcutStep^[57] (3^(a t-30)-1)=shortcutStep^[57] (3^(a t-4)-1) := by
  have ph : (a t-30)%36028797018963968=19290807173180366 := by unfold a;omega
  have base : (3:ℕ)^19290807173180366 ≡ 117367287200421497 [MOD 2^57] :=
    fold_cert 57 (certBits 19290807173180366 55) 19290807173180366 117367287200421497 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^36028797018963968 ≡ 1 [MOD 2^57] :=
    fold_cert 57 (certBits 36028797018963968 56) 36028797018963968 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 57 36028797018963968 19290807173180366 117367287200421497 (a t-30) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-30)-1=117367287200421496+2^57*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=298331896698427027909843188512+2^57*(2541865828329*z) := by
    rw [show a t-4=(a t-30)+26 by unfold a;omega,pow_add,hz,show (3:ℕ)^26=2541865828329 by decide]
    omega
  rw [e0,e1,affine 57 117367287200421496 1 167677563726686 205891132094649 (by decide +kernel) (by decide +kernel) z,
    affine 57 298331896698427027909843188512 2541865828329 167677563726686 205891132094649 (by decide +kernel) (by decide +kernel) z]

private theorem upper_23219701241964640 (t : ℕ) (phase : t%36028797018963968=23219701241964640) :
    shortcutStep^[58] (3^(b t)-17)=shortcutStep^[58] (3^(b t)-1) := by
  have ph : (b t)%72057594037927936=38478729669452229 := by unfold b;omega
  have base : (3:ℕ)^38478729669452229 ≡ 57772095109353971 [MOD 2^58] :=
    fold_cert 58 (certBits 38478729669452229 56) 38478729669452229 57772095109353971 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^72057594037927936 ≡ 1 [MOD 2^58] :=
    fold_cert 58 (certBits 72057594037927936 57) 72057594037927936 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 58 72057594037927936 38478729669452229 57772095109353971 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=57772095109353954+2^58*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=57772095109353970+2^58*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 58 57772095109353954 1 41268245992526 205891132094649 (by decide +kernel) (by decide +kernel) z,
    affine 58 57772095109353970 1 41268245992526 205891132094649 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_32 (t : ℕ) (phase : t%36028797018963968=23219701241964640) : Ready t := by
  refine ⟨30,57,58,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_23219701241964640 t phase,upper_23219701241964640 t phase⟩

private theorem lower_122633510916001 (t : ℕ) (phase : t%281474976710656=122633510916001) :
    shortcutStep^[51] (3^(a t-22)-1)=shortcutStep^[51] (3^(a t-4)-1) := by
  have ph : (a t-22)%562949953421312=212512372558488 := by unfold a;omega
  have base : (3:ℕ)^212512372558488 ≡ 632611829873377 [MOD 2^51] :=
    fold_cert 51 (certBits 212512372558488 48) 212512372558488 632611829873377 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^562949953421312 ≡ 1 [MOD 2^51] :=
    fold_cert 51 (certBits 562949953421312 50) 562949953421312 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 51 562949953421312 212512372558488 632611829873377 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=632611829873376+2^51*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=245086784476728525421352+2^51*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 51 632611829873376 1 8816072114 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 51 245086784476728525421352 387420489 8816072114 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem upper_122633510916001 (t : ℕ) (phase : t%281474976710656=122633510916001) :
    shortcutStep^[25] (3^(b t)-17)=shortcutStep^[25] (3^(b t+2)-1) := by
  have ph : (b t)%8388608=7377519 := by unfold b;omega
  have base : (3:ℕ)^7377519 ≡ 29772011 [MOD 2^25] :=
    fold_cert 25 (certBits 7377519 23) 7377519 29772011 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8388608 ≡ 1 [MOD 2^25] :=
    fold_cert 25 (certBits 8388608 24) 8388608 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 25 8388608 7377519 29772011 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=29771994+2^25*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=267948098+2^25*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 25 29771994 1 1414604 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 25 267948098 9 1414604 1594323 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_33 (t : ℕ) (phase : t%281474976710656=122633510916001) : Ready t := by
  refine ⟨22,51,25,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_122633510916001 t phase,upper_122633510916001 t phase⟩

private theorem lower_118995255671970 (t : ℕ) (phase : t%140737488355328=118995255671970) :
    shortcutStep^[50] (3^(a t-20)-1)=shortcutStep^[50] (3^(a t-4)-1) := by
  have ph : (a t-20)%281474976710656=253862503163100 := by unfold a;omega
  have base : (3:ℕ)^253862503163100 ≡ 96190396126769 [MOD 2^50] :=
    fold_cert 50 (certBits 253862503163100 48) 253862503163100 96190396126769 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^281474976710656 ≡ 1 [MOD 2^50] :=
    fold_cert 50 (certBits 281474976710656 49) 281474976710656 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 50 281474976710656 253862503163100 96190396126769 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=96190396126768+2^50*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=4140681144948505774448+2^50*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 50 96190396126768 1 893672264 10460353203 (by decide +kernel) (by decide +kernel) z,
    affine 50 4140681144948505774448 43046721 893672264 10460353203 (by decide +kernel) (by decide +kernel) z]

private theorem upper_118995255671970 (t : ℕ) (phase : t%140737488355328=118995255671970) :
    shortcutStep^[31] (3^(b t)-17)=shortcutStep^[31] (3^(b t+4)-1) := by
  have ph : (b t)%536870912=162067609 := by unfold b;omega
  have base : (3:ℕ)^162067609 ≡ 1624082595 [MOD 2^31] :=
    fold_cert 31 (certBits 162067609 28) 162067609 1624082595 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^536870912 ≡ 1 [MOD 2^31] :=
    fold_cert 31 (certBits 536870912 30) 536870912 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 31 536870912 162067609 1624082595 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1624082578+2^31*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+4)-1=131550690194+2^31*(81*z) := by
    rw [show b t+4=(b t)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  rw [e0,e1,affine 31 1624082578 1 97665140 129140163 (by decide +kernel) (by decide +kernel) z,
    affine 31 131550690194 81 97665140 129140163 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_34 (t : ℕ) (phase : t%140737488355328=118995255671970) : Ready t := by
  refine ⟨20,50,31,(b t+4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_118995255671970 t phase,upper_118995255671970 t phase⟩

private theorem lower_867402510225379 (t : ℕ) (phase : t%2251799813685248=867402510225379) :
    shortcutStep^[50] (3^(a t-22)-1)=shortcutStep^[50] (3^(a t-4)-1) := by
  have ph : (a t-22)%281474976710656=109145402612636 := by unfold a;omega
  have base : (3:ℕ)^109145402612636 ≡ 490129057174833 [MOD 2^50] :=
    fold_cert 50 (certBits 109145402612636 47) 109145402612636 490129057174833 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^281474976710656 ≡ 1 [MOD 2^50] :=
    fold_cert 50 (certBits 281474976710656 49) 281474976710656 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 50 281474976710656 109145402612636 490129057174833 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=490129057174832+2^50*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=189886039003782759353336+2^50*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 50 490129057174832 1 1106530246901 2541865828329 (by decide +kernel) (by decide +kernel) z,
    affine 50 189886039003782759353336 387420489 1106530246901 2541865828329 (by decide +kernel) (by decide +kernel) z]

private theorem upper_867402510225379 (t : ℕ) (phase : t%2251799813685248=867402510225379) :
    shortcutStep^[54] (3^(b t)-17)=shortcutStep^[54] (3^(b t+2)-1) := by
  have ph : (b t)%4503599627370496=402108410502467 := by unfold b;omega
  have base : (3:ℕ)^402108410502467 ≡ 3001164055722779 [MOD 2^54] :=
    fold_cert 54 (certBits 402108410502467 49) 402108410502467 3001164055722779 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4503599627370496 ≡ 1 [MOD 2^54] :=
    fold_cert 54 (certBits 4503599627370496 53) 4503599627370496 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 54 4503599627370496 402108410502467 3001164055722779 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3001164055722762+2^54*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=27010476501505010+2^54*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 54 3001164055722762 1 3811229511212 22876792454961 (by decide +kernel) (by decide +kernel) z,
    affine 54 27010476501505010 9 3811229511212 22876792454961 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_35 (t : ℕ) (phase : t%2251799813685248=867402510225379) : Ready t := by
  refine ⟨22,50,54,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_867402510225379 t phase,upper_867402510225379 t phase⟩

private theorem phase64_36 (t : ℕ) (phase : t%1125899906842624=13403975897572) : Ready t := by
  exact phase32_4 t phase

private theorem lower_111098954245978661 (t : ℕ) (phase : t%2305843009213693952=111098954245978661) :
    shortcutStep^[57] (3^(a t-24)-1)=shortcutStep^[57] (3^(a t-4)-1) := by
  have ph : (a t-24)%36028797018963968=18685185384906910 := by unfold a;omega
  have base : (3:ℕ)^18685185384906910 ≡ 138840679739597497 [MOD 2^57] :=
    fold_cert 57 (certBits 18685185384906910 55) 18685185384906910 138840679739597497 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^36028797018963968 ≡ 1 [MOD 2^57] :=
    fold_cert 57 (certBits 36028797018963968 56) 36028797018963968 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 57 36028797018963968 18685185384906910 138840679739597497 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=138840679739597496+2^57*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=484107516340265294558244296+2^57*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 57 138840679739597496 1 816278478635 847288609443 (by decide +kernel) (by decide +kernel) z,
    affine 57 484107516340265294558244296 3486784401 816278478635 847288609443 (by decide +kernel) (by decide +kernel) z]

private theorem upper_111098954245978661 (t : ℕ) (phase : t%2305843009213693952=111098954245978661) :
    shortcutStep^[64] (3^(b t)-17)=shortcutStep^[64] (3^(b t-6)-1) := by
  have ph : (b t-6)%4611686018427387904=54470059903716369 := by unfold b;omega
  have base : (3:ℕ)^54470059903716369 ≡ 1437521211798508995 [MOD 2^64] :=
    fold_cert 64 (certBits 54470059903716369 56) 54470059903716369 1437521211798508995 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4611686018427387904 ≡ 1 [MOD 2^64] :=
    fold_cert 64 (certBits 4611686018427387904 63) 4611686018427387904 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 64 4611686018427387904 54470059903716369 1437521211798508995 (b t-6) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=1047952963401113057338+2^64*(729*z) := by
    rw [show b t=(b t-6)+6 by unfold b;omega,pow_add,hz,show (3:ℕ)^6=729 by decide]
    omega
  have e1 : (3:ℕ)^(b t-6)-1=1437521211798508994+2^64*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 64 1047952963401113057338 729 35089805738255948 450283905890997363 (by decide +kernel) (by decide +kernel) z,
    affine 64 1437521211798508994 1 35089805738255948 450283905890997363 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_37 (t : ℕ) (phase : t%2305843009213693952=111098954245978661) : Ready t := by
  refine ⟨24,57,64,(b t-6),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_111098954245978661 t phase,upper_111098954245978661 t phase⟩

private theorem phase64_38 (t : ℕ) (phase : t%8796093022208=6208639456486) : Ready t := by
  exact phase32_6 t phase

private theorem lower_28199299103719 (t : ℕ) (phase : t%35184372088832=28199299103719) :
    shortcutStep^[46] (3^(a t-20)-1)=shortcutStep^[46] (3^(a t-4)-1) := by
  have ph : (a t-20)%17592186044416=13974206182566 := by unfold a;omega
  have base : (3:ℕ)^13974206182566 ≡ 65709548926809 [MOD 2^46] :=
    fold_cert 46 (certBits 13974206182566 44) 13974206182566 65709548926809 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^17592186044416 ≡ 1 [MOD 2^46] :=
    fold_cert 46 (certBits 17592186044416 45) 17592186044416 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 46 17592186044416 13974206182566 65709548926809 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=65709548926808+2^46*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=2828580619688196443288+2^46*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 46 65709548926808 1 29303283665 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 46 2828580619688196443288 43046721 29303283665 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem upper_28199299103719 (t : ℕ) (phase : t%35184372088832=28199299103719) :
    shortcutStep^[48] (3^(b t)-17)=shortcutStep^[48] (3^(b t+2)-1) := by
  have ph : (b t)%70368744177664=58470655514091 := by unfold b;omega
  have base : (3:ℕ)^58470655514091 ≡ 255652001010811 [MOD 2^48] :=
    fold_cert 48 (certBits 58470655514091 46) 58470655514091 255652001010811 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^70368744177664 ≡ 1 [MOD 2^48] :=
    fold_cert 48 (certBits 70368744177664 47) 70368744177664 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 48 70368744177664 58470655514091 255652001010811 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=255652001010794+2^48*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t+2)-1=2300868009097298+2^48*(9*z) := by
    rw [show b t+2=(b t)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  rw [e0,e1,affine 48 255652001010794 1 256518987905 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 48 2300868009097298 9 256518987905 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_39 (t : ℕ) (phase : t%35184372088832=28199299103719) : Ready t := by
  refine ⟨20,46,48,(b t+2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_28199299103719 t phase,upper_28199299103719 t phase⟩

private theorem phase64_40 (t : ℕ) (phase : t%274877906944=98431770792) : Ready t := by
  exact phase32_8 t phase

private theorem phase64_41 (t : ℕ) (phase : t%140737488355328=35814011066281) : Ready t := by
  exact phase32_9 t phase

private theorem phase64_42 (t : ℕ) (phase : t%35184372088832=23960708587178) : Ready t := by
  exact phase32_10 t phase

private theorem lower_143356949483 (t : ℕ) (phase : t%35184372088832=143356949483) :
    shortcutStep^[40] (3^(a t-20)-1)=shortcutStep^[40] (3^(a t-4)-1) := by
  have ph : (a t-20)%274877906944=115709830574 := by unfold a;omega
  have base : (3:ℕ)^115709830574 ≡ 269331911673 [MOD 2^40] :=
    fold_cert 40 (certBits 115709830574 37) 115709830574 269331911673 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^274877906944 ≡ 1 [MOD 2^40] :=
    fold_cert 40 (certBits 274877906944 39) 274877906944 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 40 274877906944 115709830574 269331911673 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=269331911672+2^40*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=11593855658184274232+2^40*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 40 269331911672 1 7686977165 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 40 11593855658184274232 43046721 7686977165 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem upper_143356949483 (t : ℕ) (phase : t%35184372088832=143356949483) :
    shortcutStep^[48] (3^(b t)-17)=shortcutStep^[48] (3^(b t-6)-1) := by
  have ph : (b t-6)%70368744177664=6020991878797 := by unfold b;omega
  have base : (3:ℕ)^6020991878797 ≡ 263860659915219 [MOD 2^48] :=
    fold_cert 48 (certBits 6020991878797 43) 6020991878797 263860659915219 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^70368744177664 ≡ 1 [MOD 2^48] :=
    fold_cert 48 (certBits 70368744177664 47) 70368744177664 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 48 70368744177664 6020991878797 263860659915219 (b t-6) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=192354421078194634+2^48*(729*z) := by
    rw [show b t=(b t-6)+6 by unfold b;omega,pow_add,hz,show (3:ℕ)^6=729 by decide]
    omega
  have e1 : (3:ℕ)^(b t-6)-1=263860659915218+2^48*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 48 192354421078194634 729 264755484650 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 48 263860659915218 1 264755484650 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_43 (t : ℕ) (phase : t%35184372088832=143356949483) : Ready t := by
  refine ⟨20,40,48,(b t-6),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_143356949483 t phase,upper_143356949483 t phase⟩

private theorem lower_22272008428 (t : ℕ) (phase : t%34359738368=22272008428) :
    shortcutStep^[38] (3^(a t-22)-1)=shortcutStep^[38] (3^(a t-4)-1) := by
  have ph : (a t-22)%68719476736=26843545582 := by unfold a;omega
  have base : (3:ℕ)^26843545582 ≡ 155124642041 [MOD 2^38] :=
    fold_cert 38 (certBits 26843545582 35) 26843545582 155124642041 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^68719476736 ≡ 1 [MOD 2^38] :=
    fold_cert 38 (certBits 68719476736 37) 68719476736 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 38 68719476736 26843545582 155124642041 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=155124642040+2^38*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=60098464675474178048+2^38*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 38 155124642040 1 1967732468 3486784401 (by decide +kernel) (by decide +kernel) z,
    affine 38 60098464675474178048 387420489 1967732468 3486784401 (by decide +kernel) (by decide +kernel) z]

private theorem upper_22272008428 (t : ℕ) (phase : t%34359738368=22272008428) :
    shortcutStep^[29] (3^(b t)-17)=shortcutStep^[29] (3^(b t-2)-1) := by
  have ph : (b t-2)%134217728=61008059 := by unfold b;omega
  have base : (3:ℕ)^61008059 ≡ 461579579 [MOD 2^29] :=
    fold_cert 29 (certBits 61008059 26) 61008059 461579579 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^134217728 ≡ 1 [MOD 2^29] :=
    fold_cert 29 (certBits 134217728 28) 134217728 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 29 134217728 61008059 461579579 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=4154216194+2^29*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=461579578+2^29*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 29 4154216194 9 4112201 4782969 (by decide +kernel) (by decide +kernel) z,
    affine 29 461579578 1 4112201 4782969 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_44 (t : ℕ) (phase : t%34359738368=22272008428) : Ready t := by
  refine ⟨22,38,29,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_22272008428 t phase,upper_22272008428 t phase⟩

private theorem lower_3633712265069 (t : ℕ) (phase : t%4398046511104=3633712265069) :
    shortcutStep^[45] (3^(a t-20)-1)=shortcutStep^[45] (3^(a t-4)-1) := by
  have ph : (a t-20)%8796093022208=2330497895730 := by unfold a;omega
  have base : (3:ℕ)^2330497895730 ≡ 12400911673289 [MOD 2^45] :=
    fold_cert 45 (certBits 2330497895730 42) 2330497895730 12400911673289 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8796093022208 ≡ 1 [MOD 2^45] :=
    fold_cert 45 (certBits 8796093022208 44) 8796093022208 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 45 8796093022208 2330497895730 12400911673289 (a t-20) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-20)-1=12400911673288+2^45*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=533818584945714735368+2^45*(43046721*z) := by
    rw [show a t-4=(a t-20)+16 by unfold a;omega,pow_add,hz,show (3:ℕ)^16=43046721 by decide]
    omega
  rw [e0,e1,affine 45 12400911673288 1 3686804921 10460353203 (by decide +kernel) (by decide +kernel) z,
    affine 45 533818584945714735368 43046721 3686804921 10460353203 (by decide +kernel) (by decide +kernel) z]

private theorem upper_3633712265069 (t : ℕ) (phase : t%4398046511104=3633712265069) :
    shortcutStep^[44] (3^(b t)-17)=shortcutStep^[44] (3^(b t)-1) := by
  have ph : (b t)%4398046511104=3082333755879 := by unfold b;omega
  have base : (3:ℕ)^3082333755879 ≡ 12477962088715 [MOD 2^44] :=
    fold_cert 44 (certBits 3082333755879 42) 3082333755879 12477962088715 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4398046511104 ≡ 1 [MOD 2^44] :=
    fold_cert 44 (certBits 4398046511104 43) 4398046511104 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 44 4398046511104 3082333755879 12477962088715 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=12477962088698+2^44*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=12477962088714+2^44*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 44 12477962088698 1 22258272572 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 44 12477962088714 1 22258272572 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_45 (t : ℕ) (phase : t%4398046511104=3633712265069) : Ready t := by
  refine ⟨20,45,44,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_3633712265069 t phase,upper_3633712265069 t phase⟩

private theorem lower_3200417458734 (t : ℕ) (phase : t%8796093022208=3200417458734) :
    shortcutStep^[46] (3^(a t-26)-1)=shortcutStep^[46] (3^(a t-4)-1) := by
  have ph : (a t-26)%17592186044416=121319744238 := by unfold a;omega
  have base : (3:ℕ)^121319744238 ≡ 35180342258937 [MOD 2^46] :=
    fold_cert 46 (certBits 121319744238 37) 121319744238 35180342258937 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^17592186044416 ≡ 1 [MOD 2^46] :=
    fold_cert 46 (certBits 17592186044416 45) 17592186044416 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 46 17592186044416 121319744238 35180342258937 (a t-26) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-26)-1=35180342258936+2^46*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=1103996417492723709975632+2^46*(31381059609*z) := by
    rw [show a t-4=(a t-26)+22 by unfold a;omega,pow_add,hz,show (3:ℕ)^22=31381059609 by decide]
    omega
  rw [e0,e1,affine 46 35180342258936 1 1270787348303 2541865828329 (by decide +kernel) (by decide +kernel) z,
    affine 46 1103996417492723709975632 31381059609 1270787348303 2541865828329 (by decide +kernel) (by decide +kernel) z]

private theorem upper_3200417458734 (t : ℕ) (phase : t%8796093022208=3200417458734) :
    shortcutStep^[25] (3^(b t)-17)=shortcutStep^[25] (3^(b t-4)-1) := by
  have ph : (b t-4)%8388608=5401997 := by unfold b;omega
  have base : (3:ℕ)^5401997 ≡ 6933971 [MOD 2^25] :=
    fold_cert 25 (certBits 5401997 23) 5401997 6933971 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^8388608 ≡ 1 [MOD 2^25] :=
    fold_cert 25 (certBits 8388608 24) 8388608 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 25 8388608 5401997 6933971 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=561651634+2^25*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=6933970+2^25*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 25 561651634 81 329465 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 25 6933970 1 329465 1594323 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_46 (t : ℕ) (phase : t%8796093022208=3200417458734) : Ready t := by
  refine ⟨26,46,25,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_3200417458734 t phase,upper_3200417458734 t phase⟩

private theorem phase64_47 (t : ℕ) (phase : t%562949953421312=221231444764143) : Ready t := by
  exact phase32_15 t phase

private theorem lower_3655139529846768 (t : ℕ) (phase : t%18014398509481984=3655139529846768) :
    shortcutStep^[57] (3^(a t-24)-1)=shortcutStep^[57] (3^(a t-4)-1) := by
  have ph : (a t-24)%36028797018963968=25066426856103668 := by unfold a;omega
  have base : (3:ℕ)^25066426856103668 ≡ 39972555669815569 [MOD 2^57] :=
    fold_cert 57 (certBits 25066426856103668 55) 25066426856103668 39972555669815569 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^36028797018963968 ≡ 1 [MOD 2^57] :=
    fold_cert 57 (certBits 36028797018963968 56) 36028797018963968 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 57 36028797018963968 25066426856103668 39972555669815569 (a t-24) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-24)-1=39972555669815568+2^57*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=139375683577617032536139168+2^57*(3486784401*z) := by
    rw [show a t-4=(a t-24)+20 by unfold a;omega,pow_add,hz,show (3:ℕ)^20=3486784401 by decide]
    omega
  rw [e0,e1,affine 57 39972555669815568 1 78336159572 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 57 139375683577617032536139168 3486784401 78336159572 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem upper_3655139529846768 (t : ℕ) (phase : t%18014398509481984=3655139529846768) :
    shortcutStep^[24] (3^(b t)-17)=shortcutStep^[24] (3^(b t-2)-1) := by
  have ph : (b t-2)%4194304=876387 := by unfold b;omega
  have base : (3:ℕ)^876387 ≡ 3066523 [MOD 2^24] :=
    fold_cert 24 (certBits 876387 20) 876387 3066523 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4194304 ≡ 1 [MOD 2^24] :=
    fold_cert 24 (certBits 4194304 23) 4194304 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 24 4194304 876387 3066523 (b t-2) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=27598690+2^24*(9*z) := by
    rw [show b t=(b t-2)+2 by unfold b;omega,pow_add,hz,show (3:ℕ)^2=9 by decide]
    omega
  have e1 : (3:ℕ)^(b t-2)-1=3066522+2^24*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 24 27598690 9 97139 531441 (by decide +kernel) (by decide +kernel) z,
    affine 24 3066522 1 97139 531441 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_48 (t : ℕ) (phase : t%18014398509481984=3655139529846768) : Ready t := by
  refine ⟨24,57,24,(b t-2),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_3655139529846768 t phase,upper_3655139529846768 t phase⟩

private theorem lower_35749408610865 (t : ℕ) (phase : t%281474976710656=35749408610865) :
    shortcutStep^[51] (3^(a t-28)-1)=shortcutStep^[51] (3^(a t-4)-1) := by
  have ph : (a t-28)%562949953421312=107661154632626 := by unfold a;omega
  have base : (3:ℕ)^107661154632626 ≡ 174123489389001 [MOD 2^51] :=
    fold_cert 51 (certBits 107661154632626 47) 107661154632626 174123489389001 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^562949953421312 ≡ 1 [MOD 2^51] :=
    fold_cert 51 (certBits 562949953421312 50) 562949953421312 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 51 562949953421312 107661154632626 174123489389001 (a t-28) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-28)-1=174123489389000+2^51*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=49177616398589874329645480+2^51*(282429536481*z) := by
    rw [show a t-4=(a t-28)+24 by unfold a;omega,pow_add,hz,show (3:ℕ)^24=282429536481 by decide]
    omega
  rw [e0,e1,affine 51 174123489389000 1 1768979153510 22876792454961 (by decide +kernel) (by decide +kernel) z,
    affine 51 49177616398589874329645480 282429536481 1768979153510 22876792454961 (by decide +kernel) (by decide +kernel) z]

private theorem upper_35749408610865 (t : ℕ) (phase : t%281474976710656=35749408610865) :
    shortcutStep^[28] (3^(b t)-17)=shortcutStep^[28] (3^(b t-6)-1) := by
  have ph : (b t-6)%67108864=27676169 := by unfold b;omega
  have base : (3:ℕ)^27676169 ≡ 119821539 [MOD 2^28] :=
    fold_cert 28 (certBits 27676169 25) 27676169 119821539 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^67108864 ≡ 1 [MOD 2^28] :=
    fold_cert 28 (certBits 67108864 27) 67108864 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 28 67108864 27676169 119821539 (b t-6) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=87349901914+2^28*(729*z) := by
    rw [show b t=(b t-6)+6 by unfold b;omega,pow_add,hz,show (3:ℕ)^6=729 by decide]
    omega
  have e1 : (3:ℕ)^(b t-6)-1=119821538+2^28*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 28 87349901914 729 711659 1594323 (by decide +kernel) (by decide +kernel) z,
    affine 28 119821538 1 711659 1594323 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_49 (t : ℕ) (phase : t%281474976710656=35749408610865) : Ready t := by
  refine ⟨28,51,28,(b t-6),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_35749408610865 t phase,upper_35749408610865 t phase⟩

private theorem lower_565893697691762 (t : ℕ) (phase : t%1125899906842624=565893697691762) :
    shortcutStep^[49] (3^(a t-22)-1)=shortcutStep^[49] (3^(a t-4)-1) := by
  have ph : (a t-22)%140737488355328=53549633495162 := by unfold a;omega
  have base : (3:ℕ)^53549633495162 ≡ 448825072674665 [MOD 2^49] :=
    fold_cert 49 (certBits 53549633495162 46) 53549633495162 448825072674665 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^140737488355328 ≡ 1 [MOD 2^49] :=
    fold_cert 49 (certBits 140737488355328 48) 140737488355328 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 49 140737488355328 53549633495162 448825072674665 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=448825072674664+2^49*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=173884029131079252211184+2^49*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 49 448825072674664 1 225173581535 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 49 173884029131079252211184 387420489 225173581535 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem upper_565893697691762 (t : ℕ) (phase : t%1125899906842624=565893697691762) :
    shortcutStep^[53] (3^(b t)-17)=shortcutStep^[53] (3^(b t-4)-1) := by
  have ph : (b t-4)%2251799813685248=1249537166202037 := by unfold b;omega
  have base : (3:ℕ)^1249537166202037 ≡ 319635148670003 [MOD 2^53] :=
    fold_cert 53 (certBits 1249537166202037 51) 1249537166202037 319635148670003 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^2251799813685248 ≡ 1 [MOD 2^53] :=
    fold_cert 53 (certBits 2251799813685248 52) 2251799813685248 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 53 2251799813685248 1249537166202037 319635148670003 (b t-4) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=25890447042270226+2^53*(81*z) := by
    rw [show b t=(b t-4)+4 by unfold b;omega,pow_add,hz,show (3:ℕ)^4=81 by decide]
    omega
  have e1 : (3:ℕ)^(b t-4)-1=319635148670002+2^53*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 53 25890447042270226 81 10022472506 282429536481 (by decide +kernel) (by decide +kernel) z,
    affine 53 319635148670002 1 10022472506 282429536481 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_50 (t : ℕ) (phase : t%1125899906842624=565893697691762) : Ready t := by
  refine ⟨22,49,53,(b t-4),by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_565893697691762 t phase,upper_565893697691762 t phase⟩

private theorem phase64_51 (t : ℕ) (phase : t%70368744177664=70084682970419) : Ready t := by
  exact phase32_19 t phase

private theorem phase64_52 (t : ℕ) (phase : t%1099511627776=377129562804) : Ready t := by
  exact phase32_20 t phase

private theorem phase64_53 (t : ℕ) (phase : t%576460752303423488=46316471114828277) : Ready t := by
  exact phase32_21 t phase

private theorem phase64_54 (t : ℕ) (phase : t%281474976710656=193610073199862) : Ready t := by
  exact phase32_22 t phase

private theorem phase64_55 (t : ℕ) (phase : t%35184372088832=15109618292215) : Ready t := by
  exact phase32_23 t phase

private theorem phase64_56 (t : ℕ) (phase : t%9007199254740992=2728931732544440) : Ready t := by
  exact phase32_24 t phase

private theorem phase64_57 (t : ℕ) (phase : t%2305843009213693952=963383049571897) : Ready t := by
  exact phase32_25 t phase

private theorem lower_1169415747613144250 (t : ℕ) (phase : t%2305843009213693952=1169415747613144250) :
    shortcutStep^[57] (3^(a t-22)-1)=shortcutStep^[57] (3^(a t-4)-1) := by
  have ph : (a t-22)%36028797018963968=7756127846701834 := by unfold a;omega
  have base : (3:ℕ)^7756127846701834 ≡ 45260384098583209 [MOD 2^57] :=
    fold_cert 57 (certBits 7756127846701834 53) 7756127846701834 45260384098583209 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^36028797018963968 ≡ 1 [MOD 2^57] :=
    fold_cert 57 (certBits 36028797018963968 56) 36028797018963968 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 57 36028797018963968 7756127846701834 45260384098583209 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=45260384098583208+2^57*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=17534800139800931037969200+2^57*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 57 45260384098583208 1 9855441542 31381059609 (by decide +kernel) (by decide +kernel) z,
    affine 57 17534800139800931037969200 387420489 9855441542 31381059609 (by decide +kernel) (by decide +kernel) z]

private theorem upper_1169415747613144250 (t : ℕ) (phase : t%2305843009213693952=1169415747613144250) :
    shortcutStep^[64] (3^(b t)-17)=shortcutStep^[64] (3^(b t)-1) := by
  have ph : (b t)%4611686018427387904=2998601215478179977 := by unfold b;omega
  have base : (3:ℕ)^2998601215478179977 ≡ 11811962548764203747 [MOD 2^64] :=
    fold_cert 64 (certBits 2998601215478179977 62) 2998601215478179977 11811962548764203747 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^4611686018427387904 ≡ 1 [MOD 2^64] :=
    fold_cert 64 (certBits 4611686018427387904 63) 4611686018427387904 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 64 4611686018427387904 2998601215478179977 11811962548764203747 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=11811962548764203730+2^64*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=11811962548764203746+2^64*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 64 11811962548764203730 1 43945936686839 68630377364883 (by decide +kernel) (by decide +kernel) z,
    affine 64 11811962548764203746 1 43945936686839 68630377364883 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_58 (t : ℕ) (phase : t%2305843009213693952=1169415747613144250) : Ready t := by
  refine ⟨22,57,64,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_1169415747613144250 t phase,upper_1169415747613144250 t phase⟩

private theorem lower_264358918391035 (t : ℕ) (phase : t%562949953421312=264358918391035) :
    shortcutStep^[47] (3^(a t-22)-1)=shortcutStep^[47] (3^(a t-4)-1) := by
  have ph : (a t-22)%35184372088832=31424429837260 := by unfold a;omega
  have base : (3:ℕ)^31424429837260 ≡ 106483198697201 [MOD 2^47] :=
    fold_cert 47 (certBits 31424429837260 45) 31424429837260 106483198697201 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^35184372088832 ≡ 1 [MOD 2^47] :=
    fold_cert 47 (certBits 35184372088832 46) 35184372088832 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 47 35184372088832 31424429837260 106483198697201 (a t-22) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(a t-22)-1=106483198697200+2^47*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(a t-4)-1=41253772909553774351288+2^47*(387420489*z) := by
    rw [show a t-4=(a t-22)+18 by unfold a;omega,pow_add,hz,show (3:ℕ)^18=387420489 by decide]
    omega
  rw [e0,e1,affine 47 106483198697200 1 71229541853 94143178827 (by decide +kernel) (by decide +kernel) z,
    affine 47 41253772909553774351288 387420489 71229541853 94143178827 (by decide +kernel) (by decide +kernel) z]

private theorem upper_264358918391035 (t : ℕ) (phase : t%562949953421312=264358918391035) :
    shortcutStep^[52] (3^(b t)-17)=shortcutStep^[52] (3^(b t)-1) := by
  have ph : (b t)%1125899906842624=969975410840371 := by unfold b;omega
  have base : (3:ℕ)^969975410840371 ≡ 3147237711847259 [MOD 2^52] :=
    fold_cert 52 (certBits 969975410840371 50) 969975410840371 3147237711847259 (by decide +kernel) (by decide +kernel)
  have cycle : (3:ℕ)^1125899906842624 ≡ 1 [MOD 2^52] :=
    fold_cert 52 (certBits 1125899906842624 51) 1125899906842624 1 (by decide +kernel) (by decide +kernel)
  obtain ⟨z,hz⟩ := power_shape 52 1125899906842624 969975410840371 3147237711847259 (b t) ph base cycle (by decide +kernel)
  have e0 : (3:ℕ)^(b t)-17=3147237711847242+2^52*(1*z) := by
    rw [hz];omega
  have e1 : (3:ℕ)^(b t)-1=3147237711847258+2^52*(1*z) := by
    rw [hz];omega
  rw [e0,e1,affine 52 3147237711847242 1 65789809760 94143178827 (by decide +kernel) (by decide +kernel) z,
    affine 52 3147237711847258 1 65789809760 94143178827 (by decide +kernel) (by decide +kernel) z]

private theorem phase64_59 (t : ℕ) (phase : t%562949953421312=264358918391035) : Ready t := by
  refine ⟨22,47,52,b t,by decide,by decide,by decide,by unfold a;omega,
    by decide,by decide,by decide,by unfold b;omega,by unfold b;omega,
    by unfold a b;omega,by unfold b;omega,lower_264358918391035 t phase,upper_264358918391035 t phase⟩

private theorem phase64_60 (t : ℕ) (phase : t%68719476736=18608243708) : Ready t := by
  exact phase32_28 t phase

private theorem phase64_61 (t : ℕ) (phase : t%34359738368=20469181053) : Ready t := by
  exact phase32_29 t phase

private theorem phase64_62 (t : ℕ) (phase : t%549755813888=171465541118) : Ready t := by
  exact phase32_30 t phase

private theorem phase64_63 (t : ℕ) (phase : t%18014398509481984=11426916979781823) : Ready t := by
  exact phase32_31 t phase

/-- Each of sixty-four grade residues contains a whole progression of
actual paired donor certificates with a common period 2^61. -/
theorem every_mod64 (i : ℕ) (hi : i<64) :
    ∃ r : ℕ, r<2^61 ∧ r%64=i ∧ ∀ v : ℕ, Ready (r+2305843009213693952*v) := by
  interval_cases i
  · refine ⟨336527401592886848,by decide,by decide,?_⟩
    intro v
    exact phase64_0 _ (by omega)
  · refine ⟨4639255872129,by decide,by decide,?_⟩
    intro v
    exact phase64_1 _ (by omega)
  · refine ⟨2592684709378,by decide,by decide,?_⟩
    intro v
    exact phase64_2 _ (by omega)
  · refine ⟨8701646535635523,by decide,by decide,?_⟩
    intro v
    exact phase64_3 _ (by omega)
  · refine ⟨11065155598668804,by decide,by decide,?_⟩
    intro v
    exact phase64_4 _ (by omega)
  · refine ⟨29273634681285,by decide,by decide,?_⟩
    intro v
    exact phase64_5 _ (by omega)
  · refine ⟨33933245119750,by decide,by decide,?_⟩
    intro v
    exact phase64_6 _ (by omega)
  · refine ⟨261940736391,by decide,by decide,?_⟩
    intro v
    exact phase64_7 _ (by omega)
  · refine ⟨6490441454210760,by decide,by decide,?_⟩
    intro v
    exact phase64_8 _ (by omega)
  · refine ⟨29304791653577,by decide,by decide,?_⟩
    intro v
    exact phase64_9 _ (by omega)
  · refine ⟨202555118366949386,by decide,by decide,?_⟩
    intro v
    exact phase64_10 _ (by omega)
  · refine ⟨427231427926475,by decide,by decide,?_⟩
    intro v
    exact phase64_11 _ (by omega)
  · refine ⟨7770590220,by decide,by decide,?_⟩
    intro v
    exact phase64_12 _ (by omega)
  · refine ⟨8509343721229,by decide,by decide,?_⟩
    intro v
    exact phase64_13 _ (by omega)
  · refine ⟨45054994894,by decide,by decide,?_⟩
    intro v
    exact phase64_14 _ (by omega)
  · refine ⟨38592154820963343,by decide,by decide,?_⟩
    intro v
    exact phase64_15 _ (by omega)
  · refine ⟨11996833040,by decide,by decide,?_⟩
    intro v
    exact phase64_16 _ (by omega)
  · refine ⟨595522077393,by decide,by decide,?_⟩
    intro v
    exact phase64_17 _ (by omega)
  · refine ⟨1722810268859730,by decide,by decide,?_⟩
    intro v
    exact phase64_18 _ (by omega)
  · refine ⟨4517547575123,by decide,by decide,?_⟩
    intro v
    exact phase64_19 _ (by omega)
  · refine ⟨11053044955412,by decide,by decide,?_⟩
    intro v
    exact phase64_20 _ (by omega)
  · refine ⟨515859159994901,by decide,by decide,?_⟩
    intro v
    exact phase64_21 _ (by omega)
  · refine ⟨26223747220054,by decide,by decide,?_⟩
    intro v
    exact phase64_22 _ (by omega)
  · refine ⟨8764783011095,by decide,by decide,?_⟩
    intro v
    exact phase64_23 _ (by omega)
  · refine ⟨7047366474520,by decide,by decide,?_⟩
    intro v
    exact phase64_24 _ (by omega)
  · refine ⟨1899158119492249,by decide,by decide,?_⟩
    intro v
    exact phase64_25 _ (by omega)
  · refine ⟨835611902106,by decide,by decide,?_⟩
    intro v
    exact phase64_26 _ (by omega)
  · refine ⟨3661882951323,by decide,by decide,?_⟩
    intro v
    exact phase64_27 _ (by omega)
  · refine ⟨199136905436,by decide,by decide,?_⟩
    intro v
    exact phase64_28 _ (by omega)
  · refine ⟨102579553181,by decide,by decide,?_⟩
    intro v
    exact phase64_29 _ (by omega)
  · refine ⟨344188783298078,by decide,by decide,?_⟩
    intro v
    exact phase64_30 _ (by omega)
  · refine ⟨271900701946655,by decide,by decide,?_⟩
    intro v
    exact phase64_31 _ (by omega)
  · refine ⟨23219701241964640,by decide,by decide,?_⟩
    intro v
    exact phase64_32 _ (by omega)
  · refine ⟨122633510916001,by decide,by decide,?_⟩
    intro v
    exact phase64_33 _ (by omega)
  · refine ⟨118995255671970,by decide,by decide,?_⟩
    intro v
    exact phase64_34 _ (by omega)
  · refine ⟨867402510225379,by decide,by decide,?_⟩
    intro v
    exact phase64_35 _ (by omega)
  · refine ⟨13403975897572,by decide,by decide,?_⟩
    intro v
    exact phase64_36 _ (by omega)
  · refine ⟨111098954245978661,by decide,by decide,?_⟩
    intro v
    exact phase64_37 _ (by omega)
  · refine ⟨6208639456486,by decide,by decide,?_⟩
    intro v
    exact phase64_38 _ (by omega)
  · refine ⟨28199299103719,by decide,by decide,?_⟩
    intro v
    exact phase64_39 _ (by omega)
  · refine ⟨98431770792,by decide,by decide,?_⟩
    intro v
    exact phase64_40 _ (by omega)
  · refine ⟨35814011066281,by decide,by decide,?_⟩
    intro v
    exact phase64_41 _ (by omega)
  · refine ⟨23960708587178,by decide,by decide,?_⟩
    intro v
    exact phase64_42 _ (by omega)
  · refine ⟨143356949483,by decide,by decide,?_⟩
    intro v
    exact phase64_43 _ (by omega)
  · refine ⟨22272008428,by decide,by decide,?_⟩
    intro v
    exact phase64_44 _ (by omega)
  · refine ⟨3633712265069,by decide,by decide,?_⟩
    intro v
    exact phase64_45 _ (by omega)
  · refine ⟨3200417458734,by decide,by decide,?_⟩
    intro v
    exact phase64_46 _ (by omega)
  · refine ⟨221231444764143,by decide,by decide,?_⟩
    intro v
    exact phase64_47 _ (by omega)
  · refine ⟨3655139529846768,by decide,by decide,?_⟩
    intro v
    exact phase64_48 _ (by omega)
  · refine ⟨35749408610865,by decide,by decide,?_⟩
    intro v
    exact phase64_49 _ (by omega)
  · refine ⟨565893697691762,by decide,by decide,?_⟩
    intro v
    exact phase64_50 _ (by omega)
  · refine ⟨70084682970419,by decide,by decide,?_⟩
    intro v
    exact phase64_51 _ (by omega)
  · refine ⟨377129562804,by decide,by decide,?_⟩
    intro v
    exact phase64_52 _ (by omega)
  · refine ⟨46316471114828277,by decide,by decide,?_⟩
    intro v
    exact phase64_53 _ (by omega)
  · refine ⟨193610073199862,by decide,by decide,?_⟩
    intro v
    exact phase64_54 _ (by omega)
  · refine ⟨15109618292215,by decide,by decide,?_⟩
    intro v
    exact phase64_55 _ (by omega)
  · refine ⟨2728931732544440,by decide,by decide,?_⟩
    intro v
    exact phase64_56 _ (by omega)
  · refine ⟨963383049571897,by decide,by decide,?_⟩
    intro v
    exact phase64_57 _ (by omega)
  · refine ⟨1169415747613144250,by decide,by decide,?_⟩
    intro v
    exact phase64_58 _ (by omega)
  · refine ⟨264358918391035,by decide,by decide,?_⟩
    intro v
    exact phase64_59 _ (by omega)
  · refine ⟨18608243708,by decide,by decide,?_⟩
    intro v
    exact phase64_60 _ (by omega)
  · refine ⟨20469181053,by decide,by decide,?_⟩
    intro v
    exact phase64_61 _ (by omega)
  · refine ⟨171465541118,by decide,by decide,?_⟩
    intro v
    exact phase64_62 _ (by omega)
  · refine ⟨11426916979781823,by decide,by decide,?_⟩
    intro v
    exact phase64_63 _ (by omega)

private theorem select_grade_bounded (N r R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 2) :
    ∃ q : ℕ, q<N ∧ (r+2^61*q)%N=R%N := by
  let e (i : Fin N) : Fin N := ⟨(2^61*(i:ℕ)+r)%N,Nat.mod_lt _ hN⟩
  have hi : Function.Injective e := by
    intro x y hxy
    have hm : Nat.ModEq N (2^61*(x:ℕ)+r) (2^61*(y:ℕ)+r) := congrArg Fin.val hxy
    have he := (Nat.ModEq.add_right_cancel' r hm).cancel_left_of_coprime (hc.pow_right 61)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using he)
  obtain ⟨i,he⟩ := ((Finite.injective_iff_bijective).1 hi).2
    (⟨R%N,Nat.mod_lt _ hN⟩ : Fin N)
  have hm : (2^61*(i:ℕ)+r)%N=R%N := congrArg Fin.val he
  exact ⟨i,i.isLt,by rw [add_comm];exact hm⟩

/-- Every grade residue modulo 64N, with N odd, contains a cofinal
progression of genuine lower and upper physical receipts. No
all-grade pointwise assertion is made. -/
theorem every_residue (N R : ℕ) (hN : 0<N) (hc : Nat.Coprime N 2) :
    ∃ r : ℕ, r<2^61*N ∧ r%64=R%64 ∧ r%N=R%N ∧ ∀ v : ℕ, Ready (r+2^61*N*v) := by
  obtain ⟨r,hr0,hr,hp⟩ := every_mod64 (R%64) (Nat.mod_lt _ (by decide))
  obtain ⟨q,hq0,hq⟩ := select_grade_bounded N r R hN hc
  have h8 : (r+2^61*q)%64=R%64 := by
    change (r+2305843009213693952*q)%64=R%64
    omega
  have hsmall : r+2^61*q<2^61*N := by
    have hs : r+2^61*q<2^61*(q+1) := by rw [Nat.mul_add,mul_one];omega
    exact hs.trans_le (Nat.mul_le_mul_left _ (by omega))
  refine ⟨r+2^61*q,hsmall,h8,hq,?_⟩
  intro v
  have eq : r+2305843009213693952*(q+N*v)=(r+2^61*q)+2^61*N*v := by
    change r+2305843009213693952*(q+N*v)=r+2305843009213693952*q+2305843009213693952*N*v
    ring
  rw [←eq]
  exact hp (q+N*v)

#print axioms every_mod64
#print axioms every_residue
end CollatzConjecture.PureSparseJointResidues64
