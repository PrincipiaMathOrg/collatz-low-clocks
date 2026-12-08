import Collatz.Community.Ledger.HercherWindowCeiling
import Collatz.Community.Ledger.ThreeRiseSoundness

/-!
# At least 93 minima under convergence below 2^71

The sole external hypothesis of the main actual-cycle theorems is finite
convergence strictly below 2^71. The additional three-rise arithmetic is
proved here through ThreeRiseCertificate and ThreeRiseSoundness, with no
outside table premise. This strengthens this project's former bound of92.
It is not a claim to exceed all published cycle-minimum bounds.

The existing Hercher analytical window, logarithmic-form, convergence-floor
and actual-word bridge proofs are imported unchanged and retain the credit
and licenses recorded in HercherVerifiedFloor and its dependencies. The new
finite certificate and its coverage proof are in the two ThreeRise modules.
Neither global Collatz obligation is proved by this finite-minima result.
-/
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.HercherThreeRise
open Finset Function HeavyCyclic HercherFloor ThreeRiseArithmetic Fin.CommRing
theorem rat_growth {a e x y : Nat} (r : Run a e x y) :
    2*((y:ℚ)+1) ≤ ((3:ℚ)/2)^a*((x:ℚ)+1)+1 := by
  obtain ⟨t,ht,hto,hxt,hyt⟩ := run_quotient r
  have hxq : (x:ℚ)+1=(2:ℚ)^a*t := by exact_mod_cast hxt
  have hyq : (3:ℚ)^a*t=(2:ℚ)^e*y+1 := by exact_mod_cast hyt
  have hratio : ((3:ℚ)/2)^a*((x:ℚ)+1)=(2:ℚ)^e*y+1 := by
    rw [hxq,div_pow]
    calc
      (3:ℚ)^a/2^a*(2^a*t) = 3^a*t := by field_simp
      _ = (2:ℚ)^e*y+1 := hyq
  have htwo : (2:ℚ) ≤ 2^e := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) r.epos
  rw [hratio]
  nlinarith [show (0:ℚ) ≤ y by positivity]
theorem three_height {a b c e f g x y z u : Nat}
    (r1 : Run a e x y) (r2 : Run b f y z) (r3 : Run c g z u)
    (hx : x < 2^80) : u+1 < 2^189 := by
  have hA := three_rise_bound r1 r2 r3 hx
  let R1 : ℚ := (3/2)^a
  let R2 : ℚ := (3/2)^b
  let R3 : ℚ := (3/2)^c
  have h1 : 2*((y:ℚ)+1) ≤ R1*((x:ℚ)+1)+1 := rat_growth r1
  have h2 : 2*((z:ℚ)+1) ≤ R2*((y:ℚ)+1)+1 := rat_growth r2
  have h3 : 2*((u:ℚ)+1) ≤ R3*((z:ℚ)+1)+1 := rat_growth r3
  have hR1 : 1 ≤ R1 := one_le_pow₀ (by norm_num)
  have hR2 : 1 ≤ R2 := one_le_pow₀ (by norm_num)
  have hR3 : 1 ≤ R3 := one_le_pow₀ (by norm_num)
  have h23 : R3 ≤ R2*R3 := by nlinarith
  have h123 : R2*R3 ≤ R1*(R2*R3) := by nlinarith [show 0 ≤ R2*R3 by positivity]
  have hbase : 1 ≤ R1*(R2*R3) := hR3.trans (h23.trans h123)
  have hbig : 8*((u:ℚ)+1) ≤ R1*(R2*R3)*((x:ℚ)+8) := by
    have hh1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R2*R3 by positivity)
    have hh2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*R3 by positivity)
    have hh3 := mul_le_mul_of_nonneg_left h3 (show (0:ℚ) ≤ 4 by norm_num)
    nlinarith [h123,h23.trans h123,hbase]
  have heq : R1*(R2*R3)=((3:ℚ)/2)^(a+b+c) := by
    dsimp only [R1,R2,R3]
    simp only [pow_add]
    ring
  have hprod : R1*(R2*R3) ≤ ((3:ℚ)/2)^190 := by
    rw [heq]
    exact pow_le_pow_right₀ (by norm_num) hA
  have hxq : (x:ℚ)+8 ≤ (2:ℚ)^80+7 := by exact_mod_cast (show x+8 ≤ 2^80+7 by omega)
  have hnum : ((3:ℚ)/2)^190*(2^80+7) < 8*2^189 := by norm_num
  have hh : 8*((u:ℚ)+1) < 8*2^189 := by
    apply lt_of_le_of_lt hbig
    apply lt_of_le_of_lt (mul_le_mul hprod hxq (by positivity) (by positivity)) hnum
  have hfinal : (u:ℚ)+1 < (2:ℚ)^189 := by nlinarith
  exact_mod_cast hfinal
theorem actual_run (w : List Nat) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    [NeZero (heavy w).card] (i : Fin (heavy w).card) :
    Run (episodeLength w i) (exponent w (i+1)-1)
      (endpoint w i) (endpoint w (i+1)) := by
  have hr := episodeLength_pos w i
  have he := exponent_heavy w (finRotate _ i)
  have hp := consecutive_episode w ha hd hi i
  obtain ⟨t,hxt⟩ := HeavyEpisode.start_dvd hr he hp
  have hid := HeavyEpisode.shifted_identity hr he hp
  rw [hxt] at hid
  have hyt : 3^(episodeLength w i)*t =
      2^(exponent w (finRotate _ i)-1)*endpoint w (finRotate _ i)+1 := by
    have hc : 2^(episodeLength w i)*
        (2^(exponent w (finRotate _ i)-1)*endpoint w (finRotate _ i)+1) =
      2^(episodeLength w i)*(3^(episodeLength w i)*t) := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hid
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) hc).symm
  have hh : Run (episodeLength w i) (exponent w (finRotate _ i)-1)
      (endpoint w i) (endpoint w (finRotate _ i)) :=
    ⟨by omega,by omega,endpoint_odd w ha hd hi _,⟨t,hxt,hyt⟩⟩
  simpa only [finRotate_apply] using hh
theorem clock_le_nat (w : List Nat) (i : Fin (heavy w).card)
    {H : Nat} (h : endpoint w i+1 ≤ 2^H) : actualClock w i ≤ H := by
  unfold actualClock
  rw [Real.logb]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
  have he : (endpoint w i:ℝ)+1 ≤ (2:ℝ)^H := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity : (0:ℝ)<(endpoint w i:ℝ)+1) he
  rw [Real.log_pow] at hl
  nlinarith
theorem length_le_clock (w : List Nat) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (i : Fin (heavy w).card) : (episodeLength w i:ℝ) ≤ actualClock w i := by
  have hdvd := HeavyEpisode.start_dvd (episodeLength_pos w i)
    (exponent_heavy w _) (consecutive_episode w ha hd hi i)
  have hpow : (2:ℝ)^(episodeLength w i) ≤ (endpoint w i:ℝ)+1 := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0<endpoint w i+1) hdvd
  have hl := Real.log_le_log (by positivity : (0:ℝ)<2^(episodeLength w i)) hpow
  rw [Real.log_pow] at hl
  unfold actualClock
  rw [Real.logb]
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hl


theorem clock_iter (w : List Nat) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    [NeZero (heavy w).card] (s : Fin (heavy w).card) (j : Nat) :
    actualClock w (s+(j:Fin (heavy w).card)) ≤
      (1585/1000:ℝ)^j*actualClock w s := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 := actualClock_step w ha hd hi (s+(j:Fin (heavy w).card))
    have hs : actualClock w (s+((j+1:Nat):Fin (heavy w).card)) ≤
        delta*actualClock w (s+(j:Fin (heavy w).card)) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using h0
    calc
      _ ≤ delta*actualClock w (s+(j:Fin (heavy w).card)) := hs
      _ ≤ (1585/1000:ℝ)*actualClock w (s+(j:Fin (heavy w).card)) :=
        mul_le_mul_of_nonneg_right delta_crude.2 (actualClock_pos w hd _).le
      _ ≤ (1585/1000:ℝ)*((1585/1000:ℝ)^j*actualClock w s) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1585/1000:ℝ)^(j+1)*actualClock w s := by rw [pow_succ];ring
theorem whole_clock_cap (w : List Nat) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    [NeZero (heavy w).card] (s : Fin (heavy w).card) {H : ℝ}
    (h : actualClock w s ≤ H) :
    (w.length:ℝ) ≤ H*(geom (heavy w).card:ℝ) := by
  have hcard : 0 < (heavy w).card := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn : (heavy w).Nonempty := Finset.card_pos.mp hcard
  have hperiod := actual_period_le_clock w ha hd hi hn
  have hsplit := cyclic_sum_split (actualClock w) s (H:=0) (Nat.zero_le _)
  simp only [sum_range_zero,Nat.cast_zero,add_zero,zero_add,Nat.sub_zero] at hsplit
  rw [hsplit] at hperiod
  calc
    (w.length:ℝ) ≤ ∑ j∈range (heavy w).card,actualClock w (s+(j:Fin (heavy w).card)) := hperiod
    _ ≤ ∑ j∈range (heavy w).card,(1585/1000:ℝ)^j*actualClock w s :=
      sum_le_sum fun j _ => clock_iter w ha hd hi s j
    _ = actualClock w s*(geom (heavy w).card:ℝ) := by
      rw [←sum_mul,geom_real];ring
    _ ≤ H*(geom (heavy w).card:ℝ) :=
      mul_le_mul_of_nonneg_right h (by exact_mod_cast (geom_pos _ hcard).le)
theorem prefix_period_cap (w : List Nat) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hm : (heavy w).card=92) [NeZero (heavy w).card]
    (s : Fin (heavy w).card) (hx : endpoint w s<2^80) :
    (w.length:ℝ) ≤ 190+189*(geom 89:ℝ) := by
  let m := (heavy w).card
  have h11 : (1:Fin m)+1=2 := by ring
  have h21 : (2:Fin m)+1=3 := by ring
  have r1 := actual_run w ha hd hi s
  have r2 : Run (episodeLength w (s+1)) (exponent w (s+2)-1)
      (endpoint w (s+1)) (endpoint w (s+2)) := by
    simpa only [add_assoc,h11] using actual_run w ha hd hi (s+1)
  have r3 : Run (episodeLength w (s+2)) (exponent w (s+3)-1)
      (endpoint w (s+2)) (endpoint w (s+3)) := by
    simpa only [add_assoc,h21] using actual_run w ha hd hi (s+2)
  have hA := three_rise_bound r1 r2 r3 hx
  have hh := three_height r1 r2 r3 hx
  have hclock : actualClock w (s+3) ≤ 189 := clock_le_nat w _ hh.le
  have hprefix : (∑ j∈range 3,(episodeLength w (s+(j:Fin m)):ℝ)) ≤ 190 := by
    have hr : (episodeLength w s:ℝ)+episodeLength w (s+1)+episodeLength w (s+2) ≤ 190 := by
      exact_mod_cast hA
    simpa only [sum_range_succ,sum_range_zero,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero,zero_add] using hr
  have hrest : (∑ j∈range 89,(episodeLength w (s+3+(j:Fin m)):ℝ)) ≤ 189*(geom 89:ℝ) := by
    calc
      _ ≤ ∑ j∈range 89,(1585/1000:ℝ)^j*189 := by
        apply sum_le_sum
        intro j hj
        apply (length_le_clock w ha hd hi _).trans
        apply (clock_iter w ha hd hi (s+3) j).trans
        exact mul_le_mul_of_nonneg_left hclock (by positivity)
      _ = 189*(geom 89:ℝ) := by rw [←sum_mul,geom_real];ring
  have hsum : (w.length:ℝ)=∑ i,(episodeLength w i:ℝ) := by
    exact_mod_cast (sum_episodeLength w (Finset.card_pos.mp (by omega : 0<(heavy w).card))).symm
  have hsplit := cyclic_sum_split (fun i => (episodeLength w i:ℝ)) s (H:=3) (by omega)
  rw [hsum,hsplit]
  simpa only [hm,Nat.cast_ofNat,show 92-3=89 from rfl] using add_le_add hprefix hrest
theorem actual_cost_le_inverse (w : List Nat) (hd : 0<cycleDenominator w)
    (i : Fin (heavy w).card) : actualCost w i ≤ 1/(endpoint w i:ℝ) := by
  have he : (2:ℝ)^actualClock w i=(endpoint w i:ℝ)+1 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  calc
    actualCost w i ≤ 3/(endpoint w i:ℝ)/3 := by
      simpa only [phi,he,add_sub_cancel_right] using actualCost_le_phi w hd i
    _ = 1/(endpoint w i:ℝ) := by ring
theorem defect_le_min (w : List Nat) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (hmin : ∀ i,endpoint w s ≤ endpoint w i) :
    (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3 ≤ (heavy w).card/(endpoint w s:ℝ) := by
  have hspos : (0:ℝ)<endpoint w s := by
    exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  rw [defect_eq_sum_cost w ha hd hi]
  calc
    _ ≤ ∑ i,(1:ℝ)/(endpoint w s:ℝ) := by
      apply sum_le_sum
      intro i _
      apply (actual_cost_le_inverse w hd i).trans
      exact one_div_le_one_div_of_le hspos (by exact_mod_cast hmin i)
    _ = (heavy w).card/(endpoint w s:ℝ) := by simp;ring


theorem bootstrap_ninety_two {k s : Nat} (hk : 0<k)
    (hp : (0:ℝ) ≤ (s:ℝ)*Real.log 2-k*Real.log 3)
    (hg : (s:ℝ)*Real.log 2-k*Real.log 3 ≤ (globalCap (2^71-1) 92:ℝ))
    (hw : WindowControl (2^71-1) 92 k s) : 205632218873398596256 ≤ k := by
  have k0 : 22803850947114245497 ≤ k := by
    apply rational_lattice_step 7354673373747273033 4640282259296926456
      36143248623210700400 22803850947114245497
      (38/10^21:ℚ) (globalCap (2^71-1) 92)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap]) hk hp hg
  have hc := window_at_lower hw k0 86 78 121
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,sum_range_succ])
  apply rational_lattice_step 202780263237295321099 127940101513462006853
    325919355854421968365 205632218873398596256
    (47/10^22:ℚ) (windowCap (2^71-1) 92 86 78 121)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by left;constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [windowCap,prefixCap]) hk hp hc
theorem ninety_three_at_barina
    (verified : ∀ n : Nat,0<n → n<2^71 → ReachesOne n)
    (w : List Nat) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    93 ≤ w.countP (fun a => decide (2≤a)) := by
  by_contra! hbad
  have h92 := HercherFloor.ninety_two_at_barina verified w ha hd hi hne
  have hcount : w.countP (fun a => decide (2≤a))=92 := by omega
  have hm : (heavy w).card=92 := by simpa only [card_heavy] using hcount
  have hcard : 0<(heavy w).card := by omega
  let : NeZero (heavy w).card := ⟨by omega⟩
  have hk : 0<w.length := by
    have hh := List.countP_le_length (p:=fun a : Nat => decide (2≤a)) (l:=w)
    omega
  have hsmall : w.length<2^334 := by
    by_contra! hlarge
    have hh := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    have hc := HeavyExponentDefect.valleyCount_le_heavy w ha
    omega
  let L : ℝ := (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3
  have hpos : 0 ≤ L := by
    dsimp only [L]
    rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg fun i _ => actualCost_nonneg w hd i
  have hbr : w.length<Logs23.qBr' := hsmall.trans_le (by norm_num [Logs23.qBr'])
  have hlo := Logs23.bridge_value_thm.trans
    (Logs23.bridge_gap_thm w.length (w.sum:ℤ) hk hbr)
  simp only [Int.cast_natCast] at hlo
  change (1:ℝ)/10^101 ≤ |L| at hlo
  rw [abs_of_nonneg hpos] at hlo
  obtain ⟨s,_,hsmin⟩ := Finset.exists_min_image Finset.univ (endpoint w) Finset.univ_nonempty
  have hmin : ∀ i,endpoint w s ≤ endpoint w i := fun i => hsmin i (by simp)
  have hnR : (0:ℝ)<endpoint w s := by
    exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hmin
  change L ≤ (heavy w).card/(endpoint w s:ℝ) at hmass
  rw [hm] at hmass
  have hmul : L*(endpoint w s:ℝ) ≤ 92 := (le_div_iff₀ hnR).mp hmass
  have hscale : ((1:ℝ)/10^101)*(endpoint w s:ℝ) ≤ 92 :=
    (mul_le_mul_of_nonneg_right hlo hnR.le).trans hmul
  have hnupR : (endpoint w s:ℝ) ≤ 92*10^101 := by nlinarith [hscale]
  have hnup : endpoint w s ≤ 92*10^101 := by exact_mod_cast hnupR
  have hclock343 : actualClock w s ≤ 343 := by
    apply clock_le_nat w s (H:=343)
    calc
      endpoint w s+1 ≤ 92*10^101+1 := Nat.add_le_add_right hnup 1
      _ ≤ (2:Nat)^343 := by norm_num
  have hKcap := whole_clock_cap w ha hd hi s hclock343
  rw [hm] at hKcap
  have hKupper : w.length<7736332199829210068325 := by
    have hh : (343:ℝ)*(geom 92:ℝ)<7736332199829210068325 := by
      norm_num [geom,sum_range_succ]
    exact_mod_cast hKcap.trans_lt hh
  have hgap : (8/10^23:ℝ)<L := by
    by_contra! h
    have hnext : 7736332199829210068325 ≤ w.length := by
      apply rational_lattice_step 325919355854421968365 205632218873398596256
        12261796429850908150604 7736332199829210068325
        (12/10^23:ℚ) (8/10^23:ℚ)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by right;constructor <;> norm_num [deltaLo,deltaHi])
        (by norm_num) hk hpos
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using h
    omega
  have hn80R : (endpoint w s:ℝ)<2^80 := by
    have hh := (mul_lt_mul_of_pos_right hgap hnR).trans_le hmul
    norm_num at hh
    have hnBound : (endpoint w s:ℝ)<1150000000000000000000000 := by linarith [hh]
    exact hnBound.trans (by norm_num)
  have hn80 : endpoint w s<2^80 := by exact_mod_cast hn80R
  have hv : CycleHeightGap.LowConverges (2^71-1) := by
    intro n hn hb
    exact verified n hn (by omega)
  have hg0 := HeavyCyclic.defect_le_discrete_verified w ha hd hi hne (by norm_num) hv
  rw [hcount] at hg0
  have hg : L ≤ (globalCap (2^71-1) 92:ℝ) := by
    dsimp only [L]
    norm_num [globalCap] at hg0 ⊢
    exact hg0
  have hw := actual_window_control w ha hd hi hne (B:=2^71-1) (N:=92) (by norm_num) hv (by omega)
  have hKlower := bootstrap_ninety_two hk hpos hg hw
  have hfinal := prefix_period_cap w ha hd hi hm s hn80
  have hnum : (190:ℝ)+189*(geom 89:ℝ)<205632218873398596256 := by
    norm_num [geom,sum_range_succ]
  have hkR : (205632218873398596256:ℝ) ≤ w.length := by exact_mod_cast hKlower
  linarith

/-- The new bound excludes the full actual-word family with at most92
heavy destinations under the same finite-convergence input. -/
theorem root_one_of_at_most_ninety_two
    (verified : ∀ n : Nat,0<n → n<2^71 → ReachesOne n)
    (w : List Nat) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1)
    (hcount : w.countP (fun a => decide (2≤a)) ≤ 92) :
    cycleRoot w=1 := by
  by_contra hne
  have hh := ninety_three_at_barina verified w ha hd hi hne
  omega
/-- Ninety-three distinct actual minima on any nontrivial ordinary
periodic orbit. No primitive-word or least-period premise is needed. -/
theorem ninety_three_distinct_minima_at_barina {n p : Nat}
    (verified : ∀ t : Nat,0<t → t<2^71 → ReachesOne t)
    (hn : 0<n) (hp : 0<p) (hper : collatzStep^[p] n=n)
    (hbad : ¬(n=1 ∨ n=2 ∨ n=4)) :
    ∃ f : Fin 93 → Nat,Function.Injective f ∧
      ∀ i,HeavyActualMinima.MinimumVisited n (f i) :=
  HeavyActualMinima.distinct_minima_on_given_periodic_orbit hn hp hper hbad
    (ninety_three_at_barina verified)
theorem bootstrap_ninety_three {k s : Nat} (hk : 0<k)
    (hp : (0:ℝ) ≤ (s:ℝ)*Real.log 2-k*Real.log 3)
    (hg : (s:ℝ)*Real.log 2-k*Real.log 3 ≤ (globalCap (2^71-1) 93:ℝ))
    (hw : WindowControl (2^71-1) 93 k s) : 205632218873398596256 ≤ k := by
  have k0 : 22803850947114245497 ≤ k := by
    apply rational_lattice_step 7354673373747273033 4640282259296926456
      36143248623210700400 22803850947114245497
      (38/10^21:ℚ) (globalCap (2^71-1) 93)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap]) hk hp hg
  have hc := window_at_lower hw k0 86 77 120
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,sum_range_succ])
  apply rational_lattice_step 202780263237295321099 127940101513462006853
    325919355854421968365 205632218873398596256
    (47/10^22:ℚ) (windowCap (2^71-1) 93 86 77 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by left;constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [windowCap,prefixCap]) hk hp hc
/-- Least-minimum and period resources for the next93->94 attempt.
The accepted93 theorem and the given upper bound force exactly93 minima. -/
theorem scalar_resources_up_to_ninety_three
    (verified : ∀ n : Nat,0<n → n<2^71 → ReachesOne n)
    (w : List Nat) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hupper : w.countP (fun a => decide (2≤a)) ≤ 93) :
    ∃ s : Fin (heavy w).card,
      (∀ i,endpoint w s ≤ endpoint w i) ∧ endpoint w s<2^80 ∧
      205632218873398596256 ≤ w.length ∧
      w.length<7736332199829210068325 := by
  have hlower := ninety_three_at_barina verified w ha hd hi hne
  have hcount : w.countP (fun a => decide (2≤a))=93 := by omega
  have hm : (heavy w).card=93 := by simpa only [card_heavy] using hcount
  have hcard : 0<(heavy w).card := by omega
  let : NeZero (heavy w).card := ⟨by omega⟩
  have hk : 0<w.length := by
    have hh := List.countP_le_length (p:=fun a : Nat => decide (2≤a)) (l:=w)
    omega
  have hsmall : w.length<2^334 := by
    by_contra! hlarge
    have hh := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    have hc := HeavyExponentDefect.valleyCount_le_heavy w ha
    omega
  let L : ℝ := (w.sum:ℝ)*Real.log 2-(w.length:ℝ)*Real.log 3
  have hpos : 0 ≤ L := by
    dsimp only [L]
    rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg fun i _ => actualCost_nonneg w hd i
  have hbr : w.length<Logs23.qBr' := hsmall.trans_le (by norm_num [Logs23.qBr'])
  have hlo := Logs23.bridge_value_thm.trans
    (Logs23.bridge_gap_thm w.length (w.sum:ℤ) hk hbr)
  simp only [Int.cast_natCast] at hlo
  change (1:ℝ)/10^101 ≤ |L| at hlo
  rw [abs_of_nonneg hpos] at hlo
  obtain ⟨s,_,hsmin⟩ := Finset.exists_min_image Finset.univ (endpoint w) Finset.univ_nonempty
  have hmin : ∀ i,endpoint w s ≤ endpoint w i := fun i => hsmin i (by simp)
  have hnR : (0:ℝ)<endpoint w s := by
    exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hmin
  change L ≤ (heavy w).card/(endpoint w s:ℝ) at hmass
  rw [hm] at hmass
  have hmul : L*(endpoint w s:ℝ) ≤ 93 := (le_div_iff₀ hnR).mp hmass
  have hscale : ((1:ℝ)/10^101)*(endpoint w s:ℝ) ≤ 93 :=
    (mul_le_mul_of_nonneg_right hlo hnR.le).trans hmul
  have hnupR : (endpoint w s:ℝ) ≤ 93*10^101 := by nlinarith [hscale]
  have hnup : endpoint w s ≤ 93*10^101 := by exact_mod_cast hnupR
  have hclock343 : actualClock w s ≤ 343 := by
    apply clock_le_nat w s (H:=343)
    calc
      endpoint w s+1 ≤ 93*10^101+1 := Nat.add_le_add_right hnup 1
      _ ≤ (2:Nat)^343 := by norm_num
  have hKcap := whole_clock_cap w ha hd hi s hclock343
  rw [hm] at hKcap
  have hKupper : w.length<7736332199829210068325 := by
    have hh : (343:ℝ)*(geom 93:ℝ)<7736332199829210068325 := by
      norm_num [geom,sum_range_succ]
    exact_mod_cast hKcap.trans_lt hh
  have hgap : (8/10^23:ℝ)<L := by
    by_contra! h
    have hnext : 7736332199829210068325 ≤ w.length := by
      apply rational_lattice_step 325919355854421968365 205632218873398596256
        12261796429850908150604 7736332199829210068325
        (12/10^23:ℚ) (8/10^23:ℚ)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by right;constructor <;> norm_num [deltaLo,deltaHi])
        (by norm_num) hk hpos
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using h
    omega
  have hn80R : (endpoint w s:ℝ)<2^80 := by
    have hh := (mul_lt_mul_of_pos_right hgap hnR).trans_le hmul
    norm_num at hh
    have hnBound : (endpoint w s:ℝ)<1162500000000000000000000 := by linarith [hh]
    exact hnBound.trans (by norm_num)
  have hn80 : endpoint w s<2^80 := by exact_mod_cast hn80R
  have hv : CycleHeightGap.LowConverges (2^71-1) := by
    intro n hn hb
    exact verified n hn (by omega)
  have hg0 := HeavyCyclic.defect_le_discrete_verified w ha hd hi hne (by norm_num) hv
  rw [hcount] at hg0
  have hg : L ≤ (globalCap (2^71-1) 93:ℝ) := by
    dsimp only [L]
    norm_num [globalCap] at hg0 ⊢
    exact hg0
  have hw := actual_window_control w ha hd hi hne (B:=2^71-1) (N:=93) (by norm_num) hv (by omega)
  have hKlower := bootstrap_ninety_three hk hpos hg hw
  exact ⟨s,hmin,hn80,hKlower,hKupper⟩

end CollatzConjecture.HercherThreeRise
