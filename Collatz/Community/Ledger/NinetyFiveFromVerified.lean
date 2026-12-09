import Collatz.Community.Ledger.CompleteRunNormalization
import Collatz.Community.Ledger.TwoRise570Discharge

/-! Ninety-five heavy exponents / distinct minima from F71 alone.
The original Hercher floor/window/log resources, seven universal row proofs,
actual cycle clocks, replay and primitive-orbit bridge retain full credit.
Peer helpers supplied the cap94 resource extension and the given-prefix
period cap; this worker supplied the exact seven-row replay and final assembly.
This module uses NO prime-free Growth, unproved row, prime or census premise.
Its specified elementary scalar budget fails on the next count. -/

/-! Cap94 resources following the original Hercher/window argument.
The numerical window length is85; length86 fails at94. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.NinetyFiveResources
open Finset Function HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic Fin.CommRing

theorem bootstrap_ninety_four {k s : Nat} (hk : 0<k)
    (hp : (0:ℝ) ≤ (s:ℝ)*Real.log 2-k*Real.log 3)
    (hg : (s:ℝ)*Real.log 2-k*Real.log 3 ≤ (globalCap (2^71-1) 94:ℝ))
    (hw : WindowControl (2^71-1) 94 k s) : 205632218873398596256 ≤ k := by
  have k0 : 22803850947114245497 ≤ k := by
    apply rational_lattice_step 7354673373747273033 4640282259296926456
      36143248623210700400 22803850947114245497
      (38/10^21:ℚ) (globalCap (2^71-1) 94)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right;constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap]) hk hp hg
  have hc := window_at_lower hw k0 85 77 120
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,sum_range_succ])
  apply rational_lattice_step 202780263237295321099 127940101513462006853
    325919355854421968365 205632218873398596256
    (47/10^22:ℚ) (windowCap (2^71-1) 94 85 77 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by left;constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [windowCap,prefixCap]) hk hp hc
/-- Least-minimum and period resources at count at most94.
The accepted94 theorem forces exactly94 in this branch. -/
theorem scalar_resources_up_to_ninety_four
    (verified : ∀ n : Nat,0<n → n<2^71 → ReachesOne n)
    (w : List Nat) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hupper : w.countP (fun a => decide (2≤a)) ≤ 94) :
    ∃ s : Fin (heavy w).card,
      (∀ i,endpoint w s ≤ endpoint w i) ∧ endpoint w s<2^80 ∧
      205632218873398596256 ≤ w.length ∧
      w.length<7736332199829210068325 := by
  have hlower := NinetyFourFromTwoRise.at_least_94 verified w ha hd hi hne
  have hcount : w.countP (fun a => decide (2≤a))=94 := by omega
  have hm : (heavy w).card=94 := by simpa only [card_heavy] using hcount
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
  have hmul : L*(endpoint w s:ℝ) ≤ 94 := (le_div_iff₀ hnR).mp hmass
  have hscale : ((1:ℝ)/10^101)*(endpoint w s:ℝ) ≤ 94 :=
    (mul_le_mul_of_nonneg_right hlo hnR.le).trans hmul
  have hnupR : (endpoint w s:ℝ) ≤ 94*10^101 := by nlinarith [hscale]
  have hnup : endpoint w s ≤ 94*10^101 := by exact_mod_cast hnupR
  have hclock343 : actualClock w s ≤ 343 := by
    apply clock_le_nat w s (H:=343)
    calc
      endpoint w s+1 ≤ 94*10^101+1 := Nat.add_le_add_right hnup 1
      _ ≤ (2:Nat)^343 := by norm_num
  have hKcap := whole_clock_cap w ha hd hi s hclock343
  rw [hm] at hKcap
  have hKupper : w.length<7736332199829210068325 := by
    have hh : (343:ℝ)*(geom 94:ℝ)<7736332199829210068325 := by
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
    have hnBound : (endpoint w s:ℝ)<1175000000000000000000000 := by linarith [hh]
    exact hnBound.trans (by norm_num)
  have hn80 : endpoint w s<2^80 := by exact_mod_cast hn80R
  have hv : CycleHeightGap.LowConverges (2^71-1) := by
    intro n hn hb
    exact verified n hn (by omega)
  have hg0 := HeavyCyclic.defect_le_discrete_verified w ha hd hi hne (by norm_num) hv
  rw [hcount] at hg0
  have hg : L ≤ (globalCap (2^71-1) 94:ℝ) := by
    dsimp only [L]
    norm_num [globalCap] at hg0 ⊢
    exact hg0
  have hw := actual_window_control w ha hd hi hne (B:=2^71-1) (N:=94) (by norm_num) hv (by omega)
  have hKlower := bootstrap_ninety_four hk hpos hg hw
  exact ⟨s,hmin,hn80,hKlower,hKupper⟩


#print axioms bootstrap_ninety_four
#print axioms scalar_resources_up_to_ninety_four
end CollatzConjecture.NinetyFiveResources

/-! Exact short prefix using the SEVEN existing universal two-rise rows.
Paper206Prefix replay, TwoRiseLowPrefix's logarithmic window proof, and
all original finite-row proofs retain their authors' credit. No unknown
row, prime, Growth or count-bound premise occurs in this prefix. -/
namespace CollatzConjecture.NinetyEightPrefix
open Finset HeavyCyclic HercherFloor HercherThreeRise ThreeRiseArithmetic ActualTrueTrough
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
private theorem log_run {a e x y : ℕ} (r : Run a e x y) (floor : 2^71≤x) :
    Real.logb 2 ((y:ℝ)+1)+1 ≤ Real.logb 2 ((x:ℝ)+1)+
      ((24727:ℝ)/15601-1)*a+1/7000000000 := by
  have hr := rat_growth r
  have hrR : 2*((y:ℝ)+1)≤((3:ℝ)/2)^a*((x:ℝ)+1)+1 := by
    have hc := (Rat.cast_le (K:=ℝ)).mpr hr
    push_cast at hc
    exact hc
  have hpow : (1:ℝ)≤((3:ℝ)/2)^a := one_le_pow₀ (by norm_num)
  have hx : (2:ℝ)^71≤(x:ℝ)+1 := by
    have hx' : (2:ℝ)^71≤x := by exact_mod_cast floor
    linarith
  have hbig : (2:ℝ)^71≤(3/2:ℝ)^a*((x:ℝ)+1) :=
    hx.trans (le_mul_of_one_le_left (by positivity) hpow)
  have herr : (1:ℝ)≤(3/2:ℝ)^a*((x:ℝ)+1)*(1/2^71) := by
    norm_num at hbig ⊢
    linarith
  have hlog := Real.log_le_log (show (0:ℝ)<2*((y:ℝ)+1) by positivity)
    (hrR.trans (show (3/2:ℝ)^a*((x:ℝ)+1)+1≤
      (3/2:ℝ)^a*((x:ℝ)+1)*(1+1/2^71) by linarith))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at hlog
  have he := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/2^71 by positivity)
  have h2 := log_two_coarse.le
  have hd : delta≤(24727:ℝ)/15601 := delta_bounds.2.trans (by norm_num [deltaHi])
  unfold delta at hd
  have h2p : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have h3 := (div_le_iff₀ h2p).mp hd
  unfold Real.logb
  field_simp [ne_of_gt h2p]
  nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg a)]


theorem seven_window_rows (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) : Paper206Prefix.Rows w s Paper206Rise570.proved := by
  have step (j : ℕ) : height w s (j+1)+1≤height w s j+
      ((24727:ℝ)/15601-1)*rise w s j+1/7000000000 := by
    have hf : 2^71≤endpoint w (phase w s j) := by
      by_contra! hx
      exact endpoint_not_reachesOne w ha hd hi hne _
        (verified _ (BinaryAlphabet.phaseHeight_pos w hd _) hx)
    have h := log_run (actual_run w ha hd hi (phase w s j)) hf
    simpa [height,actualClock,rise,at_succ] using h
  intro R hR j hN
  simp only [Paper206Rise570.proved,List.mem_cons] at hR
  rcases hR with rfl|hR
  · have hb := Paper206Rise570.actual_row w ha hd hi s j hN
    have hbR : (rise w s j:ℝ)+rise w s (j+1)≤577 := by exact_mod_cast hb
    have hs1 := step j
    have hs2 := step (j+1)
    norm_num [Paper206Prefix.den,Paper206Prefix.num,Paper206Prefix.scale,
      Nat.add_assoc] at hs1 hs2 ⊢
    linarith
  · exact TwoRiseLowPrefix.window_rows verified w ha hd hi hne s R hR j hN

def caps : Array ℕ := #[81000000000,128381962695,132231587720,209582108170,232015063140,339783633715,441771489012,549540059587,777294852900,885063423475,1402792338457,2223373255114,3523963238203,5585349592401,8852569666772,14030990971750,22238594561789]

def picks : Array Paper206Prefix.Row := #[(1,0,0),(2,85,91),(1,0,0),(2,166,174),(2,220,226),(2,354,362),(2,354,362),(2,570,577),(2,570,577),(1,0,0),(1,0,0),(1,0,0),(1,0,0),(1,0,0),(1,0,0),(1,0,0)]

theorem replay_caps
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (hx : endpoint w s<2^80) :
    ∀ j≤16,Paper206Prefix.scale*height w s j≤caps[j]?.getD 0 := by
  let u := fun i : ℕ => caps[i]?.getD 0
  let pick := fun i : ℕ => picks[i]?.getD (1,0,0)
  have h80 := clock_le_nat w s (H:=80) (by omega)
  have hstart : height w s 0≤81 := by
    simpa only [height,phase,Nat.cast_zero,add_zero] using
      h80.trans (show (80:ℝ)≤81 by norm_num)
  have init : Paper206Prefix.scale*height w s 0≤u 0 := by
    change 1000000000*height w s 0≤(81000000000:ℕ)
    norm_num
    linarith
  have cert : ∀ j : Fin 16,Paper206Prefix.Valid Paper206Rise570.proved u j (pick j) := by
    decide +kernel
  exact Paper206Prefix.replay w ha hd hi s Paper206Rise570.proved
    (seven_window_rows verified w ha hd hi hne s) u pick 16 init cert

theorem prefix16
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (hx : endpoint w s<2^80) :
    ∀ j<16,height w s j<20000 := by
  have cap : ∀ j : Fin 16,caps[j.val]?.getD 0<20000*Paper206Prefix.scale := by
    decide +kernel
  intro j hj
  have hh := replay_caps verified w ha hd hi hne s hx j (by omega)
  have hc : ((caps[j]?.getD 0 : ℕ):ℝ)<20000000000000 := by
    exact_mod_cast cap ⟨j,hj⟩
  norm_num [Paper206Prefix.scale] at hh
  linarith

/-- Stronger small prefix needed for the elementary F71-only95 result;
this needs no unlanded prime-free Growth source. -/
theorem prefix10
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (s : Fin (heavy w).card) (hx : endpoint w s<2^80) :
    ∀ j≤9,height w s j≤886 := by
  have cap : ∀ j : Fin 10,caps[j.val]?.getD 0≤886*Paper206Prefix.scale := by
    decide +kernel
  intro j hj
  have hh := replay_caps verified w ha hd hi hne s hx j (by omega)
  have hc : ((caps[j]?.getD 0 : ℕ):ℝ)≤886000000000 := by
    exact_mod_cast cap ⟨j,by omega⟩
  norm_num [Paper206Prefix.scale] at hh
  linarith

/-- This specified certificate's NEXT upper bound is already above H;
this does not prove that an actual next height must exceed H. -/
theorem next_replay_cap_above : 20000*Paper206Prefix.scale<caps[16]?.getD 0 := by
  decide +kernel

#print axioms seven_window_rows
#print axioms prefix16
#print axioms prefix10
#print axioms next_replay_cap_above
end CollatzConjecture.NinetyEightPrefix

/-! Given-prefix period consumer supplied by the independent helper.
Original NinetyFourFromTwoRise.period_cap, clock and actual-period authors
retain their credits. Only the proved elementary clock multiplier is used. -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.ElementaryNinetyFive
open Finset Function HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
noncomputable section

/-- Nine early clock terms and85 tail terms starting at index9:94 terms
in all. The only tail growth is the proved elementary clock multiplier. -/
theorem period_cap (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (hm : (heavy w).card=94)
    (hprefix : ∀ j≤9,height w s j≤886) :
    (w.length:ℝ)≤7974+886*(geom 85:ℝ) := by
  have hfirst : (∑ j∈range 9,height w s j)≤7974 := by
    calc
      _ ≤ ∑ _j∈range 9,(886:ℝ) :=
        sum_le_sum (fun j hj => hprefix j (by have := mem_range.mp hj;omega))
      _ = _ := by norm_num
  have h9 : actualClock w (s+9)≤886 := by
    simpa only [height,phase,Nat.cast_ofNat] using hprefix 9 le_rfl
  have htail : (∑ j∈range 85,height w s (9+j))≤886*(geom 85:ℝ) := by
    calc
      _ ≤ ∑ j∈range 85,(1585/1000:ℝ)^j*886 := by
        apply sum_le_sum
        intro j _
        have hh:=(clock_iter w ha hd hi (s+9) j).trans
          (mul_le_mul_of_nonneg_left h9 (by positivity))
        simpa only [height,phase,Nat.cast_add,Nat.cast_ofNat,add_assoc] using hh
      _ = _ := by rw [←sum_mul,geom_real];ring
  have hperiod : (w.length:ℝ)≤∑ j∈range 94,height w s j := by
    rw [←total_rises w s,hm]
    apply sum_le_sum
    intro j _
    exact length_le_clock w ha hd hi (phase w s j)
  rw [show 94=9+85 by rfl,sum_range_add] at hperiod
  linarith

theorem numeric_cap :
    (7974:ℝ)+886*(geom 85:ℝ)<205632218873398596256 := by
  have hf : (7974:ℚ)+886*HercherFloor.geom 85<205632218873398596256 := by
    unfold HercherFloor.geom
    rw [geom_sum_eq (by norm_num : (1585/1000:ℚ)≠1)]
    norm_num
  exact_mod_cast hf

#print axioms period_cap
#print axioms numeric_cap
end
end CollatzConjecture.ElementaryNinetyFive

namespace CollatzConjecture.NinetyFiveFromVerified
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

/-- The EXACT requested statement. Only proved two-rise rows and elementary
clock growth are used; F71 is the only nonstructural hypothesis. -/
theorem at_least_95
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    95≤w.countP (fun a => decide (2≤a)) := by
  by_contra! hbad
  have hc : w.countP (fun a => decide (2≤a))≤94 := by omega
  have h94 := NinetyFourFromTwoRise.at_least_94 verified w ha hd hi hne
  have hm : (heavy w).card=94 := by rw [card_heavy];omega
  let : NeZero (heavy w).card := ⟨by omega⟩
  obtain ⟨s,_,hx,hK,_⟩ :=
    NinetyFiveResources.scalar_resources_up_to_ninety_four verified w ha hd hi hne hc
  have hp := NinetyEightPrefix.prefix10 verified w ha hd hi hne s hx
  have hcap := ElementaryNinetyFive.period_cap w ha hd hi s hm hp
  have hfloor : (205632218873398596256:ℝ)≤w.length := by exact_mod_cast hK
  exact (not_lt_of_ge hfloor) (hcap.trans_lt ElementaryNinetyFive.numeric_cap)

/-- Exact next failure of THIS elementary prefix10/scalar-floor budget.
This is not a logical upper bound on all possible uses of the inputs. -/
theorem next_elementary_budget_fails :
    (205632218873398596256:ℝ)<7974+886*(geom 86:ℝ) := by
  have hf : (205632218873398596256:ℚ)<7974+886*HercherFloor.geom 86 := by
    unfold HercherFloor.geom
    rw [geom_sum_eq (by norm_num : (1585/1000:ℚ)≠1)]
    norm_num
  exact_mod_cast hf

theorem root_one_of_at_most_94
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hc : w.countP (fun a => decide (2≤a))≤94) : cycleRoot w=1 := by
  by_contra hne
  have hh := at_least_95 verified w ha hd hi hne
  omega

theorem ninety_five_distinct_minima_at_barina {n p : ℕ}
    (verified : ∀ t : ℕ,0<t → t<2^71 → ReachesOne t)
    (hn : 0<n) (hp : 0<p) (hper : collatzStep^[p] n=n)
    (hbad : ¬(n=1 ∨ n=2 ∨ n=4)) :
    ∃ f : Fin 95 → ℕ,Function.Injective f ∧
      ∀ i,HeavyActualMinima.MinimumVisited n (f i) :=
  HeavyActualMinima.distinct_minima_on_given_periodic_orbit hn hp hper hbad
    (at_least_95 verified)

#print axioms at_least_95
#print axioms next_elementary_budget_fails
#print axioms root_one_of_at_most_94
#print axioms ninety_five_distinct_minima_at_barina
end CollatzConjecture.NinetyFiveFromVerified

/-! Public entrypoint configured by the existing Principia task.
The namespaced proof/API is retained unchanged; this forwarding name adds
no mathematical result or assumption. -/
open CollatzConjecture

theorem at_least_95
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    95≤w.countP (fun a => decide (2≤a)) :=
  CollatzConjecture.NinetyFiveFromVerified.at_least_95 verified w ha hd hi hne

#print axioms at_least_95
