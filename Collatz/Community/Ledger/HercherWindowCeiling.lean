import Collatz.Community.Ledger.HercherVerifiedFloor

/-!
The exact ceiling of the existing rational WindowControl interface at the
Barina verification range. This does not assert the existence of a cycle:
the counterwitness below consists only of scalar odd/total step counts.
The analytic and actual-cycle proofs are imported unchanged and retain the
Hercher / Nimmagadda provenance recorded in HercherVerifiedFloor.
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
set_option exponentiation.threshold 2048

namespace CollatzConjecture.HercherFloor
open Finset

private theorem ceiling_gap :
    (1 : ℝ) / 10^23 ≤
      (325919355854421968365 : ℝ)*Real.log 2-
        (205632218873398596256 : ℝ)*Real.log 3 ∧
    (325919355854421968365 : ℝ)*Real.log 2-
        (205632218873398596256 : ℝ)*Real.log 3 ≤ 1/10^22 := by
  have hd := delta_bounds
  have he : (1/10^22 : ℝ) ≤
      325919355854421968365-205632218873398596256*delta ∧
      325919355854421968365-205632218873398596256*delta ≤ 13/10^23 := by
    norm_num [deltaLo,deltaHi] at hd
    constructor <;> linarith [hd.1,hd.2]
  have hl : (693/1000 : ℝ) ≤ Real.log 2 := log_two_coarse.le
  have hu : Real.log (2 : ℝ) ≤ 694/1000 := by
    linarith [Num.log_two_hi]
  have hf : (325919355854421968365 : ℝ)*Real.log 2-
      (205632218873398596256 : ℝ)*Real.log 3 =
      (325919355854421968365-205632218873398596256*delta)*Real.log 2 := by
    unfold delta
    field_simp
  rw [hf]
  constructor <;> nlinarith [he.1,he.2]

private theorem ceiling_geom :
    (205632218873398596256 : ℚ) < 48*geom 92 := by
  norm_num [geom,Finset.sum_range_succ]

private theorem geom_mono {a b : ℕ} (h : a ≤ b) : geom a ≤ geom b := by
  unfold geom
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

/-- An explicit scalar counterwitness rules out every larger N for THIS
interface. It is not a Collatz cycle or a counterexample to the conjecture. -/
theorem not_numeric_at_barina {N : ℕ} (hN : 92 ≤ N) :
    ¬ NumericObstruction (2^71-1) N := by
  intro h
  have hg := ceiling_gap
  apply h 205632218873398596256 325919355854421968365 (by norm_num)
  · exact (by norm_num : (1:ℝ)/10^101 ≤ 1/10^23).trans hg.1
  · apply hg.2.trans
    norm_num [globalCap]
    have hn : (92 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · intro H V W hH hHN hV _ hshape
    apply hg.2.trans
    by_cases he : H=N
    · subst H
      have hn : (0 : ℝ) < N := by exact_mod_cast (show 0<N by omega)
      have hs : (V : ℝ)*(geom N : ℝ) ≤ 205632218873398596256 := by
        apply (mul_le_mul_iff_left₀ hn).mp
        norm_num only [Nat.cast_ofNat] at hshape
        convert hshape using 1 <;> ring
      have hc : (205632218873398596256 : ℝ) < 48*(geom 92 : ℝ) := by
        exact_mod_cast ceiling_geom
      have hm : (geom 92 : ℝ) ≤ (geom N : ℝ) := by
        exact_mod_cast geom_mono hN
      have hp : (0 : ℝ) < (geom 92 : ℝ) := by
        exact_mod_cast geom_pos 92 (by norm_num)
      have hv : V ≤ 47 := by
        by_contra! hv
        have hv' : (48 : ℝ) ≤ V := by exact_mod_cast hv
        have hv0 : (0 : ℝ) ≤ V := by positivity
        nlinarith
      have hpow : (2 : ℝ)^V ≤ 2^47 :=
        pow_le_pow_right₀ (by norm_num) hv
      have hpv : (0 : ℝ) < (2 : ℝ)^V-1 := by
        have hh : (2 : ℝ) ≤ 2^V := by
          simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hV
        linarith
      have hb : (1/10^22 : ℝ) ≤ 1/((2 : ℝ)^V-1) := by
        apply (le_div_iff₀ hpv).2
        norm_num at hpow ⊢
        linarith
      have ht : (0 : ℝ) ≤ ((N-1 : ℕ) : ℝ)/(2 : ℝ)^W := by positivity
      simpa [windowCap_real,prefixCap] using
        (show (1/10^22 : ℝ) ≤ (prefixCap (2^71-1) (N-N) : ℝ)+
          1/((2 : ℝ)^V-1)+((N-1 : ℕ) : ℝ)/(2 : ℝ)^W by
            simpa [prefixCap] using (by linarith : (1/10^22 : ℝ) ≤
              1/((2 : ℝ)^V-1)+((N-1 : ℕ) : ℝ)/(2 : ℝ)^W))
    · have hr : 1 ≤ N-H := by omega
      have hp : (1/10^22 : ℚ) ≤ prefixCap (2^71-1) (N-H) := by
        have hm := prefixCap_mono (B:=2^71-1) (by norm_num) hr
        have hh : (1/10^22 : ℚ) ≤ prefixCap (2^71-1) 1 := by norm_num [prefixCap]
        exact hh.trans hm
      have hp' : ((1/10^22 : ℚ) : ℝ) ≤ (prefixCap (2^71-1) (N-H) : ℝ) :=
        Rat.cast_le.mpr hp
      norm_num at hp'
      rw [windowCap_real]
      have ht : (0 : ℝ) ≤ 1/((2 : ℝ)^V-1) := by
        apply one_div_nonneg.mpr
        have hh : (1 : ℝ) ≤ 2^V := one_le_pow₀ (by norm_num)
        linarith
      have hu : (0 : ℝ) ≤ ((H-1 : ℕ) : ℝ)/(2 : ℝ)^W := by positivity
      linarith

theorem numeric_ninety_one_at_barina : NumericObstruction (2^71-1) 91 := by
  intro k s hk hlow hg hw
  have hp : (0 : ℝ) ≤ (s : ℝ)*Real.log 2-k*Real.log 3 :=
    (show (0 : ℝ) ≤ 1/10^101 by positivity).trans hlow
  have k0 : 22803850947114245497 ≤ k := by
    apply rational_lattice_step 7354673373747273033 4640282259296926456 36143248623210700400 22803850947114245497
      (389073069/10000000000000000000000000000 : ℚ) (globalCap (2^71-1) 91)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right; constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp hg
  have cap0 := window_at_lower hw k0 86 79 123
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k1 : 205632218873398596256 ≤ k := by
    apply rational_lattice_step 202780263237295321099 127940101513462006853 325919355854421968365 205632218873398596256
      (23915783/5000000000000000000000000000 : ℚ) (windowCap (2^71-1) 91 86 79 123)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by left; constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap0
  have cap1 := window_at_lower hw k1 91 75 116
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have k2 : 7736332199829210068325 ≤ k := by
    apply rational_lattice_step 325919355854421968365 205632218873398596256 12261796429850908150604 7736332199829210068325
      (1284107/10000000000000000000000000000 : ℚ) (windowCap (2^71-1) 91 91 75 116)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right; constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap,windowCap,prefixCap]) hk hp cap1
  have cap2 := window_at_lower hw k2 91 512 807
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,Finset.sum_range_succ])
  have hb : (windowCap (2^71-1) 91 91 512 807 : ℝ) < 1/10^101 := by
    norm_num [windowCap,prefixCap]
  exact (not_lt_of_ge hlow) (cap2.trans_lt hb)

/-- No count above the existing 92-minimum result can be obtained merely
by finding a stronger bootstrap certificate for NumericObstruction. -/
theorem numeric_index_le_ninety_one {N : ℕ}
    (h : NumericObstruction (2^71-1) N) : N ≤ 91 := by
  by_contra! hn
  exact not_numeric_at_barina (by omega) h

/-- The largest admissible obstruction index is EXACTLY 91. Thus the
present rational window interface proves exactly a 92-minimum bound. -/
theorem numeric_maximum_at_barina :
    NumericObstruction (2^71-1) 91 ∧
      ∀ N, NumericObstruction (2^71-1) N → N ≤ 91 :=
  ⟨numeric_ninety_one_at_barina,fun _ h => numeric_index_le_ninety_one h⟩

/-- An actual nontrivial integral cycle word has at least 92 heavy
destinations, conditional only on finite convergence strictly below 2^71.
This recovers the existing bound; it is not a new literature record. -/
theorem ninety_two_at_barina
    (verified : ∀ n : ℕ,0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    92 ≤ w.countP (fun a => decide (2≤a)) := by
  have hv : CycleHeightGap.LowConverges (2^71-1) := by
    intro n hn hb
    exact verified n hn (by omega)
  exact heavy_ge_of_numeric (by norm_num) (by norm_num)
    numeric_ninety_one_at_barina hv w ha hd hi hne

/-- The bound counts distinct actual minima on every given nontrivial
ordinary periodic orbit; primitive input is not required. -/
theorem ninety_two_distinct_minima_at_barina {n p : ℕ}
    (verified : ∀ t : ℕ,0<t → t<2^71 → ReachesOne t)
    (hn : 0<n) (hp : 0<p) (hper : collatzStep^[p] n=n)
    (hbad : ¬(n=1 ∨ n=2 ∨ n=4)) :
    ∃ f : Fin 92 → ℕ,Function.Injective f ∧
      ∀ i,HeavyActualMinima.MinimumVisited n (f i) :=
  HeavyActualMinima.distinct_minima_on_given_periodic_orbit hn hp hper hbad
    (ninety_two_at_barina verified)

end CollatzConjecture.HercherFloor
