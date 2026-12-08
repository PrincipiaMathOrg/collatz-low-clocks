import Collatz.Community.Ledger.TwoSeparatedAllClocks

/-! Second-depth increment on the same two-separated-halving task.
Imports the shared accepted owner; no old declarations are redeclared.
The statement is sharp at n1275,b1007. GPT-6.1-Sol. -/


/-! Complete new component TwoSeparatedTwoActualBase.lean; raw SHA256 86ea1a0de4677fb460404d5d863d1845a5bc5473433f51c409103883790c178b. -/

/-! Supporting lemmas for testing a second additional odd departure.
The frozen submitted bundle is unchanged. GPT-6.1-Sol. -/
namespace CollatzConjecture.TwoSeparatedTwoActualBase
open Function TwoSeparatedWordCut TwoSeparatedActualWords
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_odd_even_le (b : ℕ) (ho : ¬Even b)
    (he : Even (shortcutStep b)) : shortcutStep (shortcutStep b) ≤ b := by
  have hb : 1 ≤ b := by
    by_contra! h
    have hz : b=0 := by omega
    subst b
    simp at ho
  calc
    shortcutStep (shortcutStep b) = shortcutStep b / 2 := by
      exact ite_eq_left he
    _ = ((3*b+1)/2)/2 := by rw [shortcutStep,ite_eq_right ho]
    _ ≤ b := by omega

theorem gain_strict_of_two_deficit (w : List Bool) (k i j : ℕ) (b n u : ℚ)
    (hn : 0 ≤ n) (hgap : b+1 ≤ n) (hu : -(5/9:ℚ) ≤ u)
    (hphysical : run w b=run (reference k i j) n)
    (hvirtual : run w u=run (reference k i j) 0) :
    (3:ℚ)^(k+i+j)/2^(k+i+j+2) < TwoSeparatedLongGain.gain w := by
  have hw := TwoSeparatedLongGain.word_difference_gain w b u
  have hr := TwoSeparatedLongGain.word_difference_gain (reference k i j) n 0
  rw [hphysical,hvirtual] at hw
  rw [TwoSeparatedLongGain.gain_reference,sub_zero] at hr
  have he : TwoSeparatedLongGain.gain w*(b-u)=
      ((3:ℚ)^(k+i+j)/2^(k+i+j+2))*n := hw.symm.trans hr
  have hdiff : b-u < n := by linarith
  have hg := TwoSeparatedLongGain.gain_positive w
  by_contra! hle
  have hmul := mul_le_mul_of_nonneg_right hle hn
  have hstrict := mul_lt_mul_of_pos_left hdiff hg
  nlinarith

#print axioms actual_odd_even_le
#print axioms gain_strict_of_two_deficit
end
end CollatzConjecture.TwoSeparatedTwoActualBase


/-! Complete new component TwoSeparatedTwoDeficit.lean; raw SHA256 1cf8aabe91d47cce2e41cea7de87bfc6ab040e3cbe31a13cd9624d72045eaf0d. -/

/-! Optional second-deficit strengthening within the same two-halving task.
All earlier checked source files are unchanged. No native verdict or global
Collatz conclusion is claimed. Original obstruction/cut credit is preserved.
GPT-6.1-Sol. -/
namespace CollatzConjecture.TwoSeparatedTwoDeficit
open Finset TwoSeparatedIntegerCut TwoSeparatedWordCut TwoSeparatedEqualClock
open TwoSeparatedLongGain TwoSeparatedOneDeficit
noncomputable section
set_option maxHeartbeats 3000000

theorem integral_small_decay (w : List Bool) :
    (IntegralRun w 1 → gain w≤2*(3/4:ℚ)^(odds w)) ∧
    (IntegralRun w 2 → gain w≤(3/4:ℚ)^(odds w)) := by
  induction w with
  | nil => norm_num [gain,odds]
  | cons b w ih =>
    cases b with
    | false =>
      constructor
      · intro h
        have hz := h 1 (by simp)
        have hz' : ∃z:ℤ,(1/2:ℚ)=(z:ℚ) := by simpa [run] using hz
        exact (half_not_integer hz').elim
      · intro h
        have ht : IntegralRun w 1 := by simpa using integralRun_tail false w 2 h
        have hb := ih.1 ht
        rw [gain_false,odds]
        linarith
    | true =>
      constructor
      · intro h
        have ht := integralRun_tail true w 1 h
        norm_num at ht
        have hb := ih.2 ht
        rw [gain_true,odds,pow_succ]
        nlinarith
      · intro h
        have hz := h 1 (by simp)
        have hz' : ∃z:ℤ,(7/2:ℚ)=(z:ℚ) := by norm_num [run] at hz;exact hz
        exact (odd_half_not_integer 7 (by decide) hz').elim

theorem integral_one_many (w : List Bool) (h : IntegralRun w 1) (ho : 2≤odds w) :
    gain w≤9/8 := by
  have hb := (integral_small_decay w).1 h
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤3/4)
    (by norm_num : (3/4:ℚ)≤1) ho
  norm_num at hp
  linarith

theorem integral_two_many (w : List Bool) (h : IntegralRun w 2) (ho : 2≤odds w) :
    gain w≤9/16 := by
  have hb := (integral_small_decay w).2 h
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤3/4)
    (by norm_num : (3/4:ℚ)≤1) ho
  norm_num at hp
  linarith

theorem integral_four_gain (w : List Bool) (h : IntegralRun w 4) : gain w≤1 := by
  cases w with
  | nil => norm_num [gain,odds]
  | cons b w =>
    cases b with
    | false =>
      have ht := integralRun_tail false w 4 h
      norm_num at ht
      have hb := ((integral_small_prefix w).2 ht).2
      rw [gain_false]
      linarith
    | true =>
      have hz := h 1 (by simp)
      have hz' : ∃z:ℤ,(13/2:ℚ)=(z:ℚ) := by norm_num [run] at hz;exact hz
      exact (odd_half_not_integer 13 (by decide) hz').elim

theorem integral_three_many (w : List Bool) (h : IntegralRun w 3) (ho : 2≤odds w) :
    w=[true,true] ∨ gain w≤9/8 := by
  cases w with
  | nil => simp [odds] at ho
  | cons b w =>
    cases b with
    | false =>
      have hz := h 1 (by simp)
      have hz' : ∃z:ℤ,(3/2:ℚ)=(z:ℚ) := by norm_num [run] at hz;exact hz
      exact (odd_half_not_integer 3 (by decide) hz').elim
    | true =>
      have ht := integralRun_tail true w 3 h
      norm_num at ht
      cases w with
      | nil => simp [odds] at ho
      | cons b w =>
        cases b with
        | false =>
          have hz := ht 1 (by simp)
          have hz' : ∃z:ℤ,(5/2:ℚ)=(z:ℚ) := by norm_num [run] at hz;exact hz
          exact (odd_half_not_integer 5 (by decide) hz').elim
        | true =>
          have ht' := integralRun_tail true w 5 ht
          norm_num at ht'
          cases w with
          | nil => exact Or.inl rfl
          | cons b w =>
            cases b with
            | true =>
              have hz := ht' 1 (by simp)
              have hz' : ∃z:ℤ,(25/2:ℚ)=(z:ℚ) := by norm_num [run] at hz;exact hz
              exact (odd_half_not_integer 25 (by decide) hz').elim
            | false =>
              have ht4 := integralRun_tail false w 8 ht'
              norm_num at ht4
              have hb := integral_four_gain w ht4
              right
              rw [gain_true,gain_true,gain_false]
              linarith

theorem run_positive (w : List Bool) (x : ℚ) (hx : 0<x) : 0<run w x := by
  induction w generalizing x with
  | nil => exact hx
  | cons b w ih => cases b <;> simp only [run] <;> apply ih <;> positivity

theorem reference_suffix_four_evens (tail : List Bool) (k i j : ℕ)
    (hk : 2≤k) (hi : 1 ≤ i) (hki : 4≤k+i)
    (hlen : tail.length=k+i+j+2) (z : ℤ) (hz : 5≤z)
    (hmeet : run tail (z:ℚ)=run (reference k i j) 0) : 4≤evens tail := by
  have hq := reference_suffix_three_evens tail k i j hk hi hki hlen z (by omega) hmeet
  have hP := profile_lt_two k i hk hki
  by_contra! hn
  have heq : evens tail=3 := by omega
  have he := nine_cleared_word_identity tail (k+i+j) (profile k i) (z:ℚ) hlen
    (by rw [hmeet,reference_value])
  rw [heq] at he
  norm_num at he
  have hs := weighted_nonnegative tail
  have hzq : (5:ℚ)≤(z:ℚ) := by exact_mod_cast hz
  rw [heq] at hs
  nlinarith

theorem two_deficit_long_tail (pre tail : List Bool) (k i j : ℕ)
    (hk : 2≤k) (hi : 1 ≤ i) (hki : 4≤k+i)
    (hlen : tail.length=k+i+j+2) (v : ℤ) (hv : 0≤v)
    (hint : IntegralRun pre (v:ℚ))
    (hmeet : run (true::true::(pre++tail)) ((4*(v:ℚ)-5)/9)=run (reference k i j) 0)
    (hgain : (3:ℚ)^(k+i+j)/2^(k+i+j+2)<gain (true::true::(pre++tail))) :
    odds (true::true::(pre++tail))≤k+i+j+2 := by
  have hsmall := source_lt_one (true::true::(pre++tail)) k i j hk hki ((4*(v:ℚ)-5)/9) hmeet hgain
  have hvq : (v:ℚ)<4 := by linarith
  have hvi : v<4 := by exact_mod_cast hvq
  have htail : run tail (run pre (v:ℚ))=run (reference k i j) 0 := by
    simpa only [run,show (3*((3*((4*(v:ℚ)-5)/9)+1)/2)+1)/2=(v:ℚ) by ring,run_append] using hmeet
  by_cases hv0 : v=0
  · subst v
    simp only [Int.cast_zero] at hint htail
    obtain ⟨hp0,hpo⟩ := integral_zero_prefix pre hint
    rw [hp0] at htail
    have hq := at_least_two_evens tail k i j hk hi hlen (0:ℤ) (by simpa using htail)
    have hc := counts tail
    rw [odds,odds,odds_append,hpo]
    omega
  have hv1 : (1:ℤ)≤v := by omega
  obtain ⟨z,hz⟩ := hint pre.length (by omega)
  have hzrun : run pre (v:ℚ)=(z:ℚ) := by simpa using hz
  have hzpos : (0:ℚ)<(z:ℚ) := by
    rw [←hzrun]
    apply run_positive
    exact_mod_cast (show (0:ℤ)<v by omega)
  have hzZ : (0:ℤ)<z := by exact_mod_cast hzpos
  have hzI : (1:ℤ)≤z := by omega
  have hzm : run tail (z:ℚ)=run (reference k i j) 0 := by rwa [hzrun] at htail
  have hq := reference_suffix_three_evens tail k i j hk hi hki hlen z hzI hzm
  by_contra! hodd
  have hc := counts tail
  have hopre : 2≤odds pre := by
    rw [odds,odds,odds_append] at hodd
    omega
  have hgtail := suffix_gain_le_third tail (k+i+j) (by omega) hlen hq
  have hgp := gain_positive pre
  have hgt := gain_positive tail
  have hg : (0:ℚ)<(3:ℚ)^(k+i+j)/2^(k+i+j+2) := by positivity
  have hsmallgain (hpre : gain pre≤9/8) : False := by
    rw [gain_true,gain_true,gain_append] at hgain
    have hprod := mul_le_mul hpre hgtail hgt.le (by norm_num : (0:ℚ)≤9/8)
    nlinarith
  have hcases : v=1 ∨ v=2 ∨ v=3 := by omega
  rcases hcases with hvv|hvv|hvv
  · subst v
    simp only [Int.cast_one] at hint
    exact hsmallgain (integral_one_many pre hint hopre)
  · subst v
    norm_num only [Int.cast_ofNat] at hint
    have hb := integral_two_many pre hint hopre
    apply hsmallgain
    linarith
  · subst v
    norm_num only [Int.cast_ofNat] at hint
    rcases integral_three_many pre hint hopre with hpre|hpre
    · have hzend : (z:ℚ)=8 := by rw [←hzrun,hpre];norm_num [run]
      have hz8 : z=8 := by exact_mod_cast hzend
      have hq4 := reference_suffix_four_evens tail k i j hk hi hki hlen z (by omega) hzm
      have hpo : odds pre=2 := by rw [hpre];norm_num [odds]
      rw [odds,odds,odds_append,hpo] at hodd
      omega
    · exact hsmallgain hpre

#print axioms integral_small_decay
#print axioms integral_three_many
#print axioms reference_suffix_four_evens
#print axioms two_deficit_long_tail
end
end CollatzConjecture.TwoSeparatedTwoDeficit


/-! Complete new component TwoSeparatedDivisibleThreeTwo.lean; raw SHA256 10fcc1348049f4ec43e27ffeb9cce2f07ada18640bcd7a2820f0230958aeacf4. -/

/-! A proposed second additional odd departure, within the original
two-separated-halving task. No submitted source is modified.
GPT-6.1-Sol. -/
namespace CollatzConjecture.TwoSeparatedDivisibleThreeTwo
open Function TwoSeparatedWordCut TwoSeparatedActualWords
open TwoSeparatedDivisibleThree TwoSeparatedTwoActualBase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem strengthened_twice_odd_obstruction (k i j s n : ℕ)
    (hk : 2 ≤ k) (hi : 1 ≤ i) (hki : 4 ≤ k+i) (hs : 1 ≤ s)
    (hdiv : (3:ℕ)^s ∣ n)
    (hword : trace (k+i+j+2) n=reference k i j)
    (h b : ℕ) (hbn : b < n)
    (hmeet : shortcutStep^[h] b=shortcutStep^[k+i+j+2] n) :
    k+i+j+s+2 < shortcutOddCount h b := by
  induction h generalizing b with
  | zero =>
    have hb := strengthened_odd_obstruction k i j s n hk hi hki hs
      hdiv hword 0 b hbn hmeet
    simp only [shortcutOddCount] at hb
    omega
  | succ h ih =>
    have htailmeet : shortcutStep^[h] (shortcutStep b)=shortcutStep^[k+i+j+2] n := by
      simpa only [iterate_succ_apply] using hmeet
    by_cases he : Even b
    · have hbn' : shortcutStep b < n := by
        simp only [shortcutStep,ite_eq_left he]
        exact lt_of_le_of_lt (Nat.div_le_self b 2) hbn
      have hb := ih (shortcutStep b) hbn' htailmeet
      simpa only [shortcutOddCount,ite_eq_left he,Nat.add_zero] using hb
    · have hbase := strengthened_odd_obstruction k i j s n hk hi hki hs
        hdiv hword (h+1) b hbn hmeet
      by_contra! hbound
      have hceq : shortcutOddCount (h+1) b=k+i+j+s+2 := by omega
      cases h with
      | zero =>
        simp only [shortcutOddCount,ite_eq_right he] at hceq
        omega
      | succ r =>
        have hm2 : shortcutStep^[r] (shortcutStep (shortcutStep b))=
            shortcutStep^[k+i+j+2] n := by
          simpa only [iterate_succ_apply] using hmeet
        by_cases he1 : Even (shortcutStep b)
        · have hbn2 : shortcutStep (shortcutStep b) < n :=
            lt_of_le_of_lt (actual_odd_even_le b he he1) hbn
          have hb := strengthened_odd_obstruction k i j s n hk hi hki hs
            hdiv hword r (shortcutStep (shortcutStep b)) hbn2 hm2
          simp only [shortcutOddCount,ite_eq_right he,ite_eq_left he1] at hceq
          omega
        · have htc : shortcutOddCount r (shortcutStep (shortcutStep b))=k+i+j+s := by
            simp only [shortcutOddCount,ite_eq_right he,ite_eq_right he1] at hceq
            omega
          let w := trace r (shortcutStep (shortcutStep b))
          have ho : odds w=k+i+j+s := by simp only [w,odds_trace,htc]
          have hphys : run w (shortcutStep (shortcutStep b):ℚ)=
              run (reference k i j) (n:ℚ) :=
            trace_meeting k i j n (shortcutStep (shortcutStep b)) r hword hm2
          have hint : TwoSeparatedVirtual.IntegralRun w
              (shortcutStep (shortcutStep b):ℚ) := by
            intro t ht
            exact trace_prefix_integral r (shortcutStep (shortcutStep b)) t ht
          by_cases hshort : w.length < k+i+j+2
          · obtain ⟨v,_hv,hvnorm,hvmeet⟩ := TwoSeparatedShortVirtual.short_virtual_source
              w k i j s n (shortcutStep (shortcutStep b)) hk hi hshort hdiv (by omega) hphys
            have hg := TwoSeparatedShortClocks.short_clock_gain_le w k i j v
              hk hi hki hvnorm hshort hvmeet
            exact short_high_odd_impossible w (k+i+j) hshort (by omega) hg
          · have hlong : k+i+j+2 ≤ w.length := by omega
            obtain ⟨v,hv,hvmeet,hvint,_⟩ := TwoSeparatedVirtual.long_virtual_source
              w k i j s n (shortcutStep (shortcutStep b)) hk hi hlong hdiv (by omega) hint hphys
            let u : ℚ := (4*(v:ℚ)-5)/9
            have hu2 : (3*((3*u+1)/2)+1)/2=(v:ℚ) := by dsimp [u];ring
            have hvirt : run (true::true::w) u=run (reference k i j) 0 := by
              change run w ((3*((3*u+1)/2)+1)/2)=_
              rw [hu2]
              exact hvmeet
            have htrace : trace (r+1+1) b=true::true::w := by
              simp only [trace,ite_eq_right he,ite_eq_right he1,w]
            have hwphys : run (true::true::w) (b:ℚ)=run (reference k i j) (n:ℚ) := by
              rw [←htrace]
              exact trace_meeting k i j n b (r+1+1) hword hmeet
            have hu : -(5/9:ℚ) ≤ u := by
              have hvq : (0:ℚ) ≤ (v:ℚ) := by exact_mod_cast hv
              dsimp [u]
              linarith
            have hgain := gain_strict_of_two_deficit (true::true::w) k i j (b:ℚ) (n:ℚ) u
              (by positivity) (by exact_mod_cast Nat.succ_le_of_lt hbn) hu hwphys hvirt
            let q := w.length-(k+i+j+2)
            have hlen : (w.drop q).length=k+i+j+2 := by
              rw [List.length_drop]
              dsimp [q]
              omega
            have hip : TwoSeparatedLongGain.IntegralRun (w.take q) (v:ℚ) := hvint
            have hvm : run (true::true::(w.take q++w.drop q)) ((4*(v:ℚ)-5)/9)=
                run (reference k i j) 0 := by
              simpa only [List.take_append_drop] using hvirt
            have hgg : (3:ℚ)^(k+i+j)/2^(k+i+j+2) <
                TwoSeparatedLongGain.gain (true::true::(w.take q++w.drop q)) := by
              simpa only [List.take_append_drop] using hgain
            have hz := TwoSeparatedTwoDeficit.two_deficit_long_tail (w.take q) (w.drop q)
              k i j hk hi hki hlen v hv hip hvm hgg
            simp only [List.take_append_drop,odds] at hz
            omega

/-- The new uniform bound is sharp already at positive three-depth one.
This actual visitor has exactly p+s+3=8 odd departures. -/
theorem sharpness_1275_1007 :
    trace 6 1275=reference 2 2 0 ∧ (3:ℕ)∣1275 ∧ ¬(9:ℕ)∣1275 ∧
    1007<1275 ∧ shortcutStep^[12] 1007=shortcutStep^[6] 1275 ∧
    shortcutStep^[6] 1275=1615 ∧ shortcutOddCount 12 1007=8 := by
  decide +kernel

#print axioms strengthened_twice_odd_obstruction
#print axioms sharpness_1275_1007
end
end CollatzConjecture.TwoSeparatedDivisibleThreeTwo
