import Collatz.Community.Ledger.Minima181NumericalAssembly

/-! Two-threshold reciprocal mass removes the remaining incoming-rise
assumption from the fixed 181 arithmetic. The unchanged frozen C arrays
and their actual suffix interpretations are imported from C9's accepted
work. Actual profile validity and F71 remain separate explicit premises.

Credits: C9's incoming-free floor reductions and numerical assembly;
C7 and the original actual marked-budget/chronology authors; the original
181 profile/certificate and lattice authors; Mathlib. The nested-mass
identity is elementary. This new population fork removes CriticalIncoming
without invoking or claiming a Bugeaud--Laurent bound. GPT-6.1-Sol. -/
namespace CollatzConjecture.Minima181TwoThreshold
open Finset HeavyCyclic HercherFloor HercherThreeRise
open Minima181Lattice Minima181Costs Minima181Numerical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section

/-- Exact three-region accounting for two nested populations. -/
theorem nested_mass_bound {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (P Q : ι → Prop) [DecidablePred P] [DecidablePred Q] (u v t : ℝ)
    (hPQ : ∀ i, P i → Q i)
    (hf : ∀ i, f i ≤ if P i then u else if Q i then v else t) :
    (∑ i, f i) ≤ (Fintype.card ι : ℝ)*t +
      ((univ.filter P).card : ℝ)*(u-v) + ((univ.filter Q).card : ℝ)*(v-t) := by
  classical
  have hP : (∑ i : ι, if P i then u-v else 0) =
      ((univ.filter P).card : ℝ)*(u-v) := by simp [sum_ite];ring
  have hQ : (∑ i : ι, if Q i then v-t else 0) =
      ((univ.filter Q).card : ℝ)*(v-t) := by simp [sum_ite];ring
  calc
    (∑ i, f i) ≤ ∑ i, (t + (if P i then u-v else 0) +
        (if Q i then v-t else 0)) := by
      apply sum_le_sum
      intro i _
      have hi := hf i
      by_cases hp : P i
      · have hq := hPQ i hp
        simp only [ite_eq_left hp, ite_eq_left hq] at hi ⊢
        linarith only [hi]
      · by_cases hq : Q i
        · simp only [ite_eq_right hp, ite_eq_left hq] at hi ⊢
          linarith only [hi]
        · simp only [ite_eq_right hp, ite_eq_right hq] at hi ⊢
          linarith only [hi]
    _ = _ := by
      simp only [sum_add_distrib, hP, hQ, sum_const, card_univ, nsmul_eq_mul]

namespace Numbers
theorem free76_below_b1 : Minima181Arithmetic.freeCap .r76 < threshold .b1 := by
  decide +kernel
theorem marked87_below_b2 : markedCap .r87 7 < threshold .b2 := by decide +kernel
theorem marked77_value : markedCap .r77 3 = 143323576440799868266 := by decide +kernel
theorem marked77_below_b2 : markedCap .r77 3 < threshold .b2 := by decide +kernel
theorem fork_gap : (6231/2048 : ℚ) < (2:ℚ)^75*gap .b1 := by decide +kernel
end Numbers

variable (w : List ℕ) [NeZero (heavy w).card]
variable (ha : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

/-- Simultaneous reciprocal accounting below 2^77 and 2^87. -/
theorem actual_nested_mass (s : Fin (heavy w).card)
    (hs : ∀ i, endpoint w s ≤ endpoint w i) (hfloor : 2^75 ≤ endpoint w s) :
    (2:ℝ)^75*defect w ≤ ((heavy w).card:ℝ)/4096 +
      (3/4:ℝ)*((Minima181.smallMarks w 77).card:ℝ) +
      (1023/4096:ℝ)*((Minima181.smallMarks w 87).card:ℝ) := by
  classical
  have hf (i : Fin (heavy w).card) : actualCost w i ≤
      if endpoint w i < 2^77 then 1/(2:ℝ)^75
      else if endpoint w i < 2^87 then 1/(2:ℝ)^77 else 1/(2:ℝ)^87 := by
    have hcost := actual_cost_le_inverse w hd i
    by_cases h77 : endpoint w i < 2^77
    · rw [ite_eq_left h77]
      have hlow : (2:ℝ)^75 ≤ (endpoint w i:ℝ) := by
        exact_mod_cast hfloor.trans (hs i)
      exact hcost.trans (one_div_le_one_div_of_le (by norm_num) hlow)
    · rw [ite_eq_right h77]
      by_cases h87 : endpoint w i < 2^87
      · rw [ite_eq_left h87]
        have hlow : (2:ℝ)^77 ≤ (endpoint w i:ℝ) := by
          exact_mod_cast (show 2^77 ≤ endpoint w i by omega)
        exact hcost.trans (one_div_le_one_div_of_le (by norm_num) hlow)
      · rw [ite_eq_right h87]
        have hlow : (2:ℝ)^87 ≤ (endpoint w i:ℝ) := by
          exact_mod_cast (show 2^87 ≤ endpoint w i by omega)
        exact hcost.trans (one_div_le_one_div_of_le (by norm_num) hlow)
  have hPQ (i : Fin (heavy w).card) (h : endpoint w i < 2^77) :
      endpoint w i < 2^87 := h.trans_le (by decide)
  have hsum := nested_mass_bound (actualCost w)
    (fun i => endpoint w i < 2^77) (fun i => endpoint w i < 2^87)
    (1/(2:ℝ)^75) (1/(2:ℝ)^77) (1/(2:ℝ)^87) hPQ hf
  have hdef : defect w = ∑ i, actualCost w i := defect_eq_sum_cost w ha hd hi
  rw [←hdef] at hsum
  simp only [Fintype.card_fin] at hsum
  change defect w ≤ ((heavy w).card:ℝ)*(1/(2:ℝ)^87) +
    ((Minima181.smallMarks w 77).card:ℝ)*(1/(2:ℝ)^75-1/(2:ℝ)^77) +
    ((Minima181.smallMarks w 87).card:ℝ)*(1/(2:ℝ)^77-1/(2:ℝ)^87) at hsum
  norm_num at hsum ⊢
  linarith only [hsum]

/-- The decisive alternative needs no incoming estimate, profile, or F71. -/
theorem population_fork (hm : (heavy w).card ≤ 180)
    (s : Fin (heavy w).card) (hs : ∀ i, endpoint w s ≤ endpoint w i)
    (hfloor : 2^75 ≤ endpoint w s) (hK : w.length < threshold .b1) :
    7 ≤ (Minima181.smallMarks w 87).card ∨
      3 ≤ (Minima181.smallMarks w 77).card := by
  classical
  by_cases h87 : 7 ≤ (Minima181.smallMarks w 87).card
  · exact Or.inl h87
  right
  by_contra h77
  have hmR : ((heavy w).card:ℝ) ≤ 180 := by exact_mod_cast hm
  have h87R : ((Minima181.smallMarks w 87).card:ℝ) ≤ 6 := by
    exact_mod_cast (show (Minima181.smallMarks w 87).card ≤ 6 by omega)
  have h77R : ((Minima181.smallMarks w 77).card:ℝ) ≤ 2 := by
    exact_mod_cast (show (Minima181.smallMarks w 77).card ≤ 2 by omega)
  have hmass := actual_nested_mass w ha hd hi s hs hfloor
  have hupper : (2:ℝ)^75*defect w ≤ (6231/2048:ℝ) := by
    linarith only [hmass,hmR,h87R,h77R]
  have hg := actual_gap w ha hd hi .b1 hK
  have hscale := mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 2^75 by positivity)
  have hstrict : (6231/2048:ℝ) < (2:ℝ)^75*(gap .b1:ℝ) := by
    have hh := (Rat.cast_lt (K:=ℝ)).mpr Numbers.fork_gap
    norm_num only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_ofNat,Rat.cast_one] at hh
    simpa only [show (2:ℝ)^75=37778931862957161709568 by norm_num] using hh
  linarith only [hupper,hscale,hstrict]

/-- Reuse the actual marked budget with a directly proved population. -/
theorem period_of_population (hm : (heavy w).card ≤ 180) (hprofiles : ProfileInputs w)
    (p : Profile) (q : ℕ) (hq : 0<q) (hmarks : q ≤ (Minima181.smallMarks w (root p)).card) :
    w.length ≤ markedCap p q := by
  have hh := Minima181.marked_budget w 180 hm ha hd hi (root p) (cost p)
    (finiteCost p) (hprofiles p) q hq hmarks
  have hc := ceil_le_ceilValue p (180-q)
  unfold markedCap
  omega

/-- This replaces the only incoming-dependent floor cell using the same profiles. -/
theorem cell75_without_incoming (hm : (heavy w).card ≤ 180) (hprofiles : ProfileInputs w)
    (s : Fin (heavy w).card) (hs : ∀ i, endpoint w s ≤ endpoint w i)
    (hfloor : 2^75 ≤ endpoint w s) (hclock : actualClock w s ≤ 76) : False := by
  have k0 := Minima181Arithmetic.free_period w ha hd hi hm hprofiles s .r76 hclock
  have hk1 := k0.trans_lt Numbers.free76_below_b1
  have hk2 : w.length < threshold .b2 := by
    rcases population_fork w ha hd hi hm s hs hfloor hk1 with h87 | h77
    · exact (period_of_population w ha hd hi hm hprofiles .r87 7 (by decide) h87).trans_lt
        Numbers.marked87_below_b2
    · exact (period_of_population w ha hd hi hm hprofiles .r77 3 (by decide) h77).trans_lt
        Numbers.marked77_below_b2
  have k1 := Minima181Numerical.marked_budget w ha hd hi hm hprofiles s hs 75 hfloor
    .r82 (by decide) 129 (by decide) .b2 hk2 Minima181Arithmetic.Budget.force75_0
  have k2 := k1.trans_eq Minima181Arithmetic.Budget.marked75_0
  exact Minima181Numerical.floor_contradiction w ha hd hi .b7
    (k2.trans_lt Minima181Arithmetic.Budget.small75_1) hm s hs 75 hfloor
    Minima181Arithmetic.Budget.close75

/-- All ten floors close without an incoming estimate or a convergence premise.
The floor decomposition and nine original cell proofs are C9's. -/
theorem large_minimum_impossible (hm : (heavy w).card ≤ 180) (hprofiles : ProfileInputs w)
    (s : Fin (heavy w).card) (hs : ∀ i, endpoint w s ≤ endpoint w i)
    (hfloor : 2^71 ≤ endpoint w s) (h345 : actualClock w s ≤ 345) : False := by
  have h81 := Minima181Arithmetic.root_le81 w ha hd hi hm hprofiles s hs h345
  have hn81 := Minima181Arithmetic.endpoint_lt_of_clock w s 81 h81
  have clock (B : ℕ) (h : endpoint w s < 2^B) : actualClock w s ≤ (B:ℝ) :=
    clock_le_nat w s (by omega)
  by_cases h72 : endpoint w s < 2^72
  · exact Minima181Arithmetic.cell71 w ha hd hi hm hprofiles s hs hfloor (clock 72 h72)
  by_cases h73 : endpoint w s < 2^73
  · exact Minima181Arithmetic.cell72 w ha hd hi hm hprofiles s hs (by omega) (clock 73 h73)
  by_cases h74 : endpoint w s < 2^74
  · exact Minima181Arithmetic.cell73 w ha hd hi hm hprofiles s hs (by omega) (clock 74 h74)
  by_cases h75 : endpoint w s < 2^75
  · exact Minima181Arithmetic.cell74 w ha hd hi hm hprofiles s hs (by omega) (clock 75 h75)
  by_cases h76 : endpoint w s < 2^76
  · exact cell75_without_incoming w ha hd hi hm hprofiles s hs (by omega) (clock 76 h76)
  by_cases h77 : endpoint w s < 2^77
  · exact Minima181Arithmetic.cell76 w ha hd hi hm hprofiles s hs (by omega) (clock 77 h77)
  by_cases h78 : endpoint w s < 2^78
  · exact Minima181Arithmetic.cell77 w ha hd hi hm hprofiles s hs (by omega) (clock 78 h78)
  by_cases h79 : endpoint w s < 2^79
  · exact Minima181Arithmetic.cell78 w ha hd hi hm hprofiles s hs (by omega) (clock 79 h79)
  by_cases h80 : endpoint w s < 2^80
  · exact Minima181Arithmetic.cell79 w ha hd hi hm hprofiles s hs (by omega) (clock 80 h80)
  exact Minima181Arithmetic.cell80 w ha hd hi hm hprofiles s hs (by omega) h81

/-- This isolates the finite verification boundary without assuming F71. -/
theorem least_endpoint_below71 (hm : (heavy w).card ≤ 180) (hprofiles : ProfileInputs w)
    (s : Fin (heavy w).card) (hs : ∀ i, endpoint w s ≤ endpoint w i)
    (h345 : actualClock w s ≤ 345) : endpoint w s < 2^71 := by
  by_contra h
  exact large_minimum_impossible w ha hd hi hm hprofiles s hs (by omega) h345

end

/-- The 181 conclusion now needs actual profile costs and F71, with NO incoming-rise input.
Neither remaining premise is asserted or hidden in this theorem. -/
theorem at_least_181_of_profiles
    (verified : ∀ n:ℕ, 0<n → n<2^71 → ReachesOne n)
    (w : List ℕ) (ha : ∀ a∈w, 0<a) (hd : 0<cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hinputs : ∀ inst : NeZero (heavy w).card, (heavy w).card≤180 → @ProfileInputs w inst) :
    181 ≤ w.countP (fun a => decide (2≤a)) := by
  have h12 := HeavyExponentDefect.twelve_le_heavy w ha hd hi hne
  have hpos : 0<(heavy w).card := by rw [card_heavy];omega
  let inst : NeZero (heavy w).card := ⟨Nat.ne_of_gt hpos⟩
  by_contra hbad
  have hm : (heavy w).card≤180 := by rw [card_heavy];omega
  obtain ⟨_,s,hs,h345⟩ := Minima181.initial_resources_181 w ha hd hi hne hm
  have hp := hinputs inst hm
  have hsmall := least_endpoint_below71 w ha hd hi hm hp s hs h345
  exact endpoint_not_reachesOne w ha hd hi hne s
    (verified (endpoint w s) (BinaryAlphabet.phaseHeight_pos w hd _) hsmall)

#print axioms nested_mass_bound
#print axioms actual_nested_mass
#print axioms population_fork
#print axioms period_of_population
#print axioms cell75_without_incoming
#print axioms large_minimum_impossible
#print axioms least_endpoint_below71
#print axioms at_least_181_of_profiles
end CollatzConjecture.Minima181TwoThreshold
