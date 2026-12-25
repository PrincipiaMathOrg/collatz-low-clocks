import Collatz.Community.Ledger.GuardedB15ShieldAnchors
import Collatz.Community.Ledger.Row314InteriorBooks00
import Collatz.Community.Ledger.Row314InteriorBooks01

/-! Exact Gate16 h=0 replay on t = 591 + 1024 u.
The gap is for the explicit frozen port sets below. Identifying those sets with
the complete components is external. No Shield or pricing claim is assumed here. -/
namespace CollatzConjecture.Gate16StartHitReplay
open Row314JointInterior
open GuardedB15ShieldAnchors (iter_of_runWord)
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def gap : ℚ := 119470 / 16677181699666569

def nearest (g m s : ℕ) : ℕ :=
  g + m * ((s*582117136 + m*3^18/2 - g*3^18) / (m*3^18))

theorem frozen_gap :
    (119131855450183:ℚ)/205891132094649 -
      9649680291345353/16677181699666569 = gap ∧
    7163680/10^18 < gap ∧ gap < 7163681/10^18 := by
  norm_num [gap]

/-- The two components interleave: the buyer itself lies above the entire goal set. -/
theorem frozen_separation (x y : ℚ)
    (hx : x ∈ [9649680291321772/16677181699666569,
      9649680291321776/16677181699666569, 9649680291322469/16677181699666569,
      119131855448428/205891132094649, 39710618482810/68630377364883,
      9649680291345353/16677181699666569, 54472727690/94143178827])
    (hy : y ∈ [119131855450183/205891132094649,
      781624103609780720/1350851717672992089, 4412290942606/7625597484987]) :
    gap ≤ |y-x| := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;> rw [abs_eq_max_neg, le_max_iff] <;> norm_num [gap]

#print axioms frozen_separation

theorem buyer (u : ℕ) :
    shortcutStep^[34] (65219903909650 + 112717121716224*u) = 54472727690 + 94143178827*u := by
  exact iter_of_runWord [false, true, false, true, true, true, false, true, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, true, false, false, true, true, true]
    (a := 65219903909650) (b := 112717121716224) (a' := 54472727690) (b' := 94143178827) (by decide +kernel) u

theorem hit41472_30052_gate :
    (b41472_30052[0]).gate.form.constant = 66665465650 ∧
    (b41472_30052[0]).gate.form.slope = 38654705664 ∧
    5066549580791808 = 2^49 * 3^2 ∧ 5066549580791808 % 38654705664 = 0 ∧
    nearest 66665465650 38654705664 5066549580791808 = 7612724398933810 := by decide +kernel

theorem hit41472_30052_left (u : ℕ) :
    shortcutStep^[49] (7612724398933810 + 5066549580791808*u) = 15717163088 + 10460353203*u := by
  exact iter_of_runWord [false, true, false, true, true, false, false, true, false, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, true, false, false, true, false, false, true, false, false, true, false, true, true, false, true, true, false, false]
    (a := 7612724398933810) (b := 5066549580791808) (a' := 15717163088) (b' := 10460353203) (by decide +kernel) u

theorem hit41472_30052_right (u : ℕ) :
    shortcutStep^[49] (68514519590404289 + 45598946227126272*u) = 11457811890463 + 7625597484987*u := by
  exact iter_of_runWord [true, false, true, false, true, false, false, true, false, true, true, true, true, true, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, true, true, false, true, true, false, false, false, false, true, true, true, false]
    (a := 68514519590404289) (b := 45598946227126272) (a' := 11457811890463) (b' := 7625597484987) (by decide +kernel) u

theorem hit41472_30052_start (u : ℕ) :
    shortcutStep^[59] (3001943526646892338 + 5188146770730811392*u) = 54472727690 + 94143178827*u := by
  exact iter_of_runWord [false, true, false, true, true, false, false, true, false, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, true, true, false, false, true, false, false, true, false, false, true, false, true, true, false, true, true, false, false, true, false, false, true, false, false, false, false, false, false]
    (a := 3001943526646892338) (b := 5188146770730811392) (a' := 54472727690) (b' := 94143178827) (by decide +kernel) u

theorem hit41472_30052_other (u : ℕ) :
    shortcutStep^[59] (27017491739822031041 + 46693320936577302528*u) = 119131855457989 + 205891132094649*u := by
  exact iter_of_runWord [true, false, true, false, true, false, false, true, false, true, true, true, true, true, false, false, false, true, false, false, true, false, false, true, true, false, false, false, false, false, true, true, true, false, false, false, true, true, false, true, true, false, false, false, false, true, true, true, false, false, false, true, false, false, false, false, true, true, false]
    (a := 27017491739822031041) (b := 46693320936577302528) (a' := 119131855457989) (b' := 205891132094649) (by decide +kernel) u

theorem hit41472_30052_specialize (u : ℕ) :
    7612724398933810 + 5066549580791808*(591+1024*u) = 3001943526646892338+5188146770730811392*u ∧
    9*(7612724398933810 + 5066549580791808*(591+1024*u))-1 = 27017491739822031041+46693320936577302528*u := by omega

theorem hit41472_30052_jumps :
    (15717163088:ℚ)/10460353203 - 11457811890463/7625597484987 = 689/7625597484987 ∧
    (54472727690:ℚ)/94143178827 - 119131855457989/205891132094649 = 41/205891132094649 ∧
    0 < (41:ℚ)/205891132094649 ∧ (41:ℚ)/205891132094649 < gap ∧ gap < (689:ℚ)/7625597484987 := by
  norm_num [gap]

#print axioms hit41472_30052_jumps
theorem hit4608_2738_gate :
    (b4608_2738[5]).gate.form.constant = 50139905842 ∧
    (b4608_2738[5]).gate.form.slope = 19327352832 ∧
    40532396646334464 = 2^52 * 3^2 ∧ 40532396646334464 % 19327352832 = 0 ∧
    nearest 50139905842 19327352832 40532396646334464 = 60901795191471922 := by decide +kernel

theorem hit4608_2738_left (u : ℕ) :
    shortcutStep^[52] (60901795191471922 + 40532396646334464*u) = 15717163088 + 10460353203*u := by
  exact iter_of_runWord [false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, false, true, true, true, false, false, true, false, false, true, false, false, true, false, true, true, false, true, true, false, false]
    (a := 60901795191471922) (b := 40532396646334464) (a' := 15717163088) (b' := 10460353203) (by decide +kernel) u

theorem hit4608_2738_right (u : ℕ) :
    shortcutStep^[52] (548116156723247297 + 364791569817010176*u) = 103120307014157 + 68630377364883*u := by
  exact iter_of_runWord [true, false, true, false, true, false, false, true, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, false, false, false, true, true, true, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true]
    (a := 548116156723247297) (b := 364791569817010176) (a' := 103120307014157) (b' := 68630377364883) (by decide +kernel) u

theorem hit4608_2738_start (u : ℕ) :
    shortcutStep^[62] (24015548213175140146 + 41505174165846491136*u) = 54472727690 + 94143178827*u := by
  exact iter_of_runWord [false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, false, true, true, true, false, false, true, false, false, true, false, false, true, false, true, true, false, true, true, false, false, true, false, false, true, false, false, false, false, false, false]
    (a := 24015548213175140146) (b := 41505174165846491136) (a' := 54472727690) (b' := 94143178827) (by decide +kernel) u

theorem hit4608_2738_other (u : ℕ) :
    shortcutStep^[62] (216139933918576261313 + 373546567492618420224*u) = 357395566373965 + 617673396283947*u := by
  exact iter_of_runWord [true, false, true, false, true, false, false, true, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, false, false, false, true, true, true, false, true, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, true, false, false, false]
    (a := 216139933918576261313) (b := 373546567492618420224) (a' := 357395566373965) (b' := 617673396283947) (by decide +kernel) u

theorem hit4608_2738_specialize (u : ℕ) :
    60901795191471922 + 40532396646334464*(591+1024*u) = 24015548213175140146+41505174165846491136*u ∧
    9*(60901795191471922 + 40532396646334464*(591+1024*u))-1 = 216139933918576261313+373546567492618420224*u := by omega

theorem hit4608_2738_jumps :
    (15717163088:ℚ)/10460353203 - 103120307014157/68630377364883 = 6211/68630377364883 ∧
    (54472727690:ℚ)/94143178827 - 357395566373965/617673396283947 = 125/617673396283947 ∧
    0 < (125:ℚ)/617673396283947 ∧ (125:ℚ)/617673396283947 < gap ∧ gap < (6211:ℚ)/68630377364883 := by
  norm_num [gap]

#print axioms hit4608_2738_jumps
end CollatzConjecture.Gate16StartHitReplay
