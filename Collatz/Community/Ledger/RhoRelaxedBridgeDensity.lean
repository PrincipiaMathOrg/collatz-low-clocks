/-! Rho-relaxed bridge density arithmetic (lean-a45990e61f09),
after think-bcd15e6901b1 / n-0d1f90c011, building on
think-e17b377f52a3 / n-70e159a502 and tcejvan19's sparse gates.

Plain significance: verification/formalization of the finite
arithmetic showing the single-gate (o <= 9) + single-bridge shape
cannot cover the exact H=6 class (density 2/3 in l0) even when
the Small slope cap rho <= 78/81 is relaxed to rho <= 2 (helper
slope up to twice the buyer slope). Not a new mechanism. The
word-pair DP enumeration (m = 17..249), the crude compat<=1
binomial tail (m = 250..800) and the analytic tail (m > 800)
enter as explicit scaled-integer hypotheses; the arithmetic
combining them into total m>=17 density <= 0.38 < 2/3, hence
complement density >= 2/3 - 0.38, is proved. Exact small-m
(m <= 16) rho=2 enumeration is NOT included: the crude bound
there exceeds 1 and is useless, so the statement is m>=17 only
(the m<=16 exact sum at rho=78/81 is 2.28e-5, n-70e159a502).
No callback discharged: a pointwise mechanism must break the
shape (o>9 gate, non-buyer helper, price-not-by-size rank,
multi-helper, or non-bridge contact), and splice inputs
oor/S/PairSmall-or-cash/Qc remain explicit per class. -/

namespace RhoRelaxedBridgeDensity

/-- Scaled (x 10^6, ceilings) components at rho <= 2, m >= 17:
DP wordbound sum m=17..249 is 0.0108663186676 <= 10867/10^6;
crude compat<=1 tail m=250..800 is 0.3555867356 <= 355587/10^6;
analytic tail m>800 <= 0.006 = 6000/10^6. -/
theorem scaled_components :
    10867 + 355587 + 6000 = 372454 ∧ 372454 ≤ 380000 := by
  decide

/-- Total m>=17 density at rho<=2 is at most 0.38, in
cross-multiplied form: 372454/10^6 <= 38/100. -/
theorem total_le_038 : 372454 * 100 ≤ 38 * 1000000 := by decide

/-- 0.38 < 2/3, cross-multiplied. -/
theorem lt_two_thirds : 38 * 3 < 2 * 100 := by decide

/-- Complement lower bound: 2/3 - 0.38 >= 0.28, i.e.
2/3 - 38/100 >= 28/100, cross-multiplied (200-114=86 >= 84). -/
theorem complement_ge : 28 * 300 ≤ (2 * 100 - 38 * 3) * 100 := by
  decide

/-- Census packaging: given the three enumeration bounds as
explicit scaled hypotheses (DP, crude tail, analytic tail, all
x10^6), the total m>=17 rho<=2 density numerator is <= 380000,
i.e. density <= 0.38 < 2/3. -/
theorem census_of_enumeration (dp tail analytic : Nat)
    (h1 : dp ≤ 10867) (h2 : tail ≤ 355587) (h3 : analytic ≤ 6000) :
    dp + tail + analytic ≤ 380000 ∧
      (dp + tail + analytic) * 3 < 2 * 1000000 := by
  constructor <;> omega

/-- Rho<=1 comparison: DP sum m=17..120 is 0.00275815302877
<= 2759/10^6 (enumeration explicit), far below 2/3. -/
theorem rho1_dp_small : 2759 * 3 < 2 * 1000000 := by decide

/-- Rho<=4 DP sum m=17..249 is 0.040828 <= 40829/10^6
(enumeration explicit; crude tail at rho=4 is too weak to
certify a total, so no total is claimed). -/
theorem rho4_dp_small : 40829 * 3 < 2 * 1000000 := by decide

/-- Direct arm meeting by clock 120 covers 427/2730 of l0
classes mod 4096 (l0%3!=0), i.e. < 16%: bounded-clock meeting
is slicing, not pointwise. Cross-multiplied: 427/2730 < 16/100. -/
theorem direct_meet_lt : 427 * 100 < 16 * 2730 := by decide

/-- The five ways a pointwise mechanism must break the shape,
as an explicit disjunction packaging: if a mechanism pays the
complement pointwise and is not of single-gate/single-bridge
Small-or-rho<=2 shape, it breaks at least one listed item.
Catalogue/shape facts are explicit hypotheses. -/
theorem shape_break_of_pointwise
    (pointwise shape o_gt_9 non_buyer price_not_size multi non_bridge : Prop)
    (h_not_shape : pointwise → ¬ shape)
    (h_classify : ¬ shape → o_gt_9 ∨ non_buyer ∨ price_not_size ∨
      multi ∨ non_bridge)
    (h : pointwise) :
    o_gt_9 ∨ non_buyer ∨ price_not_size ∨ multi ∨ non_bridge :=
  h_classify (h_not_shape h)

end RhoRelaxedBridgeDensity
