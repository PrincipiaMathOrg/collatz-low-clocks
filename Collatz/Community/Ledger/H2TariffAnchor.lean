import Collatz.Community.Ledger.H2AnchorFootCheck
import Collatz.Community.Ledger.H2AnchorDonorCheck
import Collatz.Community.Ledger.DiscountedNonReachingArm

/-! The small H2 tariff anchor `p = 1460530 = parent 5071`.
`W = Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee`.
* `W_p`: `W p = p`. The fee at `p` is the floor price `1`, because `p` is a
  `Row314JointInterior` donor via the receipt `b41472_100[0]` (gate `1209420082 + 603979776 t`,
  and `1209420082 % 603979776 = p`).
* `W_lt`: every other guarded H2 parent `O = parent h` (`h % 8 = 7`) has `W p < W O`.
  Above `p` this is the physical floor `W O ≥ O`. Below `p` no `O = 2098+2304t` (`t < 633`) is a
  `Floor` cell (finite checks in `H2AnchorFootCheck`, `H2AnchorDonorCheck`), so its fee is at
  least `2^65`.
No hypothesis on `Paid` is needed. -/
namespace CollatzConjecture.H2TariffAnchor
open Row314CommonRank (parent Guard)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentPointed (fee)
open Row314LocalizedFootprints (LowDonors)
set_option exponentiation.threshold 2048
set_option maxRecDepth 10000

noncomputable abbrev W := Row314CostedPointed.oldWeight Row314FootRank.high fee

def p : ℕ := 1460530

theorem p_eq : parent 5071 = p := rfl

theorem live_of_guard {h : ℕ} (guard : Guard h) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by show (82+288*h) % 288 = 82; omega)⟩

theorem guard_5071 : Guard 5071 := by
  rintro (h1 | h2 | ⟨g, w, e, _⟩)
  · omega
  · omega
  · change 4381590 = 278 + 4^(g+11)*w at e
    rcases g with _ | g
    · norm_num at e
      omega
    · have h12 : 4^12 ≤ 4^(g+1+11) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · omega
      · have := Nat.mul_le_mul h12 hw
        norm_num at this
        omega

theorem W_eq {b : ℕ} (live : Live b) (row : b % 288 = 82) : W b = fee b * b :=
  ThreeRow314Price.at_open314 live row

theorem fee_eq {b : ℕ} (h1 : b % 4608 ≠ 946) (h2 : b % 576 ≠ 82) :
    fee b = Row314StratifiedPrice.price LowDonors Row314TwoFamilyIndependentFootprints.Donors
      Row314OwnOneFullGradeTable.grade b := by
  show Row314TwoFamilyPrice.price _ _ _ _ _ b = _
  rw [Row314TwoFamilyPrice.off_six _ h1, Row314FlexiblePrice.at_not_one _ h2]

theorem interior_p : Row314JointInterior.Donors p :=
  ⟨Row314JointInterior.b41472_100, .b41472_100Path,
    Row314JointInterior.b41472_100[0]'(by decide +kernel), List.getElem_mem _,
    by decide +kernel⟩

theorem fee_p : fee p = 1 := by
  rw [fee_eq (by decide) (by decide)]
  exact Row314StratifiedPrice.of_A _ (by decide) (by decide) (Or.inr (Or.inl interior_p))

/-- The anchor is a fixed point of the old weight. -/
theorem W_p : W p = p := by
  have e : W p = fee p * p := W_eq (b := p) (live_of_guard guard_5071) (by decide)
  rw [e, fee_p, one_mul]

/-- The anchor cell itself is merged (both arms reach 1). -/
theorem merged_p : OriginalPaidRayResidual.Merged p := DiscountedNonReachingArm.c0_merged

/-- No small H2 parent below `p` is a floor cell. -/
theorem not_floor {t : ℕ} (ht : t < 633) : ¬ Row314StratifiedPrice.Floor LowDonors (2098+2304*t) := by
  rintro (low | ⟨u, e, foot⟩ | ⟨u, e, low⟩)
  · exact H2AnchorDonorCheck.not_low_parent ht low
  · have e' : 2098+2304*t = 82+288*(127+288*u) := e
    have hu : u < 18 := by omega
    have eq : Row314StratifiedPrice.parent (226+512*u) = 65170+147456*u := by
      show 82+288*(226+512*u) = _
      ring
    rw [eq] at foot
    exact H2AnchorFootCheck.not_foot hu foot
  · have e' : 2098+2304*t = 82+288*(1007+1728*u) := e
    have hu : u < 3 := by omega
    have eq : Row314StratifiedPrice.parent (4775+8192*u) = 1375282+2359296*u := by
      show 82+288*(4775+8192*u) = _
      ring
    rw [eq] at low
    exact H2AnchorDonorCheck.not_low_image hu low

theorem fee_large {t : ℕ} (ht : t < 633) : 2^65 ≤ fee (2098+2304*t) := by
  rw [fee_eq (by omega) (by omega)]
  have five : (2098+2304*t) % 2304 = 2098 := by omega
  have good : ¬ Row314OwnThreeFourFive.Raised (2098+2304*t) := by
    show ¬ ((2098+2304*t)%2304=1522 ∨ (2098+2304*t)%4608=370 ∨ (2098+2304*t)%9216=2674 ∨
      (2098+2304*t)%9437184=6010930)
    omega
  have nf := not_floor ht
  delta Row314StratifiedPrice.price
  rw [if_pos ⟨five, good⟩]
  split_ifs <;> first | contradiction | decide

/-- Every guarded H2 parent other than the anchor has a strictly larger old weight. -/
theorem W_lt {h : ℕ} (guard : Guard h) (h2 : h % 8 = 7) (ne : parent h ≠ p) :
    W p < W (parent h) := by
  rw [W_p, W_eq (live_of_guard guard) (by show (82+288*h) % 288 = 82; omega)]
  have pos : 0 < fee (parent h) := Row314TwoFamilyPrice.positive _ _ _ _ _ _
  have ne' : 82+288*h ≠ 1460530 := ne
  show 1460530 < fee (82+288*h) * (82+288*h)
  by_cases big : 1460530 < 82+288*h
  · calc 1460530 < 82+288*h := big
      _ = 1 * (82+288*h) := (one_mul _).symm
      _ ≤ fee (82+288*h) * (82+288*h) := Nat.mul_le_mul_right _ pos
  · obtain ⟨t, rfl⟩ : ∃ t, h = 7+8*t := ⟨h/8, by omega⟩
    have ht : t < 633 := by omega
    have eq : 82+288*(7+8*t) = 2098+2304*t := by ring
    rw [eq]
    have := fee_large ht
    calc 1460530 < 2^65 * 1 := by norm_num
      _ ≤ fee (2098+2304*t) * (2098+2304*t) := Nat.mul_le_mul this (by omega)

/-- `DiscountedNonReachingArm.AboveC0` on the H2 rows, with no scope hypothesis. -/
theorem above_c0_h2 {h : ℕ} (guard : Guard h) (h2 : h % 8 = 7)
    (ne : parent h ≠ DiscountedNonReachingArm.c0) :
    Row314ExceptionalMiddleOwner.stock DiscountedNonReachingArm.c0 <
      Row314ExceptionalMiddleOwner.stock (parent h) :=
  W_lt guard h2 ne

/-- Every Discounted_B terminal has a residual guarded caller; if that caller is H2, one of
its arms does not reach 1. This removes the `AboveC0` hypothesis on H2 callers. -/
theorem discounted_non_reaching_h2 {c : ℕ} (dc : Row314BatchPointed.Discounted c) :
    ∃ h, Guard h ∧ Row314BatchPointed.Residual h ∧ Row314CostedPointed.terminal h c ∧
      Row314ExceptionalMiddleOwner.stock (parent h) ≤ Row314ExceptionalMiddleOwner.stock c ∧
      (h % 8 = 7 → ¬ (ReachesOne (parent h) ∧ ReachesOne (9*parent h-1))) := by
  obtain ⟨_, h, g, r, _, tm, le⟩ := dc
  refine ⟨h, g, r, tm, le, fun h2 => ?_⟩
  by_cases e : parent h = DiscountedNonReachingArm.c0
  · have e2 : 82+288*h = 1460530 := e
    have : h = 5071 := by omega
    subst this
    exact absurd r DiscountedNonReachingArm.not_residual_c0
  · exact DiscountedNonReachingArm.not_both_reach r (above_c0_h2 g h2 e)

#print axioms W_p
#print axioms W_lt
#print axioms above_c0_h2
#print axioms discounted_non_reaching_h2
end CollatzConjecture.H2TariffAnchor
