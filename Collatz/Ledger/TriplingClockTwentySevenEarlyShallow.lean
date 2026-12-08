import Collatz.Ledger.TriplingClockTwentyEightEarlyShallow
import Collatz.Ledger.TriplingClockTwentyNineEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

private theorem clock27EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (he : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def fundedAffineAvoid (c : EarlySignedAffine) (m r : ℕ) : Prop :=
  c.seed % Nat.gcd c.stride m ≠ r % Nat.gcd c.stride m

private instance (c : EarlySignedAffine) (m r : ℕ) : Decidable (fundedAffineAvoid c m r) := by
  unfold fundedAffineAvoid
  infer_instance

private theorem fundedAffineMod (c : EarlySignedAffine) {m : ℕ} (hm : m ∣ c.stride) (j : ℕ) :
    c.value j % m = c.seed % m := by
  have hz := Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_right _ j))
  rw [EarlySignedAffine.value, Nat.add_mod, hz, add_zero, Nat.mod_mod]

private theorem fundedAffineAvoidResidue {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  apply hr
  rw [← he, Nat.mod_mod_of_dvd c hm]

private theorem fundedAffineAvoid_value {c : EarlySignedAffine} {m r : ℕ}
    (h : fundedAffineAvoid c m r) (j : ℕ) : c.value j % m ≠ r :=
  fundedAffineAvoidResidue (Nat.gcd_dvd_right c.stride m)
    (by rw [fundedAffineMod c (Nat.gcd_dvd_left c.stride m) j]; exact h)

private theorem fundedAffineNumericalWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h4 : c % 4 ≠ 1) (h13 : c % 8192 ≠ 2031)
    (h0 : c % 1099511627776 ≠ 0) (h8 : c % 1099511627776 ≠ 1099511627768)
    (hb1 : c % 1099511627776 ≠ 1099511627775) (hb17 : c % 1099511627776 ≠ 1099511627759)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) (h18 : c % 262144 ≠ 194543) :
    W c ≤ c := by
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h13, fundedAffineAvoidResidue (m := 16) (r := 1)
      (by decide : 4 ∣ 16) h4, h1, h17, hb17, h8, hb1, h0, ite_false, one_mul]
  exact hW.2.2 c he (Or.inl h4) h18

/-- An exact affine comparison may spend ordinary price on a light helper
or use the certified ternary detours for an even helper. -/
structure TriplingFundedAffineStep where
  helper : EarlySignedAffine
  reverse : Bool
  funded : Bool
  leftClock : ℕ
  rightClock : ℕ

private def fundedAffineUpper (c : EarlySignedAffine) : EarlySignedAffine :=
  ⟨9 * c.seed - 1, 9 * c.stride⟩

private theorem fundedAffineUpper_value {c : EarlySignedAffine} (hc : 0 < c.seed) (j : ℕ) :
    (fundedAffineUpper c).value j = 9 * c.value j - 1 := by
  simp only [fundedAffineUpper, EarlySignedAffine.value]
  rw [mul_assoc, mul_add]
  omega

private def TriplingFundedAffineStep.entry (s : TriplingFundedAffineStep) : EarlySignedAffine :=
  if s.reverse then fundedAffineUpper s.helper else s.helper

private def TriplingFundedAffineStep.exit (s : TriplingFundedAffineStep) : EarlySignedAffine :=
  if s.reverse then s.helper else fundedAffineUpper s.helper

private def TriplingFundedAffineStep.price (s : TriplingFundedAffineStep) : ℕ :=
  if s.funded then 512 else 1

private def TriplingFundedAffineStep.Payable (s : TriplingFundedAffineStep) (b : EarlySignedAffine) : Prop :=
  let c := s.helper
  0 < c.seed ∧ c.seed % 9 = 1 ∧ 9 ∣ c.stride ∧
    s.price * c.seed < b.seed ∧ s.price * c.stride ≤ b.stride ∧
    fundedAffineAvoid c 1099511627776 0 ∧ fundedAffineAvoid c 1099511627776 1099511627768 ∧
    (if s.funded then c.seed % 2 = 0 ∧ 2 ∣ c.stride else
      fundedAffineAvoid c 4 1 ∧ fundedAffineAvoid c 8192 2031 ∧
      fundedAffineAvoid c 1099511627776 1099511627775 ∧
      fundedAffineAvoid c 1099511627776 1099511627759 ∧
      fundedAffineAvoid c 4782969 1 ∧ fundedAffineAvoid c 4782969 4782952 ∧
      fundedAffineAvoid c 262144 194543)

private instance (s : TriplingFundedAffineStep) (b : EarlySignedAffine) : Decidable (s.Payable b) := by
  unfold TriplingFundedAffineStep.Payable
  infer_instance

private theorem fundedAffineEvenComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hc : 0 < c) (h2 : c % 2 = 0) (hc9 : c % 9 = 1)
    (h0 : c % 1099511627776 ≠ 0) (h8 : c % 1099511627776 ≠ 1099511627768)
    (hraw : 512 * c < b) (hbelow : TriplingAgreementBelowWith W P b) :
    P c ↔ P (9 * c - 1) := by
  by_cases h1 : c % 4782969 = 1
  · exact triplingTernaryOneReturn_of_parentBudget hp hW (by omega) h1 (by omega) hbelow
  by_cases h17 : c % 4782969 = 4782952
  · exact triplingTernaryMinusSeventeenEvenReturn_of_parentBudget hp hW h2 h17 hraw.le hbelow
  have avoid {m r : ℕ} (hm : 2 ∣ m) (hr : r % 2 = 1) : c % m ≠ r :=
    fundedAffineAvoidResidue hm (by omega)
  have hw := fundedAffineNumericalWeight hW (avoid (by decide) (by decide)) (avoid (by decide) (by decide))
    h0 h8 (avoid (by decide) (by decide)) (avoid (by decide) (by decide)) h1 h17
    (avoid (by decide) (by decide))
  exact hbelow c hc hc9 (hw.trans_lt ((show c < b by omega).trans_le
    ((extendedTriplingWeight_ge b).trans (hW.1 b))))

private theorem fundedAffineCompare {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : EarlySignedAffine} {step : TriplingFundedAffineStep} (hf : step.Payable b)
    {j target : ℕ} (hbudget : b.value j ≤ target) (hbelow : TriplingAgreementBelowWith W P target) :
    P (step.entry.value j) ↔ P (step.exit.value j) := by
  let c := step.helper
  obtain ⟨hc, h9, hs, hseed, hstride, h0, h8, hguard⟩ := hf
  have hb : step.price * c.value j < b.value j := by
    rw [EarlySignedAffine.value, EarlySignedAffine.value, mul_add, ← mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le hseed (Nat.mul_le_mul_right j hstride)
  have hcpos : 0 < c.value j := hc.trans_le (Nat.le_add_right _ _)
  have hc9 := (fundedAffineMod c hs j).trans h9
  have h0' := fundedAffineAvoid_value h0 j
  have h8' := fundedAffineAvoid_value h8 j
  have hpay : P (c.value j) ↔ P (9 * c.value j - 1) := by
    by_cases hfund : step.funded = true
    · obtain ⟨he, hd⟩ : c.seed % 2 = 0 ∧ 2 ∣ c.stride := by simpa only [hfund, ite_true] using hguard
      have h2 := (fundedAffineMod c hd j).trans he
      have hraw : 512 * c.value j < target := by
        have hf' : 512 * c.value j < b.value j := by simpa only [TriplingFundedAffineStep.price, hfund, ite_true] using hb
        exact hf'.trans_le hbudget
      exact fundedAffineEvenComparison hp hW hcpos h2 hc9 h0' h8' hraw hbelow
    · have hlight : fundedAffineAvoid c 4 1 ∧ fundedAffineAvoid c 8192 2031 ∧
          fundedAffineAvoid c 1099511627776 1099511627775 ∧
          fundedAffineAvoid c 1099511627776 1099511627759 ∧
          fundedAffineAvoid c 4782969 1 ∧ fundedAffineAvoid c 4782969 4782952 ∧
          fundedAffineAvoid c 262144 194543 := by
        simpa only [ite_eq_right hfund] using hguard
      obtain ⟨h4, h13, hud1, hud17, ht1, ht17, h18⟩ := hlight
      have hw := fundedAffineNumericalWeight hW (fundedAffineAvoid_value h4 j)
        (fundedAffineAvoid_value h13 j) h0' h8' (fundedAffineAvoid_value hud1 j)
        (fundedAffineAvoid_value hud17 j) (fundedAffineAvoid_value ht1 j)
        (fundedAffineAvoid_value ht17 j) (fundedAffineAvoid_value h18 j)
      have hraw : c.value j < target := by
        have hf' : c.value j < b.value j := by simpa only [TriplingFundedAffineStep.price, ite_eq_right hfund, one_mul] using hb
        exact hf'.trans_le hbudget
      exact hbelow _ hcpos hc9 (hw.trans_lt (hraw.trans_le ((extendedTriplingWeight_ge target).trans (hW.1 target))))
  have hq := fundedAffineUpper_value (c := c) hc j
  rw [← hq] at hpay
  cases hr : step.reverse
  · simpa only [TriplingFundedAffineStep.entry, TriplingFundedAffineStep.exit, hr, Bool.false_eq_true, ite_false, c] using hpay
  · simpa only [TriplingFundedAffineStep.entry, TriplingFundedAffineStep.exit, hr, ite_true, c] using hpay.symm

def triplingFundedAffineCheck (b target : EarlySignedAffine) (finish : ℕ × ℕ) :
    EarlySignedAffine → List TriplingFundedAffineStep → Bool
  | start, [] => earlySignedCheck b target 0 finish start []
  | start, step :: rest =>
      (earlySignedCheck b step.entry 0 (step.leftClock, step.rightClock) start [] &&
        decide (step.Payable b)) && triplingFundedAffineCheck b target finish step.exit rest

/-- Standalone affine chains with exact light prices and funded even comparisons. -/
theorem triplingAgreement_of_fundedAffineCheck {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b target start : EarlySignedAffine} {finish : ℕ × ℕ} {rows : List TriplingFundedAffineStep}
    (h : triplingFundedAffineCheck b target finish start rows = true)
    {j bound : ℕ} (hbudget : b.value j ≤ bound) (hbelow : TriplingAgreementBelowWith W P bound) :
    P (start.value j) ↔ P (target.value j) := by
  induction rows generalizing start with
  | nil => exact earlySignedCheck_sound hp hW h j hbudget hbelow
  | cons step rest ih =>
    change ((_ && _) && _) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hj, hpay⟩, hrest⟩ := h
    exact (earlySignedCheck_sound hp hW hj j hbudget hbelow).trans
      ((fundedAffineCompare hp hW (of_decide_eq_true hpay) hbudget hbelow).trans (ih hrest))

private theorem clock27Low73Checked :
    triplingFundedAffineCheck ⟨13000000 * 73, 13000000 * 486⟩ ⟨6561 * 73 + 2, 6561 * 486⟩
      (13, 0) ⟨73, 486⟩
      [⟨⟨4672, 31104⟩, false, false, 0, 6⟩,
       ⟨⟨354376, 2359296⟩, true, true, 2, 13⟩,
       ⟨⟨199342, 1327104⟩, false, true, 10, 6⟩,
       ⟨⟨1196038, 7962624⟩, false, false, 12, 13⟩,
       ⟨⟨1794052, 11943936⟩, false, true, 8, 7⟩] = true := by decide

private theorem clock27Low235Checked :
    triplingFundedAffineCheck ⟨13000000 * 235, 13000000 * 486⟩ ⟨6561 * 235 + 2, 6561 * 486⟩
      (13, 0) ⟨235, 486⟩
      [⟨⟨15040, 31104⟩, false, false, 0, 6⟩,
       ⟨⟨35650, 73728⟩, true, true, 0, 6⟩,
       ⟨⟨213904, 442368⟩, false, true, 2, 3⟩,
       ⟨⟨7700518, 15925248⟩, true, false, 11, 13⟩,
       ⟨⟨3850246, 7962624⟩, false, false, 14, 13⟩,
       ⟨⟨5775364, 11943936⟩, false, true, 8, 7⟩] = true := by decide

private theorem clock27Low397Checked :
    triplingFundedAffineCheck ⟨13000000 * 397, 13000000 * 486⟩ ⟨6561 * 397 + 2, 6561 * 486⟩
      (13, 0) ⟨397, 486⟩
      [⟨⟨963622, 1179648⟩, true, true, 0, 16⟩,
       ⟨⟨1084078, 1327104⟩, false, false, 9, 6⟩,
       ⟨⟨6504454, 7962624⟩, false, false, 12, 13⟩,
       ⟨⟨9756676, 11943936⟩, false, true, 8, 7⟩] = true := by decide

private theorem clock27Low55Checked :
    triplingFundedAffineCheck ⟨4194304 * 55, 4194304 * 486⟩ ⟨6561 * 55 + 2, 6561 * 486⟩
      (13, 0) ⟨55, 486⟩
      [⟨⟨3520, 31104⟩, false, false, 0, 6⟩,
       ⟨⟨76895074, 679477248⟩, true, false, 4, 20⟩,
       ⟨⟨57671299, 509607936⟩, false, false, 14, 12⟩,
       ⟨⟨133498, 1179648⟩, true, true, 20, 16⟩,
       ⟨⟨300376, 2654208⟩, false, false, 5, 3⟩,
       ⟨⟨1351684, 11943936⟩, false, false, 10, 9⟩] = true := by decide

private theorem clock27Low433Checked :
    triplingFundedAffineCheck ⟨4194304 * 433, 4194304 * 486⟩ ⟨6561 * 433 + 2, 6561 * 486⟩
      (13, 0) ⟨433, 486⟩
      [⟨⟨27712, 31104⟩, false, false, 0, 6⟩,
       ⟨⟨151344388, 169869312⟩, true, false, 5, 19⟩,
       ⟨⟨227016586, 254803968⟩, false, false, 5, 4⟩,
       ⟨⟨1576504, 1769472⟩, true, true, 12, 8⟩,
       ⟨⟨525502, 589824⟩, false, true, 8, 8⟩,
       ⟨⟨7094278, 7962624⟩, false, false, 6, 5⟩,
       ⟨⟨10641412, 11943936⟩, false, false, 8, 7⟩] = true := by decide

private theorem clock27ToMixed1135Checked :
    triplingFundedAffineCheck ⟨131072 * 1135, 131072 * 1458⟩ ⟨6561 * 1135 + 2, 6561 * 1458⟩
      (13, 0) ⟨1135, 1458⟩
      [⟨⟨72640, 93312⟩, false, false, 0, 6⟩,
       ⟨⟨11767672, 15116544⟩, false, false, 2, 3⟩,
       ⟨⟨22039498, 28311552⟩, true, false, 5, 17⟩,
       ⟨⟨1033102, 1327104⟩, true, false, 9, 3⟩,
       ⟨⟨688735, 884736⟩, false, false, 6, 7⟩,
       ⟨⟨18595846, 23887872⟩, false, false, 5, 5⟩,
       ⟨⟨27893764, 35831808⟩, false, false, 8, 7⟩] = true := by decide

private theorem clock27ToMixed4213Checked :
    triplingFundedAffineCheck ⟨131072 * 4213, 131072 * 4374⟩ ⟨6561 * 4213 + 2, 6561 * 4374⟩
      (13, 0) ⟨4213, 4374⟩
      [⟨⟨269632, 279936⟩, false, false, 0, 6⟩,
       ⟨⟨465924070, 483729408⟩, true, false, 5, 11⟩,
       ⟨⟨184068766, 191102976⟩, false, false, 5, 10⟩,
       ⟨⟨13634722, 14155776⟩, true, false, 10, 11⟩,
       ⟨⟨184068820, 191102976⟩, false, false, 8, 7⟩,
       ⟨⟨43680394, 45349632⟩, true, false, 10, 0⟩,
       ⟨⟨69025798, 71663616⟩, false, false, 4, 11⟩,
       ⟨⟨103538692, 107495424⟩, false, false, 8, 7⟩] = true := by decide

private theorem clock27ToMixed1783Checked :
    triplingFundedAffineCheck ⟨131072 * 1783, 131072 * 4374⟩ ⟨6561 * 1783 + 2, 6561 * 4374⟩
      (13, 0) ⟨1783, 4374⟩
      [⟨⟨5635, 13824⟩, true, false, 0, 8⟩,
       ⟨⟨45082, 110592⟩, false, false, 1, 4⟩,
       ⟨⟨4327876, 10616832⟩, true, false, 8, 13⟩,
       ⟨⟨1442602, 3538944⟩, false, false, 9, 9⟩,
       ⟨⟨29212678, 71663616⟩, false, false, 15, 13⟩,
       ⟨⟨43819012, 107495424⟩, false, false, 8, 7⟩] = true := by decide

private def clock27CommonFourSteps (r s : ℕ) : List TriplingFundedAffineStep :=
  [⟨⟨64 * r, 64 * s⟩, false, false, 0, 6⟩,
   ⟨⟨110592 * r - 17, 110592 * s⟩, true, false, 6, 12⟩,
   ⟨⟨55296 * r - 8, 55296 * s⟩, true, false, 6, 5⟩,
   ⟨⟨(8192 * r - 2) / 9, 8192 * s / 9⟩, true, false, 3, 5⟩]

private def clock27CommonFiveSteps (r s : ℕ) : List TriplingFundedAffineStep :=
  clock27CommonFourSteps r s ++
    [⟨⟨(131072 * r + 124) / 3, 131072 * s / 3⟩, false, false, 3, 7⟩,
     ⟨⟨10368 * r + 10, 10368 * s⟩, true, false, 10, 0⟩]

private theorem clock27CommonMixedChecked {r : ℕ} (hr : r = 811 ∨ r = 973) :
    triplingFundedAffineCheck ⟨131072 * r, 131072 * 1458⟩ ⟨6561 * r + 2, 6561 * 1458⟩
      (13, 0) ⟨r, 1458⟩
      (clock27CommonFiveSteps r 1458 ++
        [⟨⟨16384 * r + 6, 16384 * 1458⟩, false, false, 4, 11⟩,
         ⟨⟨24576 * r + 4, 24576 * 1458⟩, false, false, 8, 7⟩]) = true := by
  rcases hr with rfl | rfl <;> decide

private theorem clock27PureFiveChecked :
    triplingFundedAffineCheck ⟨131072 * 811, 131072 * 1458⟩ ⟨243 * 811, 243 * 1458⟩
      (8, 1) ⟨811, 1458⟩ (clock27CommonFiveSteps 811 1458) = true := by decide

private theorem clock27PureFourChecked :
    triplingFundedAffineCheck ⟨131072 * 811, 131072 * 1458⟩ ⟨81 * 811, 81 * 1458⟩
      (14, 1) ⟨811, 1458⟩ (clock27CommonFourSteps 811 1458) = true := by decide

private theorem clock27PureThreeChecked :
    triplingFundedAffineCheck ⟨131072 * 811, 131072 * 1458⟩ ⟨27 * 811, 27 * 1458⟩
      (10, 1) ⟨811, 1458⟩
      (clock27CommonFourSteps 811 1458 ++ [⟨⟨415234, 746496⟩, true, false, 12, 8⟩]) = true := by decide

private theorem clock27EarlyChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v r s B C A : ℕ} {rows : List TriplingFundedAffineStep} {finish : ℕ × ℕ}
    (hcheck : triplingFundedAffineCheck ⟨B * r, B * s⟩ ⟨C * r + A, C * s⟩ finish ⟨r, s⟩ rows = true)
    (hr : v % s = r) (hbudget : B * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (A + C * v) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨B * r, B * s⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hbudget
  have h := triplingAgreement_of_fundedAffineCheck hp hW hcheck hb hbelow
  change P (r + s * j) ↔ P (C * r + A + (C * s) * j) at h
  rw [hv]
  convert h using 2
  ring

def triplingClockTwentySevenEarlyShallowIndex : ℕ → ℕ
  | 2 => 11 | 3 => 10 | 4 => 8 | 5 => 8 | 6 => 7
  | 7 => 5 | 8 => 5 | 9 => 4 | 10 => 3 | _ => 0

def triplingClockTwentySevenEarlyShallowPrice : ℕ → ℕ
  | 2 => 13000000 | 3 => 2 ^ 22 | 4 => 2 ^ 20 | 5 => 2 ^ 20 | 6 => 2 ^ 18 | _ => 2 ^ 17

private theorem clock27EarlyPriceCheck : ∀ D : Fin 11, 2 ≤ D.val →
    3 ^ D.val * triplingClockTwentySevenEarlyShallowPrice D.val ≤ 2 ^ (D.val - 3 + 27) := by decide

private theorem clock27EarlyBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) :
    triplingClockTwentySevenEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock27EarlyPriceCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show D - 3 + 27 ≤ d + 27 by omega))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 27) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock27EarlyWindowBudget : ∀ D : Fin 11, 2 ≤ D.val →
    2 ^ 17 ≤ triplingClockTwentySevenEarlyShallowPrice D.val ∧
    (D.val ≤ 6 → let i := triplingClockTwentySevenEarlyShallowIndex D.val
      7 ≤ i ∧ triplingPositiveNineteenMixedWindowPrice (i - 1) ≤ triplingClockTwentySevenEarlyShallowPrice D.val ∧
      triplingPositiveNineteenWindowPrice i ≤ triplingClockTwentySevenEarlyShallowPrice D.val) := by decide

private theorem clock27LowResidueCases : ∀ r : Fin 486, r.val % 162 = 73 →
    r.val = 73 ∨ r.val = 235 ∨ r.val = 397 := by decide

private theorem clock27EarlyMixedEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 6)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v)
    (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1) (hbudget : triplingClockTwentySevenEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 6561 * v) := by
  have hb : 131072 * v ≤ b :=
    (Nat.mul_le_mul_right v (clock27EarlyWindowBudget ⟨D, by omega⟩ hlo).1).trans hbudget
  by_cases hD2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 73 := triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv
      (by decide) (by decide) (by decide)
    have hm : (v % 486) % 162 = 73 := by rwa [Nat.mod_mod_of_dvd v (by decide : 162 ∣ 486)]
    have hcases := clock27LowResidueCases ⟨v % 486, Nat.mod_lt v (by decide)⟩ hm
    have hb₂ : 13000000 * v ≤ b := by rwa [show triplingClockTwentySevenEarlyShallowPrice 2 = 13000000 by decide] at hbudget
    rcases hcases with h | h | h
    · exact clock27EarlyChart hp hW clock27Low73Checked h hb₂ hbelow
    · exact clock27EarlyChart hp hW clock27Low235Checked h hb₂ hbelow
    · exact clock27EarlyChart hp hW clock27Low397Checked h hb₂ hbelow
  by_cases hD3 : D = 3
  · subst D
    have hb₃ : 4194304 * v ≤ b := by rwa [show triplingClockTwentySevenEarlyShallowPrice 3 = 4194304 by decide] at hbudget
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 55 := triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv
        (by decide) (by decide) (by decide)
      exact clock27EarlyChart hp hW clock27Low55Checked hr hb₃ hbelow
    · have hr : v % 486 = 433 := triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv
        (by decide) (by decide) (by decide)
      exact clock27EarlyChart hp hW clock27Low433Checked hr hb₃ hbelow
  by_cases hD4 : D = 4
  · subst D
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have hr : v % 1458 = 1135 := triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv
        (by decide) (by decide) (by decide)
      exact clock27EarlyChart hp hW clock27ToMixed1135Checked hr hb hbelow
    · have hr : v % 1458 = 973 := triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv
        (by decide) (by decide) (by decide)
      exact clock27EarlyChart hp hW (clock27CommonMixedChecked (by decide)) hr hb hbelow
  by_cases hD5 : D = 5
  · subst D
    rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
    · have hr : v % 4374 = 4213 := triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv
        (by decide) (by decide) (by decide)
      exact clock27EarlyChart hp hW clock27ToMixed4213Checked hr hb hbelow
    · have hr : v % 4374 = 1783 := triplingUpperCofactorResidue_of_admissibleBase hshape hadm hv
        (by decide) (by decide) (by decide)
      exact clock27EarlyChart hp hW clock27ToMixed1783Checked hr hb hbelow
  have hr : v % 1458 = 811 :=
    triplingUpperCofactorResidue (m := 6) (r := 811) (by omega) (by decide) hshape hv (by decide)
  exact clock27EarlyChart hp hW (clock27CommonMixedChecked (by decide)) hr hb hbelow

/-- At a cofactor congruent to one modulo nine, the short positive window
can finish with its long 19/170 comparison into the next pure phase. -/
theorem triplingPositive_nextPureFromNineteen_of_modNineOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i v : ℕ} (hi : 7 ≤ i) (hv : Odd v) (h9 : v % 9 = 1)
    (hbudget : triplingPositiveNineteenWindowPrice i * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ (i + 1) * v) ↔ P (3 ^ i * v) := by
  let m := i - 5
  let c := triplingPositiveNineteenBase m 0 v
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hform : c = 19 + 2 ^ 14 * (3 ^ m * v) := rfl
  have h16 : c % 16 = 3 := by rw [hform]; omega
  have avoid16 {j R : ℕ} (hd : 16 ∣ j) (hR : 3 ≠ R % 16) : c % j ≠ R :=
    fundedAffineAvoidResidue hd (by rw [h16]; exact hR)
  have h4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 16), h16]; decide
  have h81 : c % 81 ≠ 1 ∧ c % 81 ≠ 64 := by
    by_cases h : 3 ≤ m
    · have h27 : c % 27 = 19 := by
        obtain ⟨z, hz⟩ := (show 27 ∣ (3 : ℕ) ^ m from Nat.pow_dvd_pow 3 h)
        rw [hform, hz, show 19 + 2 ^ 14 * (27 * z * v) = 19 + 27 * (2 ^ 14 * (z * v)) by ring,
          Nat.add_mul_mod_self_left]
      exact ⟨fundedAffineAvoidResidue (by decide : 27 ∣ 81) (by rw [h27]; decide),
        fundedAffineAvoidResidue (by decide : 27 ∣ 81) (by rw [h27]; decide)⟩
    · have he : m = 2 := by omega
      have hs := (((show Nat.ModEq 9 v 1 from h9).mul_left' 9).mul_left (2 ^ 14)).add_left 19
      change (19 + 2 ^ 14 * (9 * v)) % 81 = (19 + 2 ^ 14 * (9 * 1)) % 81 at hs
      rw [hform, he, show (3 : ℕ) ^ 2 = 9 by decide, hs]
      decide
  have h1 : c % 4782969 ≠ 1 := fundedAffineAvoidResidue (by decide : 81 ∣ 4782969) h81.1
  have h17 : c % 4782969 ≠ 4782952 := fundedAffineAvoidResidue (by decide : 81 ∣ 4782969)
    (by simpa only [show (4782952 : ℕ) % 81 = 64 by decide] using h81.2)
  have hw := fundedAffineNumericalWeight hW h4 (avoid16 (by decide) (by decide))
    (avoid16 (by decide) (by decide)) (avoid16 (by decide) (by decide))
    (avoid16 (by decide) (by decide)) (avoid16 (by decide) (by decide)) h1 h17
    (avoid16 (by decide) (by decide))
  have hsize : c ≤ (19 + 2 ^ 14 * 3 ^ m) * v := by
    rw [hform, add_mul, mul_assoc]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
  have hlt := hsize.trans_lt (Nat.mul_lt_mul_of_pos_right
    (by omega : 19 + 2 ^ 14 * 3 ^ m < 20 + 2 ^ 14 * 3 ^ m) hv.pos)
  have hcost : W c < W b := hw.trans_lt (hlt.trans_le
    (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))
  have h := triplingPositive_nineteenBridge hp hm (by decide : (0 : ℕ) ≤ 1) hv hcost hbelow
  have hi5 : m + 5 = i := by dsimp [m]; omega
  have hi6 : m + 4 + 0 + 2 = i + 1 := by omega
  simpa only [triplingMixedPhaseLabel, ite_true, Nat.sub_zero, one_ne_zero, ite_false, hi5, hi6] using h.symm

private theorem clock27EarlyComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v)
    (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1) (hbudget : triplingClockTwentySevenEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (3 ^ triplingClockTwentySevenEarlyShallowIndex D * v) := by
  have hB := clock27EarlyWindowBudget ⟨D, by omega⟩ hlo
  by_cases hD : D ≤ 6
  · let i := triplingClockTwentySevenEarlyShallowIndex D
    have hI := hB.2 hD
    have hi : 7 ≤ i := hI.1
    have h18 : v % 18 = 1 :=
      triplingUpperCofactorResidue (m := 2) (r := 1) hlo (by decide) hshape hv (by decide)
    have h9 : v % 9 = 1 := by rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 18), h18]
    have hentry := clock27EarlyMixedEntry hp hW hlo hD hphase hshape hv hadm hbudget hbelow
    have hwindow := triplingPositive_mixedWindowFromNineteen hp hW (a := 6) (z := i - 1) hv
      (by decide) (by omega) (Or.inr ⟨by rw [h9]; decide, by rw [h9]; decide⟩)
      ((Nat.mul_le_mul_right v hI.2.1).trans hbudget) hbelow
    have hfinal := triplingPositive_nextPureFromNineteen_of_modNineOne hp hW hi hv h9
      ((Nat.mul_le_mul_right v hI.2.2).trans hbudget) hbelow
    have hstep : P (2 + 6561 * v) ↔ P (2 + 3 ^ (i + 1) * v) := by
      simpa only [show 3 ^ (6 + 2 : ℕ) = 6561 by decide,
        show i - 1 + 2 = i + 1 by omega] using hwindow
    exact hentry.trans (hstep.trans hfinal)
  have h811 : v % 1458 = 811 :=
    triplingUpperCofactorResidue (m := 6) (r := 811) (by omega) (by decide) hshape hv (by decide)
  have hb : 131072 * v ≤ b := (Nat.mul_le_mul_right v hB.1).trans hbudget
  have h5 : P v ↔ P (243 * v) := by
    simpa only [zero_add] using clock27EarlyChart hp hW (A := 0) (C := 243)
      (by rw [Nat.add_zero]; exact clock27PureFiveChecked) h811 hb hbelow
  have h4 : P v ↔ P (81 * v) := by
    simpa only [zero_add] using clock27EarlyChart hp hW (A := 0) (C := 81)
      (by rw [Nat.add_zero]; exact clock27PureFourChecked) h811 hb hbelow
  have h3 : P v ↔ P (27 * v) := by
    simpa only [zero_add] using clock27EarlyChart hp hW (A := 0) (C := 27)
      (by rw [Nat.add_zero]; exact clock27PureThreeChecked) h811 hb hbelow
  have hDlo : 7 ≤ D := by omega
  interval_cases D <;> first | exact h5 | exact h4 | exact h3

private theorem clock27EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 27 0 (triplingClockTwentySevenEarlyShallowIndex D.val + 1) 1 1 := by decide

theorem triplingClockTwentySevenEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) :
    shortcutStep^[27] u = 1 + 3 ^ (triplingClockTwentySevenEarlyShallowIndex D + 1) * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (27 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  have h := clock27EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (by omega : 0 ≤ D) hx h.1 h.2

theorem triplingAgreement_of_clockTwentySevenEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 27 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 27 * v by positivity)) hshape
  let i := triplingClockTwentySevenEarlyShallowIndex D
  have hleft := (clock27EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock27EarlyLabel hp (triplingClockTwentySevenEarlyShallowLanding hlo hhi hshape))
  have hcmp := clock27EarlyComparison hp hW hlo hhi hphase hshape hv hadm (clock27EarlyBudget hlo hhi hphase hshape) hbelow
  have hlabel : P (1 + 3 ^ (i + 1) * v) ↔ P (3 ^ i * v) := by
    simpa only [pow_zero, one_mul, Nat.zero_mod, triplingMixedPhaseLabel, ite_true] using
      (triplingRationalBridgePhase hp (X := v) (n := 0) (E := i + 1) (i := i) hv (by simp))
  exact hleft.trans (hlabel.trans
    (hcmp.symm.trans (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 27) hphase hshape).symm))

#print axioms triplingAgreement_of_fundedAffineCheck
#print axioms triplingPositive_nextPureFromNineteen_of_modNineOne
#print axioms triplingClockTwentySevenEarlyShallowLanding
#print axioms triplingAgreement_of_clockTwentySevenEarlyShallow

end CollatzConjecture
