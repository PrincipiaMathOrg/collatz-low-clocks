import Collatz.Ledger.TriplingClockTwentyEightShallowMiddle
import Collatz.Ledger.TriplingClockThirtyEarlyShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

private theorem clock28EarlyLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (he : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private def clock28AffineAvoid (c : EarlySignedAffine) (m r : ℕ) : Prop :=
  c.seed % Nat.gcd c.stride m ≠ r % Nat.gcd c.stride m

private instance (c : EarlySignedAffine) (m r : ℕ) : Decidable (clock28AffineAvoid c m r) := by
  unfold clock28AffineAvoid
  infer_instance

private theorem clock28AffineMod (c : EarlySignedAffine) {m : ℕ} (hm : m ∣ c.stride) (j : ℕ) :
    c.value j % m = c.seed % m := by
  have hz := Nat.mod_eq_zero_of_dvd (hm.trans (dvd_mul_right _ j))
  rw [EarlySignedAffine.value, Nat.add_mod, hz, add_zero, Nat.mod_mod]

private theorem clock28EarlyAvoid {c m n r : ℕ} (hm : n ∣ m) (hr : c % n ≠ r % n) :
    c % m ≠ r := by
  intro he
  apply hr
  rw [← he, Nat.mod_mod_of_dvd c hm]

private theorem clock28AffineAvoid_value {c : EarlySignedAffine} {m r : ℕ}
    (h : clock28AffineAvoid c m r) (j : ℕ) : c.value j % m ≠ r :=
  clock28EarlyAvoid (Nat.gcd_dvd_right c.stride m)
    (by rw [clock28AffineMod c (Nat.gcd_dvd_left c.stride m) j]; exact h)

private theorem clock28NumericalWeight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h4 : c % 4 ≠ 1) (h13 : c % 8192 ≠ 2031)
    (h0 : c % 1099511627776 ≠ 0) (h8 : c % 1099511627776 ≠ 1099511627768)
    (hb1 : c % 1099511627776 ≠ 1099511627775) (hb17 : c % 1099511627776 ≠ 1099511627759)
    (h1 : c % 4782969 ≠ 1) (h17 : c % 4782969 ≠ 4782952) (h18 : c % 262144 ≠ 194543) :
    W c ≤ c := by
  have he : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h13, clock28EarlyAvoid (m := 16) (r := 1)
      (by decide : 4 ∣ 16) h4, h1, h17, hb17, h8, hb1, h0, ite_false, one_mul]
  exact hW.2.2 c he (Or.inl h4) h18

/-- An exact affine comparison may spend ordinary price on a light helper
or use the certified ternary detours for an even helper. -/
private structure Clock28EarlyStep where
  helper : EarlySignedAffine
  reverse : Bool
  funded : Bool
  leftClock : ℕ
  rightClock : ℕ

private def clock28EarlyUpper (c : EarlySignedAffine) : EarlySignedAffine :=
  ⟨9 * c.seed - 1, 9 * c.stride⟩

private theorem clock28EarlyUpper_value {c : EarlySignedAffine} (hc : 0 < c.seed) (j : ℕ) :
    (clock28EarlyUpper c).value j = 9 * c.value j - 1 := by
  simp only [clock28EarlyUpper, EarlySignedAffine.value]
  rw [mul_assoc, mul_add]
  omega

private def Clock28EarlyStep.entry (s : Clock28EarlyStep) : EarlySignedAffine :=
  if s.reverse then clock28EarlyUpper s.helper else s.helper

private def Clock28EarlyStep.exit (s : Clock28EarlyStep) : EarlySignedAffine :=
  if s.reverse then s.helper else clock28EarlyUpper s.helper

private def Clock28EarlyStep.price (s : Clock28EarlyStep) : ℕ :=
  if s.funded then 512 else 1

private def Clock28EarlyStep.Payable (s : Clock28EarlyStep) (b : EarlySignedAffine) : Prop :=
  let c := s.helper
  0 < c.seed ∧ c.seed % 9 = 1 ∧ 9 ∣ c.stride ∧
    s.price * c.seed < b.seed ∧ s.price * c.stride ≤ b.stride ∧
    clock28AffineAvoid c 1099511627776 0 ∧ clock28AffineAvoid c 1099511627776 1099511627768 ∧
    (if s.funded then c.seed % 2 = 0 ∧ 2 ∣ c.stride else
      clock28AffineAvoid c 4 1 ∧ clock28AffineAvoid c 8192 2031 ∧
      clock28AffineAvoid c 1099511627776 1099511627775 ∧
      clock28AffineAvoid c 1099511627776 1099511627759 ∧
      clock28AffineAvoid c 4782969 1 ∧ clock28AffineAvoid c 4782969 4782952 ∧
      clock28AffineAvoid c 262144 194543)

private instance (s : Clock28EarlyStep) (b : EarlySignedAffine) : Decidable (s.Payable b) := by
  unfold Clock28EarlyStep.Payable
  infer_instance

private theorem clock28FundedEven {P : ℕ → Prop} {W : ℕ → ℕ}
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
    clock28EarlyAvoid hm (by omega)
  have hw := clock28NumericalWeight hW (avoid (by decide) (by decide)) (avoid (by decide) (by decide))
    h0 h8 (avoid (by decide) (by decide)) (avoid (by decide) (by decide)) h1 h17
    (avoid (by decide) (by decide))
  exact hbelow c hc hc9 (hw.trans_lt ((show c < b by omega).trans_le
    ((extendedTriplingWeight_ge b).trans (hW.1 b))))

private theorem clock28EarlyPay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : EarlySignedAffine} {step : Clock28EarlyStep} (hf : step.Payable b)
    {j target : ℕ} (hbudget : b.value j ≤ target) (hbelow : TriplingAgreementBelowWith W P target) :
    P (step.entry.value j) ↔ P (step.exit.value j) := by
  let c := step.helper
  obtain ⟨hc, h9, hs, hseed, hstride, h0, h8, hguard⟩ := hf
  have hb : step.price * c.value j < b.value j := by
    rw [EarlySignedAffine.value, EarlySignedAffine.value, mul_add, ← mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le hseed (Nat.mul_le_mul_right j hstride)
  have hcpos : 0 < c.value j := hc.trans_le (Nat.le_add_right _ _)
  have hc9 := (clock28AffineMod c hs j).trans h9
  have h0' := clock28AffineAvoid_value h0 j
  have h8' := clock28AffineAvoid_value h8 j
  have hpay : P (c.value j) ↔ P (9 * c.value j - 1) := by
    by_cases hfund : step.funded = true
    · obtain ⟨he, hd⟩ : c.seed % 2 = 0 ∧ 2 ∣ c.stride := by simpa only [hfund, ite_true] using hguard
      have h2 := (clock28AffineMod c hd j).trans he
      have hraw : 512 * c.value j < target := by
        have hf' : 512 * c.value j < b.value j := by simpa only [Clock28EarlyStep.price, hfund, ite_true] using hb
        exact hf'.trans_le hbudget
      exact clock28FundedEven hp hW hcpos h2 hc9 h0' h8' hraw hbelow
    · have hlight : clock28AffineAvoid c 4 1 ∧ clock28AffineAvoid c 8192 2031 ∧
          clock28AffineAvoid c 1099511627776 1099511627775 ∧
          clock28AffineAvoid c 1099511627776 1099511627759 ∧
          clock28AffineAvoid c 4782969 1 ∧ clock28AffineAvoid c 4782969 4782952 ∧
          clock28AffineAvoid c 262144 194543 := by
        simpa only [ite_eq_right hfund] using hguard
      obtain ⟨h4, h13, hud1, hud17, ht1, ht17, h18⟩ := hlight
      have hw := clock28NumericalWeight hW (clock28AffineAvoid_value h4 j)
        (clock28AffineAvoid_value h13 j) h0' h8' (clock28AffineAvoid_value hud1 j)
        (clock28AffineAvoid_value hud17 j) (clock28AffineAvoid_value ht1 j)
        (clock28AffineAvoid_value ht17 j) (clock28AffineAvoid_value h18 j)
      have hraw : c.value j < target := by
        have hf' : c.value j < b.value j := by simpa only [Clock28EarlyStep.price, ite_eq_right hfund, one_mul] using hb
        exact hf'.trans_le hbudget
      exact hbelow _ hcpos hc9 (hw.trans_lt (hraw.trans_le ((extendedTriplingWeight_ge target).trans (hW.1 target))))
  have hq := clock28EarlyUpper_value (c := c) hc j
  rw [← hq] at hpay
  cases hr : step.reverse
  · simpa only [Clock28EarlyStep.entry, Clock28EarlyStep.exit, hr, Bool.false_eq_true, ite_false, c] using hpay
  · simpa only [Clock28EarlyStep.entry, Clock28EarlyStep.exit, hr, ite_true, c] using hpay.symm

private def clock28EarlyCheck (b target : EarlySignedAffine) (finish : ℕ × ℕ) :
    EarlySignedAffine → List Clock28EarlyStep → Bool
  | start, [] => earlySignedCheck b target 0 finish start []
  | start, step :: rest =>
      (earlySignedCheck b step.entry 0 (step.leftClock, step.rightClock) start [] &&
        decide (step.Payable b)) && clock28EarlyCheck b target finish step.exit rest

private theorem clock28EarlyCheck_sound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b target start : EarlySignedAffine} {finish : ℕ × ℕ} {rows : List Clock28EarlyStep}
    (h : clock28EarlyCheck b target finish start rows = true)
    {j bound : ℕ} (hbudget : b.value j ≤ bound) (hbelow : TriplingAgreementBelowWith W P bound) :
    P (start.value j) ↔ P (target.value j) := by
  induction rows generalizing start with
  | nil => exact earlySignedCheck_sound hp hW h j hbudget hbelow
  | cons step rest ih =>
    change ((_ && _) && _) = true at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hj, hpay⟩, hrest⟩ := h
    exact (earlySignedCheck_sound hp hW hj j hbudget hbelow).trans
      ((clock28EarlyPay hp hW (of_decide_eq_true hpay) hbudget hbelow).trans (ih hrest))

private theorem clock28EarlyMixedChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v r s B : ℕ} {rows : List Clock28EarlyStep} {finish : ℕ × ℕ}
    (hcheck : clock28EarlyCheck ⟨B * r, B * s⟩ ⟨2187 * r + 2, 2187 * s⟩ finish ⟨r, s⟩ rows = true)
    (hr : v % s = r) (hbudget : B * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 2187 * v) := by
  let j := v / s
  have hv : v = r + s * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨B * r, B * s⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hbudget
  have h := clock28EarlyCheck_sound hp hW hcheck hb hbelow
  change P (r + s * j) ↔ P (2187 * r + 2 + (2187 * s) * j) at h
  rw [hv]
  convert h using 2
  ring

private theorem clock28Low77Checked :
    clock28EarlyCheck ⟨17915924 * 77, 17915924 * 486⟩ ⟨2187 * 77 + 2, 2187 * 486⟩
      (14, 0) ⟨77, 486⟩
      [⟨⟨373798, 2359296⟩, true, true, 0, 17⟩,
       ⟨⟨420526, 2654208⟩, false, false, 9, 6⟩] = true := by decide

private theorem clock28Low239Checked :
    clock28EarlyCheck ⟨17915924 * 239, 17915924 * 486⟩ ⟨2187 * 239 + 2, 2187 * 486⟩
      (16, 0) ⟨239, 486⟩
      [⟨⟨30592, 62208⟩, false, false, 0, 7⟩,
       ⟨⟨72514, 147456⟩, true, true, 0, 6⟩,
       ⟨⟨435088, 884736⟩, false, true, 2, 3⟩,
       ⟨⟨15663142, 31850496⟩, true, false, 11, 13⟩] = true := by decide

private theorem clock28Low401Checked :
    clock28EarlyCheck ⟨17915924 * 401, 17915924 * 486⟩ ⟨2187 * 401 + 2, 2187 * 486⟩
      (14, 0) ⟨401, 486⟩
      [⟨⟨51328, 62208⟩, false, false, 0, 7⟩,
       ⟨⟨3893320, 4718592⟩, true, true, 2, 13⟩,
       ⟨⟨2189998, 2654208⟩, false, true, 10, 6⟩] = true := by decide

private theorem clock28Low149Checked :
    clock28EarlyCheck ⟨5971988 * 149, 5971988 * 486⟩ ⟨2187 * 149 + 2, 2187 * 486⟩
      (18, 1) ⟨149, 486⟩
      [⟨⟨19072, 62208⟩, false, false, 0, 7⟩,
       ⟨⟨416633698, 1358954496⟩, true, false, 4, 20⟩,
       ⟨⟨312475267, 1019215872⟩, false, false, 14, 12⟩,
       ⟨⟨723322, 2359296⟩, true, true, 20, 16⟩,
       ⟨⟨19529866, 63700992⟩, false, false, 11, 11⟩] = true := by decide

private theorem clock28Low95Checked :
    clock28EarlyCheck ⟨5971988 * 95, 5971988 * 486⟩ ⟨2187 * 95 + 2, 2187 * 486⟩
      (16, 0) ⟨95, 486⟩
      [⟨⟨12160, 62208⟩, false, false, 0, 7⟩,
       ⟨⟨66409732, 339738624⟩, true, false, 5, 19⟩,
       ⟨⟨99614602, 509607936⟩, false, false, 5, 4⟩,
       ⟨⟨691768, 3538944⟩, true, true, 12, 8⟩,
       ⟨⟨230590, 1179648⟩, false, true, 8, 8⟩] = true := by decide

private theorem clock28M51013Checked :
    clock28EarlyCheck ⟨131072 * 1013, 131072 * 4374⟩ ⟨2187 * 1013 + 2, 2187 * 4374⟩
      (20, 0) ⟨1013, 4374⟩
      [⟨⟨129664, 559872⟩, false, false, 0, 7⟩,
       ⟨⟨39341008, 169869312⟩, true, false, 3, 16⟩,
       ⟨⟨39341026, 169869312⟩, false, false, 8, 8⟩] = true := by decide

private theorem clock28SixToSevenChecked :
    clock28EarlyCheck ⟨131072 * 41, 131072 * 162⟩ ⟨2187 * 41 + 2, 2187 * 162⟩
      (8, 0) ⟨729 * 41 + 2, 729 * 162⟩
      [⟨⟨3582676, 14155776⟩, false, false, 0, 18⟩,
       ⟨⟨850186, 3359232⟩, true, false, 10, 0⟩] = true := by decide

private def clock28CommonEntry (r s : ℕ) : List Clock28EarlyStep :=
  [⟨⟨128 * r, 128 * s⟩, false, false, 0, 7⟩,
   ⟨⟨46656 * r - 8, 46656 * s⟩, false, false, 4, 3⟩,
   ⟨⟨93312 * r - 17, 93312 * s⟩, false, false, 5, 6⟩,
   ⟨⟨131072 * r - 24, 131072 * s⟩, true, false, 2, 12⟩,
   ⟨⟨(16384 * r - 2) / 9, 16384 * s / 9⟩, true, false, 3, 0⟩,
   ⟨⟨(262144 * r + 124) / 3, 262144 * s / 3⟩, false, false, 3, 7⟩,
   ⟨⟨20736 * r + 10, 20736 * s⟩, true, false, 10, 0⟩]

private theorem clock28CommonEntryChecked {r : ℕ} (hr : r = 41 ∨ r = 203 ∨ r = 851) :
    clock28EarlyCheck ⟨131072 * r, 131072 * 1458⟩ ⟨2187 * r + 2, 2187 * 1458⟩
      (8, 0) ⟨r, 1458⟩ (clock28CommonEntry r 1458) = true := by
  rcases hr with rfl | rfl | rfl <;> decide

private theorem clock28CommonEntry1985Checked :
    clock28EarlyCheck ⟨131072 * 1985, 131072 * 4374⟩ ⟨2187 * 1985 + 2, 2187 * 4374⟩
      (8, 0) ⟨1985, 4374⟩ (clock28CommonEntry 1985 4374) = true := by decide

def triplingClockTwentyEightEarlyShallowExcess : ℕ → ℕ
  | 2 => 13 | 3 => 12 | 4 => 10 | 5 => 10 | 6 => 9
  | 7 => 7 | 8 => 7 | 9 => 6 | 10 => 5 | _ => 0

def triplingClockTwentyEightEarlyShallowPrice (D : ℕ) : ℕ :=
  if D = 2 then triplingPositiveNineteenMixedWindowPrice 11 else
  if D = 3 then triplingPositiveNineteenMixedWindowPrice 10 else
  if D ≤ 5 then 2 ^ 20 else if D = 6 then 2 ^ 18 else 2 ^ 17

private theorem clock28EarlyResidue {d D u v r : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v) (hadm : (2 ^ d * u) % 9 = 1) (hv : Odd v)
    (hr : r < 2 * 3 ^ (D + 2)) (hrodd : Odd r)
    (hcop : Nat.Coprime (3 ^ (D + 2)) (2 ^ (d + 28))) (hcop₂ : Nat.Coprime 2 (3 ^ (D + 2)))
    (htest : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 28) * r) (3 ^ D)) :
    v % (2 * 3 ^ (D + 2)) = r := by
  let k := (2 ^ d * u) / 9
  have hu : 2 ^ d * u = 1 + 9 * k := by
    dsimp [k]
    rw [← hadm]
    exact (Nat.mod_add_div _ _).symm
  have hprod : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 28) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  have hm : Nat.ModEq (3 ^ (D + 2)) (2 ^ d + 2 ^ (d + 28) * v) (3 ^ D) := by
    change (2 ^ d + 2 ^ (d + 28) * v) % (3 ^ (D + 2)) = 3 ^ D % (3 ^ (D + 2))
    rw [← hprod, hu, show 3 ^ D * (1 + 9 * k) = 3 ^ D + 3 ^ (D + 2) * k by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]
  have hternary := (Nat.ModEq.add_left_cancel' (2 ^ d) (hm.trans htest.symm)).cancel_left_of_coprime hcop
  have hparity : Nat.ModEq 2 v r := (Nat.odd_iff.mp hv).trans (Nat.odd_iff.mp hrodd).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop₂).mp ⟨hparity, hternary⟩
  change v % (2 * 3 ^ (D + 2)) = r % (2 * 3 ^ (D + 2)) at hboth
  rwa [Nat.mod_eq_of_lt hr] at hboth

private theorem clock28EarlyPriceCheck : ∀ D : Fin 11, 2 ≤ D.val →
    3 ^ D.val * triplingClockTwentyEightEarlyShallowPrice D.val ≤ 2 ^ (D.val - 3 + 28) := by decide

private theorem clock28EarlyBudget {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v) :
    triplingClockTwentyEightEarlyShallowPrice D * v ≤ 2 ^ d * u := by
  have hfixed := clock28EarlyPriceCheck ⟨D, by omega⟩ hlo
  have hcoef := hfixed.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show D - 3 + 28 ≤ d + 28 by omega))
  have hraw : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 28) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  rw [← mul_assoc, hraw]
  exact (Nat.mul_le_mul_right v hcoef).trans (Nat.le_add_left _ _)

private theorem clock28EarlyWindowBudget : ∀ D : Fin 11, 2 ≤ D.val →
    2 ^ 17 ≤ triplingClockTwentyEightEarlyShallowPrice D.val ∧
    triplingPositiveNineteenMixedWindowPrice (triplingClockTwentyEightEarlyShallowExcess D.val - 2) ≤
      triplingClockTwentyEightEarlyShallowPrice D.val := by decide

private theorem clock28LowResidueCases : ∀ r : Fin 486, r.val % 162 = 77 →
    r.val = 77 ∨ r.val = 239 ∨ r.val = 401 := by decide

private theorem clock28EarlyEntry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v)
    (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1) (hbudget : triplingClockTwentyEightEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P v ↔ P (2 + 2187 * v) := by
  have hb : 131072 * v ≤ b :=
    (Nat.mul_le_mul_right v (clock28EarlyWindowBudget ⟨D, by omega⟩ hlo).1).trans hbudget
  by_cases hD2 : D = 2
  · subst D
    have hd : d = 0 := by omega
    subst d
    have hr : v % 162 = 77 := clock28EarlyResidue hshape hadm hv
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have hm : (v % 486) % 162 = 77 := by rwa [Nat.mod_mod_of_dvd v (by decide : 162 ∣ 486)]
    have hcases := clock28LowResidueCases ⟨v % 486, Nat.mod_lt v (by decide)⟩ hm
    have hb₂ : 17915924 * v ≤ b := by
      rwa [show triplingClockTwentyEightEarlyShallowPrice 2 = 17915924 by decide] at hbudget
    rcases hcases with h | h | h
    · exact clock28EarlyMixedChart hp hW clock28Low77Checked h hb₂ hbelow
    · exact clock28EarlyMixedChart hp hW clock28Low239Checked h hb₂ hbelow
    · exact clock28EarlyMixedChart hp hW clock28Low401Checked h hb₂ hbelow
  by_cases hD3 : D = 3
  · subst D
    have hb₃ : 5971988 * v ≤ b := by
      rwa [show triplingClockTwentyEightEarlyShallowPrice 3 = 5971988 by decide] at hbudget
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · have hr : v % 486 = 149 := clock28EarlyResidue hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock28EarlyMixedChart hp hW clock28Low149Checked hr hb₃ hbelow
    · have hr : v % 486 = 95 := clock28EarlyResidue hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock28EarlyMixedChart hp hW clock28Low95Checked hr hb₃ hbelow
  by_cases hD4 : D = 4
  · subst D
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have hr : v % 1458 = 203 := clock28EarlyResidue hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock28EarlyMixedChart hp hW (clock28CommonEntryChecked (by decide)) hr hb hbelow
    · have hr : v % 1458 = 851 := clock28EarlyResidue hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock28EarlyMixedChart hp hW (clock28CommonEntryChecked (by decide)) hr hb hbelow
  by_cases hD5 : D = 5
  · subst D
    rcases (show d = 2 ∨ d = 3 by omega) with rfl | rfl
    · have hr : v % 4374 = 1013 := clock28EarlyResidue hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock28EarlyMixedChart hp hW clock28M51013Checked hr hb hbelow
    · have hr : v % 4374 = 1985 := clock28EarlyResidue hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      exact clock28EarlyMixedChart hp hW clock28CommonEntry1985Checked hr hb hbelow
  have hr : v % 1458 = 41 :=
    triplingUpperCofactorResidue (m := 6) (r := 41) (by omega) (by decide) hshape hv (by decide)
  exact clock28EarlyMixedChart hp hW (clock28CommonEntryChecked (by decide)) hr hb hbelow

private theorem clock28EarlySixToSeven {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hr : v % 162 = 41) (hbudget : 131072 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 729 * v) ↔ P (2 + 2187 * v) := by
  let j := v / 162
  have hv : v = 41 + 162 * j := by rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hb : (⟨131072 * 41, 131072 * 162⟩ : EarlySignedAffine).value j ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv]
    exact hbudget
  have h := clock28EarlyCheck_sound hp hW clock28SixToSevenChecked hb hbelow
  change P (729 * 41 + 2 + (729 * 162) * j) ↔ P (2187 * 41 + 2 + (2187 * 162) * j) at h
  rw [hv]
  convert h using 2 <;> ring

private theorem clock28EarlySevenToEight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 27 = 14 ∨ v % 27 = 23) (hbudget : 131072 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 7 * v) ↔ P (2 + 3 ^ 8 * v) := by
  let c := 34 + 98304 * v
  have hc : triplingPositiveThirtyFourBase v = c := by dsimp [c, triplingPositiveThirtyFourBase]; ring
  have h16 : c % 16 = 2 := by dsimp [c]; omega
  have h81 : c % 81 = 19 ∨ c % 81 = 73 := by
    dsimp [c]
    rcases hr with h | h
    · left; omega
    · right; omega
  have h9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81)]; omega
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hweight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (clock28EarlyAvoid (by decide : 81 ∣ 243) (by omega))
    (clock28EarlyAvoid (by decide : 81 ∣ 243) (by omega))
  have hcost : c < 131072 * v := by dsimp [c]; have := hv.pos; omega
  rw [← hc] at h9 hweight hcost
  exact triplingPositive_mixedFiveToSixFromThirtyFour hp hv h9
    (hweight.trans_lt (hcost.trans_le (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))) hbelow

private theorem clock28EarlyFiveToSix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hv : Odd v) (hr : v % 81 = 41) (hbudget : 131072 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 + 3 ^ 5 * v) ↔ P (2 + 3 ^ 6 * v) := by
  let c := 2 + 1024 * v
  have h16 : c % 16 = 2 := by dsimp [c]; omega
  have h81 : c % 81 = 28 := by dsimp [c]; omega
  have h9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), h81]
  have he : c % 2 = 0 := by rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 16), h16]
  have hweight := triplingEvenHelper_weight_of_residues hW he (by omega) (by omega)
    (clock28EarlyAvoid (by decide : 81 ∣ 243) (by omega))
    (clock28EarlyAvoid (by decide : 81 ∣ 243) (by omega))
  have hcost : c < 131072 * v := by dsimp [c]; have := hv.pos; omega
  exact triplingPositive_nextMixedFromTwo hp (i := 3) (by decide) hv h9
    (hweight.trans_lt (hcost.trans_le (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))))) hbelow

private theorem clock28EarlyComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v)
    (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1) (hbudget : triplingClockTwentyEightEarlyShallowPrice D * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P v ↔ P (2 + 3 ^ triplingClockTwentyEightEarlyShallowExcess D * v) := by
  have hbudget' := clock28EarlyWindowBudget ⟨D, by omega⟩ hlo
  have hb : 131072 * v ≤ b := (Nat.mul_le_mul_right v hbudget'.1).trans hbudget
  have he : P v ↔ P (2 + 3 ^ 7 * v) :=
    clock28EarlyEntry hp hW hlo hhi hphase hshape hv hadm hbudget hbelow
  have hr : v % 27 = 14 ∨ v % 27 = 23 := by
    by_cases hd2 : D = 2
    · subst D
      have hd : d = 0 := by omega
      subst d
      have h162 : v % 162 = 77 := clock28EarlyResidue hshape hadm hv
        (by decide) (by decide) (by decide) (by decide) (by decide)
      right
      rw [← Nat.mod_mod_of_dvd v (by decide : 27 ∣ 162), h162]
    · have h54 : v % 54 = 41 :=
        triplingUpperCofactorResidue (m := 3) (r := 41) (by omega) (by decide) hshape hv (by decide)
      left
      rw [← Nat.mod_mod_of_dvd v (by decide : 27 ∣ 54), h54]
  have h9 : v % 9 = 5 := by
    rw [← Nat.mod_mod_of_dvd v (by decide : 9 ∣ 27)]
    omega
  by_cases hwide : 8 ≤ triplingClockTwentyEightEarlyShallowExcess D
  · have h8 := clock28EarlySevenToEight hp hW hv hr hb hbelow
    have hwindow := triplingPositive_mixedWindowFromNineteen hp hW (a := 6)
      (z := triplingClockTwentyEightEarlyShallowExcess D - 2) hv (by decide) (by omega)
      (Or.inr ⟨by rw [h9]; decide, by rw [h9]; decide⟩)
      ((Nat.mul_le_mul_right v hbudget'.2).trans hbudget) hbelow
    exact he.trans (h8.trans (by simpa only [show triplingClockTwentyEightEarlyShallowExcess D - 2 + 2 =
      triplingClockTwentyEightEarlyShallowExcess D by omega] using hwindow))
  have hl : 7 ≤ D := by
    by_contra! h
    interval_cases D <;> simp [triplingClockTwentyEightEarlyShallowExcess] at hwide
  have h162 : v % 162 = 41 :=
    triplingUpperCofactorResidue (m := 4) (r := 41) (by omega) (by decide) hshape hv (by decide)
  have h81 : v % 81 = 41 := by rw [← Nat.mod_mod_of_dvd v (by decide : 81 ∣ 162), h162]
  have h6 := he.trans (clock28EarlySixToSeven hp hW h162 hb hbelow).symm
  have h5 := h6.trans (clock28EarlyFiveToSix hp hW hv h81 hb hbelow).symm
  interval_cases D <;> first | exact he | exact h6 | exact h5

private theorem clock28EarlyReference : ∀ D : Fin 11, 2 ≤ D.val →
    TriplingScaledClockReplay D.val 28 0 (triplingClockTwentyEightEarlyShallowExcess D.val) 2 1 := by decide

theorem triplingClockTwentyEightEarlyShallowLanding {D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10)
    (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v) :
    shortcutStep^[28] u = 2 + 3 ^ triplingClockTwentyEightEarlyShallowExcess D * v := by
  have hx : (3 : ℤ) ^ D * (u : ℤ) = 1 + 2 ^ (28 + 0 : ℕ) * (v : ℤ) := by exact_mod_cast hshape
  have h := clock28EarlyReference ⟨D, by omega⟩ hlo
  simpa only [pow_zero, one_mul] using triplingRationalReplay_scaled (by omega : 0 ≤ D) hx h.1 h.2

theorem triplingAgreement_of_clockTwentyEightEarlyShallow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hlo : 2 ≤ D) (hhi : D ≤ 10) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 28 * v) (hv : Odd v) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 28 * v by positivity)) hshape
  have hl := (clock28EarlyLabel hp (shortcutFork_halvings d u)).trans
    (clock28EarlyLabel hp (triplingClockTwentyEightEarlyShallowLanding hlo hhi hshape))
  have hcmp := clock28EarlyComparison hp hW hlo hhi hphase hshape hv hadm (clock28EarlyBudget hlo hhi hphase hshape) hbelow
  exact hl.trans (hcmp.symm.trans (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 28) hphase hshape).symm)

#print axioms triplingClockTwentyEightEarlyShallowLanding
#print axioms triplingAgreement_of_clockTwentyEightEarlyShallow

end CollatzConjecture
