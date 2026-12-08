import Collatz.Ledger.TriplingUpperHalvingDepthZero
import Collatz.Ledger.TriplingUpperHalvingProfiles
import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 600

private theorem upperEvenLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k a x : ℕ} (h : shortcutStep^[k] a = x) : P a ↔ P x := by
  subst x
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem upperEvenCapWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i j e f v : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (he : e ≤ 1) (hf : f ≤ 1) (hv : Odd v)
    (hprice : 1048576 * (1 + 12 * (3 ^ (max i j - 1) * v)) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i e) ↔ P (triplingMixedPhaseLabel v j f) := by
  have hl := triplingRationalBridgePhase hp (n := 2 * (i + 1) + e) (E := 0) (i := i) hv (by omega)
  have hr := triplingRationalBridgePhase hp (n := 2 * (j + 1) + f) (E := 0) (i := j) hv (by omega)
  rw [show (2 * (i + 1) + e) % 2 = e by omega, pow_zero, one_mul] at hl
  rw [show (2 * (j + 1) + f) % 2 = f by omega, pow_zero, one_mul] at hr
  have hs (k a : ℕ) (hk : 2 ≤ k) : 2 ^ (2 * (k + 1) + a) * v =
      4 ^ (k - 1 + 2) * (2 ^ a * (3 ^ 0 * v)) := by
    rw [pow_add, pow_mul, show k - 1 + 2 = k + 1 by omega, pow_zero, one_mul]
    ring
  rw [hs i e hi] at hl
  rw [hs j f hj] at hr
  have hm : max (i - 1 + 0) (j - 1 + 0) = max i j - 1 := by omega
  have hcap := triplingMixedPositiveEndpointsWithTightBudget hp hW
    (j := j - 1) (k := i - 1) (E := 0) (E' := 0) (by omega) (by omega) he hf hv
    (by rwa [hm]) hbelow
  exact hl.symm.trans (hcap.trans hr)

/-- Spend the full cap only below the protected window. Above index thirteen,
the 19 and 172 anchors supply all positive-phase comparisons at their numerical prices. -/
theorem triplingPositive_hybridPhaseWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b i j e f v : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (he : e ≤ 1) (hf : f ≤ 1) (hv : Odd v)
    (hcap : 1048576 * (1 + 12 * (3 ^ 12 * v)) < W b)
    (hproxy : triplingPositiveMixedProxy (max (max 13 i) (max 13 j)) v < b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel v i e) ↔ P (triplingMixedPhaseLabel v j f) := by
  have hlow (k a : ℕ) (hk : 2 ≤ k) (ha : a ≤ 1) :
      P (triplingMixedPhaseLabel v k a) ↔ P (triplingMixedPhaseLabel v (max 13 k) a) := by
    by_cases h : 13 ≤ k
    · rw [max_eq_right h]
    · rw [max_eq_left (by omega : k ≤ 13)]
      exact upperEvenCapWindow hp hW hk (by decide) ha ha hv
        (by rwa [max_eq_right (by omega : k ≤ 13)]) hbelow
  have hhigh := triplingPositive_protectedPhaseWindow hp hW (le_max_left 13 i) (le_max_left 13 j)
    he hf hv hproxy hbelow
  exact (hlow i e hi he).trans (hhigh.trans (hlow j f hj hf).symm)

/-- Indices after replaying the lower rational reference and the even phase-three helper. -/
def triplingUpperEvenLeftIndex (D g : ℕ) : ℕ :=
  (g - triplingUpperHalvingClock D) / 2 + triplingUpperHalvingExcess D - 1

def triplingUpperEvenRightIndex (g : ℕ) : ℕ := (g - 41) / 2 - 1

private def upperEvenWindowIndex (D g : ℕ) : ℕ :=
  max (max 13 (triplingUpperEvenLeftIndex D g)) (max 13 (triplingUpperEvenRightIndex g))

/-- The two linear comparison budgets tested at the two parity bases. -/
def TriplingUpperEvenHelperBudget (d D g : ℕ) : Prop :=
  3 ^ D * (1048576 * (1 + 12 * 3 ^ 12)) ≤ 2 ^ (d + g) ∧
  3 ^ D * triplingPositiveMixedProxy (upperEvenWindowIndex D g) 1 ≤ 2 ^ (d + g)

private instance (d D g : ℕ) : Decidable (TriplingUpperEvenHelperBudget d D g) := by
  unfold TriplingUpperEvenHelperBudget
  infer_instance

private theorem upperEvenNumericalPrice {d D u g v cost : ℕ}
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hcost : 3 ^ D * cost ≤ 2 ^ (d + g) * v) :
    cost < 2 ^ d * u := by
  have hb : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + g) * v := calc
    _ = 2 ^ d * (3 ^ D * u) := by ring
    _ = _ := by rw [hshape, pow_add]; ring
  have hlt : 3 ^ D * cost < 3 ^ D * (2 ^ d * u) := by
    rw [hb]
    have : 0 < (2 : ℕ) ^ d := by positivity
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

private theorem upperEvenHelperPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (hc32 : c % 32 = 6) (hc81 : c % 81 = 37) : W c ≤ c := by
  have hav (m r : ℕ) (hm : 32 ∣ m) (hr : r % 32 ≠ 6) : c % m ≠ r := by
    intro h
    have he := congrArg (fun n : ℕ => n % 32) h
    rw [Nat.mod_mod_of_dvd c hm, hc32] at he
    exact hr he.symm
  have ht (r : ℕ) (hr : r % 81 ≠ 37) : c % 4782969 ≠ r := by
    intro h
    have he := congrArg (fun n : ℕ => n % 81) h
    rw [Nat.mod_mod_of_dvd c (show 81 ∣ 4782969 by decide), hc81] at he
    exact hr he.symm
  have hc4 : c % 4 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 4 ∣ 32), hc32]; decide
  have h16 : c % 16 ≠ 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 16 ∣ 32), hc32]; decide
  have he : extendedTriplingWeight c = c := by
    simp [extendedTriplingWeight, ht 1 (by decide), ht 4782952 (by decide), h16,
      hav 8192 2031 (by decide) (by decide), hav 1099511627776 0 (by decide) (by decide),
      hav 1099511627776 1099511627775 (by decide) (by decide),
      hav 1099511627776 1099511627768 (by decide) (by decide),
      hav 1099511627776 1099511627759 (by decide) (by decide)]
  exact hW.2.2 c he (Or.inl hc4) (hav 262144 194543 (by decide) (by decide))

private theorem upperEvenHelperResidue {D u g v : ℕ} (hD : 7 ≤ D) (hg : 36 ≤ g)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) : (2 ^ (g - 36) * v) % 2187 = 1592 := by
  let Y := (2 : ℕ) ^ (g - 36) * v
  have hY : 2 ^ 36 * Y = 2 ^ g * v := by
    dsimp only [Y]
    rw [← mul_assoc, ← pow_add, show 36 + (g - 36) = g by omega]
  have hd : 2187 ∣ 3 ^ D * u := (show (2187 : ℕ) ∣ 3 ^ D from Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [hshape, ← hY] at hm
  have hrel : Nat.ModEq 2187 (2 ^ 36 * Y) (2 ^ 36 * 1592) := by
    rw [Nat.ModEq, show (2 : ℕ) ^ 36 * 1592 % 2187 = 2186 by decide]
    omega
  have hc : Nat.Coprime 2187 (2 ^ 36) := (by decide : Nat.Coprime 2187 2).pow_right _
  have h := hrel.cancel_left_of_coprime hc
  simpa [Nat.ModEq] using h

/-- Once the helper comparison is funded, replay both lower references and
connect their positive phases in the hybrid window. -/
theorem triplingAgreement_of_upperEvenHelperWithPaidReplay {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v a : ℕ} (hD : 2 ≤ D) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hv : Odd v)
    (hg : 47 ≤ g) (hclock : triplingUpperHalvingClock D ≤ g)
    (hi : 2 ≤ triplingUpperEvenLeftIndex D g) (hj : 2 ≤ triplingUpperEvenRightIndex g)
    (haV : 27 * a = 1 + 2 ^ (g - 36) * v)
    (hpaid : P (2 * a) ↔ P (9 * (2 * a) - 1)) (hbudget : TriplingUpperEvenHelperBudget d D g)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let c := 2 * a
  let b := (2 : ℕ) ^ d * u
  have hbLow : b ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
  have haPos : 0 < a := by omega
  have huPos : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ g * v by positivity)) hshape
  have hUpper := triplingUpperHalving_upperLabel hp huPos (by omega) hphase hshape
  have hUpperC : P (9 * c - 1) ↔ P v := by
    have h := triplingUpperHalving_upperLabel hp haPos (h := 1) (d := 3) (g := g - 36)
      (by omega) (Or.inl rfl) (show 3 ^ 3 * a = 1 + 2 ^ (g - 36) * v from haV)
    simpa only [c, pow_one] using h
  let t := triplingUpperHalvingClock D
  let E := triplingUpperHalvingExcess D
  let i := triplingUpperEvenLeftIndex D g
  let j := triplingUpperEvenRightIndex g
  have hp₃ : TriplingUpperHalvingLanding 3 5 0 := ⟨19, 16, by decide, by decide, by decide, by decide⟩
  obtain ⟨profile⟩ := triplingUpperHalving_landing (by omega) hmax
  have hleftRun : shortcutStep^[t] u = 1 + 2 ^ (g - t) * (3 ^ E * v) :=
    triplingUpperHalving_lift profile (by rwa [show t + (g - t) = g by omega])
  have hrightRun : shortcutStep^[5] a = 1 + 2 ^ (g - 41) * v := by
    simpa only [pow_zero, one_mul] using triplingUpperHalving_lift hp₃ (H := g - 41)
      (by rw [show 5 + (g - 41) = g - 36 by omega]; exact haV)
  have hleftPhase := triplingRationalBridgePhase hp (n := g - t) (E := E) (i := i) hv
    (by dsimp only [i, triplingUpperEvenLeftIndex, t, E] at hi ⊢; omega)
  have hrightPhase := triplingRationalBridgePhase hp (n := g - 41) (E := 0) (i := j) hv
    (by dsimp only [j, triplingUpperEvenRightIndex] at hj ⊢; omega)
  simp only [pow_zero, one_mul] at hrightPhase
  have hLeft := (upperEvenLabel hp (shortcutFork_halvings d u)).trans
    ((upperEvenLabel hp hleftRun).trans hleftPhase)
  have hRight : P c ↔ P (triplingMixedPhaseLabel v j ((g - 41) % 2)) :=
    (upperEvenLabel hp (shortcutFork_halvings 1 a)).trans
      ((upperEvenLabel hp hrightRun).trans hrightPhase)
  have hlinCap : 1048576 * (1 + 12 * (3 ^ 12 * v)) ≤ (1048576 * (1 + 12 * 3 ^ 12)) * v := by
    have h : 1 + 12 * (3 ^ 12 * v) ≤ (1 + 12 * 3 ^ 12) * v := by
      rw [Nat.add_mul, one_mul, mul_assoc]
      exact Nat.add_le_add_right hv.pos _
    simpa only [mul_assoc] using Nat.mul_le_mul_left 1048576 h
  have hbudgetCap : 1048576 * (1 + 12 * (3 ^ 12 * v)) < W b := by
    apply (upperEvenNumericalPrice hshape ?_).trans_le hbLow
    exact (Nat.mul_le_mul_left _ hlinCap).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hbudget.1)
  let I := upperEvenWindowIndex D g
  have hlinProxy : triplingPositiveMixedProxy I v ≤ triplingPositiveMixedProxy I 1 * v := by
    simp only [triplingPositiveMixedProxy, Nat.add_mul, mul_one, mul_assoc]
    exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 172 hv.pos) _
  have hbudgetProxy : triplingPositiveMixedProxy I v < b := by
    apply upperEvenNumericalPrice hshape
    exact (Nat.mul_le_mul_left _ hlinProxy).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hbudget.2)
  have hparity (x : ℕ) : x % 2 ≤ 1 := by have := Nat.mod_lt x (by decide : 0 < 2); omega
  have hpath := triplingPositive_hybridPhaseWindow hp hW hi hj (hparity (g - t))
    (hparity (g - 41)) hv hbudgetCap hbudgetProxy hbelow
  exact hLeft.trans (hpath.trans (hRight.symm.trans (hpaid.trans (hUpperC.trans hUpper.symm))))

/-- Move the same upper cofactor to depth one with a protected even helper. -/
theorem triplingAgreement_of_upperEvenHelperWithBudget {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hD : 7 ≤ D) (hmax : D ≤ 42) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hv : Odd v)
    (hg : 47 ≤ g) (hclock : triplingUpperHalvingClock D ≤ g)
    (hi : 2 ≤ triplingUpperEvenLeftIndex D g) (hj : 2 ≤ triplingUpperEvenRightIndex g)
    (hsmall : 4 * 3 ^ (D - 3) ≤ 2 ^ (d + 36)) (hbudget : TriplingUpperEvenHelperBudget d D g)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let Y := (2 : ℕ) ^ (g - 36) * v
  let a := 59 + 81 * (Y / 2187)
  let c := 2 * a
  have hY0 : Y % 2187 = 1592 := upperEvenHelperResidue hD (by omega) hshape
  have hYpos : 0 < Y := by have := hv.pos; dsimp [Y]; positivity
  have haV : 27 * a = 1 + Y := by
    have hm := Nat.mod_add_div Y 2187
    rw [hY0] at hm
    dsimp only [a]
    omega
  have hcV : 27 * c = 2 * (1 + Y) := by dsimp [c]; omega
  have hc81 : c % 81 = 37 := by dsimp only [c, a]; omega
  have hc9 : c % 9 = 1 := by rw [← Nat.mod_mod_of_dvd c (by decide : 9 ∣ 81), hc81]
  have hY16 : Y % 16 = 0 := Nat.mod_eq_zero_of_dvd
    ((show (16 : ℕ) ∣ 2 ^ (g - 36) from Nat.pow_dvd_pow 2 (by omega : 4 ≤ g - 36)).trans
      (dvd_mul_right _ _))
  have hc32 : c % 32 = 6 := by
    have hm : Nat.ModEq 32 (27 * c) (27 * 6) := by rw [Nat.ModEq, hcV]; omega
    exact hm.cancel_left_of_coprime (by decide)
  have hcNum : 3 ^ D * c ≤ 2 ^ (d + g) * v := calc
    _ = 3 ^ (D - 3) * (27 * c) := by
      have he : (3 : ℕ) ^ D = 3 ^ (D - 3) * 27 := by
        rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ D)]
      rw [he]
      ring
    _ ≤ (4 * 3 ^ (D - 3)) * Y := by
      rw [hcV, show (4 * 3 ^ (D - 3)) * Y = 3 ^ (D - 3) * (4 * Y) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 ^ (d + 36) * Y := Nat.mul_le_mul_right _ hsmall
    _ = _ := by
      dsimp only [Y]
      rw [← mul_assoc, ← pow_add, show d + 36 + (g - 36) = d + g by omega]
  let b := (2 : ℕ) ^ d * u
  have hbLow : b ≤ W b := (extendedTriplingWeight_ge _).trans (hW.1 _)
  have hcPrice := (upperEvenHelperPrice hW hc32 hc81).trans_lt
    ((upperEvenNumericalPrice hshape hcNum).trans_le hbLow)
  have hpaid := hbelow c (by dsimp [c]; positivity) hc9 hcPrice
  exact triplingAgreement_of_upperEvenHelperWithPaidReplay hp hW (by omega) hmax hphase hshape hv
    hg hclock hi hj haV hpaid hbudget hbelow

private theorem upperEvenHelperResidue243 {D u g v : ℕ} (hD : 5 ≤ D) (hg : 36 ≤ g)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) : (2 ^ (g - 36) * v) % 243 = 134 := by
  let Y := (2 : ℕ) ^ (g - 36) * v
  have hY : 2 ^ 36 * Y = 2 ^ g * v := by
    dsimp only [Y]
    rw [← mul_assoc, ← pow_add, show 36 + (g - 36) = g by omega]
  have hd : 243 ∣ 3 ^ D * u := (show (243 : ℕ) ∣ 3 ^ D from Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [hshape, ← hY] at hm
  have hrel : Nat.ModEq 243 (2 ^ 36 * Y) (2 ^ 36 * 134) := by
    rw [Nat.ModEq, show (2 : ℕ) ^ 36 * 134 % 243 = 242 by decide]
    omega
  exact hrel.cancel_left_of_coprime ((by decide : Nat.Coprime 243 2).pow_right 36)

/-- For phases five and six the even helper is small enough to pay at the
full cap, so only the admissibility modulus 243 is needed. -/
theorem triplingAgreement_of_upperEvenHelperSmallPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u g v : ℕ} (hD : 5 ≤ D) (hmax : D ≤ 6) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hv : Odd v)
    (hg : 47 ≤ g) (hclock : triplingUpperHalvingClock D ≤ g)
    (hi : 2 ≤ triplingUpperEvenLeftIndex D g) (hj : 2 ≤ triplingUpperEvenRightIndex g)
    (hbudget : TriplingUpperEvenHelperBudget d D g)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let Y := (2 : ℕ) ^ (g - 36) * v
  let a := 5 + 9 * (Y / 243)
  let c := 2 * a
  have hr : Y % 243 = 134 := upperEvenHelperResidue243 hD (by omega) hshape
  have haV : 27 * a = 1 + Y := by
    have hm := Nat.mod_add_div Y 243
    rw [hr] at hm
    dsimp only [a]
    omega
  have hc9 : c % 9 = 1 := by dsimp only [c, a]; omega
  have hYpos : 0 < Y := by have := hv.pos; dsimp [Y]; positivity
  have hsmall : 4194304 * 3 ^ (D - 3) ≤ 2 ^ (d + 36) := by
    have hcases : D = 5 ∨ D = 6 := by omega
    rcases hcases with rfl | rfl <;> rcases hphase with hh | hh
    · obtain rfl : d = 3 := by omega
      decide
    · obtain rfl : d = 2 := by omega
      decide
    · obtain rfl : d = 4 := by omega
      decide
    · obtain rfl : d = 3 := by omega
      decide
  have hnum : 3 ^ D * (1048576 * c) ≤ 2 ^ (d + g) * v := calc
    _ = 1048576 * (3 ^ (D - 3) * (27 * c)) := by
      rw [show (3 : ℕ) ^ D = 3 ^ (D - 3) * 27 by
        rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ D)]]
      ring
    _ ≤ (4194304 * 3 ^ (D - 3)) * Y := by
      rw [show 27 * c = 2 * (1 + Y) by dsimp [c]; omega]
      rw [show (4194304 * 3 ^ (D - 3)) * Y = 1048576 * (3 ^ (D - 3) * (4 * Y)) by ring]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 2 ^ (d + 36) * Y := Nat.mul_le_mul_right _ hsmall
    _ = _ := by
      dsimp only [Y]
      rw [← mul_assoc, ← pow_add, show d + 36 + (g - 36) = d + g by omega]
  have hcost : W c < W (2 ^ d * u) := (hW.2.1 c).trans_lt
    ((upperEvenNumericalPrice hshape hnum).trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _)))
  exact triplingAgreement_of_upperEvenHelperWithPaidReplay hp hW (by omega) (by omega) hphase hshape hv
    hg hclock hi hj haV (hbelow c (by dsimp [c, a]; positivity) hc9 hcost) hbudget hbelow

/-- The smallest precision allowed by the clock, the two phase indices,
and the capped part of the price. The protected price is checked at both parities. -/
def triplingUpperEvenHelperThreshold (d D : ℕ) : ℕ :=
  max 47 (max (triplingUpperHalvingClock D + 2 * (3 - triplingUpperHalvingExcess D))
    (Nat.log2 (3 ^ D * (1048576 * (1 + 12 * 3 ^ 12)) - 1) + 1 - d))

private abbrev UpperEvenHelperReady (d D : ℕ) : Prop :=
  let G := triplingUpperEvenHelperThreshold d D
  47 ≤ G ∧ triplingUpperHalvingClock D ≤ G ∧ 2 ≤ triplingUpperEvenLeftIndex D G ∧
    2 ≤ triplingUpperEvenRightIndex G ∧ 4 * 3 ^ (D - 3) ≤ 2 ^ (d + 36) ∧
    TriplingUpperEvenHelperBudget d D G ∧ TriplingUpperEvenHelperBudget d D (G + 1) ∧ G ≤ 77

private theorem upperEvenHelperReadyRows : ∀ D : Fin 41, ∀ phase : Bool,
    5 ≤ D.val → UpperEvenHelperReady (D.val - 3 + phase.toNat) D.val := by decide

private theorem upperEvenHelperReady_of_phase {d D : ℕ} (hD : 5 ≤ D) (hmax : D ≤ 40)
    (hphase : D = d + 2 ∨ D = d + 3) : UpperEvenHelperReady d D := by
  rcases hphase with h | h
  · have hd : D - 3 + true.toNat = d := by simp; omega
    simpa only [hd] using upperEvenHelperReadyRows ⟨D, by omega⟩ true hD
  · have hd : D - 3 + false.toNat = d := by simp; omega
    simpa only [hd] using upperEvenHelperReadyRows ⟨D, by omega⟩ false hD

private theorem upperEvenHelperStep {d D g : ℕ} (hg : 47 ≤ g) (ht : triplingUpperHalvingClock D ≤ g)
    (hi : 2 ≤ triplingUpperEvenLeftIndex D g) (h : TriplingUpperEvenHelperBudget d D g) :
    TriplingUpperEvenHelperBudget d D (g + 2) := by
  have hL : triplingUpperEvenLeftIndex D (g + 2) = triplingUpperEvenLeftIndex D g + 1 := by
    dsimp [triplingUpperEvenLeftIndex] at hi ⊢
    omega
  have hR : triplingUpperEvenRightIndex (g + 2) = triplingUpperEvenRightIndex g + 1 := by
    dsimp [triplingUpperEvenRightIndex]
    omega
  let I := upperEvenWindowIndex D g
  have hI : 13 ≤ I := (le_max_left _ _).trans (le_max_left _ _)
  have hI' : upperEvenWindowIndex D (g + 2) ≤ I + 1 := by
    dsimp only [upperEvenWindowIndex, I]
    rw [hL, hR]
    omega
  have hproxy : triplingPositiveMixedProxy (upperEvenWindowIndex D (g + 2)) 1 ≤
      3 * triplingPositiveMixedProxy I 1 := by
    have hp : (3 : ℕ) ^ (upperEvenWindowIndex D (g + 2) - 9) ≤ 3 ^ (I - 9 + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hp
    simpa only [triplingPositiveMixedProxy, mul_one] using
      (show 172 + 2 ^ 24 * 3 ^ (upperEvenWindowIndex D (g + 2) - 9) ≤
        3 * (172 + 2 ^ 24 * 3 ^ (I - 9)) by omega)
  have hpow : (2 : ℕ) ^ (d + (g + 2)) = 2 ^ (d + g) * 4 := by rw [← Nat.add_assoc, pow_add]; rfl
  constructor
  · rw [hpow]
    exact h.1.trans (Nat.le_mul_of_pos_right _ (by decide))
  · rw [hpow]
    apply (Nat.mul_le_mul_left (3 ^ D) hproxy).trans
    rw [show 3 ^ D * (3 * triplingPositiveMixedProxy I 1) = (3 ^ D * triplingPositiveMixedProxy I 1) * 3 by ring]
    exact (Nat.mul_le_mul_right 3 h.2).trans (Nat.mul_le_mul_left _ (by decide : 3 ≤ 4))

/-- The clock and two prices propagate to every higher precision in both parities. -/
theorem triplingUpperEvenHelperBudget_aboveThreshold {d D g : ℕ} (hD : 5 ≤ D) (hmax : D ≤ 40)
    (hphase : D = d + 2 ∨ D = d + 3) (hg : triplingUpperEvenHelperThreshold d D ≤ g) :
    TriplingUpperEvenHelperBudget d D g := by
  let G := triplingUpperEvenHelperThreshold d D
  obtain ⟨hg47, ht, hi, _, _, h0, h1, _⟩ := upperEvenHelperReady_of_phase hD hmax hphase
  have hg' : G ≤ g := hg
  have hiter (r : ℕ) (hr : G ≤ r) (hb : TriplingUpperEvenHelperBudget d D r) (k : ℕ) :
      TriplingUpperEvenHelperBudget d D (r + 2 * k) := by
    induction k with
    | zero => simpa using hb
    | succ k ih =>
      have hri : 2 ≤ triplingUpperEvenLeftIndex D (r + 2 * k) := by
        dsimp [triplingUpperEvenLeftIndex] at hi ⊢
        omega
      have hs := upperEvenHelperStep (hg := by omega) (ht := by omega) hri ih
      rwa [show r + 2 * k + 2 = r + 2 * (k + 1) by omega] at hs
  let k := (g - G) / 2
  have hr : g = G + 2 * k ∨ g = G + 1 + 2 * k := by dsimp [k]; omega
  rcases hr with h | h
  · rw [h]; exact hiter _ le_rfl h0 k
  · rw [h]; exact hiter _ (by omega) h1 k

theorem triplingUpperEvenHelperThreshold_le_77 {d D : ℕ} (hD : 5 ≤ D) (hmax : D ≤ 40)
    (hphase : D = d + 2 ∨ D = d + 3) : triplingUpperEvenHelperThreshold d D ≤ 77 :=
  (upperEvenHelperReady_of_phase hD hmax hphase).2.2.2.2.2.2.2

/-- A phase-by-phase upper cutoff with uniform maximum 77 over phases 5 through 40. -/
def TriplingUpperEvenHelperCovered (b : ℕ) : Prop :=
  ∃ d D u g v : ℕ, 5 ≤ D ∧ D ≤ 40 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    Odd v ∧ 3 ^ D * u = 1 + 2 ^ g * v ∧ triplingUpperEvenHelperThreshold d D ≤ g

theorem triplingAgreement_of_upperEvenHelperCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hb : TriplingUpperEvenHelperCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, g, v, hD, hmax, hphase, rfl, hv, hshape, hg⟩ := hb
  obtain ⟨hg47, ht, hi, hj, hsmall, _, _, _⟩ := upperEvenHelperReady_of_phase hD hmax hphase
  have hIg : 2 ≤ triplingUpperEvenLeftIndex D g := by
    dsimp [triplingUpperEvenLeftIndex] at hi ⊢
    omega
  have hJg : 2 ≤ triplingUpperEvenRightIndex g := by
    dsimp [triplingUpperEvenRightIndex] at hj ⊢
    omega
  by_cases hlarge : 7 ≤ D
  · exact triplingAgreement_of_upperEvenHelperWithBudget hp hW hlarge (by omega) hphase hshape hv
      (hg47.trans hg) (ht.trans hg) hIg hJg hsmall
      (triplingUpperEvenHelperBudget_aboveThreshold hD hmax hphase hg) hbelow
  · exact triplingAgreement_of_upperEvenHelperSmallPhase hp hW hD (by omega) hphase hshape hv
      (hg47.trans hg) (ht.trans hg) hIg hJg
      (triplingUpperEvenHelperBudget_aboveThreshold hD hmax hphase hg) hbelow

#print axioms triplingAgreement_of_upperEvenHelperWithPaidReplay
#print axioms triplingAgreement_of_upperEvenHelperSmallPhase
#print axioms triplingPositive_hybridPhaseWindow
#print axioms triplingAgreement_of_upperEvenHelperWithBudget
#print axioms triplingUpperEvenHelperThreshold_le_77
#print axioms triplingAgreement_of_upperEvenHelperCovered

end CollatzConjecture

