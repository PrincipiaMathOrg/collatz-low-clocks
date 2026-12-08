import Collatz.Ledger.TriplingLowerPhaseThirtyFour149LightRational
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149ShortSecondary

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 700

private theorem protectedSecondaryLabel {P : ℕ → Prop} (hp : ∀ a, P a ↔ P (shortcutStep a))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

def triplingPositiveFlatPhase (v k : ℕ) : ℕ :=
  triplingMixedPhaseLabel v (k / 2) (k % 2)

def triplingPositiveProtectedPhasePrice (z : ℕ) : ℕ :=
  20 + 2 ^ 15 * 3 ^ ((z - 1) / 2 - 4)

private theorem protectedSecondaryPriceMono {j z : ℕ} (hj : j ≤ z) :
    triplingPositiveProtectedPhasePrice j ≤ triplingPositiveProtectedPhasePrice z := by
  unfold triplingPositiveProtectedPhasePrice
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega))) _

/-- Every consecutive positive phase above index sixteen uses a unit-price
19/170 helper. One bound at the last phase funds both parity choices. -/
theorem triplingPositive_lightFlatWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v a z : ℕ} (hv : Odd v) (ha : 16 ≤ a) (haz : a ≤ z)
    (hbudget : triplingPositiveProtectedPhasePrice z * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingPositiveFlatPhase v a) ↔ P (triplingPositiveFlatPhase v z) := by
  have pay (m e : ℕ) (hm : 3 ≤ m) (he : e ≤ 1) (hz : m ≤ (z - 1) / 2 - 4) :
      W (triplingPositiveNineteenBase m e v) < W b := by
    let c := triplingPositiveNineteenBase m e v
    have hwc : W c = c := triplingPositive_nineteenLightWeight hW hm
    have hsize : c ≤ (19 + 2 ^ (14 + e) * 3 ^ m) * v := by
      dsimp only [c, triplingPositiveNineteenBase]
      rw [add_mul, mul_assoc]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hv.pos) le_rfl
    have hpowers : (2 : ℕ) ^ (14 + e) * 3 ^ m ≤ 2 ^ 15 * 3 ^ ((z - 1) / 2 - 4) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) hz)
    have hlt : 19 + 2 ^ (14 + e) * 3 ^ m < triplingPositiveProtectedPhasePrice z := by
      unfold triplingPositiveProtectedPhasePrice
      omega
    rw [show W (triplingPositiveNineteenBase m e v) = c from hwc]
    exact (hsize.trans_lt (Nat.mul_lt_mul_of_pos_right hlt hv.pos)).trans_le
      (hbudget.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have edge (k : ℕ) (hk : a ≤ k) (hkz : k < z) :
      P (triplingPositiveFlatPhase v k) ↔ P (triplingPositiveFlatPhase v (k + 1)) := by
    let i := k / 2
    by_cases he : k % 2 = 0
    · have hm : 3 ≤ i - 5 := by dsimp [i]; omega
      have h := triplingPositive_nineteenBridge hp (e := 1) (by omega : 2 ≤ i - 5)
        (by decide : (1 : ℕ) ≤ 1) hv (pay (i - 5) 1 hm (by decide) (by dsimp [i]; omega)) hbelow
      simpa only [triplingPositiveFlatPhase, show k / 2 = i from rfl, he,
        show (k + 1) / 2 = i by dsimp [i]; omega,
        show (k + 1) % 2 = 1 by omega, show i - 5 + 5 = i by omega,
        show i - 5 + 4 + 1 = i by omega, show (1 : ℕ) - 1 = 0 by decide] using h.symm
    · have ho : k % 2 = 1 := by omega
      have hm : 3 ≤ i - 4 := by dsimp [i]; omega
      have h := triplingPositive_nineteenBridge hp (e := 0) (by omega : 2 ≤ i - 4)
        (by decide : (0 : ℕ) ≤ 1) hv (pay (i - 4) 0 hm (by decide) (by dsimp [i]; omega)) hbelow
      simpa only [triplingPositiveFlatPhase, show k / 2 = i from rfl, ho,
        show (k + 1) / 2 = i + 1 by dsimp [i]; omega,
        show (k + 1) % 2 = 0 by omega, Nat.add_zero, show i - 4 + 5 = i + 1 by omega,
        show i - 4 + 4 = i by omega, show (1 : ℕ) - 0 = 1 by decide] using h.symm
  have chain (k : ℕ) (hk : a + k ≤ z) :
      P (triplingPositiveFlatPhase v a) ↔ P (triplingPositiveFlatPhase v (a + k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ]
      exact (ih (by omega)).trans (edge (a + k) (by omega) (by omega))
  simpa only [Nat.add_sub_of_le haz] using chain (z - a) (by omega)

private theorem protectedSecondaryTwoLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {v p m : ℕ} (hv : Odd v) (hp1 : 1 ≤ p) (hm : 1 ≤ (p - 1) / 2 + m) :
    P (2 + 2 ^ p * (3 ^ m * v)) ↔ P (triplingPositiveFlatPhase v (p - 1 + 2 * m - 2)) := by
  let a := p - 1
  let k := a + 2 * m - 2
  let i := a / 2 + m - 1
  have hshape : 2 + 2 ^ p * (3 ^ m * v) = 2 ^ 1 * (1 + 2 ^ a * (3 ^ m * v)) := by
    rw [show p = a + 1 by dsimp [a]; omega, pow_succ]
    ring
  have hleft : P (2 + 2 ^ p * (3 ^ m * v)) ↔ P (1 + 2 ^ a * (3 ^ m * v)) := by
    rw [hshape]
    exact protectedSecondaryLabel hp (shortcutFork_halvings _ _)
  have hright := triplingRationalBridgePhase hp (n := a) (E := m) (i := i) hv (by dsimp [i, a]; omega)
  have hphase : triplingPositiveFlatPhase v k = triplingMixedPhaseLabel v i (a % 2) := by
    unfold triplingPositiveFlatPhase
    rw [show k / 2 = i by dsimp [k, i, a]; omega, show k % 2 = a % 2 by dsimp [k, a]; omega]
  exact hleft.trans (by simpa only [show p - 1 + 2 * m - 2 = k from rfl, hphase] using hright)

/-- On the lift of reference two, the short upper references 20 and 56
give terminal phase offsets one and three. -/
theorem triplingShortSecondary_agreement_atTwoProtected {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b E n v : ℕ} (hE : E = 2 ∨ E = 3) (hn : 19 ≤ n) (hv : Odd v)
    (hbudget : triplingPositiveProtectedPhasePrice n * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 + 2 ^ n * v) ↔ P (3 ^ E * (2 + 2 ^ n * v) + 2) := by
  let k := if E = 2 then 5 else 13
  let o := if E = 2 then 1 else 5
  let z := n - k - 1 + 2 * (o + E) - 2
  have hk : k ≤ 13 := by dsimp [k]; split_ifs <;> decide
  have hclock : shortcutStep^[k] (3 ^ E * 2 + 2) = 2 ∧ shortcutSlope k (3 ^ E * 2 + 2) = 3 ^ o := by
    rcases hE with rfl | rfl <;> decide
  have hbound : n - 3 ≤ z ∧ z ≤ n := by
    rcases hE with rfl | rfl <;> simp only [z, o, k, ite_true, ite_false,
      show (3 : ℕ) ≠ 2 by decide] <;> omega
  have hshape : 3 ^ E * (2 + 2 ^ n * v) + 2 =
      (3 ^ E * 2 + 2) + 2 ^ k * (2 ^ (n - k) * (3 ^ E * v)) := by
    rw [show (2 : ℕ) ^ k * (2 ^ (n - k) * (3 ^ E * v)) = 2 ^ n * (3 ^ E * v) by
      rw [← mul_assoc, ← pow_add, show k + (n - k) = n by omega]]
    ring
  have hright : shortcutStep^[k] (3 ^ E * (2 + 2 ^ n * v) + 2) = 2 + 2 ^ (n - k) * (3 ^ (o + E) * v) := by
    rw [hshape, shortcutIterate_add_pow, hclock.1, hclock.2, pow_add]
    ring
  have hleftLabel : P (2 + 2 ^ n * v) ↔ P (triplingPositiveFlatPhase v (n - 3)) := by
    have h := protectedSecondaryTwoLabel hp (p := n) (m := 0) hv (by omega) (by omega)
    simpa only [pow_zero, one_mul, show n - 1 + 2 * 0 - 2 = n - 3 by omega] using h
  have hrightLabel := (protectedSecondaryLabel hp hright).trans
    (protectedSecondaryTwoLabel hp hv (by omega) (by omega))
  have hmid := triplingPositive_lightFlatWindow hp hW hv (by omega : 16 ≤ n - 3) hbound.1
    ((Nat.mul_le_mul_right v (protectedSecondaryPriceMono hbound.2)).trans hbudget) hbelow
  exact hleftLabel.trans (hmid.trans hrightLabel.symm)

private theorem protectedSecondaryCoefficient {h n : ℕ} (hh : 2 ≤ h) (hn : 3 * h + 30 ≤ n) :
    (2 ^ 16 * 3 ^ (n / 2 - 4)) * 3 ^ (h - 1) ≤ (2 : ℕ) ^ (n + h + 2) := by
  let k := n - (3 * h + 30)
  let p := n / 2 - 4
  have hm : 2 * (p + (h - 1)) ≤ 5 * h + 20 + k := by dsimp [p, k]; omega
  have hsquared : ((2 ^ 16 * 3 ^ p) * 3 ^ (h - 1)) ^ 2 ≤ ((2 : ℕ) ^ (n + h + 2)) ^ 2 := calc
    _ = 2 ^ 32 * 3 ^ (2 * (p + (h - 1))) := by
      rw [mul_assoc, ← pow_add, mul_pow, ← pow_mul (2 : ℕ) 16 2,
        ← pow_mul (3 : ℕ) (p + (h - 1)) 2, Nat.mul_comm (p + (h - 1)) 2]
    _ ≤ 2 ^ 32 * 3 ^ (5 * h + 20 + k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
    _ = (3 ^ 5) ^ h * ((2 ^ 32 * 3 ^ 20) * 3 ^ k) := by rw [pow_add, pow_add, pow_mul]; ring
    _ ≤ (2 ^ 8) ^ h * (2 ^ 64 * (2 ^ 2) ^ k) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by
      rw [← pow_mul (2 : ℕ) (n + h + 2) 2, show (n + h + 2) * 2 = 8 * h + 64 + 2 * k by dsimp [k]; omega,
        pow_add (2 : ℕ) (8 * h + 64) (2 * k), pow_add (2 : ℕ) (8 * h) 64,
        pow_mul (2 : ℕ) 8 h, pow_mul (2 : ℕ) 2 k]
      ring
  by_contra! hfail
  exact (not_lt_of_ge hsquared) (Nat.pow_lt_pow_left hfail (by decide))

theorem triplingShortSecondary_protectedFunding {E h n v w : ℕ} (hE : 2 ≤ E)
    (hh : 2 ≤ h) (hn : 3 * h + 30 ≤ n)
    (hshape : 3 ^ (h - 1) * w = 4 ^ (E - 1) * (2 + 2 ^ n * v) + 1) :
    triplingPositiveProtectedPhasePrice n * v ≤ 2 ^ h * w := by
  have hx : 2 ^ (n + 2) * v ≤ 3 ^ (h - 1) * w := by
    rw [pow_add, hshape]
    have hc : (4 : ℕ) ≤ 4 ^ (E - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < (4 : ℕ)) (by omega : 1 ≤ E - 1)
    calc
      _ = 4 * (2 ^ n * v) := by ring
      _ ≤ 4 ^ (E - 1) * (2 + 2 ^ n * v) := Nat.mul_le_mul hc (Nat.le_add_left _ _)
      _ ≤ _ := Nat.le_add_right _ _
  have hcost : (2 ^ 16 * 3 ^ (n / 2 - 4)) * v ≤ 2 ^ h * w := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ (n + 2))
    calc
      _ = (2 ^ 16 * 3 ^ (n / 2 - 4)) * (2 ^ (n + 2) * v) := by ring
      _ ≤ (2 ^ 16 * 3 ^ (n / 2 - 4)) * (3 ^ (h - 1) * w) := Nat.mul_le_mul_left _ hx
      _ = ((2 ^ 16 * 3 ^ (n / 2 - 4)) * 3 ^ (h - 1)) * w := by ring
      _ ≤ 2 ^ (n + h + 2) * w := Nat.mul_le_mul_right _ (protectedSecondaryCoefficient hh hn)
      _ = _ := by rw [show n + h + 2 = (n + 2) + h by omega, pow_add, mul_assoc]
  have hpower : (3 : ℕ) ^ ((n - 1) / 2 - 4) ≤ 3 ^ (n / 2 - 4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hcoef : triplingPositiveProtectedPhasePrice n ≤ 2 ^ 16 * 3 ^ (n / 2 - 4) := by
    have hpos : 1 ≤ (3 : ℕ) ^ (n / 2 - 4) := Nat.succ_le_of_lt (by positivity)
    have hp := Nat.mul_le_mul_left (2 ^ 15) hpower
    unfold triplingPositiveProtectedPhasePrice
    norm_num at hp ⊢
    omega
  exact (Nat.mul_le_mul_right _ hcoef).trans hcost

def TriplingLowerPhaseThirtyFour149ProtectedTwoCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w E n v : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ (E = 2 ∨ E = 3) ∧ 3 ^ (h - 1) * w = 4 ^ (E - 1) * (2 + 2 ^ n * v) + 1 ∧
    Odd v ∧ 3 * h + 30 ≤ n

theorem triplingAgreement_of_lowerPhaseThirtyFour149ProtectedTwoCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149ProtectedTwoCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, E, n, v, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hE, hshape, hv, hn⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  obtain ⟨hl, hr⟩ := triplingLowerPhaseThirtyFour149_shortSecondaryLabels hp hW
    hδ ht.pos hh hw hR hE hshape hbudget hbelow
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRle : 2 ^ h * w ≤ 2 ^ d * u := calc
    _ = triplingLowerPhaseThirtyFour149Neighbor δ t := hR.symm
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  have hprice := (triplingShortSecondary_protectedFunding (by omega : 2 ≤ E) hh hn hshape).trans hRle
  have hcompare := triplingShortSecondary_agreement_atTwoProtected hp hW hE (by omega : 19 ≤ n) hv hprice hbelow
  exact hl.trans (hcompare.symm.trans hr.symm)

#print axioms triplingPositive_lightFlatWindow
#print axioms triplingShortSecondary_agreement_atTwoProtected
#print axioms triplingShortSecondary_protectedFunding
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149ProtectedTwoCovered

end CollatzConjecture
