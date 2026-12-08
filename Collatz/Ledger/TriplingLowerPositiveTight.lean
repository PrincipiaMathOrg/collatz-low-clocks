import Collatz.Ledger.TriplingLowerPositiveProfiles
import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 700

private theorem lowerTightLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The lower replay works with the exact protected price and the actual profile clocks. -/
theorem triplingAgreement_of_lowerPositiveProtectedWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D δ u s t : ℕ} (profile : TriplingLowerPositiveUpperProfile (D + δ)) (hδ : δ ≤ 1)
    (hphase : D = d + 2 ∨ D = d + 3) (hu : u = 3 ^ δ + 2 ^ s * t) (ht : Odd t)
    (hL : 5 * δ ≤ s) (hR : profile.a + profile.clock ≤ s)
    (hi : 13 ≤ (s - 5 * δ) / 2 + 2 * δ - 1)
    (hj : 13 ≤ (s - profile.a - profile.clock) / 2 + (D + profile.odds) - 1)
    (hprice : triplingPositiveMixedProxy
      (max ((s - 5 * δ) / 2 + 2 * δ - 1) ((s - profile.a - profile.clock) / 2 + (D + profile.odds) - 1)) t
      < 2 ^ d * u)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  let x := s - 5 * δ
  let y := s - profile.a - profile.clock
  let i := x / 2 + 2 * δ - 1
  let j := y / 2 + (D + profile.odds) - 1
  let v := profile.seed + 2 ^ (s - profile.a) * (3 ^ D * t)
  have hs : shortcutStep^[5 * δ] (3 ^ δ) = 1 ∧ shortcutSlope (5 * δ) (3 ^ δ) = 3 ^ (2 * δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hl : shortcutStep^[5 * δ] u = 1 + 2 ^ x * (3 ^ (2 * δ) * t) := by
    rw [hu, show s = 5 * δ + x by dsimp [x]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, hs.1, hs.2]
    ring
  have hr : shortcutStep^[profile.clock] v = 1 + 2 ^ y * (3 ^ (D + profile.odds) * t) := by
    dsimp only [v]
    rw [show s - profile.a = profile.clock + y by dsimp [y]; omega, pow_add, mul_assoc,
      shortcutIterate_add_pow, profile.destination, profile.slope, pow_add]
    ring
  have hvl : 3 ^ D * u = 1 + 2 ^ profile.a * v := by
    rw [hu, mul_add, ← pow_add, profile.factor]
    dsimp only [v]
    rw [show (2 : ℕ) ^ s = 2 ^ profile.a * 2 ^ (s - profile.a) by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    ring
  have hlower := (lowerTightLabel hp hl).trans
    (triplingRationalBridgePhase hp (i := i) ht (by dsimp [i]; change 13 ≤ i at hi; omega))
  have hupper := (lowerTightLabel hp hr).trans
    (triplingRationalBridgePhase hp (i := j) ht (by dsimp [j]; change 13 ≤ j at hj; omega))
  have hwindow := triplingPositive_protectedPhaseWindow hp hW (i := i) (j := j) (e := x % 2) (f := y % 2)
    hi hj (by omega) (by omega) ht hprice hbelow
  have huPos : 0 < u := by rw [hu]; positivity
  exact (lowerTightLabel hp (shortcutFork_halvings d u)).trans
    (hlower.trans (hwindow.trans (hupper.symm.trans
      (triplingUpperHalving_upperLabel hp huPos profile.a_min hphase hvl).symm)))

private def lowerTightPhaseBound (M a c o s : ℕ) : ℕ :=
  max (s / 2 - 1) ((s - a - c) / 2 + M + o - 1)

private structure LowerTightProfile (M : ℕ) where
  reference : TriplingLowerPositiveUpperProfile M
  fits : reference.a + reference.clock ≤ 303
  minimum : 13 ≤ (303 - reference.a - reference.clock) / 2 + (M - 1) + reference.odds - 1
  oddPrice : triplingPositiveMixedProxy
    (lowerTightPhaseBound M reference.a reference.clock reference.odds 303) 1 < 2 ^ (303 + (M - 4))
  evenPrice : triplingPositiveMixedProxy
    (lowerTightPhaseBound M reference.a reference.clock reference.odds 304) 1 < 2 ^ (304 + (M - 4))

/-- The clocks and slopes of the existing finite upper replays. The seeds are computed from the depth. -/
private def lowerTightSchedule : ℕ → ℕ × ℕ × ℕ
  | 2 => (3, 0, 0)
  | 4 => (4, 4, 1)
  | 6 => (3, 59, 33)
  | 8 => (5, 19, 7)
  | 10 => (3, 29, 10)
  | 12 => (4, 85, 44)
  | 14 => (3, 86, 42)
  | 16 => (6, 64, 28)
  | 18 => (3, 124, 62)
  | 20 => (4, 93, 41)
  | 22 => (3, 170, 87)
  | 24 => (5, 271, 150)
  | 26 => (3, 254, 136)
  | 28 => (4, 215, 110)
  | 30 => (3, 254, 132)
  | 32 => (7, 250, 130)
  | 34 => (3, 300, 157)
  | 36 => (4, 299, 155)
  | 38 => (3, 300, 153)
  | 40 => (5, 298, 151)
  | 42 => (3, 300, 149)
  | _ => (0, 0, 0)

private def lowerTightScheduleValid (M : ℕ) : Prop :=
  let (a, c, o) := lowerTightSchedule M
  let r := (3 ^ M - 1) / 2 ^ a
  3 ^ M = 1 + 2 ^ a * r ∧ 0 < r ∧ 2 ≤ a ∧ a ≤ 7 ∧ c ≤ 300 ∧
    2 * (M + o) ≤ a + c + 79 ∧ shortcutStep^[c] r = 1 ∧ shortcutSlope c r = 3 ^ o ∧
    a + c ≤ 303 ∧ 13 ≤ (303 - a - c) / 2 + (M - 1) + o - 1 ∧
    triplingPositiveMixedProxy (lowerTightPhaseBound M a c o 303) 1 < 2 ^ (303 + (M - 4)) ∧
    triplingPositiveMixedProxy (lowerTightPhaseBound M a c o 304) 1 < 2 ^ (304 + (M - 4))

private instance (M : ℕ) : Decidable (lowerTightScheduleValid M) := by
  unfold lowerTightScheduleValid
  split
  infer_instance

private theorem lowerTightSchedule_verified {M : ℕ} (hmin : 2 ≤ M) (hmax : M ≤ 42)
    (he : Even M) : lowerTightScheduleValid M := by
  have hm := Nat.even_iff.mp he
  interval_cases M <;> first | decide | norm_num at hm

private def lowerTightProfileOfSchedule (M : ℕ) (h : lowerTightScheduleValid M) : LowerTightProfile M := by
  unfold lowerTightScheduleValid at h
  split at h
  rename_i a c o he
  obtain ⟨hfac, hpos, hamin, hamax, hcmax, hgap, hdest, hslope, hfit, hidx, hodd, heven⟩ := h
  exact ⟨⟨a, _, c, o, hfac, hpos, hamin, hamax, hcmax, hgap, hdest, hslope⟩, hfit, hidx, hodd, heven⟩

private theorem lowerTightPrice {M s t : ℕ} (p : LowerTightProfile M) (hM : 2 ≤ M)
    (hs : 303 ≤ s) (ht : 0 < t) :
    triplingPositiveMixedProxy (lowerTightPhaseBound M p.reference.a p.reference.clock p.reference.odds s) t
      < 2 ^ (s + (M - 4)) * t := by
  let S := if s % 2 = 0 then 304 else 303
  let k := (s - S) / 2
  let J := lowerTightPhaseBound M p.reference.a p.reference.clock p.reference.odds S
  have hS : 303 ≤ S := by dsimp [S]; split_ifs <;> decide
  have hsEq : s = S + 2 * k := by dsimp only [S, k]; split_ifs <;> omega
  have hreach := p.fits
  have hJ : 9 ≤ J := (show 9 ≤ S / 2 - 1 by omega).trans (le_max_left _ _)
  have hincrease : lowerTightPhaseBound M p.reference.a p.reference.clock p.reference.odds s = J + k := by
    dsimp only [J, lowerTightPhaseBound]
    omega
  have hbase : triplingPositiveMixedProxy J 1 < 2 ^ (S + (M - 4)) := by
    dsimp only [J, S]
    split_ifs
    · exact p.evenPrice
    · exact p.oddPrice
  rw [hincrease]
  unfold triplingPositiveMixedProxy at hbase ⊢
  rw [show J + k - 9 = (J - 9) + k by omega, pow_add]
  let Q := (2 : ℕ) ^ 24 * 3 ^ (J - 9)
  have hv : 0 < (4 : ℕ) ^ k * t := by positivity
  have hslope : 3 ^ k * t ≤ (4 : ℕ) ^ k * t := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide) _)
  have h172 : 172 ≤ 172 * (4 ^ k * t) := by
    simpa only [mul_one] using Nat.mul_le_mul_left 172 hv
  calc
    _ = 172 + Q * (3 ^ k * t) := by dsimp [Q]; ring
    _ ≤ (172 + Q) * (4 ^ k * t) := by rw [add_mul]; exact Nat.add_le_add h172 (Nat.mul_le_mul_left _ hslope)
    _ < 2 ^ (S + (M - 4)) * (4 ^ k * t) := Nat.mul_lt_mul_of_pos_right (by simpa [Q] using hbase) hv
    _ = _ := by
      rw [show s + (M - 4) = (S + (M - 4)) + 2 * k by omega,
        pow_add (2 : ℕ) (S + (M - 4)) (2 * k), pow_mul]
      ring

/-- The whole positive lower strip is covered above its maximum actual reference clock. -/
def TriplingLowerPositiveTightCovered (b : ℕ) : Prop :=
  ∃ d D δ u s t : ℕ, d ≤ 39 ∧ δ ≤ 1 ∧ (D = d + 2 ∨ D = d + 3) ∧ Even (D + δ) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ s * t ∧ Odd t ∧ 303 ≤ s

theorem triplingAgreement_of_lowerPositiveTightCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPositiveTightCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, s, t, hd, hδ, hphase, hEven, rfl, hu, ht, hs⟩ := hc
  let M := D + δ
  have hmin : 2 ≤ M := by dsimp [M]; omega
  have hmax : M ≤ 42 := by have h := Nat.even_iff.mp hEven; dsimp [M]; omega
  let p := lowerTightProfileOfSchedule M (lowerTightSchedule_verified hmin hmax hEven)
  let r := p.reference
  let i := (s - 5 * δ) / 2 + 2 * δ - 1
  let j := (s - r.a - r.clock) / 2 + (D + r.odds) - 1
  have hClock : r.a + r.clock ≤ s := p.fits.trans hs
  have hi : 13 ≤ i := by dsimp [i]; omega
  have hj : 13 ≤ j := by
    have hj := p.minimum
    change 13 ≤ (303 - r.a - r.clock) / 2 + (M - 1) + r.odds - 1 at hj
    dsimp only [i, j, M] at hj ⊢
    omega
  have hidx : max i j ≤ lowerTightPhaseBound M r.a r.clock r.odds s := by
    dsimp only [i, j, M, lowerTightPhaseBound]
    omega
  have hmono : triplingPositiveMixedProxy (max i j) t ≤
      triplingPositiveMixedProxy (lowerTightPhaseBound M r.a r.clock r.odds s) t := by
    unfold triplingPositiveMixedProxy
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))) _
  have hfinal : 2 ^ (s + (M - 4)) * t ≤ 2 ^ d * u := by
    have hpow : (2 : ℕ) ^ (M - 4) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega)
    have hsBound : (2 : ℕ) ^ s * t ≤ u := by
      rw [hu]
      exact Nat.le_add_left _ _
    rw [add_comm s, pow_add, mul_assoc]
    exact Nat.mul_le_mul hpow hsBound
  have hprice := hmono.trans_lt ((lowerTightPrice p hmin hs ht.pos).trans_le hfinal)
  exact triplingAgreement_of_lowerPositiveProtectedWindow hp hW r hδ hphase hu ht
    (by omega) hClock hi hj hprice hbelow

#print axioms triplingAgreement_of_lowerPositiveProtectedWindow
#print axioms triplingAgreement_of_lowerPositiveTightCovered

end CollatzConjecture
