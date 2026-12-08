import Collatz.Ledger.TriplingG2G4PositiveReturn

namespace CollatzConjecture

open Function

private def scaledPositiveSeed (D : ℕ) : ℕ :=
  [29, 31, 21, 7, 13, 15, 5, 23][D % 8]!

private def scaledPositiveClock (x : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, clock, odds => (clock, odds)
  | fuel + 1, clock, odds =>
    if x = 1 then (clock, odds)
    else scaledPositiveClock (shortcutStep x) fuel (clock + 1) (odds + x % 2)

/-- Start from the normalized odd reference one, or five when one gives
a nonpositive upper seed. Multiplying by the fixed lower halving factor preserves its residue. -/
def triplingG2G4ScaledPositiveProfile (D S : ℕ) : TriplingG2G4PositiveProfile :=
  let seed := scaledPositiveSeed D
  let o := shortcutOddCount 5 seed
  let C := 32 * shortcutStep^[5] seed - 3 ^ o * seed
  let R := 2 ^ S * (if C ≤ 32 * 2 ^ S then 1 else 5)
  let q := D + 2 - o
  let U := (3 ^ q * (32 * R - C) + 11) / 16
  let (tl, ol) := scaledPositiveClock R 450 0 0
  let (tu, ou) := scaledPositiveClock U 450 0 0
  ⟨D, seed, o, C, R, U, tl, ol, tu, ou, 410⟩

private abbrev G2G4ScaledPositiveValid (D S : ℕ) : Prop :=
  let p := triplingG2G4ScaledPositiveProfile D S
  p.Valid ∧ p.offset ≤ 32 * p.lowerSeed ∧
    p.Budget (D - 3) p.minPrecision ∧ p.Budget (D - 3) (p.minPrecision + 1)

set_option maxRecDepth 45000 in
set_option maxHeartbeats 12000000 in
private theorem scaledPositiveProfile_valid :
    ∀ D : Fin 41, ∀ S : Fin 3, G2G4ScaledPositiveValid (D.val + 2) (S.val + 1) := by
  decide

/-- For one through three lower halvings, return near a positive odd reference
scaled by the exact power of two of that branch. -/
def TriplingG2G4ScaledPositiveCovered (b : ℕ) : Prop :=
  ∃ d D u S s w : ℕ, b = 2 ^ d * u ∧ 0 < u ∧ d ≤ 39 ∧ (D = d + 2 ∨ D = d + 3) ∧
    1 ≤ S ∧ S ≤ 3 ∧
    let p := triplingG2G4ScaledPositiveProfile D S
    u % 32 = p.seed ∧ p.minPrecision ≤ s ∧ Odd w ∧ shortcutStep^[5] u = p.lowerSeed + 2 ^ s * w

theorem triplingAgreement_of_g2G4ScaledPositiveCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingG2G4ScaledPositiveCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, u, S, s, w, rfl, hu, hd, hphase, hS, hS', hseed, hs, hw, hy⟩ := h
  let i : Fin 41 := ⟨D - 2, by omega⟩
  let j : Fin 3 := ⟨S - 1, by omega⟩
  have hi : i.val + 2 = D := by dsimp [i]; omega
  have hj : j.val + 1 = S := by dsimp [j]; omega
  have hvalid := scaledPositiveProfile_valid i j
  rw [hi, hj] at hvalid
  obtain ⟨hv, hoffset, hb0, hb1⟩ := hvalid
  let p := triplingG2G4ScaledPositiveProfile D S
  have hbudget := triplingG2G4PositiveBudget_of_parities p hv hs hb0 hb1
  have hbudget' : p.Budget d s := hbudget.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hprice := triplingG2G4PositivePrice hW p hv hseed hw.pos hy hoffset hbudget'
  exact triplingAgreement_of_g2G4PositiveReturnWithCost hp hW p hv hphase hu hseed hs hw hy hprice hbelow

#print axioms triplingAgreement_of_g2G4ScaledPositiveCovered

end CollatzConjecture
