import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture

set_option maxRecDepth 12000

private theorem lateOffsetOdd_of_path {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w seed stride index anchor cap : ℕ} {finish : ℕ × ℕ} {path : List EarlySignedStep}
    (hpath : earlySignedCheck ⟨cap * seed, cap * stride⟩ ⟨9 * seed + 8, 9 * stride⟩
      anchor finish ⟨3 * seed + 11, 3 * stride⟩ path = true)
    (hw : w = seed + stride * index) (hprice : cap * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * w + 11) ↔ P (9 * w + 8) := by
  have hcost : (⟨cap * seed, cap * stride⟩ : EarlySignedAffine).value index ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hw]
    exact hprice
  rw [hw, show 3 * (seed + stride * index) + 11 = (3 * seed + 11) + (3 * stride) * index by ring,
      show 9 * (seed + stride * index) + 8 = (9 * seed + 8) + (9 * stride) * index by ring]
  exact earlySignedCheck_sound hp hW hpath index hcost hbelow

/-- Four comparisons suffice at the ternary precision fixed by the late
clock-84 profiles. The anchor is `111 + 729 * k`. -/
private def lateOffsetOddPath : List EarlySignedStep := [
  ⟨11976, 14, 0, 4, false, 1, 14, true⟩,
  ⟨23871, 15, 0, 4, false, 14, 15, true⟩,
  ⟨21684, 15, 0, 4, false, 15, 15, true⟩,
  ⟨10770, 14, 0, 2, false, 15, 14, true⟩
]

private theorem lateOffsetOddPath_checked :
    earlySignedCheck ⟨2 ^ 27 * 2009, 2 ^ 27 * 13122⟩ ⟨9 * 2009 + 8, 9 * 13122⟩
      111 (14, 1) ⟨3 * 2009 + 11, 3 * 13122⟩ lateOffsetOddPath = true := by decide

/-- Clock 84 at odd cofactor and the forced ternary precision. -/
theorem triplingLateClockOffsetOdd {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hmod : w % 6561 = 2009) (hodd : Odd w) (hprice : 2 ^ 27 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * w + 11) ↔ P (9 * w + 8) := by
  have hw : w = 2009 + 13122 * (w / 13122) := by
    have hquot := Nat.mod_add_div w 6561
    have hparity := Nat.odd_iff.mp hodd
    omega
  exact lateOffsetOdd_of_path hp hW lateOffsetOddPath_checked hw hprice hbelow

/-- At modulus 729 the same return uses a thirteen-comparison path. The
anchor is `275 + 729 * k`. -/
private def lateOffsetOddWidePath : List EarlySignedStep := [
  ⟨4772, 11, 0, 4, true, 1, 11, true⟩,
  ⟨2980, 10, 0, 3, false, 11, 10, true⟩,
  ⟨185, 6, 0, 0, false, 10, 6, true⟩,
  ⟨2881, 10, 0, 2, true, 6, 10, true⟩,
  ⟨1445, 9, 0, 2, true, 10, 9, true⟩,
  ⟨11650, 12, 0, 4, true, 9, 12, true⟩,
  ⟨119606, 15, 0, 4, false, 12, 15, true⟩,
  ⟨1868, 9, 0, 3, true, 15, 9, true⟩,
  ⟨129812, 15, 0, 4, true, 9, 15, true⟩,
  ⟨1856, 11, 0, 4, false, 15, 11, true⟩,
  ⟨3631, 12, 0, 4, false, 11, 12, true⟩,
  ⟨3334, 12, 0, 3, false, 12, 12, true⟩,
  ⟨410, 9, 0, 3, true, 12, 9, true⟩
]

private theorem lateOffsetOddWidePath_checked :
    earlySignedCheck ⟨2 ^ 28 * 551, 2 ^ 28 * 1458⟩ ⟨9 * 551 + 8, 9 * 1458⟩
      275 (9, 1) ⟨3 * 551 + 11, 3 * 1458⟩ lateOffsetOddWidePath = true := by decide

/-- The entire normalized odd lane also closes under the weaker residue
assumption `w % 729 = 551`. -/
theorem triplingLateClockOffsetOddWide {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hmod : w % 729 = 551) (hodd : Odd w) (hprice : 2 ^ 28 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (3 * w + 11) ↔ P (9 * w + 8) := by
  have hw : w = 551 + 1458 * (w / 1458) := by
    have hquot := Nat.mod_add_div w 729
    have hparity := Nat.odd_iff.mp hodd
    omega
  exact lateOffsetOdd_of_path hp hW lateOffsetOddWidePath_checked hw hprice hbelow

#print axioms triplingLateClockOffsetOdd
#print axioms triplingLateClockOffsetOddWide

end CollatzConjecture
