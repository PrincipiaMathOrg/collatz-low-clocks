import Collatz.Community.Ledger.Row314ClosedAboveTwoHeights

/-!
# Row 224, height four: the tower step on the classes `t ≡ 2 (mod 3)`

For `B = 1108 + 1152 * t` with `t = 3 * u + 2`, the smaller height-four value
`c = 1108 + 1152 * (2 * u + 1)` has the same shortcut orbit: seven steps from `B` and
eight steps from `c` both arrive at `80 + 81 * u`.  Since `c < B` at the same (lowest)
grade, agreement below `B` already pays `Q P c`.  So on these classes the open obligation
`Q P B` is exactly the single link `P (9 * c - 1) ↔ P (9 * B - 1)`.
-/

namespace CollatzConjecture.Row224HeightFourTower

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live live_of_cheap)
open ThreeHeightSixGateCertificates (Form value endpoint Safe safe_at)
open Row314ClosedAboveTwoHeights (weight)
open private endpoints_labels from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

private def large : Form := ⟨3412, 3456⟩
private def small : Form := ⟨2260, 2304⟩

private theorem meet : endpoint large 7 = endpoint small 8 := by
  decide +kernel

private theorem safe_large : Safe large := by
  decide +kernel

private theorem safe_small : Safe small := by
  decide +kernel

/-- On `t = 3 * u + 2`, the row 224 height-four obligation at `B = 1108 + 1152 * t` is
equivalent, under agreement below `B`, to one link between the two tripled companions. -/
theorem tower {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (u : ℕ)
    (below : TriplingAgreementBelowWith (weight L) P (1108 + 1152 * (3 * u + 2))) :
    Q P (1108 + 1152 * (3 * u + 2)) ↔
      (P (9 * (1108 + 1152 * (2 * u + 1)) - 1) ↔ P (9 * (1108 + 1152 * (3 * u + 2)) - 1)) := by
  have hB : value large u = 1108 + 1152 * (3 * u + 2) := by
    show 3412 + 3456 * u = _
    omega
  have hc : value small u = 1108 + 1152 * (2 * u + 1) := by
    show 2260 + 2304 * u = _
    omega
  obtain ⟨cheapB, _, _⟩ := safe_at safe_large u
  obtain ⟨cheapC, _, unit⟩ := safe_at safe_small u
  have b288 : value large u % 288 = 244 := by rw [hB]; omega
  have b128 : value large u % 128 ≠ 20 := by rw [hB]; omega
  have c288 : value small u % 288 = 244 := by rw [hc]; omega
  have c128 : value small u % 128 ≠ 20 := by rw [hc]; omega
  have bl : Live (value large u) := live_of_cheap cheapB (Or.inl b288)
  have cl : Live (value small u) := live_of_cheap cheapC (Or.inl c288)
  have gB : Row314ClosedAboveTwoHeights.grade (value large u) = 0 := by simp only [Row314ClosedAboveTwoHeights.grade, if_pos b288, if_pos b128]
  have gC : Row314ClosedAboveTwoHeights.grade (value small u) = 0 := by simp only [Row314ClosedAboveTwoHeights.grade, if_pos c288, if_pos c128]
  have lt : weight L (value small u) < weight L (value large u) := by
    rw [weight, ThreeRow224Price.at_live cl, ThreeRow224Price.at_live bl]
    show L ^ Row314ClosedAboveTwoHeights.grade (value small u) * value small u < L ^ Row314ClosedAboveTwoHeights.grade (value large u) * value large u
    rw [gB, gC, hB, hc, pow_zero, one_mul, one_mul]
    omega
  have cpos : 0 < value small u := by rw [hc]; omega
  rw [← hB] at below
  have paid : P (value small u) ↔ P (9 * value small u - 1) := below _ cpos unit lt
  obtain ⟨loB, _⟩ := endpoints_labels inv (f := large) (j := 7) (k := u)
    (by decide) (by decide)
  obtain ⟨loC, _⟩ := endpoints_labels inv (f := small) (j := 8) (k := u)
    (by decide) (by decide)
  rw [meet] at loB
  have same : P (value large u) ↔ P (value small u) := loB.trans loC.symm
  rw [← hB, ← hc]
  exact ⟨fun q => paid.symm.trans (same.symm.trans q), fun r => same.trans (paid.trans r)⟩

end CollatzConjecture.Row224HeightFourTower
