import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Row314JointInteriorPaid

namespace CollatzConjecture.Row314R249Extra

open Row314TwoFamilyIndependentFootprints (Checked)

/-- The R249 family: `h h(w) = 206228204214598 + 1202315964973056 * w`. -/
def hh (w : ℕ) : ℕ := 206228204214598 + 1202315964973056 * w

/-- Caller form of the family: `parent (hh w) = 82 + 288 * hh w`. -/
theorem parent_hh (w : ℕ) :
    Row314CommonRank.parent (hh w) = 59393722813804306 + 346266997912240128 * w := by
  show 82 + 288 * hh w = _
  unfold hh
  ring

/-- Every caller in the 191-entry batch table is `370 mod 576` with slope
`0 mod 576`, while `parent (hh w)` is `82 mod 576`. -/
theorem batch_callers : ∀ C ∈ Row314DirectChainPriceTable.batch,
    C.caller.constant % 576 = 370 ∧ C.caller.slope % 576 = 0 := by
  decide +kernel

theorem noBatchCovered (w : ℕ) : ¬ Row314BatchPointed.BatchCovered (hh w) := by
  rintro ⟨C, hC, z, e⟩
  obtain ⟨hc, hs⟩ := batch_callers C hC
  obtain ⟨s', hs'⟩ := Nat.dvd_of_mod_eq_zero hs
  have h2 : C.caller.slope * z = 576 * (s' * z) := by rw [hs']; ring
  have hpar : (Row314CommonRank.parent (hh w)) % 576 = 82 := by
    rw [parent_hh]
    omega
  rw [e] at hpar
  unfold ThreeHeightSixGateCertificates.value at hpar
  omega

theorem noCovered (w : ℕ) : ¬ Row314CentreZeroConcrete.Covered (hh w) := by
  intro hit
  rcases hit with ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ |
    ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ | ⟨z, e⟩ <;>
    simp only [hh, Row314CentreZeroChains.Single.hh, Row314CentreZeroChains.Centre.hh,
      Row314CentreZeroChains.Sub1.hh, Row314CentreZeroChains.Sub2.hh,
      Row314CentreZeroChains.Sub3.hh, Row314CentreZeroChains.Sub4.hh,
      Row314CentreZeroChains.Sub5.hh, Row314CentreZeroChains.Sub6.hh,
      Row314CentreZeroChains.Sub7.hh, Row314CentreZeroChains.Sub8.hh,
      Row314CentreZeroChains.Sub9.hh, Row314CentreZeroChains.Sub10.hh,
      Row314CentreZeroChains.Sub11.hh, Row314CentreZeroChains.Sub12.hh,
      Row314CentreZeroChains.Sub13.hh] at e <;> omega

set_option maxHeartbeats 0 in
theorem noChecked (w : ℕ) : ¬ Checked (hh w) := by
  intro hit
  rcases hit with ⟨t, e⟩ | ⟨t, e⟩ | middle | ⟨t, e, _⟩
  · unfold hh at e
    repeat' first | cases e | omega
  · unfold hh at e
    repeat' first | cases e | omega
  · rcases middle with a | a | a
    · unfold Row314JointInterior.Part0 hh at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part1 hh at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part2 hh at a
      omega
  · unfold hh at e
    omega

/-- The `H` disjunct of the crossed-floor criterion, spelled out (it is
private in `Row314CrossedFloorBatchCriterion`): its values are
`370 mod 576`, while `parent (hh w)` is `82 mod 576`. -/
theorem noH (w : ℕ) : ¬ ∃ j : ℕ, Row314CommonRank.parent (hh w) =
    8683214126995215154 + 398899581594900627456 * (29990 + 131072 * j) := by
  rintro ⟨j, e⟩
  rw [parent_hh] at e
  have e576 := congrArg (fun n => n % 576) e
  omega

/-- On this family `Row314BatchPointed.Extra` is empty. -/
theorem noExtra (w : ℕ) : ¬ Row314BatchPointed.Extra (hh w) := by
  intro hit
  unfold Row314BatchPointed.Extra at hit
  rcases hit with h | h | h
  · exact noChecked w h
  · exact noCovered w h
  · exact noBatchCovered w h

/-- Hence the crossed-floor `Extra` (whose body is
`Row314BatchPointed.Extra ∨ H ∨ Crossed stock`, with `H` spelled out above
and `stock = Row314TwoFamilyIndependentFootprints.weight
ThreeRow224Closed.scale`) is equivalent to `Crossed stock` on this family. -/
theorem extra_iff_crossed (w : ℕ) :
    (Row314BatchPointed.Extra (hh w) ∨
      (∃ j : ℕ, Row314CommonRank.parent (hh w) =
        8683214126995215154 + 398899581594900627456 * (29990 + 131072 * j)) ∨
      Row314PaidCrossed.Crossed
        (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale)
        (hh w))
    ↔ Row314PaidCrossed.Crossed
        (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale)
        (hh w) := by
  constructor
  · rintro (h | h | h)
    · exact absurd h (noExtra w)
    · exact absurd h (noH w)
    · exact h
  · intro h
    exact Or.inr (Or.inr h)

#print axioms noBatchCovered
#print axioms noCovered
#print axioms noChecked
#print axioms extra_iff_crossed

end CollatzConjecture.Row314R249Extra
