import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Collatz.Community.Ledger.Row314CentreZeroConcrete
import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314DirectChainPriceTable
import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.ThreeRow224Closed

namespace CollatzConjecture.R249ExtraMuse

open Row314TwoFamilyIndependentFootprints (Checked)

/-- The R249 meeting family in `h`-coordinates: `82+288*hw w` is the caller
`B(w) = 59393722813804306+346266997912240128*w`. -/
def hw (w : ℕ) : ℕ := 206228204214598+1202315964973056*w

set_option maxHeartbeats 0 in
/-- On this family none of the named `Checked` checks applies: the family is
`73 mod 81` while every Cheap chart is `≠73 mod 81`, `19 mod 27` while every
Splice chart is `≠19 mod 27`, and `6 mod 8` while every Interior chart and
the Cells chart (`7 mod 8`) are `≠6 mod 8`. Pattern after
`Row314BuyerCentreUnchecked.noChecked`. -/
theorem noChecked (w : ℕ) : ¬Checked (hw w) := by
  intro hit
  rcases hit with ⟨t,e⟩ | ⟨t,e⟩ | middle | ⟨t,e,_⟩
  · unfold hw at e
    repeat' first | cases e | omega
  · unfold hw at e
    repeat' first | cases e | omega
  · rcases middle with a|a|a
    · unfold Row314JointInterior.Part0 hw at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part1 hw at a
      repeat' first | cases a | omega
    · unfold Row314JointInterior.Part2 hw at a
      omega
  · unfold hw at e
    omega

/-- Every chart of the fifteen centre-zero callers is `0 mod 8`, while
`hw w ≡ 6 mod 8`. -/
theorem noCovered (w : ℕ) : ¬Row314CentreZeroConcrete.Covered (hw w) := by
  intro hit
  rcases hit with ⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩|⟨z,e⟩
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 0+302231454903657293676544*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 0+36893488147419103232*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 0+15564440312192434176*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 10376293541461622784+15564440312192434176*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 20752587082923245568+46693320936577302528*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 5188146770730811392+46693320936577302528*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 36317027395115679744+46693320936577302528*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 2305843009213693952+5188146770730811392*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 87622034350120370176+124515522497539473408*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 4611686018427387904+124515522497539473408*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 295147905179352825856+373546567492618420224*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 46116860184273879040+373546567492618420224*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 170632382681813352448+373546567492618420224*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 288230376151711744+648518346341351424*z at e
    omega
  · unfold hw at e
    change 206228204214598+1202315964973056*w = 144115188075855872+648518346341351424*z at e
    omega

set_option maxHeartbeats 0 in
/-- All 191 batch callers are `370 mod 576`: constant `370`, slope `0`. -/
theorem caller_residues : ∀ C ∈ Row314DirectChainPriceTable.batch,
    C.caller.constant % 576 = 370 ∧ C.caller.slope % 576 = 0 := by
  decide +kernel

/-- `parent (hw w) = B(w) ≡ 82 mod 576`, so no batch caller reaches it. -/
theorem not_batch (w : ℕ) : ¬Row314BatchPointed.BatchCovered (hw w) := by
  rintro ⟨C,hC,z,eq⟩
  obtain ⟨hc,hs⟩ := caller_residues C hC
  obtain ⟨s,hs'⟩ := Nat.dvd_of_mod_eq_zero hs
  have hmod : (ThreeHeightSixGateCertificates.value C.caller z) % 576 = 370 := by
    unfold ThreeHeightSixGateCertificates.value
    rw [hs',Nat.mul_assoc,Nat.add_mul_mod_self_left]
    exact hc
  have hpar : (Row314CommonRank.parent (hw w)) % 576 = 82 := by
    unfold Row314CommonRank.parent hw
    omega
  omega

theorem extra_disjuncts_empty (w : ℕ) :
    ¬Row314BatchPointed.BatchCovered (hw w) ∧ ¬Checked (hw w) ∧
      ¬Row314CentreZeroConcrete.Covered (hw w) :=
  ⟨not_batch w,noChecked w,noCovered w⟩

/-- Hence on this family the enlarged `Extra` of
`Row314CrossedFloorBatchCriterion` (spelled out here, since it is private
there) collapses to the stock `Crossed` disjunct: the added `H` chart is
also `370 mod 576`. -/
theorem extra_iff_crossed (w : ℕ) :
    (Checked (hw w) ∨ Row314CentreZeroConcrete.Covered (hw w) ∨
      Row314BatchPointed.BatchCovered (hw w) ∨
      (∃ j : ℕ, Row314CommonRank.parent (hw w) =
        8683214126995215154+398899581594900627456*(29990+131072*j)) ∨
      Row314PaidCrossed.Crossed
        (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale)
        (hw w)) ↔
    Row314PaidCrossed.Crossed
      (Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale)
      (hw w) := by
  constructor
  · rintro (h|h|h|⟨j,h⟩|h)
    · exact absurd h (noChecked w)
    · exact absurd h (noCovered w)
    · exact absurd h (not_batch w)
    · unfold Row314CommonRank.parent hw at h
      omega
    · exact h
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inr h)))

#print axioms extra_disjuncts_empty
#print axioms extra_iff_crossed

end CollatzConjecture.R249ExtraMuse
