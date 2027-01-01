import Collatz.Community.Ledger.Ray40IntervalOriginalCore
import Collatz.Community.Ledger.Row314H2ResetEndpoint
import Collatz.Community.Ledger.Row314H2BadClock
import Collatz.Community.Ledger.Row314BatchShieldGeometry
import Collatz.Community.Ledger.Row314MiddleQuarterCriterion
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace CollatzConjecture.Row314H2NineResetContacts

open Function
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open Row314H2ResetEndpoint (buyer resetInput)
open Row314H2BadClock (chartIndex)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopeFootprint (primitiveForms primitiveForm)
open Row314CheckedSegments (Segment)
open ThreeHeightSixGateCertificates (Form value Avoids)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private own_floor from Collatz.Community.Ledger.Row314MiddleQuarterCriterion

/-- The original wallet on the ray-40 chart. -/
noncomputable abbrev old := Ray40IntervalCorePrice.old

/-- The discounted (Mark) predicate at the original tariff. -/
abbrev MarkQ := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra

/-- The original stock weight. -/
noncomputable abbrev stockQ := Row314TwoFamilyIndependentFootprints.weight scale

/-- The nine packed `(modulus, residue)` classes of the bounded reset contacts
on the depth-2000 bad cylinder (note n-27c60b0a13). The contacts are
`(arm, clock, modulus, residue)`:
`(1,274,127401984,97318738)`, `(0,280,3981312,617554)`,
`(1,480,15925248,6098770)`, `(0,559,131072,124050)`,
`(1,1508,1990656,1209682)`, `(0,1916,2654208,2312722)`,
`(1,2702,15925248,10128466)`, `(1,3676,5971968,4896082)`,
`(1,3698,382205952,8072146)`. -/
def nineClasses : List (ℕ × ℕ) :=
  [(127401984, 97318738), (3981312, 617554), (15925248, 6098770),
    (131072, 124050), (1990656, 1209682), (2654208, 2312722),
    (15925248, 10128466), (5971968, 4896082), (382205952, 8072146)]

/-- Every value of an avoided affine form misses the residue. -/
theorem avoids_ne {a b modulus residue : ℕ}
    (different : Avoids a b modulus residue) (k : ℕ) :
    (a + b * k) % modulus ≠ residue := by
  intro e
  let g := Nat.gcd b modulus
  have d1 : g ∣ b := Nat.gcd_dvd_left b modulus
  have d2 : g ∣ modulus := Nat.gcd_dvd_right b modulus
  obtain ⟨u, hu⟩ := d1
  apply different
  change a % g = residue % g
  calc
    _ = (a + b * k) % g := by rw [hu, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    _ = ((a + b * k) % modulus) % g := (Nat.mod_mod_of_dvd _ d2).symm
    _ = _ := by rw [e]

/-- Membership form of `Row314BatchShieldGeometry.bare_form`: a used terminal
endpoint lies on a primitive form of the canonical graph book. -/
theorem bare_form_mem {header : Header} {start count : ℕ} {book : Segment header start count}
    {i u c : ℕ} (hit : Row314AffineTerminals.Terminal book.get header i u c) :
    ∃ (i' : ℕ) (n : Node) (e : Row314EnvelopePaths.Edge) (z : ℕ),
      book.get i' = some n ∧ e.gate.form ∈ primitiveForms n.edges ∧
      c = value e.gate.form z := by
  induction hit with
  | @primitive i u n e found mem bare =>
    exact ⟨i, n, e, u, found,
      List.mem_filterMap.mpr ⟨e, mem, by simp [primitiveForm, bare]⟩, rfl⟩
  | via _ _ _ _ _ _ _ ih => exact ih

/-- The graph screen: every primitive form of the canonical book avoids every
one of the nine packed classes. This is the integer-replay disjointness of
note n-27c60b0a13, taken here as an explicit hypothesis. -/
def NineScreen : Prop :=
  ∀ (i : ℕ) (n : Node), Row314CompFiveGraph.book.get i = some n →
    ∀ f ∈ primitiveForms n.edges, ∀ c ∈ nineClasses,
      Avoids f.constant f.slope c.1 c.2

/-- A contact in one of the nine classes has no Mark: any Mark witness would
give a used terminal, hence a primitive form through the contact. -/
theorem no_mark_of_nine {y m p : ℕ} (hscreen : NineScreen)
    (hcls : (m, p) ∈ nineClasses) (hmem : y % m = p) : ¬ MarkQ y := by
  rintro ⟨_, _, _, _, _, ⟨_, _, used, _⟩, _⟩
  obtain ⟨i, n, e, z, found, hfmem, rfl⟩ := bare_form_mem used
  have hav := hscreen i n found e.gate.form hfmem (m, p) hcls
  change (e.gate.form.constant + e.gate.form.slope * z) % m = p at hmem
  exact avoids_ne hav z hmem

/-- The exact old wallet of the chart buyer. -/
theorem old_buyer_eq (v : ℕ) : old (buyer v) = K * (2 ^ 30 * buyer v) := by
  have hchart : buyer v = Ray40IntervalCorePrice.rayBuyer (1 + 8 * v) := by
    show 48158230212370 + 169075682574336 * v =
      27023769890578 + 21134460321792 * (1 + 8 * v)
    ring
  have hfee : old (Ray40IntervalCorePrice.rayBuyer (1 + 8 * v)) =
      K * (2 ^ 30 * Ray40IntervalCorePrice.rayBuyer (1 + 8 * v)) :=
    Ray40IntervalCorePrice.buyer_fee _
  rw [hchart]
  exact hfee

/-- Price chain: an unmarked row-82 contact strictly above the buyer is
strictly more expensive than the buyer at the original tariff. -/
theorem old_lt_of_gt {v y : ℕ} (hnot : ¬ MarkQ y) (hrow : y % 576 = 82)
    (hgt : buyer v < y) : old (buyer v) < old y := by
  classical
  have hy : old y = K * stockQ y := Row314CostlyTerminalLift.at_retained hnot
  have hfloor : 2 ^ 30 * y ≤ stockQ y := own_floor hrow
  have hpos : 0 < K * 2 ^ 30 := Nat.mul_pos (Nat.succ_pos _) (by decide)
  rw [old_buyer_eq, hy]
  calc
    K * (2 ^ 30 * buyer v) = (K * 2 ^ 30) * buyer v := by ring
    _ < (K * 2 ^ 30) * y := Nat.mul_lt_mul_of_pos_left hgt hpos
    _ = K * (2 ^ 30 * y) := by ring
    _ ≤ K * stockQ y := Nat.mul_le_mul_left K hfloor

/-- A nine-class contact above the buyer is too expensive. -/
theorem nine_contact_old_lt {v y m p : ℕ} (hscreen : NineScreen)
    (hrow : y % 576 = 82) (hcls : (m, p) ∈ nineClasses) (hmem : y % m = p)
    (hgt : buyer v < y) : old (buyer v) < old y :=
  old_lt_of_gt (no_mark_of_nine hscreen hcls hmem) hrow hgt

/-- Bounded forward reset contacts on the chart cylinder: under the arithmetic
clock replay `hrec` (exactly the nine contacts, each above the buyer in a
packed class) and the graph screen `hscreen`, every row-82 forward contact at
clock at most 4009 is strictly more expensive than the buyer. -/
theorem contact_old_lt (hscreen : NineScreen)
    (hrec : ∀ (r a j : ℕ), (a = 0 ∨ a = 1) → j ≤ 4009 →
      ((shortcutStep^[j]) (if a = 0 then resetInput (chartIndex r)
        else 27 * (resetInput (chartIndex r)) + 2)) % 576 = 82 →
      ∃ m p, (m, p) ∈ nineClasses ∧
        ((shortcutStep^[j]) (if a = 0 then resetInput (chartIndex r)
          else 27 * (resetInput (chartIndex r)) + 2)) % m = p ∧
        buyer (chartIndex r) < (shortcutStep^[j]) (if a = 0 then resetInput (chartIndex r)
          else 27 * (resetInput (chartIndex r)) + 2))
    {r a j : ℕ} (ha : a = 0 ∨ a = 1) (hj : j ≤ 4009)
    (hrow : ((shortcutStep^[j]) (if a = 0 then resetInput (chartIndex r)
      else 27 * (resetInput (chartIndex r)) + 2)) % 576 = 82) :
    old (buyer (chartIndex r)) < old ((shortcutStep^[j]) (if a = 0 then resetInput (chartIndex r)
      else 27 * (resetInput (chartIndex r)) + 2)) := by
  obtain ⟨m, p, hcls, hmem, hgt⟩ := hrec r a j ha hj hrow
  exact nine_contact_old_lt hscreen hrow hcls hmem hgt

#print axioms avoids_ne
#print axioms bare_form_mem
#print axioms no_mark_of_nine
#print axioms old_buyer_eq
#print axioms old_lt_of_gt
#print axioms nine_contact_old_lt
#print axioms contact_old_lt

end CollatzConjecture.Row314H2NineResetContacts
