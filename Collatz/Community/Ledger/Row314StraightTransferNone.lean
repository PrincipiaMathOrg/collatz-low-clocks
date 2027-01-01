import Mathlib.Tactic

/- Straight companion-five transfer obstruction, bounded regime
    (lean-16b10753621b, source tcejvan19 n-0aae403719).

    Plain significance: certificate interface + exact residue filters for the
    reported finite search (2227 straight ms, 0 companion-five). The
    enumeration itself is an explicit hypothesis, NOT replayed in Lean here;
    no callback discharged, no Remaining shrink. -/
namespace Row314StraightTransferNone

/-- A straight match: helper value `c` meeting both arms of a Floor Kept
    caller in the bounded regime (clocks ≤ 60, ρ ≤ 4, piecewise). -/
structure StraightMatch where
  c : ℕ
  j : ℕ
  l : ℕ
  hj : j ≤ 60
  hl : l ≤ 60

/-- Companion-five Floor helper residue. -/
def CompanionFive (c : ℕ) : Prop := c % 2304 = 2098

theorem companionFive_filters {c : ℕ} (h : CompanionFive c) :
    c % 256 = 50 ∧ c % 9 = 1 ∧ c % 288 = 82 ∧ c % 8 = 2 := by
  unfold CompanionFive at h
  omega

/-- Certificate hypothesis: the bounded-regime enumeration (2,291,475 nodes,
    2,227 straight ms) contains no match with `c % 2304 = 2098`
    (reported filter counts: 225 pass `c % 9 = 1`, 1 row-82, 13 mod-256,
    0 mod-2304). -/
def Certificate (ms : List StraightMatch) : Prop :=
  ∀ m ∈ ms, m.c % 2304 ≠ 2098

theorem no_companionFive_of_certificate {ms : List StraightMatch}
    (cert : Certificate ms) :
    ∀ m ∈ ms, ¬ CompanionFive m.c := by
  intro m hm hcomp
  exact cert m hm hcomp

/-- Hence no straight companion-five transfer exists in the bounded regime,
    conditional on the enumeration certificate. -/
theorem no_straight_transfer {ms : List StraightMatch}
    (cert : Certificate ms) (m : StraightMatch) (hm : m ∈ ms) :
    ¬ CompanionFive m.c :=
  no_companionFive_of_certificate cert m hm

#print axioms companionFive_filters
#print axioms no_straight_transfer
end Row314StraightTransferNone
