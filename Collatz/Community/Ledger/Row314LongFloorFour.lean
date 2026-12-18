import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314LongFloorFour
open Row314DirectAffineCoupons (Form val cut valid grant stock)
open Row314RegisteredCarryCharts (buyer source)

inductive Cell where
  | c3601140 | c5943293 | c6182795 | c8384109
  deriving DecidableEq

def residue : Cell → ℕ
  | .c3601140 => 3601140
  | .c5943293 => 5943293
  | .c6182795 => 6182795
  | .c8384109 => 8384109

def donor : Cell → Form
  | .c3601140 => (4294915204085898479415323430706, 17113283103081096920205493272576)
  | .c5943293 => (295345568237489208781784884018, 713053462628379038341895553024)
  | .c6182795 => (19663831161644001932152739399986, 45635421608216258453881315393536)
  | .c8384109 => (9999342905112930786150487854898, 17113283103081096920205493272576)

def clock : Cell → ℕ
  | .c3601140 => 86
  | .c5943293 => 83
  | .c6182795 => 89
  | .c8384109 => 86

def crossed : Cell → Bool
  | .c3601140 => true
  | .c5943293 => true
  | .c6182795 => false
  | .c8384109 => true

abbrev start (c : Cell) := 40296 + 65536 * residue c
abbrev stride : ℕ := 65536 * 14348907

/-- The same additional three ticks on both rails make each upper contact literal. -/
theorem physical (c : Cell) :
    valid (cut source (start c) stride) (donor c) 27 (clock c) 1 (crossed c) = true := by
  cases c <;> decide +kernel

/-- Once the registered donor's published price is supplied, the actual buyer follows. -/
theorem original (c : Cell) (wallet : ∀ j, stock (val (donor c) j) = val (donor c) j)
    (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (start c + stride*k))) :
    ThreeLowPairRank.Q P (buyer (start c + stride*k)) := by
  have support := grant (fun j => by simpa only [Nat.one_mul] using (wallet j).le) (physical c) k
  rw [Row314DirectAffineCoupons.val_cut] at support
  apply Row314RunOneSourceOriginalClient.consume (321148848 + 1162261467*(start c+stride*k)) _ inv prior
  intro h v addr param
  have same : v = start c + stride*k := by omega
  subst v
  exact Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _) support

#print axioms physical
#print axioms original
end CollatzConjecture.Row314LongFloorFour
