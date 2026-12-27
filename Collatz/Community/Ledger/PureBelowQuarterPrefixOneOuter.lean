import Collatz.Community.Ledger.PureBelowQuarterOuterTrits

namespace CollatzConjecture.PureBelowQuarterPrefixOneOuter
open Function Zero81RankPurchases Zero81HeightThreeCells Original54HeightOneBook TriplingNineStackedThree
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private power_phase from Collatz.Community.Ledger.PureBelowQuarterZeroPrefix
open private upper_affine affine_mod labels_contact original_price_lt
  from Collatz.Community.Ledger.PureBelowQuarterOuterTrits

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

structure CrossedCell where
  first : ℕ
  period : ℕ
  b : ℕ
  db : ℕ
  c : ℕ
  dc : ℕ
  j : ℕ
  dj : ℕ
  lower : ℕ
  lowerParent : ℕ
  upper : ℕ
  upperParent : ℕ
  factor : ℕ

def parent (r : CrossedCell) (q : ℕ) : ℕ := r.b + r.db*q
def donor (r : CrossedCell) (q : ℕ) : ℕ := r.c + r.dc*q

structure Checked (r : CrossedCell) : Prop where
  baseSmall : r.b + 12 < r.db
  initial : Nat.powMod 2 (812+66*r.first) r.db = r.b+12
  jump : ((r.b+12)*Nat.powMod 2 (66*r.period) r.db)%r.db = r.b+12
  parentPos : 0 < r.b
  donorPos : 0 < r.c
  parentBase : r.b = 244 + 576*r.j
  parentStride : r.db = 576*r.dj
  donorPhase : r.c%1152 = 667
  donorStride : r.dc%1152 = 0
  safe : ∀ q, Safe (donor r q)
  quarter : 4 ≤ r.factor
  firstSize : r.factor*r.c < r.b
  strideSize : r.factor*r.dc ≤ r.db
  lowerContact : pair r.lower r.lowerParent (9*r.c-1) r.b (9*r.dc) r.db
  upperContact : pair r.upper r.upperParent r.c (9*r.b-1) r.dc (9*r.db)

theorem physical {r : CrossedCell} (h : Checked r) (v : ℕ) :
    ∃ q, 2^(812+66*(r.first+r.period*v))-12 = parent r q := by
  let y := (2 : ℕ)^(812+66*(r.first+r.period*v))
  have residue : y % r.db = r.b + 12 := by
    change 2^(812+66*(r.first+r.period*v)) % r.db = r.b+12
    rw [show 812+66*(r.first+r.period*v) = 812+66*r.first+(66*r.period)*v by ring]
    exact power_phase r.db (r.b+12) (812+66*r.first) (66*r.period) v
      h.baseSmall h.initial h.jump
  have split := Nat.mod_add_div y r.db
  rw [residue] at split
  refine ⟨y/r.db, ?_⟩
  change y-12 = r.b+r.db*(y/r.db)
  omega

theorem smaller {r : CrossedCell} (h : Checked r) (q : ℕ) :
    0 < donor r q ∧ r.factor * donor r q < parent r q := by
  constructor
  · exact h.donorPos.trans_le (Nat.le_add_right _ _)
  · unfold donor parent
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le h.firstSize (Nat.mul_le_mul_right q h.strideSize)

theorem contacts {r : CrossedCell} (h : Checked r) (q : ℕ) :
    shortcutStep^[r.lower] (9*donor r q-1) = shortcutStep^[r.lowerParent] (parent r q) ∧
    shortcutStep^[r.upper] (donor r q) = shortcutStep^[r.upperParent] (9*parent r q-1) := by
  unfold donor parent
  rw [upper_affine r.c r.dc q h.donorPos, upper_affine r.b r.db q h.parentPos]
  exact ⟨lift h.lowerContact q, lift h.upperContact q⟩

theorem pure {r : CrossedCell} (h : Checked r) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (v B : ℕ)
    (hB : B = 2^(812+66*(r.first+r.period*v))-12) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨q, eq⟩ := physical h v
  rw [hB, eq]
  obtain ⟨pos, small⟩ := smaller h q
  have quarter : 4 * donor r q < parent r q :=
    (Nat.mul_le_mul_right _ h.quarter).trans_lt small
  have shape : parent r q = 244+576*(r.j+r.dj*q) := by
    unfold parent
    rw [h.parentBase, h.parentStride]
    ring
  have phase : donor r q % 1152 = 667 :=
    (affine_mod r.c r.dc q 1152 h.donorStride).trans h.donorPhase
  have unit := (donorRow _ (Or.inr phase)).2
  obtain ⟨lo, up⟩ := contacts h q
  have cross (paid : P (donor r q) ↔ P (9*donor r q-1)) :
      P (parent r q) ↔ P (9*parent r q-1) :=
    (labels_contact inv lo).trans (paid.symm.trans (labels_contact inv up).symm)
  constructor
  · intro below
    exact cross (below _ pos unit (original_price_lt shape phase quarter))
  · intro below
    apply cross
    apply below _ pos unit
    have price : ThreeHeightSixRank.W (parent r q) = 4617*parent r q := by
      rw [shape]
      exact SuccessorExactEvenGate.callerPrice _
    rw [successorPrice _ (Or.inr phase) (h.safe q), price]
    omega

def tritZero : CrossedCell where
  first := 1755825655216791160
  period := 12157665459056928801
  b := 1280739398753187741761524
  db := 3585441435861396986560512
  c := 242907160028786174632987
  dc := 680020773533228910772224
  j := 2223505900613173162780
  dj := 6224724715037147546112
  lower := 66
  lowerParent := 5
  upper := 76
  upperParent := 15
  factor := 5

def tritTwo : CrossedCell where
  first := 137249206872901471
  period := 4052555153018976267
  b := 1822649647985581207284063649398772
  db := 10266235805831987764100233710010368
  c := 437509802225899727554460654225179
  dc := 2464312766843677956509591031250944
  j := 3164322305530522929312610502428
  dj := 17823326051791645423785127968768
  lower := 60
  lowerParent := 5
  upper := 103
  upperParent := 48
  factor := 4

private theorem safeZero (q : ℕ) : Safe (donor tritZero q) := by
  have residue : donor tritZero q%1024 = 27 :=
    (affine_mod tritZero.c tritZero.dc q 1024 (by decide +kernel)).trans (by decide +kernel)
  constructor
  · intro mark
    have rem := congrArg (fun n : ℕ => n%1024) mark
    rw [Nat.mod_mod_of_dvd _ (by decide : 1024∣82944), residue] at rem
    omega
  · intro mark
    change donor tritZero q%248832 ∈ [1819,11035,57115,66331,93979,158491,167707,176923,241435] at mark
    simp at mark
    rcases mark with h|h|h|h|h|h|h|h|h <;>
      have rem := congrArg (fun n : ℕ => n%1024) h <;>
      rw [Nat.mod_mod_of_dvd _ (by decide : 1024∣248832),residue] at rem <;>
      omega

private theorem safeTwo (q : ℕ) : Safe (donor tritTwo q) := by
  have residue : donor tritTwo q%248832 = 75547 :=
    (affine_mod tritTwo.c tritTwo.dc q 248832 (by decide +kernel)).trans (by decide +kernel)
  constructor
  · intro mark
    have rem := congrArg (fun n : ℕ => n%82944) residue
    rw [Nat.mod_mod_of_dvd _ (by decide : 82944∣248832), mark] at rem
    omega
  · intro mark
    change donor tritTwo q%248832 ∈ [1819,11035,57115,66331,93979,158491,167707,176923,241435] at mark
    rw [residue] at mark
    exact (by decide : ¬ (75547 : ℕ) ∈ [1819,11035,57115,66331,93979,158491,167707,176923,241435]) mark

theorem checkedZero : Checked tritZero := by
  constructor <;> first | exact safeZero | decide +kernel

theorem checkedTwo : Checked tritTwo := by
  constructor <;> first | exact safeTwo | decide +kernel

#print axioms pure
#print axioms checkedZero
#print axioms checkedTwo
end CollatzConjecture.PureBelowQuarterPrefixOneOuter
