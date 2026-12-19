import Collatz.Community.Ledger.AdjacentTowerPayments
import Collatz.Community.Ledger.SameCofactorTowerGap
import Collatz.Community.Ledger.TowerClockUnpaid
import Collatz.Community.Ledger.CanonicalTowerMeetings

/-!
# Direct ordinary meetings inside the two original odd windows

On the physical price band, these tower pairs pass the arithmetic tests of
both original ranks. The upper odd exit is above the parent and there is
no synchronized funded receipt. Invariant labels on the adjacent and
gap-two towers agree by their common ordinary meeting.

Every tower in the direct dyadic chart can consequently be removed from
either remaining ranked test. The removal applies at every chart clock.
-/

namespace CollatzConjecture.RankedTowerClockMeetings

open PhysicalBinaryRank (Tower)
open SameCofactorTowerGap (Gap)

theorem labels_of_both {s w j z : ℕ}
    (hit : TowerClockChart.Both (3^(s+2)*w) j z) (P : ℕ→Prop)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Tower P s w ∧ Gap P (s+2) 2 w := by
  let c := 3^(s+2)*w
  have at_meeting {x : ℕ} (hx : shortcutStep^[j] x = z) : P x ↔ P z :=
    hx ▸ OneFamilyChainEndToEnd.label_iterate inv j x
  have low : P (c-1) ↔ P z := at_meeting hit.adjacent.lower
  have adj : P (3*c-1) ↔ P z := at_meeting hit.adjacent.upper
  have gap : P (9*c-1) ↔ P z := at_meeting hit.gap.upper
  have three : 3^(s+3)*w = 3*c := by dsimp only [c]; ring
  have nine : 3^((s+2)+2)*w = 9*c := by dsimp only [c]; ring
  simpa only [Tower, Gap, three, nine] using
    And.intro (low.trans adj.symm) (low.trans gap.symm)

end CollatzConjecture.RankedTowerClockMeetings

namespace CollatzConjecture.CanonicalTowerMeetings

theorem Paid.labels {B k w : ℕ} (paid : Paid B k w) (P : ℕ→Prop)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    PhysicalBinaryRank.Tower P k w ∧ SameCofactorTowerGap.Gap P (k+2) 2 w := by
  obtain ⟨z, hit⟩ := paid.meeting
  exact RankedTowerClockMeetings.labels_of_both hit P inv

end CollatzConjecture.CanonicalTowerMeetings

namespace CollatzConjecture.RankedTowerClockMeetings

open CanonicalTowerMeetings (Paid)
open AdjacentTowerPayments (Funded Oriented UpperUnpaid OddWindow)
open PhysicalBinaryRank (Tower EarlierSparse threeDen threeCap threeCovered)
open SameCofactorTowerGap (Gap)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)

/-- The physical tests of both original odd windows, with a common upper
odd exit of height two. The agreement of invariant labels uses ordinary
iteration and needs no earlier-price labels. -/
structure Ranked (B s w : ℕ) : Prop where
  paid : Paid B s w
  odd : Odd w
  unit : w%3≠0
  near : (3^s*w)%4=1
  misses_wall : ¬2^(4*s+13) ∣ 3^(s+4)*w-1
  oriented : Oriented s w
  no_funded : ∀ pay : ℕ→Prop, ¬Funded pay s w
  sparse_price : 2*(2^s*w)≤B
  three_price : threeDen B*(2^s*w)≤threeCap B
  sparse_open : ¬(196609*(8*(2^s*w)-1)≤B ∨ EarlierSparse B (2^s*w))
  three_open : ¬threeCovered B (2^s*w)
  exit : ∃ r, Odd r ∧ 3^(s+4)*w=1+2^2*r ∧ B<r ∧
    9*(2^s*w)≤8*(r+1) ∧ 2^2*2^s<81*3^s ∧ 3*2<2*s+20
  upper_unpaid : UpperUnpaid (fun n => 196609*n≤B) s w ∧
    UpperUnpaid (fun n => 1024*n<B) s w
  labels : ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    Tower P s w ∧ Gap P (s+2) 2 w

theorem ranked {B k w : ℕ} (paid : Paid B k w) (deep : 2≤k) : Ranked B k w := by
  obtain ⟨sparseFee, sparseLimit, threeLimit⟩ := TowerClockUnpaid.physical_prices paid.location
  have threeFee : threeDen B*(2^k*w)≤threeCap B := by
    have h := paid.location.below
    by_cases a : B%144=91
    · simp [threeDen, threeCap, a]
      omega
    · by_cases b : B%288=244 <;> simp [threeDen, threeCap, a, b] <;> omega
  obtain ⟨r, odd, mass, above, rate, cap, cost⟩ :=
    TowerClockUnpaid.upper_exit paid.location paid.crest
  have unpaid {pay : ℕ→Prop} (off : ¬pay r) : UpperUnpaid pay k w :=
    fun _ => ⟨2, r, le_rfl, odd, mass, rate, off, cap, cost⟩
  refine {
    paid := paid
    odd := paid.odd
    unit := by have h := paid.location.unit; omega
    near := TowerClockUnpaid.near paid.crest
    misses_wall := TowerClockUnpaid.misses_wall paid.crest
    oriented := Or.inl deep
    no_funded := ?_
    sparse_price := sparseFee
    three_price := threeFee
    sparse_open := ?_
    three_open := Nat.not_lt.mpr threeLimit
    exit := ⟨r, odd, mass, above, rate, cap, cost⟩
    upper_unpaid := ⟨unpaid (by omega), unpaid (by omega)⟩
    labels := paid.labels }
  · intro pay
    rintro ⟨q, t, receipt, _, _⟩
    exact TowerClockUnpaid.no_receipt paid.crest q t receipt.2.2
  · rintro (fee | earlier)
    · exact Nat.not_le_of_lt sparseLimit fee
    · exact TowerClockUnpaid.no_sparse_double (by omega : 1≤k) earlier.1

theorem many {B k : ℕ} (deep : 64≤k) (room : 2^(3*k+72)≤B) :
    ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i<2^k, Ranked B k (f i) := by
  obtain ⟨f, mono, payments⟩ := CanonicalTowerMeetings.many_towers deep room
  exact ⟨f, mono, fun i hi => ranked (payments i hi) (by omega)⟩

theorem moving {B : ℕ} (large : 264≤B.log2) : let k := (B.log2-72)/3
    ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i<2^k, Ranked B k (f i) := by
  obtain ⟨f, mono, payments⟩ := CanonicalTowerMeetings.moving large
  exact ⟨f, mono, fun i hi => ranked (payments i hi) (by omega)⟩

/-- The parent and the common grade can both exceed prescribed bounds
inside the original sparse residual. -/
theorem cofinal_sparse (bound grade : ℕ) : ∃ B>bound, S B ∧ Residual4 B ∧
    let k := (B.log2-72)/3
    grade≤k ∧ ∃ f : ℕ→ℕ, StrictMono f ∧ ∀ i<2^k, Ranked B k (f i) := by
  let bits := 3*(max 64 grade)+72
  obtain ⟨B, gt, sparse, residual, _⟩ :=
    WidePaidMixedClocks.cofinal (N:=0) (bound:=max bound (2^bits))
  have size : 2^bits≤B := (le_max_right bound _).trans gt.le
  have pos : 0<B := (pow_pos (by decide : 0<(2:ℕ)) bits).trans_le size
  have enough : 3*(max 64 grade)+72≤B.log2 := (Nat.le_log2 pos.ne').mpr size
  exact ⟨B, (le_max_left bound _).trans_lt gt, sparse, residual, by omega, moving (by omega)⟩

/-- All binary prices represented by any grade and clock of the direct
ordinary dyadic chart. -/
def ChartPrice (u : ℕ) : Prop :=
  ∃ s w n : ℕ, u=2^s*w ∧
    w ≡ TowerClockChart.residue (s+2) n [MOD TowerClockChart.modulus n]

theorem Ranked.in_chart {B s w : ℕ} (h : Ranked B s w) : ChartPrice (2^s*w) :=
  ⟨s, w, s, rfl, h.paid.location.dyadic⟩

theorem edge_of_chart {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {u : ℕ} (chart : ChartPrice u) : PhysicalBinaryWindow.Edge P u := by
  obtain ⟨s, w, n, form, dyadic⟩ := chart
  obtain ⟨v, cert⟩ := TowerClockChart.of_residue dyadic
  have positive : 0<w := by obtain ⟨a, hw⟩ := cert.odd; omega
  exact (PhysicalBinaryRank.edge_iff_tower inv positive form).mpr
    (labels_of_both cert.meeting P inv).1

theorem odd_without_chart {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (d cap : ℕ) (covered pay : ℕ→Prop) :
    OddWindow P d cap covered pay ↔
      OddWindow P d cap (fun u => covered u ∨ ChartPrice u) pay := by
  constructor
  · intro bank s w odd unit phase wall fee off earlier fresh upper
    exact bank s w odd unit phase wall fee (fun h => off (Or.inl h)) earlier fresh upper
  · intro bank s w odd unit phase wall fee off earlier fresh upper
    by_cases chart : ChartPrice (2^s*w)
    · have positive : 0<w := by obtain ⟨a, hw⟩ := odd; omega
      exact (PhysicalBinaryRank.edge_iff_tower inv positive rfl).mp (edge_of_chart inv chart)
    · exact bank s w odd unit phase wall fee (fun h => h.elim off chart) earlier fresh upper

def SparseRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B → Residual4 B →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
    OddWindow P 2 B (fun u => (196609*(8*u-1)≤B ∨ EarlierSparse B u) ∨ ChartPrice u)
      (fun n => 196609*n≤B)

def ThreeRemaining : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    OddWindow P (threeDen B) (threeCap B) (fun u => threeCovered B u ∨ ChartPrice u)
      (fun n => 1024*n<B)

/-- Either original rank can discard every direct dyadic chart price. -/
theorem original_ranks :
    ((∀ n, 0<n → ReachesOne n) ↔ SparseRemaining) ∧
    ((∀ n, 0<n → ReachesOne n) ↔ ThreeRemaining) := by
  constructor
  · rw [AdjacentTowerPayments.collatz_iff_sparse_odd]
    constructor
    · intro bank P inv B pos sparse residual below
      exact (odd_without_chart inv _ _ _ _).mp (bank P inv B pos sparse residual below)
    · intro bank P inv B pos sparse residual below
      exact (odd_without_chart inv _ _ _ _).mpr (bank P inv B pos sparse residual below)
  · rw [AdjacentTowerPayments.collatz_iff_three_odd]
    constructor
    · intro bank P inv B bottom below
      exact (odd_without_chart inv _ _ _ _).mp (bank P inv B bottom below)
    · intro bank P inv B bottom below
      exact (odd_without_chart inv _ _ _ _).mpr (bank P inv B bottom below)

#print axioms ranked
#print axioms moving
#print axioms cofinal_sparse
#print axioms original_ranks

end CollatzConjecture.RankedTowerClockMeetings
