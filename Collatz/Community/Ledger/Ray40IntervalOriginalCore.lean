import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
import Collatz.Community.Ledger.Row314BatchShieldGeometry
import Collatz.Community.Ledger.Original54HeightOneRank
import Collatz.Community.Ledger.Ray40IntervalGeometry
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0

namespace CollatzConjecture.Ray40IntervalCorePrice
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open Row314OwnOneFullGradeTable (grade)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
open private free_mod from Collatz.Community.Ledger.TriplingNineStackedThree

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

noncomputable abbrev old := Row314CrossedFloorBatchCriterion.weight
abbrev rayBuyer (t : ℕ) : ℕ := 27023769890578+21134460321792*t

abbrev A : ℕ := 2^1119*(2102928824402888884224*2^34+1)^2 *
  (324518553658426726783156020576256 *
    221464253713733114084818657377881155357234379651943905422706614710235088513393768792064) *
  (24583*2308*3073*3641^2)

private abbrev Mark := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra
private noncomputable abbrev stock := ThreeRow314Price.weight scale fee
  (Row314TariffBottom.ceiling Row314FootRank.high)

private theorem free_at (j : ℕ) : TriplingNineStackedThree.Free (10+288*j) := by
  apply (free_mod (10+288*j)).mp
  have phase : (10+288*j)%576=10 ∨ (10+288*j)%576=298 := by omega
  rcases phase with residue | residue <;> rw [residue] <;> decide +kernel

private theorem stock_at (j : ℕ) : stock (10+288*j)=A*(10+288*j) := by
  classical
  let c := 10+288*j
  have free := free_at j
  change TriplingNineStackedThree.Free c at free
  have off : ¬TriplingNineStackedThree.Bottom c := by
    rintro (row | row | row) <;> unfold c at row <;> omega
  have cheap : ¬ThreeCompanionSevenRank.Cheap7 c := by
    rintro (⟨row,_⟩ | ⟨row,_,_,_⟩ | ⟨row,_,_,_⟩)
    · exact off (.inl row)
    · exact off (.inr (.inl row))
    · exact off (.inr (.inr row))
  have live : ¬ThreeRow224Price.Live c := by
    rintro ⟨_, row | row⟩ <;> unfold c at row <;> omega
  have tier : TriplingNineStackedThree.tier c=5 := by
    have row : c%144=10 := by unfold c; omega
    simp [TriplingNineStackedThree.tier, row]
  have roof : Row314TariffBottom.ceiling Row314FootRank.high * scale^4 = 2^1119 := by
    decide +kernel
  change ThreeRow224Price.W
      (ThreeRow314Price.coefficient scale fee (Row314TariffBottom.ceiling Row314FootRank.high))
      (Row314TariffBottom.ceiling Row314FootRank.high * scale^4) c = A*c
  rw [ThreeRow224Price.W,ite_eq_right live,roof]
  change 2^1119*ThreeLowPairRank.W ThreeRow303Closed.budget c=A*c
  rw [ThreeLowPairRank.W,factor_old ThreeRow303Closed.budget c (Or.inl cheap),off_price c off,
    TriplingNineStackedThree.rank,ite_eq_left free,tier]
  have capValue : cap = 324518553658426726783156020576256 *
      221464253713733114084818657377881155357234379651943905422706614710235088513393768792064 := by
    decide +kernel
  rw [capValue]
  simp only [A,ThreeLowPairRank.step,ThreeLowPairRank.tariff,ThreeRow303Closed.budget,
    TriplingNineStackedThree.weight,pow_two,Nat.mul_assoc]

/-- The only comparisons used by the interval have this exact old fee. -/
theorem row_fee (j : ℕ) : old (10+288*j)=K*A*(10+288*j) := by
  classical
  have off : ¬Mark (10+288*j) := by
    intro hit
    have phase := hit.1.1
    omega
  have priced : old (10+288*j)=K*stock (10+288*j) := Row314CostlyTerminalLift.at_retained off
  exact priced.trans ((congrArg (K*·) (stock_at j)).trans (Nat.mul_assoc K A _).symm)

theorem coefficient_pos : 0 < K*A := Nat.mul_pos (Nat.succ_pos _) (by decide +kernel)

theorem buyer_phase (t : ℕ) : rayBuyer t%576=82 := by unfold rayBuyer; omega

/-- The exact old wallet of the physical ray-40 buyer. -/
theorem buyer_fee (t : ℕ) : old (rayBuyer t)=K*(2^30*rayBuyer t) := by
  classical
  have clear : ¬Mark (rayBuyer t) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact Row314BatchShieldGeometry.terminals Row314BatchShieldGeometry.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold rayBuyer; omega)
  have shield : Shield (rayBuyer t) := by
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 t)
  have live : ThreeRow224Price.Live (rayBuyer t) := by
    have addr : rayBuyer t=82+576*(rayBuyer t/576) := by have := buyer_phase t;omega
    rw [addr]
    exact Original54HeightOneRank.live _
  have fee_eq : fee (rayBuyer t)=2^30 := by
    change Row314TwoFamilyPrice.price _ _ _ _ grade (rayBuyer t)=_
    have phase := buyer_phase t
    rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade phase shield] <;> rfl
  have row : rayBuyer t%288=82 := by have := buyer_phase t;omega
  have stock_eq : stock (rayBuyer t)=2^30*rayBuyer t :=
    (ThreeRow314Price.at_open314 (L:=scale) (price:=fee)
      (multiplier:=Row314TariffBottom.ceiling Row314FootRank.high) live row).trans
      (congrArg (·*rayBuyer t) fee_eq)
  have retained : old (rayBuyer t)=K*stock (rayBuyer t) := Row314CostlyTerminalLift.at_retained clear
  rw [retained,stock_eq]

#print axioms row_fee
#print axioms buyer_fee
end CollatzConjecture.Ray40IntervalCorePrice

namespace CollatzConjecture.Ray40IntervalOriginalCore
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (A old row_fee coefficient_pos rayBuyer)
open Row314CostedPointed (K)
open Row314CommonRank (Below)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

private theorem buyer_chart (v : ℕ) : buyer v=rayBuyer (1+8*v) := by
  unfold buyer rayBuyer
  ring

private theorem orbit_data {k : ℕ} (positive : 0<k) (v : ℕ) (phase : terminal v%4^k=1) :
  ∃ w, 0<w ∧ 5387*4^k*w≤buyer v ∧
    shortcutStep^[33+2*k] (buyer v)=1+3^k*w ∧
    shortcutStep^[33+2*k] (9*buyer v-1)=2+3^(k+1)*w := by
  obtain ⟨w,wp,addr⟩ := Ray40IntervalGeometry.chart k v phase
  obtain ⟨lo,hi⟩ := Ray40IntervalGeometry.deep_endpoints positive addr
  have wide := Ray40IntervalGeometry.large_buyer v
  rw [addr] at wide
  have smaller : 4^k*w ≤ 1+4^k*w := by omega
  have size : 5387*4^k*w≤buyer v := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ smaller).trans wide.le
  exact ⟨w,wp,size,lo,hi⟩

private theorem maximum (k w : ℕ) : max (1+3^k*w) (2+3^(k+1)*w)=2+3^(k+1)*w := by
  apply max_eq_right
  exact Nat.add_le_add (by decide)
    (Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))

private theorem bound (k : ℕ) {w : ℕ} (wp : 0<w) : 2+3^(k+1)*w≤(3^(k+1)+2)*w := by
  calc
    _ ≤ 2*w+3^(k+1)*w := Nat.add_le_add_right (Nat.le_mul_of_pos_right 2 wp) _
    _ = _ := by ring

private theorem affordable : A*196609*(3^4245+2) ≤ 2^30*5387*4^4244 := by decide +kernel
private theorem legacy : 2^4096*196609*(3^9887+2) ≤ 5387*4^9886 := by decide +kernel

private theorem deep_data (v : ℕ) (phase : terminal v%2^8488=1) :
    ∃ w, 0<w ∧ shortcutStep^[8521] (buyer v)=1+3^4244*w ∧
      shortcutStep^[8521] (9*buyer v-1)=2+3^4245*w ∧
      K*A*(196609*max (1+3^4244*w) (2+3^4245*w))≤old (buyer v) := by
  have power : (4:ℕ)^4244=2^8488 := by rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  obtain ⟨w,wp,size,lo,hi⟩ := orbit_data (k:=4244) (by decide) v (power.symm ▸ phase)
  refine ⟨w,wp,lo,hi,?_⟩
  rw [maximum]
  have buyer_price : old (buyer v)=K*(2^30*buyer v) := by rw [buyer_chart,Ray40IntervalCorePrice.buyer_fee]
  calc
    _ ≤ K*A*(196609*((3^4245+2)*w)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bound 4244 wp))
    _ = K*((A*196609*(3^4245+2))*w) := by ring
    _ ≤ K*((2^30*5387*4^4244)*w) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ affordable)
    _ = K*(2^30*(5387*4^4244*w)) := by ring
    _ ≤ K*(2^30*buyer v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = _ := buyer_price.symm

/-- At clock 8521 both positive endpoints are within the exact old-wallet interval. -/
theorem endpoints_inside (v : ℕ) (phase : terminal v%2^8488=1) :
    let limit := old (buyer v)/(K*A*196609)
    0<shortcutStep^[8521] (buyer v) ∧ shortcutStep^[8521] (buyer v)≤limit ∧
    0<shortcutStep^[8521] (9*buyer v-1) ∧ shortcutStep^[8521] (9*buyer v-1)≤limit := by
  obtain ⟨w,_,lo,hi,room⟩ := deep_data v phase
  have positive : 0<K*A*196609 := Nat.mul_pos coefficient_pos (by decide)
  have inside : max (1+3^4244*w) (2+3^4245*w) ≤ old (buyer v)/(K*A*196609) := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    calc
      _ = K*A*(196609*max (1+3^4244*w) (2+3^4245*w)) := by ac_rfl
      _ ≤ _ := room
  rw [lo,hi]
  exact ⟨Nat.add_pos_left (by decide) _,(le_max_left _ _).trans inside,
    Nat.add_pos_left (by decide) _,(le_max_right _ _).trans inside⟩

/-- Direct contacts and the exact old comparison row suffice for every
    invariant on the entire deep cylinder. -/
theorem old_pay {P : ℕ → Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (v : ℕ) (phase : terminal v%2^8488=1) (below : Below old P (buyer v)) : Q P (buyer v) := by
  obtain ⟨w,_,lo,hi,room⟩ := deep_data v phase
  let a := 1+3^4244*w
  let d := 2+3^4245*w
  let N := max a d
  have labels := EvenCoverCert.invariant_below_of_low0 inv N (fun j address =>
    below _ (by omega) (by omega) (by
      rw [row_fee]
      exact (Nat.mul_lt_mul_of_pos_left address coefficient_pos).trans_le room))
  have da : P a ↔ P 1 := labels a (by unfold a; positivity) (le_max_left _ _)
  have dd : P d ↔ P 1 := labels d (by unfold d; positivity) (le_max_right _ _)
  have lower := meet_labels inv (show Meets (buyer v) a from ⟨8521,0,lo⟩)
  have upper := meet_labels inv (show Meets (9*buyer v-1) d from ⟨8521,0,hi⟩)
  exact lower.trans (da.trans (dd.symm.trans upper.symm))

/-- The earlier interval already fits at the physical buyer, which is at
    most its previous rank. The two actual paths are ordinary contacts. -/
theorem legacy_physical (v : ℕ) (phase : terminal v%2^19772=1) :
    ∃ a d, Meets (buyer v) a ∧ Meets (9*buyer v-1) d ∧ 0<a ∧ 0<d ∧
      2^4096*(196609*max a d)≤buyer v := by
  have power : (4:ℕ)^9886=2^19772 := by rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  obtain ⟨w,wp,size,lo,hi⟩ := orbit_data (k:=9886) (by decide) v (power.symm ▸ phase)
  refine ⟨1+3^9886*w,2+3^9887*w,⟨19805,0,lo⟩,⟨19805,0,hi⟩,
    Nat.add_pos_left (by decide) _,Nat.add_pos_left (by decide) _,?_⟩
  rw [maximum]
  calc
    _ ≤ 2^4096*(196609*((3^9887+2)*w)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (bound 9886 wp))
    _ = (2^4096*196609*(3^9887+2))*w := by ring
    _ ≤ (5387*4^9886)*w := Nat.mul_le_mul_right _ legacy
    _ ≤ buyer v := size

#print axioms endpoints_inside
#print axioms old_pay
#print axioms legacy_physical
end CollatzConjecture.Ray40IntervalOriginalCore
