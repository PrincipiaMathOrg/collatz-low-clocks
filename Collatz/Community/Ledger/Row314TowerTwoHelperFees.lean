import Collatz.Community.Ledger.Row314TowerTwoHelper
import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314IntegerAnchorsIndependent

/-!
# Row 314 tower rule at the common-rank weight `Row314MiddleFootprints.weight L`

Part (4) of m-2c401a5c90a0. For `h = hh z ≡ −1 (mod 2^39)` with a Kept caller
`B = 82 + 288h` off the Floor, and the two helpers `c1, c2` of `Row314TowerTwoHelper`:
* all three are Live; `c1, c2` are own-one rows (`≡ 82 mod 576`), `B` is companion five;
* caller fee: `2^65 ≤ fee(B) ≤ 2^94` (`caller_bounds`: Kept, not Promoted, not Floor);
* helper fee: `fee(cᵢ) = 2^30` if `Shield cᵢ`, else `factor (grade (idx cᵢ)) ≥ 2^96`
  (`helper_on`, `helper_off`).
Hence (`fees_iff`): both helpers are below the caller at `weight L` **iff** both are in
`Shield`. Off `Shield` the fee fails at that helper (tier: own-one grade tier, fee ≥ 2^96,
against a caller fee ≤ 2^94). `Cut` is the paid part, removed by `remaining_iff` from
`Row314MiddleFootprints.Remaining` (the steer's starting criterion), with
`open_steps_iff_remaining` on the same rank.
-/

namespace CollatzConjecture.Row314TowerTwoHelperFees
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314TowerTwoHelper (hh BB c1 c2)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option exponentiation.threshold 2048
set_option maxHeartbeats 4000000

private theorem live_of (k : ℕ) (hv : ¬2^6∣46+162*k) (cv : ¬2^7∣56+216*k)
    (seed : ¬4^11∣3*(82+288*k)-278) : Live (82+288*k) := by
  refine ⟨Or.inr (Or.inr ⟨k,rfl,?_⟩),Or.inr (by omega)⟩
  rintro (e|e|⟨g,w,eq,_⟩)
  · exact hv e
  · exact cv e
  · apply seed
    obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    exact ⟨v*w,by rw [hv,Nat.mul_assoc] at eq; omega⟩

theorem liveB (z : ℕ) : Live (BB z) := by
  show Live (82+288*(549755813887+549755813888*z))
  exact live_of _ (by omega) (by omega) (by omega)

theorem live1 (z : ℕ) : Live (c1 z) := by
  rw [(Row314TowerTwoHelper.index_eq z).1]
  exact live_of _ (by omega) (by omega) (by omega)

theorem live2 (z : ℕ) : Live (c2 z) := by
  rw [(Row314TowerTwoHelper.index_eq z).2]
  exact live_of _ (by omega) (by omega) (by omega)

theorem helper_rows (z : ℕ) :
    c1 z % 576 = 82 ∧ c1 z % 4608 ≠ 946 ∧ c1 z % 2304 ≠ 2098 ∧
    c2 z % 576 = 82 ∧ c2 z % 4608 ≠ 946 ∧ c2 z % 2304 ≠ 2098 := by
  rw [(Row314TowerTwoHelper.index_eq z).1, (Row314TowerTwoHelper.index_eq z).2]
  omega

theorem caller_rows (z : ℕ) :
    BB z % 288 = 82 ∧ BB z % 2304 = 2098 ∧ BB z % 9437184 ≠ 6010930 ∧
    BB z % 4608 ≠ 946 ∧ BB z % 576 ≠ 82 ∧ 158329674399538 ≤ BB z := by
  simp only [BB, hh]
  omega

theorem helpers_ge (z : ℕ) : BB z ≤ c1 z ∧ BB z ≤ c2 z ∧ c1 z ≤ 32768 * BB z + 6750208 ∧
    c2 z ≤ 8 * BB z + 2 := by
  obtain ⟨f1, f2⟩ := Row314TowerTwoHelper.helper_formula z
  rw [show (2:ℕ)^15 = 32768 by norm_num] at f1
  have := (caller_rows z).2.2.2.2.2
  rw [f1, f2]
  omega

/-- The weight on a Live row-314 point is its fee times the point. -/
theorem w_eq {L b : ℕ} (live : Live b) (row : b % 288 = 82) :
    Row314MiddleFootprints.weight L b =
      Row314MiddleRaise.price (Row314MiddleFootprints.Allowed) b * b :=
  ThreeRow314Price.at_open314 live row

theorem helper_on {E : ℕ → Prop} {c : ℕ} (one : c%576=82) (six : c%4608≠946)
    (five : c%2304≠2098) (s : Shield c) : Row314MiddleRaise.price E c = 2^30 := by
  rw [Row314MiddleRaise.non_five five]
  show Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c = 2^30
  rw [Row314TwoFamilyPrice.off_six grade six]
  exact Row314FlexiblePrice.at_low grade one s

theorem helper_off {E : ℕ → Prop} {c : ℕ} (one : c%576=82) (six : c%4608≠946)
    (five : c%2304≠2098) (s : ¬Shield c) :
    Row314MiddleRaise.price E c = Row314FootRank.factor (grade (Row314FootRank.idx c)) := by
  rw [Row314MiddleRaise.non_five five]
  show Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c = _
  rw [Row314TwoFamilyPrice.off_six grade six, Row314FlexiblePrice.at_grade grade one s]

theorem factor_ge (k : ℕ) : 2^96 ≤ Row314FootRank.factor k := by
  unfold Row314FootRank.factor
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem caller_bounds {z : ℕ} (keep : Row314MiddleFootprints.Kept (BB z))
    (off : ¬Row314StratifiedPrice.Floor LowDonors (BB z)) :
    2^65 ≤ Row314MiddleRaise.price (Row314MiddleFootprints.Allowed) (BB z) ∧
      Row314MiddleRaise.price (Row314MiddleFootprints.Allowed) (BB z) ≤ 2^94 := by
  obtain ⟨_, five, r, six, one, _⟩ := caller_rows z
  rw [Row314MiddleRaise.off keep.2]
  refine ⟨Row314IntegerAnchorsIndependent.five_fee five r keep.1 off, ?_⟩
  show Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (BB z) ≤ 2^94
  rw [Row314TwoFamilyPrice.off_six grade six, Row314FlexiblePrice.at_not_one grade one]
  exact Row314StratifiedPrice.at_kept grade five (Row314IntegerAnchorsIndependent.not_raised five r) keep.1

private theorem fail {p q x y : ℕ} (hp : 2^96 ≤ p) (hq : q ≤ 2^94) (hxy : y ≤ x) (hy : 0 < y) :
    ¬ p*x < q*y := by
  intro lt
  have a : q*y ≤ 2^94*y := Nat.mul_le_mul_right y hq
  have b : 2^96*y ≤ p*x := Nat.mul_le_mul hp hxy
  have c : 0 < 2^94*y := Nat.mul_pos (by decide) hy
  rw [show (2:ℕ)^96 = 4*2^94 by norm_num, Nat.mul_assoc] at b
  omega

private theorem ok {q x y : ℕ} (hq : 2^65 ≤ q) (hx : x ≤ 32768*y + 6750208)
    (hy : 158329674399538 ≤ y) : 2^30*x < q*y := by
  have a : 2^65*y ≤ q*y := Nat.mul_le_mul_right y hq
  have b : 2^30*x ≤ 2^30*(32768*y + 6750208) := Nat.mul_le_mul_left _ hx
  rw [show (2:ℕ)^30 = 1073741824 by norm_num] at b ⊢
  rw [show (2:ℕ)^65 = 36893488147419103232 by norm_num] at a
  omega

/-- At the common-rank weight, rule R's two fees hold exactly when both helpers are `Shield`. -/
theorem fees_iff {L z : ℕ} (keep : Row314MiddleFootprints.Kept (BB z))
    (off : ¬Row314StratifiedPrice.Floor LowDonors (BB z)) :
    (Row314MiddleFootprints.weight L (c1 z) < Row314MiddleFootprints.weight L (BB z) ∧
      Row314MiddleFootprints.weight L (c2 z) < Row314MiddleFootprints.weight L (BB z)) ↔
    (Shield (c1 z) ∧ Shield (c2 z)) := by
  obtain ⟨lo, hi⟩ := caller_bounds keep off
  obtain ⟨rowB, _, _, _, _, big⟩ := caller_rows z
  obtain ⟨one1, six1, five1, one2, six2, five2⟩ := helper_rows z
  obtain ⟨ge1, ge2, le1, le2⟩ := helpers_ge z
  have row1 : c1 z % 288 = 82 := by omega
  have row2 : c2 z % 288 = 82 := by omega
  rw [w_eq (liveB z) rowB, w_eq (live1 z) row1, w_eq (live2 z) row2]
  constructor
  · rintro ⟨o1, o2⟩
    constructor
    · by_contra s
      rw [helper_off one1 six1 five1 s] at o1
      exact fail (factor_ge _) hi ge1 (by omega) o1
    · by_contra s
      rw [helper_off one2 six2 five2 s] at o2
      exact fail (factor_ge _) hi ge2 (by omega) o2
  · rintro ⟨s1, s2⟩
    rw [helper_on one1 six1 five1 s1, helper_on one2 six2 five2 s2]
    exact ⟨ok lo le1 big, ok lo (by omega) big⟩

/-- Rule R pays every Kept caller off the Floor whose two helpers are `Shield`. -/
theorem goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L z : ℕ}
    (keep : Row314MiddleFootprints.Kept (BB z))
    (off : ¬Row314StratifiedPrice.Floor LowDonors (BB z))
    (s1 : Shield (c1 z)) (s2 : Shield (c2 z)) :
    Row314TariffBottom.Goal (Row314MiddleFootprints.weight L) P (hh z) := fun below =>
  have o := (fees_iff keep off).2 ⟨s1, s2⟩
  Row314TowerTwoHelper.pay inv z o.1 o.2 below

/-- The paid part of the tower class. -/
def Cut (h : ℕ) : Prop :=
  ∃ z, h = hh z ∧ ¬Row314StratifiedPrice.Floor LowDonors (BB z) ∧ Shield (c1 z) ∧ Shield (c2 z)

/-- `Row314MiddleFootprints.Remaining` with the cut removed. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Shield Row314MiddleFootprints.Kept h → h%32768≠20871 →
    ¬Row314CompSixCuts.Six h → ¬Row314CommonRank.Paid (Row314MiddleFootprints.weight L) h →
    ¬Checked h → ¬Cut h → Row314TariffBottom.Goal (Row314MiddleFootprints.weight L) P h

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h tight special six paid checked _
    exact old h tight special six paid checked
  · intro next h tight special six paid checked
    by_cases cut : Cut h
    · obtain ⟨z, rfl, off, s1, s2⟩ := cut
      rcases tight with ⟨e, _⟩ | ⟨_, keep⟩
      · simp only [hh] at e; omega
      · exact goal inv keep off s1 s2
    · exact next h tight special six paid checked cut

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans (remaining_iff invariant L)

#print axioms fees_iff
#print axioms goal
#print axioms remaining_iff
#print axioms open_steps_iff_remaining

end CollatzConjecture.Row314TowerTwoHelperFees
