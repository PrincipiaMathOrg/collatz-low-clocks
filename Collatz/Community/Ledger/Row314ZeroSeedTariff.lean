import Collatz.Community.Ledger.Thin43Transport
import Collatz.Community.Ledger.Row314BatchMixedPrice

namespace CollatzConjecture.Row314ZeroSeedTariff

open Row314CommonRank (parent Paid)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Source)
open Row314PositiveSeedNeighborhoods (Family Ready)
open Row314SeedLapDescent (buyer helper)
open Row314CostedPointed (K)
open Row314BatchRetainedShield (stock)
open Row314TwoFamilyIndependentPointed (fee)
open Row314OwnOneFullGradeTable (grade)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private forms from Collatz.Community.Ledger.Row314SeedLapDescent
open private loop_of_cycle live_shift from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods

set_option exponentiation.threshold 10000
set_option maxRecDepth 40000

private theorem family_zero : Family 0 := .inl rfl
private theorem ready_zero : Ready 0 88 := by decide +kernel

/-- A height-one address with grade index zero pays at most the exact
    grade-one original tariff, including the marked and shielded cases. -/
theorem original_grade_one_cap {c : ℕ} (live : ThreeRow224Price.Live c)
    (row : c%419904=82) : old c≤(K*2^128)*c := by
  have phase : c%576=82 := by
    rw [←Nat.mod_mod_of_dvd c (by decide : (576:ℕ)∣419904),row]
  have openRow : c%288=82 := by
    rw [←Nat.mod_mod_of_dvd c (by decide : (288:ℕ)∣576),phase]
  have stockEq : stock c=fee c*c :=
    ThreeRow314Price.at_open314 live openRow
  have feeCap : fee c≤2^128 := by
    change Row314TwoFamilyPrice.price _ _ _ _ grade c≤2^128
    rw [Row314TwoFamilyPrice.off_six grade (by omega : c%4608≠946)]
    apply (Row314FlexiblePrice.own_cap grade phase).trans
    rw [Row314FootRank.idx,row]
    decide +kernel
  calc
    old c ≤ K*stock c := Row314BatchMixedPrice.ceiling Extra c
    _ = (K*fee c)*c := by rw [stockEq,Nat.mul_assoc]
    _ ≤ (K*2^128)*c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ feeCap)

theorem zero_seed_helper_residue {r w : ℕ} (six : 6≤r) :
    parent (helper 0 88 r w)%419904=82 := by
  have scale : (3:ℕ)^r=3^6*3^(r-6) := by
    rw [←pow_add,Nat.add_sub_of_le six]
  have addr : parent (helper 0 88 r w)=82+419904*(2^87*3^(r-6)*w) := by
    unfold helper parent
    rw [scale]
    ring
  rw [addr,Nat.add_mul_mod_self_left]

/-- The price of the zero-seed donor is controlled by its fixed
    ternary grade, rather than the ceiling over the whole rank. -/
theorem zero_seed_paid_at_factor {r w L : ℕ} (six : 6≤r) (pos : 0<w)
    (positive : 0<L) (ratio : (K*2^128)*(1+3^r)≤L*4^r)
    (buyerFloor : L*parent (buyer 0 88 r w)≤old (parent (buyer 0 88 r w))) :
    Paid old (buyer 0 88 r w) := by
  apply Row314SeedLapDescent.paid (loop_of_cycle ready_zero.1)
    (loop_of_cycle ready_zero.2)
  have helperLive : ThreeRow224Price.Live (parent (helper 0 88 r w)) :=
    live_shift family_zero (by decide : 3≤88) (3^r*w)
  have donor := original_grade_one_cap helperLive (zero_seed_helper_residue (w:=w) six)
  let D : ℕ := 288*2^88*w
  have head : parent 0≤D := Nat.le_trans (by decide +kernel)
    (Nat.le_mul_of_pos_right _ pos)
  have first : parent (helper 0 88 r w)=parent 0+3^r*D := (forms 0 88 r w).1
  have second : parent (buyer 0 88 r w)=parent 0+4^r*D := (forms 0 88 r w).2
  calc
    old (parent (helper 0 88 r w)) ≤ (K*2^128)*parent (helper 0 88 r w) := donor
    _ ≤ (K*2^128)*(D+3^r*D) := by
      rw [first]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right head _)
    _ = ((K*2^128)*(1+3^r))*D := by ring
    _ ≤ (L*4^r)*D := Nat.mul_le_mul_right _ ratio
    _ < L*parent (buyer 0 88 r w) := by
      rw [second,Nat.mul_assoc]
      apply Nat.mul_lt_mul_of_pos_left _ positive
      unfold parent
      omega
    _ ≤ old (parent (buyer 0 88 r w)) := buyerFloor

private theorem bridge_as_zero_seed {r t w : ℕ} (eq : t=2^(88+2*r-24)*w) :
    2^24*t=buyer 0 88 r w := by
  unfold buyer
  rw [eq,←Nat.mul_assoc,←pow_add,show 24+(88+2*r-24)=88+2*r by omega,zero_add]

private theorem source_zero_false (source : Source 0) : False :=
  source.seed (by simpa using
    (Row314BatchSeedCriterion.covered_small (a:=0) (by decide) family_zero 0))

theorem source_bridge_not_dvd_2266 {t : ℕ} (source : Source (2^24*t)) :
    ¬(2:ℕ)^2266∣t := by
  rintro ⟨w,hw⟩
  by_cases zero : w=0
  · apply source_zero_false
    simpa [hw,zero] using source
  have address := bridge_as_zero_seed (r:=1101) hw
  apply source.crossed
  apply Or.inl
  rw [address]
  apply zero_seed_paid_at_factor (r:=1101) (L:=1) (by decide) (Nat.pos_of_ne_zero zero)
    (by decide) (by decide +kernel)
  rw [one_mul]
  apply Row314BatchMixedPrice.physical Extra
  unfold buyer parent
  omega

theorem unmarked_source_bridge_not_dvd_538 {t : ℕ} (source : Source (2^24*t))
    (unmarked : ¬Thin43Transport.Mark (parent (2^24*t))) :
    ¬(2:ℕ)^538∣t := by
  rintro ⟨w,hw⟩
  by_cases zero : w=0
  · apply source_zero_false
    simpa [hw,zero] using source
  have heavy := (Thin43Transport.source_price source unmarked).2.2
  have address := bridge_as_zero_seed (r:=237) hw
  apply source.crossed
  apply Or.inl
  rw [address]
  apply zero_seed_paid_at_factor (r:=237) (L:=K*2^30) (by decide) (Nat.pos_of_ne_zero zero)
    (by decide +kernel) (by decide +kernel)
  rw [←address,heavy,Nat.mul_assoc]

#print axioms original_grade_one_cap
#print axioms zero_seed_helper_residue
#print axioms zero_seed_paid_at_factor
#print axioms source_bridge_not_dvd_2266
#print axioms unmarked_source_bridge_not_dvd_538
end CollatzConjecture.Row314ZeroSeedTariff
