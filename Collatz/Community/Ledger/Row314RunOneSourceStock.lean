import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314RunOneSourceStock
open ThreeHeightSixGateCertificates (Gate)
open ThreeRow224Price (Live)
open Row314GraphModularAvoid (Ray In disjoint)
open Row314TwoFamilyIndependentPointed (Keep fee)
open Row314LocalizedFootprints (LowDonors)
open Row314FootRank (Foot b81_68)
set_option exponentiation.threshold 4096
set_option maxRecDepth 60000
set_option maxHeartbeats 36000000

noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high fee
abbrev source (t : ℕ) := 273737926450+990677827584*t

private theorem live (t : ℕ) : Live (source t) := by
  have address : source t=2098+2304*((source t)/2304) := by unfold source; omega
  exact address ▸ Original54CrossedRank.h2live _

private def phase : Ray := (273737926450,990677827584)
private def clearGate (g : Gate) : Bool := disjoint g.form.constant g.form.slope phase

private theorem incompatible {b : ℕ} {g : Gate} (inside : In phase b)
    (ok : clearGate g = true) (eq : b%g.form.slope = g.form.constant%g.form.slope) : False := by
  have a : Nat.ModEq g.form.slope b g.form.constant := eq
  have v : Nat.ModEq phase.2 b phase.1 := inside
  exact (of_decide_eq_true ok)
    ((a.of_dvd (Nat.gcd_dvd_right phase.2 g.form.slope)).symm.trans
      (v.of_dvd (Nat.gcd_dvd_left phase.2 g.form.slope)))

private theorem cheapCheck {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all clearGate = true := by
  cases book <;> decide +kernel

private theorem interiorCheck {rs : List Row314FootInterior.Receipt}
    (path : Row314JointInterior.PathData rs) : rs.all (fun r => clearGate r.gate) = true := by
  cases path <;> decide +kernel

private theorem notFloor (z : ℕ) : ¬ Row314StratifiedPrice.Floor LowDonors (source z) := by
  have inside : In phase (source z) := by
    change (273737926450+990677827584*z)%990677827584 =
      273737926450%990677827584
    omega
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,_⟩)
  · rcases Row314LocalizedFootprints.lowDonors_subset low with
      ⟨gs,book,g,mem,eq⟩ | ⟨rs,path,r,mem,eq⟩
    · exact incompatible inside (List.all_eq_true.mp (cheapCheck book) g mem) eq
    · exact incompatible (g := r.gate) inside
        (List.all_eq_true.mp (interiorCheck path) r mem) eq
  · change source z = 82+288*(127+288*t) at eq
    unfold source at eq
    omega
  · change source z = 82+288*(1007+1728*t) at eq
    unfold source at eq
    omega

/-- The actual source tariff, including the first and slope of its genuine Foot receipt. -/
theorem source_stock (z : ℕ) : stock (source z) = 2^65 * source z := by
  classical
  have five : source z % 2304 = 2098 := by unfold source; omega
  have good : ¬ Row314OwnThreeFourFive.Raised (source z) := by
    unfold Row314OwnThreeFourFive.Raised source
    omega
  have ft : Foot (source z) := by
    refine ⟨b81_68,.of81_68,b81_68[17]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (273737926450+990677827584*z)%30958682112 =
      57027151666%30958682112
    omega
  have kept : Keep (source z) := Or.inl (Or.inl ft)
  have middle : Row314StratifiedPrice.Middle (source z) := Or.inl ft
  have price : fee (source z) = 2^65 := by
    unfold fee
    rw [Row314TwoFamilyPrice.off_six _ (by unfold source; omega),
        Row314FlexiblePrice.at_not_one _ (by unfold source; omega),
        Row314StratifiedPrice.price, if_pos ⟨five,good⟩, if_neg (not_not_intro kept),
        if_neg (notFloor z), if_pos middle] <;> rfl
  unfold stock Row314CostedPointed.oldWeight Row314TariffBottom.weight
  rw [ThreeRow314Price.at_open314 (live z) (by unfold source; omega),price]


#print axioms source_stock
end CollatzConjecture.Row314RunOneSourceStock
