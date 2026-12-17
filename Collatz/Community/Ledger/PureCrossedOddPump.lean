import Collatz.Community.Ledger.PureBelowQuarterCatalogue

namespace CollatzConjecture.PureCrossedOddPump
open Function TriplingNineStackedThree PureEvenRow303Price Zero81RankPurchases
open private safeLow from Collatz.Community.Ledger.PureBelowQuarterCatalogue
open private labels_contact from Collatz.Community.Ledger.PureBelowQuarterOuterTrits

private theorem oddStep (z : ℕ) (pos : 0 < z) :
    shortcutStep (2*z-1) = 3*z-1 := by
  have odd : ¬ Even (2*z-1) := by rw [Nat.even_iff]; omega
  rw [shortcutStep, ite_eq_right odd]
  omega

theorem oddRun (n z : ℕ) (pos : 0 < z) :
    shortcutStep^[n] (2^n*z-1) = 3^n*z-1 := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have positive : 0 < 2^n*z := Nat.mul_pos (by positivity) pos
    have scale : 2^(n+1)*z = 2*(2^n*z) := by rw [pow_succ]; ring
    rw [iterate_succ_apply, scale,
      oddStep _ positive, show 3*(2^n*z) = 2^n*(3*z) by ring,
      ih (3*z) (by omega), pow_succ, Nat.mul_assoc]

def donor (q : ℕ) : ℕ := 91 + 1024*q
def buyer (v : ℕ) : ℕ := 16*(448900792+1162261467*v)-12

private theorem prefixLower (q : ℕ) :
    shortcutStep^[10] (9*donor q-1) = 65+729*q := by
  have x : 9*donor q-1 = 818+2^10*(9*q) := by unfold donor; norm_num; omega
  have value : shortcutStep^[10] 818 = 65 := by decide +kernel
  have slope : shortcutSlope 10 818 = 81 := by decide +kernel
  rw [x, shortcutIterate_add_pow, value, slope]
  ring

private theorem prefixUpper (q : ℕ) :
    shortcutStep^[8] (donor q) = 263+2916*q := by
  have x : donor q = 91+2^8*(4*q) := by unfold donor; norm_num; omega
  have value : shortcutStep^[8] 91 = 263 := by decide +kernel
  have slope : shortcutSlope 8 91 = 729 := by decide +kernel
  rw [x, shortcutIterate_add_pow, value, slope]
  ring

private theorem suffixLower (v : ℕ) :
    shortcutStep^[24] (12959744+33554432*v-1) = 2693404748+6973568802*v := by
  have x : 12959744+33554432*v-1 = 12959743+2^24*(2*v) := by norm_num; omega
  have value : shortcutStep^[24] 12959743 = 2693404748 := by decide +kernel
  have slope : shortcutSlope 24 12959743 = 3486784401 := by decide +kernel
  rw [x, shortcutIterate_add_pow, value, slope]
  ring

private theorem suffixUpper (v : ℕ) :
    shortcutStep^[27] (4*(12959744+33554432*v)-1) = 36360964091+94143178827*v := by
  have x : 4*(12959744+33554432*v)-1 = 51838975+2^27*v := by norm_num; omega
  have value : shortcutStep^[27] 51838975 = 36360964091 := by decide +kernel
  have slope : shortcutSlope 27 51838975 = 94143178827 := by decide +kernel
  rw [x, shortcutIterate_add_pow, value, slope]

private theorem buyerLower (v : ℕ) :
    shortcutStep^[3] (buyer v) = 2693404748+6973568802*v := by
  have x : buyer v = 4+2^3*(897801582+2324522934*v) := by unfold buyer; norm_num; omega
  have value : shortcutStep^[3] 4 = 2 := by decide +kernel
  have slope : shortcutSlope 3 4 = 3 := by decide +kernel
  rw [x, shortcutIterate_add_pow, value, slope]
  ring

private theorem buyerUpper (v : ℕ) :
    shortcutStep^[4] (9*buyer v-1) = 36360964091+94143178827*v := by
  have x : 9*buyer v-1 = 35+2^4*(4040107119+10460353203*v) := by unfold buyer; norm_num; omega
  have value : shortcutStep^[4] 35 = 20 := by decide +kernel
  have slope : shortcutSlope 4 35 = 9 := by decide +kernel
  rw [x, shortcutIterate_add_pow, value, slope]
  ring

/-- The two crossed contacts survive insertion of any common odd-run length. -/
theorem contacts (n q v z : ℕ) (pos : 0 < z)
    (pre : 2^n*z = 66+729*q) (post : 3^n*z = 12959744+33554432*v) :
    shortcutStep^[34+n] (9*donor q-1) = shortcutStep^[3] (buyer v) ∧
    shortcutStep^[35+n] (donor q) = shortcutStep^[4] (9*buyer v-1) := by
  have lowerStart : shortcutStep^[10] (9*donor q-1) = 2^n*z-1 := by
    rw [prefixLower, pre]
    omega
  have upperStart : shortcutStep^[8] (donor q) = 2^n*(4*z)-1 := by
    rw [prefixUpper, show 2^n*(4*z) = 4*(2^n*z) by ring, pre]
    omega
  have lowerEnd : shortcutStep^[n] (shortcutStep^[10] (9*donor q-1)) =
      12959744+33554432*v-1 := by
    rw [lowerStart, oddRun n z pos, post]
  have upperEnd : shortcutStep^[n] (shortcutStep^[8] (donor q)) =
      4*(12959744+33554432*v)-1 := by
    rw [upperStart, oddRun n (4*z) (by omega),
      show 3^n*(4*z) = 4*(3^n*z) by ring, post]
  constructor
  · calc
      shortcutStep^[34+n] (9*donor q-1) =
          shortcutStep^[24] (shortcutStep^[n] (shortcutStep^[10] (9*donor q-1))) := by
        rw [← iterate_add_apply, ← iterate_add_apply, show 24+n+10=34+n by omega]
      _ = 2693404748+6973568802*v := by rw [lowerEnd, suffixLower]
      _ = shortcutStep^[3] (buyer v) := (buyerLower v).symm
  · calc
      shortcutStep^[35+n] (donor q) =
          shortcutStep^[27] (shortcutStep^[n] (shortcutStep^[8] (donor q))) := by
        rw [← iterate_add_apply, ← iterate_add_apply, show 27+n+8=35+n by omega]
      _ = 36360964091+94143178827*v := by rw [upperEnd, suffixUpper]
      _ = shortcutStep^[4] (9*buyer v-1) := (buyerUpper v).symm

theorem size (n q v z m : ℕ) (positive : 0 < m)
    (pre : 2^n*z = 66+729*q) (post : 3^n*z = 12959744+33554432*v)
    (rate : m*(2147483648*2^n) ≤ 847288609443*3^n) :
    m*donor q < buyer v := by
  have cl : 729*donor q < 1024*(2^n*z) := by
    rw [pre]
    unfold donor
    omega
  have bl : (1162261467*3^n)*z < 2097152*buyer v := by
    rw [Nat.mul_assoc, post]
    unfold buyer
    omega
  have h : (847288609443*3^n)*donor q < (2147483648*2^n)*buyer v := by
    calc
      _ = (1162261467*3^n)*(729*donor q) := by ring
      _ < (1162261467*3^n)*(1024*(2^n*z)) :=
        Nat.mul_lt_mul_of_pos_left cl (by positivity)
      _ = (1024*2^n)*((1162261467*3^n)*z) := by ring
      _ < (1024*2^n)*(2097152*buyer v) :=
        Nat.mul_lt_mul_of_pos_left bl (by positivity)
      _ = _ := by ring
  have ht := Nat.mul_lt_mul_of_pos_left h positive
  have hr := Nat.mul_le_mul_right (buyer v) rate
  have strictly : (847288609443*3^n)*(m*donor q) <
      (847288609443*3^n)*buyer v := by
    calc
      _ = m*((847288609443*3^n)*donor q) := by ring
      _ < m*((2147483648*2^n)*buyer v) := ht
      _ = (m*(2147483648*2^n))*buyer v := by ring
      _ ≤ _ := hr
  by_contra! failed
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ failed)) strictly

theorem purchases (n q v z : ℕ) (pos : 0 < z)
    (pre : 2^n*z = 66+729*q) (post : 3^n*z = 12959744+33554432*v)
    (unitPhase : donor q % 9 = 1) (buyerPhase : buyer v % 576 = 244)
    (smaller : donor q < buyer v)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (TriplingAgreementBelowWith EvenCoverActualParent.W P (buyer v) →
      (P (buyer v) ↔ P (9*buyer v-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P (buyer v) →
      (P (buyer v) ↔ P (9*buyer v-1))) := by
  have positive : 0 < donor q := by unfold donor; omega
  have row : donor q % 144 = 91 := by unfold donor at *; omega
  have not64 : ¬ 64 ∣ 3*donor q-1 := by
    rintro ⟨w, e⟩
    unfold donor at e
    omega
  have fee : donor q/144%8 ≠ 5 := by unfold donor at *; omega
  have safe : Safe (donor q) := by
    apply safeLow
    unfold donor
    omega
  have unit := (donorRowOf (donor q) row not64 fee).2
  have donorFees := bothFeesOf (donor q) row not64 fee safe
  have form : buyer v = 244+576*(buyer v/576) := by omega
  have original : EvenCoverActualParent.W (buyer v) = 81000*buyer v := by
    rw [form]
    exact HeightThreeNormalForm.price _
  have successor : ThreeHeightSixRank.W (buyer v) = 4617*buyer v := by
    rw [form]
    exact SuccessorExactEvenGate.callerPrice _
  obtain ⟨leftContact,rightContact⟩ := contacts n q v z pos pre post
  have transport (agree : P (donor q) ↔ P (9*donor q-1)) :
      P (buyer v) ↔ P (9*buyer v-1) :=
    (labels_contact inv leftContact).trans
      (agree.symm.trans (labels_contact inv rightContact).symm)
  constructor
  · intro below
    apply transport
    apply below _ positive unit
    rw [donorFees.1, original]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
  · intro below
    apply transport
    apply below _ positive unit
    rw [donorFees.2, successor]
    omega

#print axioms oddRun
#print axioms contacts
#print axioms size
#print axioms purchases
end CollatzConjecture.PureCrossedOddPump
