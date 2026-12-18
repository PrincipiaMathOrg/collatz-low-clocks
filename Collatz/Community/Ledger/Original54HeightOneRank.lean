import Collatz.Community.Ledger.Original54HeightOne
import Collatz.Community.Ledger.Row314OwnThreeFourFive
namespace CollatzConjecture.Original54HeightOneRank
open Function Original54HeightOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- All even row indices have own height one and companion height three. -/
theorem live (u : ℕ) : Live (82+576*u) := by
  refine ⟨Or.inr (Or.inr ⟨2*u,by ring,?_⟩),Or.inr (by omega)⟩
  rintro (⟨z,h⟩|⟨z,h⟩|⟨g,w,h,_⟩)
  · omega
  · omega
  · have dv : 64∣4^(g+11)*w := dvd_mul_of_dvd_left
        (by exact (show (4:ℕ)^3∣4^(g+11) from Nat.pow_dvd_pow 4 (by omega))) _
    omega

theorem one_price (u : ℕ) : Row314OwnThreeFourFive.price (82+576*u)=1 := by
  have off : ¬Row314OwnThreeFourFive.Raised (82+576*u) := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  simp only [Row314OwnThreeFourFive.price,ite_eq_right off]

/-- Applies to the final row-314 coefficient as soon as its ratio at the
actual helper and caller is known. A factor of five remains affordable. -/
theorem tariff {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L M : ℕ)
    (price : ℕ→ℕ) (z : ℕ) (pos : 0<price (B z)) (ratio : price (d z)≤5*price (B z))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L price M) P (B z)) : Q P (B z) := by
  obtain ⟨caller,helper⟩:=rows z
  have lb : Live (B z) := by rw [caller];exact live _
  have ld : Live (d z) := by rw [helper];exact live _
  have a:=ThreeRow314Price.at_open314 (L:=L) (price:=price) (multiplier:=M) lb (by rw [caller];omega)
  have c:=ThreeRow314Price.at_open314 (L:=L) (price:=price) (multiplier:=M) ld (by rw [helper];omega)
  have small : ThreeRow314Price.weight L price M (d z)<ThreeRow314Price.weight L price M (B z) := by
    rw [a,c]
    calc
      _≤(5*price (B z))*d z := Nat.mul_le_mul_right _ ratio
      _=price (B z)*(5*d z) := by ring
      _<_ := Nat.mul_lt_mul_of_pos_left (strict z).1 pos
  exact payment inv z (below _ (by rw [helper];omega) (by rw [helper];omega) small)

theorem paid {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L z : ℕ)
    (below : TriplingAgreementBelowWith (Row314OwnThreeFourFive.weight L) P (B z)) : Q P (B z) := by
  obtain ⟨caller,helper⟩:=rows z
  apply tariff inv L Row314OwnThreeFourFive.ceiling Row314OwnThreeFourFive.price z _ _ below
  · rw [caller,one_price];decide
  · rw [caller,helper,one_price,one_price];decide

#print axioms live
#print axioms tariff
#print axioms paid
end CollatzConjecture.Original54HeightOneRank
