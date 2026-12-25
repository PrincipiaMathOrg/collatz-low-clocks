import Collatz.Community.Ledger.Original54HeightOneBook
import Collatz.Community.Ledger.Original54HeightOneRank
namespace CollatzConjecture.Original54HeightOneBookRank
open ThreeLowPairRank (Q)
open Original54HeightOneBook (B D)
open ThreeRow224Price (Live)

theorem weighted {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L M : ℕ)
    (price : ℕ→ℕ) (v : Fin 37) (q : ℕ) (pos : 0<price (B v q))
    (ratio : price (D v q)≤5*price (B v q))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L price M) P (B v q)) : Q P (B v q) := by
  obtain ⟨⟨i,j,b,d⟩,small⟩:=Original54HeightOneBook.height_size v q
  have lb : Live (B v q) := by rw [b];exact Original54HeightOneRank.live _
  have ld : Live (D v q) := by rw [d];exact Original54HeightOneRank.live _
  have a:=ThreeRow314Price.at_open314 (L:=L) (price:=price) (multiplier:=M) lb (by rw [b];omega)
  have c:=ThreeRow314Price.at_open314 (L:=L) (price:=price) (multiplier:=M) ld (by rw [d];omega)
  have fee : ThreeRow314Price.weight L price M (D v q)<ThreeRow314Price.weight L price M (B v q) := by
    rw [a,c]
    calc
      _≤(5*price (B v q))*D v q := Nat.mul_le_mul_right _ ratio
      _=price (B v q)*(5*D v q) := by ring
      _<_ := Nat.mul_lt_mul_of_pos_left small pos
  exact Original54HeightOneBook.transfer inv v q (below _ (by rw [d];omega) (by rw [d];omega) fee)

theorem paid {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L : ℕ) (v : Fin 37) (q : ℕ)
    (below : TriplingAgreementBelowWith (Row314OwnThreeFourFive.weight L) P (B v q)) : Q P (B v q) := by
  obtain ⟨⟨i,j,b,d⟩,_⟩:=Original54HeightOneBook.height_size v q
  apply weighted inv L Row314OwnThreeFourFive.ceiling Row314OwnThreeFourFive.price v q _ _ below
  · rw [b,Original54HeightOneRank.one_price];decide
  · rw [b,d,Original54HeightOneRank.one_price,Original54HeightOneRank.one_price];decide
#print axioms weighted
#print axioms paid
end CollatzConjecture.Original54HeightOneBookRank
