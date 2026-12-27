import Collatz.Community.Ledger.Row314StratifiedPrice
import Collatz.Community.Ledger.Row314JointFootprints

namespace CollatzConjecture.Row314StratDirect
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314StratifiedPrice (weight price)
open private Legal replay LowForm low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 2048

theorem pay {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} {L : ℕ} {f g : Form} {amount limit t : ℕ}
    (right : f.constant%288=82 ∧ f.slope%288=0) (gright : g.constant%288=82 ∧ g.slope%288=0) (safe : Safe g)
    (fits : amount*g.constant < limit*f.constant ∧ amount*g.slope ≤ limit*f.slope)
    (grow : limit ≤ price A X G (value f t)) (cost : price A X G (value g t) ≤ amount)
    (live : Live (value f t)) (below : TriplingAgreementBelowWith (weight A X G L) P (value f t)) :
    Q P (value g t) := by
  have br := mod_val f t _ _ right.1 right.2
  have gr := mod_val g t _ _ gright.1 gright.2
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have bound : amount *value g t < limit*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le fits.1 (Nat.mul_le_mul_right t fits.2)
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live br]
  exact (Nat.mul_le_mul_right _ cost).trans_lt (bound.trans_le (Nat.mul_le_mul_right _ grow))

theorem ownlow {A X : ℕ → Prop} (G : ℕ → ℕ) {g : Form} (t : ℕ) (lo : LowForm g)
    (one : value g t%576=82) (foot : Row314FootRank.Foot (value g t)) : price A X G (value g t) ≤ 2^30 := by
  classical
  rw [Row314StratifiedPrice.at_noncomp5 G (by omega),Row314FootRank.price,if_neg (low_at lo t),if_neg (by omega),if_pos one,if_pos foot]
  decide

theorem sixcost {A X : ℕ → Prop} (G : ℕ → ℕ) {g : Form} (t : ℕ) (lo : LowForm g)
    (six : value g t%4608=946) : price A X G (value g t) ≤ 2^94 := by
  classical
  rw [Row314StratifiedPrice.at_noncomp5 G (by omega),Row314FootRank.price,if_neg (low_at lo t),if_pos six]
  decide

end CollatzConjecture.Row314StratDirect
