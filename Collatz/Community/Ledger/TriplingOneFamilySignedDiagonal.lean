import Collatz.Community.Ledger.TriplingOneFamilyPoweredSquare
import Collatz.Community.Ledger.TriplingOneFamilySourceExcision

namespace CollatzConjecture.TriplingOneFamilySignedDiagonal
open TriplingOneFamilyPoweredSquare TriplingOneFamilySourceExcision

/-- The two separate lap counts are minimal for the original outside tariff. -/
theorem tariff_powers :
    2187^219 < 1769481 * 2048^219 ∧ 1769481 * 2048^220 < 2187^220 ∧
    9^122 < 1769481 * 8^122 ∧ 1769481 * 8^123 < 9^123 := by
  decide +kernel

private theorem scale_bounds (u : ℕ) :
    1769481 * A 220 123 u ≤ Y 220 123 u ∧
    1769481 * B 220 123 u ≤ Y 220 123 u ∧
    1769481 * M 220 123 u ≤ Y 220 123 u := by
  have h₁ : 1769481*(16384*2048^220*9^123) ≤ 16384*2187^220*9^123 := by decide +kernel
  have h₂ : 1769481*(16384*2187^220*8^123) ≤ 16384*2187^220*9^123 := by decide +kernel
  have h₃ : 1769481*(16384*2048^220*8^123) ≤ 16384*2187^220*9^123 := by decide +kernel
  exact ⟨by simpa only [A,Y,Nat.mul_assoc] using Nat.mul_le_mul_right u h₁,
         by simpa only [B,Y,Nat.mul_assoc] using Nat.mul_le_mul_right u h₂,
         by simpa only [M,Y,Nat.mul_assoc] using Nat.mul_le_mul_right u h₃⟩

private theorem physical_price {c y : ℕ} (pos : 0 < y) (bound : 1769481*c ≤ y) :
    1769481*point c < point y := by
  unfold point
  omega

/-- All three helpers fit even if each pays the largest allowed multiplier. -/
theorem at_bounded_rank {V : ℕ → ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (floor_price : ∀ c, c ≤ V c) (ceiling_price : ∀ c, V c ≤ 1769481*c)
    (u : ℕ) (pos : 0 < u)
    (below : TriplingAgreementBelowWith V P (point (Y 220 123 u))) :
    Comparison P (point (Y 220 123 u)) := by
  have yp : 0 < Y 220 123 u := by unfold Y; positivity
  have pay (c : ℕ) (bound : 1769481*c ≤ Y 220 123 u) :
      V (point c) < V (point (Y 220 123 u)) :=
    (ceiling_price _).trans_lt ((physical_price yp bound).trans_le (floor_price _))
  obtain ⟨ha,hb,hm⟩ := scale_bounds u
  exact at_three_original_prices hp below 220 123 u pos (pay _ ha) (pay _ hb) (pay _ hm)

/-- Every positive y divisible by 2^14 * 3^1786 gives the original 214
    comparison at k=y-1 under its own sparse Below, for any retained set. -/
theorem original_sparse {P : ℕ → Prop} (keep : ℕ → Prop)
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (y : ℕ) (pos : 0 < y)
    (phase : 2^14 * 3^1786 ∣ y)
    (below : TriplingAgreementBelowWith (supportRank keep) P (10+144*(y-1))) :
    Comparison P (10+144*(y-1)) := by
  classical
  obtain ⟨u,hu⟩ := phase
  have coeff : 16384*2187^220*9^123 = 2^14*3^1786 := by decide +kernel
  have he : Y 220 123 u = y := by simpa only [Y,coeff] using hu.symm
  have up : 0 < u := by
    by_contra! h
    have uz : u=0 := by omega
    rw [uz, Nat.mul_zero] at hu
    omega
  have ix : point (Y 220 123 u) = 10+144*(y-1) := by rw [he]; unfold point; omega
  rw [← ix] at below ⊢
  apply at_bounded_rank hp _ _ u up below
  · intro c
    unfold supportRank
    split <;> omega
  · intro c
    unfold supportRank
    split <;> omega

#print axioms tariff_powers
#print axioms at_bounded_rank
#print axioms original_sparse
end CollatzConjecture.TriplingOneFamilySignedDiagonal
