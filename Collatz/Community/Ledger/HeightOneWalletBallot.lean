import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus
namespace CollatzConjecture.HeightOneWalletBallot
open Function FullHorizonOccupancy

/-- A wallet that has not bought an iterate must pass this test at every positive prefix. -/
def gate (C i o : ℕ) : Bool := decide (2^i * 256^o < C * 769^o)

theorem survives (F B Y C m : ℕ) (floor : F*256 ≤ B) (start : F*Y ≤ C*B)
    (unpaid : ∀ j ≤ m, B < F*(shortcutStep^[j] Y)) :
    prefixPass (gate C) m Y = true := by
  apply prefixPass_of_all
  intro i _ him
  let o := shortcutOddCount i Y
  let L := 2^i * 256^o
  let R := 769^o
  let Z := shortcutStep^[i] Y
  have floor' (j : ℕ) (hj : j < i) : 256 ≤ shortcutStep^[j] Y := by
    by_contra! small
    exact (not_le_of_gt (unpaid j (hj.le.trans him)))
      ((Nat.mul_le_mul_left F small.le).trans floor)
  have product : L*Z ≤ R*Y := scaled_orbit_prefix 256 i Y floor'
  have pos : 0 < L := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have barrier : L*B < (C*R)*B := calc
    L*B < L*(F*Z) := Nat.mul_lt_mul_of_pos_left (unpaid i him) pos
    _ = F*(L*Z) := by ring
    _ ≤ F*(R*Y) := Nat.mul_le_mul_left F product
    _ = R*(F*Y) := by ring
    _ ≤ R*(C*B) := Nat.mul_le_mul_left R start
    _ = (C*R)*B := by ring
  exact decide_eq_true (Nat.lt_of_mul_lt_mul_right barrier)

theorem purchased (F B Y C m : ℕ) (floor : F*256 ≤ B) (start : F*Y ≤ C*B)
    (miss : prefixPass (gate C) m Y = false) :
    ∃ j ≤ m, F*(shortcutStep^[j] Y) ≤ B := by
  by_contra absent
  have high (j : ℕ) (hj : j ≤ m) : B < F*(shortcutStep^[j] Y) :=
    lt_of_not_ge (fun cheap => absent ⟨j,hj,cheap⟩)
  have good := survives F B Y C m floor start high
  rw [miss] at good
  contradiction

#print axioms survives
#print axioms purchased
end CollatzConjecture.HeightOneWalletBallot
