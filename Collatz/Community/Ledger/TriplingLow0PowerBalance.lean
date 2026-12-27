import Collatz.Community.Ledger.TriplingLow0NormalizedCertificate
/-! Reuse the three unbounded ordinary clocks at their explicit coefficient
budget, without a conservative linear relation between the two depths.
The unchanged original Window, prior complete returns and all other tests
are preserved. Noncontracting cases and the complete route remain open. -/
namespace CollatzConjecture.TriplingLow0PowerBalance
open private edge_of_terminal from Collatz.Community.Ledger.TriplingLow0OddContractingReturn
open private phase_one_clock phase_two_clock from Collatz.Community.Ledger.TriplingLow0ContractingPhases
open private tail_run from Collatz.Community.Ledger.TriplingLow0ContractingTail

private theorem price_zero (r s c v z : ℕ) (pow : 3^s*(4*9^(r+1)) ≤ 4^s*(7*8^r))
    (factor : c+1=8^r*v) (tail : 9^(r+1)*v=11+4^s*z) :
    4*(1+3^s*z) ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 4*3^s*(11+4^s*z) ≤ 7*4^s*(c+1) := by
    calc
      _ = (3^s*(4*9^(r+1)))*v := by rw [←tail];ring
      _ ≤ (4^s*(7*8^r))*v := scaled
      _ = _ := by rw [factor];ring
  have folded : 4^s*(4*(1+3^s*z)) ≤ 4^s*(7*c+11) := by
    nlinarith only [lifted,Nat.zero_le (3^s)]
  have pos : 0<4^s := by positivity
  nlinarith only [folded,pos]

private theorem price_one (r s c v z : ℕ) (pow : 3^s*(1*9^(r+1)) ≤ 4^s*(7*8^r))
    (factor : c+1=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z) :
    4*(1+3^s*z) ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^s*(7+2*4^s*z) ≤ 7*4^s*(c+1) := by
    calc
      _ = 2*((3^s*(1*9^(r+1)))*v) := by rw [←tail];ring
      _ ≤ 2*((4^s*(7*8^r))*v) := Nat.mul_le_mul_left 2 scaled
      _ = _ := by rw [factor];ring
  have folded : 4^s*(4*(1+3^s*z)) ≤ 4^s*(7*c+11) := by
    nlinarith only [lifted,Nat.zero_le (3^s)]
  have pos : 0<4^s := by positivity
  nlinarith only [folded,pos]

private theorem price_two (r s c v z : ℕ) (pow : 3^s*(3*9^(r+1)) ≤ 4^s*(14*8^r))
    (factor : c+1=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z) :
    4*(1+3^s*z) ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^s*(9+2*4^s*z) ≤ 7*4^s*(c+1) := by
    calc
      _ = 2*((3^s*(3*9^(r+1)))*v) := by rw [←tail];ring
      _ ≤ 2*((4^s*(14*8^r))*v) := Nat.mul_le_mul_left 2 scaled
      _ = _ := by rw [factor];ring
  have folded : 4^s*(4*(1+3^s*z)) ≤ 4^s*(7*c+11) := by
    nlinarith only [lifted,Nat.zero_le (3^s)]
  have pos : 0<4^s := by positivity
  nlinarith only [folded,pos]

private theorem phase_zero_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (hr : 1 ≤ r) (pow : 3^s*(4*9^(r+1)) ≤ 4^s*(7*8^r)) (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=8^r*v) (tail : 9^(r+1)*v=11+4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_zero r s (1279+1458*j) v z pow (by omega) tail
  have path := tail_run r s v z hr vp vo tail
  have norm : 4*(1279+1458*j)-1=4*8^r*v-5 := by
    rw [show 4*8^r*v=4*(8^r*v) by ring,←factor]
    omega
  rw [←norm] at path
  exact edge_of_terminal hp j (1+3^s*z) (3*r+2+2*s) (by omega) path price earlier

private theorem phase_one_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (pow : 3^s*(1*9^(r+1)) ≤ 4^s*(7*8^r)) (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_one r s (1279+1458*j) v z pow (by omega) tail
  have path := phase_one_clock r s v z vp vo tail
  have norm : 4*(1279+1458*j)-1=8*8^r*v-5 := by
    rw [show 8*8^r*v=4*(2*8^r*v) by ring,←factor]
    omega
  rw [←norm] at path
  exact edge_of_terminal hp j (1+3^s*z) (3*r+4+2*s) (by omega) path price earlier

private theorem phase_two_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j r s v z : ℕ) (pow : 3^s*(3*9^(r+1)) ≤ 4^s*(14*8^r)) (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_two r s (1279+1458*j) v z pow (by omega) tail
  have path := phase_two_clock r s v z vp vo tail
  have norm : 4*(1279+1458*j)-1=16*8^r*v-5 := by
    rw [show 16*8^r*v=4*(4*8^r*v) by ring,←factor]
    omega
  rw [←norm] at path
  exact edge_of_terminal hp j (1+3^s*z) (3*r+5+2*s) (by omega) path price earlier

theorem window_of_power_balanced_returns
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨ (∃ j : ℕ, u = 869 + 2304 * j) ∨
        (∃ h : ℕ, u = 4325 + 4608 * h) ∨
        (∃ h : ℕ, u = 20453 + 36864 * h) ∨
        (∃ j r s v z : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
          ((1 ≤ r ∧ 3 ^ s * (4 * 9 ^ (r + 1)) ≤ 4 ^ s * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 8 ^ r * v ∧
            9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (3 ^ s * (1 * 9 ^ (r + 1)) ≤ 4 ^ s * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 2 * 8 ^ r * v ∧
            9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (3 ^ s * (3 * 9 ^ (r + 1)) ≤ 4 ^ s * (14 * 8 ^ r) ∧
            1280 + 1458 * j = 4 * 8 ^ r * v ∧
            3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n;simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0NormalizedCertificate.window_of_normalized_returns hp d cap
    (fun u => covered u ∨ (∃ j r s v z : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
          ((1 ≤ r ∧ 3 ^ s * (4 * 9 ^ (r + 1)) ≤ 4 ^ s * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 8 ^ r * v ∧
            9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (3 ^ s * (1 * 9 ^ (r + 1)) ≤ 4 ^ s * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 2 * 8 ^ r * v ∧
            9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (3 ^ s * (3 * 9 ^ (r + 1)) ≤ 4 ^ s * (14 * 8 ^ r) ∧
            1280 + 1458 * j = 4 * 8 ^ r * v ∧
            3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))))
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,r,s,v,z,rfl,vp,vo,phase⟩
    · exact recover u positive price old earlier
    · rcases phase with zero | one | two
      · exact phase_zero_return inv j r s v z zero.1 zero.2.1 vp vo zero.2.2.1 zero.2.2.2 earlier
      · exact phase_one_return inv j r s v z one.1 vp vo one.2.1 one.2.2 earlier
      · exact phase_two_return inv j r s v z two.1 vp vo two.2.1 two.2.2 earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | whole | oddReturn | eighth | guarded
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl whole)
    · exact Or.inr (Or.inr (Or.inl oddReturn))
    · exact Or.inr (Or.inr (Or.inr (Or.inl eighth)))
    · exact Or.inl (Or.inr guarded)

#print axioms window_of_power_balanced_returns
end CollatzConjecture.TriplingLow0PowerBalance
