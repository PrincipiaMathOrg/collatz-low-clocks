import Collatz.Community.Ledger.TriplingLow0RemainingTower
/-! Normalize the terminal of each existing unbounded return by any available
power of two. The actual additional clock and its price remain explicit.
All original budgets, recoveries and previously paid families are retained. -/
namespace CollatzConjecture.TriplingLow0TerminalNormalization
open private edge_of_terminal from Collatz.Community.Ledger.TriplingLow0OddContractingReturn
open private phase_one_clock phase_two_clock from Collatz.Community.Ledger.TriplingLow0ContractingPhases
open private tail_run from Collatz.Community.Ledger.TriplingLow0ContractingTail

private theorem halve_run (h w : ℕ) : shortcutStep^[h] (2^h*w)=w := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    have step : shortcutStep (2^(h+1)*w)=2^h*w := by
      rw [show 2^(h+1)*w=2*(2^h*w) by rw [pow_succ];ring]
      rw [TowerJumpIsCollatz.ss_even _ (by omega)]
      omega
    rw [step,ih]

private theorem append_halves (n k h w : ℕ)
    (clock : shortcutStep^[k] n=2^h*w) :
    shortcutStep^[k+h] n=w := by
  rw [show k+h=h+k by omega,Function.iterate_add_apply,clock,halve_run]

private theorem normalized_bill (c s h z w : ℕ)
    (normalize : 1+3^s*z=2^h*w)
    (paid : 4*3^s*4^s*z ≤ 2^h*7*4^s*(c+1)) :
    4*w ≤ 7*c+11 := by
  have hp : 1 ≤ 2^h := Nat.one_le_pow h 2 (by decide)
  have pad : 4*4^s ≤ 2^h*4*4^s := by
    nlinarith only [Nat.mul_le_mul_left (4*4^s) hp]
  have bound : (2^h*4^s)*(4*w) ≤ (2^h*4^s)*(7*c+11) := calc
    _ = 4*4^s*(2^h*w) := by ring
    _ = 4*3^s*4^s*z+4*4^s := by rw [←normalize];ring
    _ ≤ 2^h*7*4^s*(c+1)+2^h*4*4^s := Nat.add_le_add paid pad
    _ = _ := by ring
  have pp : 0<2^h*4^s := by positivity
  nlinarith only [bound,pp]

private theorem price_zero (r s h c v z w : ℕ)
    (pow : 3^s*(4*9^(r+1)) ≤ 2^h*4^s*(7*8^r))
    (factor : c+1=8^r*v) (tail : 9^(r+1)*v=11+4^s*z)
    (normalize : 1+3^s*z=2^h*w) : 4*w ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 4*3^s*(11+4^s*z) ≤ 2^h*7*4^s*(c+1) := calc
    _ = (3^s*(4*9^(r+1)))*v := by rw [←tail];ring
    _ ≤ (2^h*4^s*(7*8^r))*v := scaled
    _ = _ := by rw [factor];ring
  exact normalized_bill c s h z w normalize (by nlinarith only [lifted,Nat.zero_le (3^s)])

private theorem price_one (r s h c v z w : ℕ)
    (pow : 3^s*(1*9^(r+1)) ≤ 2^h*4^s*(7*8^r))
    (factor : c+1=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z)
    (normalize : 1+3^s*z=2^h*w) : 4*w ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^s*(7+2*4^s*z) ≤ 2^h*7*4^s*(c+1) := calc
    _ = 2*((3^s*(1*9^(r+1)))*v) := by rw [←tail];ring
    _ ≤ 2*((2^h*4^s*(7*8^r))*v) := Nat.mul_le_mul_left 2 scaled
    _ = _ := by rw [factor];ring
  exact normalized_bill c s h z w normalize (by nlinarith only [lifted,Nat.zero_le (3^s)])

private theorem price_two (r s h c v z w : ℕ)
    (pow : 3^s*(3*9^(r+1)) ≤ 2^h*4^s*(14*8^r))
    (factor : c+1=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z)
    (normalize : 1+3^s*z=2^h*w) : 4*w ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^s*(9+2*4^s*z) ≤ 2^h*7*4^s*(c+1) := calc
    _ = 2*((3^s*(3*9^(r+1)))*v) := by rw [←tail];ring
    _ ≤ 2*((2^h*4^s*(14*8^r))*v) := Nat.mul_le_mul_left 2 scaled
    _ = _ := by rw [factor];ring
  exact normalized_bill c s h z w normalize (by nlinarith only [lifted,Nat.zero_le (3^s)])

private theorem phase_zero_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j r s h v z w : ℕ)
    (hr : 1 ≤ r) (pow : 3^s*(4*9^(r+1)) ≤ 2^h*4^s*(7*8^r))
    (vp : 0<v) (vo : Odd v) (wp : 0<w)
    (factor : 1280+1458*j=8^r*v) (tail : 9^(r+1)*v=11+4^s*z)
    (normalize : 1+3^s*z=2^h*w)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_zero r s h (1279+1458*j) v z w pow (by omega) tail normalize
  have path := tail_run r s v z hr vp vo tail
  have norm : 4*(1279+1458*j)-1=4*8^r*v-5 := by
    rw [show 4*8^r*v=4*(8^r*v) by ring,←factor];omega
  rw [←norm,normalize] at path
  exact edge_of_terminal hp j w (3*r+2+2*s+h) wp
    (append_halves _ _ _ _ path) price earlier

private theorem phase_one_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j r s h v z w : ℕ)
    (pow : 3^s*(1*9^(r+1)) ≤ 2^h*4^s*(7*8^r))
    (vp : 0<v) (vo : Odd v) (wp : 0<w)
    (factor : 1280+1458*j=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z)
    (normalize : 1+3^s*z=2^h*w)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_one r s h (1279+1458*j) v z w pow (by omega) tail normalize
  have path := phase_one_clock r s v z vp vo tail
  have norm : 4*(1279+1458*j)-1=8*8^r*v-5 := by
    rw [show 8*8^r*v=4*(2*8^r*v) by ring,←factor];omega
  rw [←norm,normalize] at path
  exact edge_of_terminal hp j w (3*r+4+2*s+h) wp
    (append_halves _ _ _ _ path) price earlier

private theorem phase_two_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j r s h v z w : ℕ)
    (pow : 3^s*(3*9^(r+1)) ≤ 2^h*4^s*(14*8^r))
    (vp : 0<v) (vo : Odd v) (wp : 0<w)
    (factor : 1280+1458*j=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z)
    (normalize : 1+3^s*z=2^h*w)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_two r s h (1279+1458*j) v z w pow (by omega) tail normalize
  have path := phase_two_clock r s v z vp vo tail
  have norm : 4*(1279+1458*j)-1=16*8^r*v-5 := by
    rw [show 16*8^r*v=4*(4*8^r*v) by ring,←factor];omega
  rw [←norm,normalize] at path
  exact edge_of_terminal hp j w (3*r+5+2*s+h) wp
    (append_halves _ _ _ _ path) price earlier

theorem window_of_terminal_normalization
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨ TriplingLow0RemainingTower.Closed u ∨
        (∃ j r s h v z w : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
          0 < w ∧ 1 + 3 ^ s * z = 2 ^ h * w ∧
          ((1 ≤ r ∧ 3 ^ s * (4 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ s * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 8 ^ r * v ∧
            9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (3 ^ s * (1 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ s * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 2 * 8 ^ r * v ∧
            9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (3 ^ s * (3 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ s * (14 * 8 ^ r) ∧
            1280 + 1458 * j = 4 * 8 ^ r * v ∧
            3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n;simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  let extra (u : ℕ) := ∃ j r s h v z w : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
          0 < w ∧ 1 + 3 ^ s * z = 2 ^ h * w ∧
          ((1 ≤ r ∧ 3 ^ s * (4 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ s * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 8 ^ r * v ∧ 9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (3 ^ s * (1 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ s * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 2 * 8 ^ r * v ∧ 9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (3 ^ s * (3 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ s * (14 * 8 ^ r) ∧
            1280 + 1458 * j = 4 * 8 ^ r * v ∧ 3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))
  have recovered : ∀ u : ℕ, 0<u → d*u≤cap → (covered u ∨ extra u) →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u := by
    intro u positive price branch earlier
    rcases branch with old | ⟨j,r,s,h,v,z,w,rfl,vp,vo,wp,norm,phase⟩
    · exact recover u positive price old earlier
    · rcases phase with zero | one | two
      · exact phase_zero_return inv j r s h v z w zero.1 zero.2.1 vp vo wp
          zero.2.2.1 zero.2.2.2 norm earlier
      · exact phase_one_return inv j r s h v z w one.1 vp vo wp
          one.2.1 one.2.2 norm earlier
      · exact phase_two_return inv j r s h v z w two.1 vp vo wp
          two.2.1 two.2.2 norm earlier
  apply (TriplingLow0RemainingTower.remaining_tower_criterion.1 P hp d cap
    (fun u => covered u ∨ extra u) recovered).mpr
  intro s w odd unit crest price uncovered
  apply test s w odd unit crest price
  intro branch
  apply uncovered
  rcases branch with old | closed | extra
  · exact Or.inl (Or.inl old)
  · exact Or.inr closed
  · exact Or.inl (Or.inr extra)

#print axioms window_of_terminal_normalization
end CollatzConjecture.TriplingLow0TerminalNormalization
