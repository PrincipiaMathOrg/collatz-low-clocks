import Collatz.Community.Ledger.TriplingLow0TerminalNormalization
/-! After terminal halving, reuse the arbitrary-length positive contracting
ladder at its actual cofactor. All three clock parameters remain unbounded.
The original caller budget is unchanged; t=0 retains terminal normalization. -/
namespace CollatzConjecture.TriplingLow0TerminalRecontraction
open private edge_of_terminal from Collatz.Community.Ledger.TriplingLow0OddContractingReturn
open private phase_one_clock phase_two_clock from Collatz.Community.Ledger.TriplingLow0ContractingPhases
open private tail_run from Collatz.Community.Ledger.TriplingLow0ContractingTail

open private append_halves from Collatz.Community.Ledger.TriplingLow0TerminalNormalization
open private oh_run from Collatz.Community.Ledger.TriplingLow0ContractingTail

private theorem normalized_bill (c s h t z y : ℕ)
    (normalize : 1+3^s*z=2^h*(1+4^t*y))
    (paid : 4*3^(s+t)*4^s*z ≤ 2^h*7*4^(s+t)*(c+1)) :
    4*(1+3^t*y) ≤ 7*c+11 := by
  have hp : 1 ≤ 2^h := Nat.one_le_pow h 2 (by decide)
  have relate : 2^h*4^t*(1+3^t*y)+3^t*(2^h-1)=
      3^t*3^s*z+2^h*4^t := by
    have sub : 2^h-1+1=2^h := by omega
    nlinarith only [congrArg (fun n : ℕ => 3^t*n) normalize,
      congrArg (fun n : ℕ => 3^t*n) sub]
  have bound : (2^h*4^(s+t))*(4*(1+3^t*y)) ≤
      (2^h*4^(s+t))*(7*c+11) := by
    rw [pow_add (3:ℕ) s t,pow_add (4:ℕ) s t] at paid
    rw [pow_add (4:ℕ) s t]
    nlinarith only [paid,congrArg (fun n : ℕ => 4*4^s*n) relate,
      Nat.zero_le (4*4^s*3^t*(2^h-1))]
  have pp : 0<2^h*4^(s+t) := by positivity
  nlinarith only [bound,pp]

private theorem price_zero (r s h t c v z y : ℕ)
    (pow : 3^(s+t)*(4*9^(r+1)) ≤ 2^h*4^(s+t)*(7*8^r))
    (factor : c+1=8^r*v) (tail : 9^(r+1)*v=11+4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y)) : 4*(1+3^t*y) ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 4*3^(s+t)*(11+4^s*z) ≤ 2^h*7*4^(s+t)*(c+1) := calc
    _ = (3^(s+t)*(4*9^(r+1)))*v := by rw [←tail];ring
    _ ≤ (2^h*4^(s+t)*(7*8^r))*v := scaled
    _ = _ := by rw [factor];ring
  exact normalized_bill c s h t z y normalize (by nlinarith only [lifted,Nat.zero_le (3^(s+t))])

private theorem price_one (r s h t c v z y : ℕ)
    (pow : 3^(s+t)*(1*9^(r+1)) ≤ 2^h*4^(s+t)*(7*8^r))
    (factor : c+1=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y)) : 4*(1+3^t*y) ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^(s+t)*(7+2*4^s*z) ≤ 2^h*7*4^(s+t)*(c+1) := calc
    _ = 2*((3^(s+t)*(1*9^(r+1)))*v) := by rw [←tail];ring
    _ ≤ 2*((2^h*4^(s+t)*(7*8^r))*v) := Nat.mul_le_mul_left 2 scaled
    _ = _ := by rw [factor];ring
  exact normalized_bill c s h t z y normalize (by nlinarith only [lifted,Nat.zero_le (3^(s+t))])

private theorem price_two (r s h t c v z y : ℕ)
    (pow : 3^(s+t)*(3*9^(r+1)) ≤ 2^h*4^(s+t)*(14*8^r))
    (factor : c+1=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y)) : 4*(1+3^t*y) ≤ 7*c+11 := by
  have scaled := Nat.mul_le_mul_right v pow
  have lifted : 2*3^(s+t)*(9+2*4^s*z) ≤ 2^h*7*4^(s+t)*(c+1) := calc
    _ = 2*((3^(s+t)*(3*9^(r+1)))*v) := by rw [←tail];ring
    _ ≤ 2*((2^h*4^(s+t)*(14*8^r))*v) := Nat.mul_le_mul_left 2 scaled
    _ = _ := by rw [factor];ring
  exact normalized_bill c s h t z y normalize (by nlinarith only [lifted,Nat.zero_le (3^(s+t))])

private theorem phase_zero_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j r s h t v z y : ℕ)
    (hr : 1 ≤ r) (pow : 3^(s+t)*(4*9^(r+1)) ≤ 2^h*4^(s+t)*(7*8^r))
    (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=8^r*v) (tail : 9^(r+1)*v=11+4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y))
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_zero r s h t (1279+1458*j) v z y pow (by omega) tail normalize
  have path := tail_run r s v z hr vp vo tail
  have norm : 4*(1279+1458*j)-1=4*8^r*v-5 := by
    rw [show 4*8^r*v=4*(8^r*v) by ring,←factor];omega
  rw [←norm,normalize] at path
  have halves := append_halves _ _ _ _ path
  have final : shortcutStep^[2*t+(3*r+2+2*s+h)] (4*(1279+1458*j)-1)=1+3^t*y := by
    rw [Function.iterate_add_apply,halves,oh_run]
  exact edge_of_terminal hp j (1+3^t*y) _ (by positivity) final price earlier

private theorem phase_one_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j r s h t v z y : ℕ)
    (pow : 3^(s+t)*(1*9^(r+1)) ≤ 2^h*4^(s+t)*(7*8^r))
    (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=2*8^r*v) (tail : 9^(r+1)*v=7+2*4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y))
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_one r s h t (1279+1458*j) v z y pow (by omega) tail normalize
  have path := phase_one_clock r s v z vp vo tail
  have norm : 4*(1279+1458*j)-1=8*8^r*v-5 := by
    rw [show 8*8^r*v=4*(2*8^r*v) by ring,←factor];omega
  rw [←norm,normalize] at path
  have halves := append_halves _ _ _ _ path
  have final : shortcutStep^[2*t+(3*r+4+2*s+h)] (4*(1279+1458*j)-1)=1+3^t*y := by
    rw [Function.iterate_add_apply,halves,oh_run]
  exact edge_of_terminal hp j (1+3^t*y) _ (by positivity) final price earlier

private theorem phase_two_return {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j r s h t v z y : ℕ)
    (pow : 3^(s+t)*(3*9^(r+1)) ≤ 2^h*4^(s+t)*(14*8^r))
    (vp : 0<v) (vo : Odd v)
    (factor : 1280+1458*j=4*8^r*v) (tail : 3*9^(r+1)*v=9+2*4^s*z)
    (normalize : 1+3^s*z=2^h*(1+4^t*y))
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  have price := price_two r s h t (1279+1458*j) v z y pow (by omega) tail normalize
  have path := phase_two_clock r s v z vp vo tail
  have norm : 4*(1279+1458*j)-1=16*8^r*v-5 := by
    rw [show 16*8^r*v=4*(4*8^r*v) by ring,←factor];omega
  rw [←norm,normalize] at path
  have halves := append_halves _ _ _ _ path
  have final : shortcutStep^[2*t+(3*r+5+2*s+h)] (4*(1279+1458*j)-1)=1+3^t*y := by
    rw [Function.iterate_add_apply,halves,oh_run]
  exact edge_of_terminal hp j (1+3^t*y) _ (by positivity) final price earlier

theorem window_of_terminal_recontraction
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨ TriplingLow0RemainingTower.Closed u ∨
        (∃ j r s h t v z y : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
          1 + 3 ^ s * z = 2 ^ h * (1 + 4 ^ t * y) ∧
          ((1 ≤ r ∧ 3 ^ (s + t) * (4 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ (s + t) * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 8 ^ r * v ∧
            9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (3 ^ (s + t) * (1 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ (s + t) * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 2 * 8 ^ r * v ∧
            9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (3 ^ (s + t) * (3 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ (s + t) * (14 * 8 ^ r) ∧
            1280 + 1458 * j = 4 * 8 ^ r * v ∧
            3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n;simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  let extra (u : ℕ) := ∃ j r s h t v z y : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
          1 + 3 ^ s * z = 2 ^ h * (1 + 4 ^ t * y) ∧
          ((1 ≤ r ∧ 3 ^ (s + t) * (4 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ (s + t) * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 8 ^ r * v ∧ 9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (3 ^ (s + t) * (1 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ (s + t) * (7 * 8 ^ r) ∧
            1280 + 1458 * j = 2 * 8 ^ r * v ∧ 9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (3 ^ (s + t) * (3 * 9 ^ (r + 1)) ≤ 2 ^ h * 4 ^ (s + t) * (14 * 8 ^ r) ∧
            1280 + 1458 * j = 4 * 8 ^ r * v ∧ 3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))
  have recovered : ∀ u : ℕ, 0<u → d*u≤cap → (covered u ∨ extra u) →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u := by
    intro u positive price branch earlier
    rcases branch with old | ⟨j,r,s,h,t,v,z,y,rfl,vp,vo,norm,phase⟩
    · exact recover u positive price old earlier
    · rcases phase with zero | one | two
      · exact phase_zero_return inv j r s h t v z y zero.1 zero.2.1 vp vo
          zero.2.2.1 zero.2.2.2 norm earlier
      · exact phase_one_return inv j r s h t v z y one.1 vp vo
          one.2.1 one.2.2 norm earlier
      · exact phase_two_return inv j r s h t v z y two.1 vp vo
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

#print axioms window_of_terminal_recontraction
end CollatzConjecture.TriplingLow0TerminalRecontraction
