import Collatz.Community.Ledger.ThreeCentre314
import Collatz.Community.Ledger.TriplingNineStackedThreeRankChange

/-! # Row 314 from height 49 at the residue rank

Eric Hou's centres 6004 and 532 give two comparisons from the same lower
grade. Their row-224 indices both receive weight 81, including the first
height on each parity of the 532 gate. This permits both purchases at the
original caller when each gate is less than three times that caller.
-/

namespace CollatzConjecture.ThreeCentre314ResidueRank

open ThreeCentre314 ThreeSourceNormalForms TriplingNineStackedThree

private theorem key_first (F : ℕ) : 3^(F+5) + 1 ≤ 2^(2*F+8) := by
  have g := ThreeOriginalPrices.gap 3 4 (F+4) (by decide) (by omega)
  have e : (4:ℕ)^(F+4) = 2^(2*F+8) := by
    rw [show (4:ℕ)^(F+4) = 2^(2*(F+4)) by rw [pow_mul]; norm_num]
    congr 1
  rw [e] at g
  rw [show F+5 = (F+4)+1 by omega, pow_succ]
  omega

private theorem key_second (F : ℕ) : 3^(F+3) + 1 ≤ 2^(2*F+5) := by
  have g := ThreeOriginalPrices.gap 2 3 (F+3) (by decide) (by omega)
  have e : (4:ℕ)^(F+3) = 2^(2*F+5)*2 := by
    rw [show (4:ℕ)^(F+3) = 2^(2*(F+3)) by rw [pow_mul]; norm_num,
      show 2*(F+3) = (2*F+5)+1 by omega, pow_succ]
  rw [e] at g
  omega

private theorem gate_index (c k s e n : ℕ) (centre : c=244+288*k) :
    c+2^(s+5)*3^(e+2)*n = 244+288*(k+2^s*3^e*n) := by
  rw [centre]
  ring

private theorem first_tariff (F q n : ℕ) :
    (20 + 2^(40+q)*3^(F+2)*n) % 12 ≠ 9 := by
  have factor : 2^(40+q)*3^(F+2)*n = 3*(2^(40+q)*3^(F+1)*n) := by
    rw [show F+2 = (F+1)+1 by omega, pow_succ]
    ring
  rw [factor]
  omega

private theorem second_tariff (h F q n : ℕ)
    (equation : 46+162*h = 2^(2*F+49+q)*n) :
    (1 + 2^(43+q)*3^F*n) % 12 ≠ 9 := by
  cases F with
  | zero =>
    have factor : (2:ℕ)^(2*0+49+q)*n = 64*(2^(43+q)*n) := by
      rw [show 2*0+49+q = (43+q)+6 by omega, pow_add]
      ring
    rw [factor] at equation
    simp only [pow_zero, Nat.mul_one]
    omega
  | succ F =>
    have factor : 2^(43+q)*3^(F+1)*n = 3*(2^(43+q)*3^F*n) := by
      rw [pow_succ]
      ring
    rw [factor]
    omega

private theorem physical_price (h a n c s e d : ℕ)
    (equation : 46+162*h = 2^a*n) (hn : 1 ≤ n) (hs : s+d=a+4)
    (constant : 3*c ≤ 2^s) (key : 3^(e+1)+1 ≤ 2^d) :
    c+2^s*3^e*n < 3*(82+288*h) := by
  have price := ThreeCentre314.pay s d (3*c) (e+1) n hn constant key
  have rate : 2^s*3^(e+1)*n = 3*(2^s*3^e*n) := by rw [pow_succ]; ring
  have source : (2:ℕ)^s*2^d*n = 16*(46+162*h) := by
    calc (2:ℕ)^s*2^d*n = 2^(a+4)*n := by rw [← pow_add, hs]
         _ = 16*(2^a*n) := by rw [pow_add]; ring
         _ = 16*(46+162*h) := by rw [equation]
  rw [rate, source] at price
  omega

private theorem buy {P : ℕ → Prop} {h d k : ℕ}
    (below : TriplingAgreementBelowWith residueRank P (82+288*h))
    (positive : 0<d) (unit : d%9=1) (index : d=244+288*k)
    (tariff : k%12≠9) (small : d<3*(82+288*h)) : P d ↔ P (9*d-1) := by
  have gate : residueRank d = 81*d := by simp [index, residueRank_224, tariff]
  have floor : 243*(82+288*h) ≤ residueRank (82+288*h) := by
    rw [residueRank_314]
    split <;> omega
  apply below d positive unit
  rw [gate]
  omega

/-- For every factorization of height at least 49, the same-caller residue budget
buys both centre gates and gives the literal row-314 callback. Lower heights remain open here. -/
theorem q314_from49_residue {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h a n : ℕ) (ha : 49 ≤ a)
    (equation : 46 + 162*h = 2^a*n)
    (below : TriplingAgreementBelowWith
      TriplingNineStackedThree.residueRank P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with zero | pos
    · rw [zero, Nat.mul_zero] at equation
      omega
    · exact pos
  obtain ⟨q, hq, parity⟩ : ∃ q, q≤1 ∧ (a+1)%2=q := ⟨(a+1)%2, by omega, rfl⟩
  obtain ⟨F, height⟩ : ∃ F, 2*F+49+q=a := ⟨(a-49-q)/2, by omega⟩
  let G := 2*F+46+q
  have first : P (1+2^G*n) ↔ P (1+2^(G+3)*n) := by
    apply (ladder6004 hp G (45+q) (F+4) n (by dsimp [G]; omega) (by dsimp [G]; omega)).mp
    obtain ⟨_, unit, positive⟩ := gate_facts 6004 (45+q) (F+4) n
      (by decide) (by decide) (by decide) (by omega) (by omega)
    apply buy (k := 20+2^(40+q)*3^(F+2)*n) below positive unit _ (first_tariff F q n)
      (physical_price h a n 6004 (45+q) (F+4) (2*F+8) equation hn (by omega)
        (le_trans (by decide : 3*6004 ≤ (2:ℕ)^45) (Nat.pow_le_pow_right (by decide) (by omega)))
        (key_first F))
    rw [show 45+q = (40+q)+5 by omega, show F+4 = (F+2)+2 by omega]
    exact gate_index 6004 20 (40+q) (F+2) n (by decide)
  have second : P (1+2^G*n) ↔ P (1+2^(G+7)*n) := by
    apply (ladder532 hp G (48+q) (F+2) n (by dsimp [G]; omega) (by dsimp [G]; omega)).mp
    obtain ⟨_, unit, positive⟩ := gate_facts 532 (48+q) (F+2) n
      (by decide) (by decide) (by decide) (by omega) (by omega)
    apply buy (k := 1+2^(43+q)*3^F*n) below positive unit _
      (second_tariff h F q n (by rw [height]; exact equation))
      (physical_price h a n 532 (48+q) (F+2) (2*F+5) equation hn (by omega)
        (le_trans (by decide : 3*532 ≤ (2:ℕ)^48) (Nat.pow_le_pow_right (by decide) (by omega)))
        (key_second F))
    rw [show 48+q = (43+q)+5 by omega]
    exact gate_index 532 1 (43+q) F n (by decide)
  rw [show G+3 = a by dsimp [G]; omega] at first
  rw [show G+7 = a+4 by dsimp [G]; omega] at second
  exact (src314 hp h a n equation).mpr (first.symm.trans second)

#print axioms q314_from49_residue

end CollatzConjecture.ThreeCentre314ResidueRank
