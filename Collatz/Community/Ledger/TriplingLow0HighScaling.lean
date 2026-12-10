import Collatz.Community.Ledger.TriplingPhysicalHigh25Low0
import Collatz.Community.Ledger.TheoremUUpperArmLow0

/-! # High ternary scalings from physical height-zero comparisons

The unit is placed in the physical class `17 mod 243` by a binary shift.
High25, the height-zero upper arm and Growth881 identify its ordinary label
with the label of `1 + 2^22*u`. Ordinary steps then handle every exponent
at least ten. The three-step upper entry stops at `6*f-1`.
-/

namespace CollatzConjecture.TriplingLow0HighScaling

open TriplingAffineRoute TriplingTowerForkRoute
open private lower_entry from Collatz.Community.Ledger.TriplingPhysicalHigh25
open private plain from Collatz.Community.Ledger.TriplingPairedCycleMerger

/-- The physical and Growth881 formulations select exactly the same parents. -/
theorem low0_iff_growth {P : ℕ → Prop} :
    Low0MinusFiveCompensator.Low0 P ↔ PositiveCycleGrowth881.Low0 P := by
  constructor
  · intro low c phase fee
    have rphase : c % 288 % 144 = 10 :=
      (Nat.mod_mod_of_dvd c (by decide : 144 ∣ 288)).trans phase
    have bound : c % 288 < 288 := Nat.mod_lt _ (by decide)
    have cases : c % 288 = 10 ∨ c % 288 = 154 := by omega
    rcases cases with good | bad
    · exact low c (by omega) good
    · have recover := Nat.mod_add_div c 288
      have wrong : 27*c+2 = 32*(130+243*(c/288)) := by omega
      rw [wrong] at fee
      omega
  · intro low c _hc phase
    apply low
    · have residue := Nat.mod_mod_of_dvd c (by decide : 144 ∣ 288)
      rw [phase] at residue
      exact residue.symm
    · have recover := Nat.mod_add_div c 288
      have valid : 27*c+2 = 16+32*(8+243*(c/288)) := by omega
      rw [valid]
      omega

-- Entry r selects d with 2^(25+d)*r = 17 (mod 243) at every unit r.
private def phaseExponent : Array ℕ := #[
  0, 8, 7, 0, 6, 147, 0, 100, 5, 0, 146, 49, 0, 0, 99, 0, 4, 137,
  0, 14, 145, 0, 48, 105, 0, 124, 161, 0, 98, 133, 0, 150, 3, 0, 136, 77,
  0, 74, 13, 0, 144, 117, 0, 40, 47, 0, 104, 109, 0, 30, 123, 0, 160, 71,
  0, 26, 97, 0, 132, 21, 0, 10, 149, 0, 2, 139, 0, 126, 135, 0, 76, 119,
  0, 32, 73, 0, 12, 141, 0, 34, 143, 0, 116, 61, 0, 114, 39, 0, 46, 59,
  0, 92, 103, 0, 108, 153, 0, 112, 29, 0, 122, 37, 0, 156, 159, 0, 70, 53,
  0, 44, 25, 0, 96, 57, 0, 82, 131, 0, 20, 67, 0, 90, 9, 0, 148, 101,
  0, 50, 1, 0, 138, 15, 0, 106, 125, 0, 134, 151, 0, 78, 75, 0, 118, 41,
  0, 110, 31, 0, 72, 27, 0, 22, 11, 0, 140, 127, 0, 120, 33, 0, 142, 35,
  0, 62, 115, 0, 60, 93, 0, 154, 113, 0, 38, 157, 0, 54, 45, 0, 58, 83,
  0, 68, 91, 0, 102, 51, 0, 16, 107, 0, 152, 79, 0, 42, 111, 0, 28, 23,
  0, 128, 121, 0, 36, 63, 0, 94, 155, 0, 158, 55, 0, 84, 69, 0, 52, 17,
  0, 80, 43, 0, 24, 129, 0, 64, 95, 0, 56, 85, 0, 18, 81, 0, 130, 65,
  0, 86, 19, 0, 66, 87, 0, 88, 89]

set_option maxRecDepth 4096 in
private theorem phase_table : ∀ r : Fin 243, r.val % 3 ≠ 0 →
    (2^(25+phaseExponent[r.val]!)*r.val)%243=17 := by decide +kernel

private theorem unit_phase (u : ℕ) (unit : u%3≠0) :
    ∃ d : ℕ, (2^(25+d)*u)%243=17 := by
  let r : Fin 243 := ⟨u%243, Nat.mod_lt _ (by decide)⟩
  have ru : r.val%3≠0 := by
    change u%243%3≠0
    rwa [Nat.mod_mod_of_dvd u (by decide : 3 ∣ 243)]
  refine ⟨phaseExponent[r.val]!,?_⟩
  have h := phase_table r ru
  simpa only [r, Nat.mul_mod, Nat.mod_mod] using h

private theorem binary_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e u : ℕ) : P (2^e*u) ↔ P u := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h := (TheoremUUpperArmLow.halve_iff P hp (2^e*u)).trans ih
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

private theorem unit_positive {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P) (u : ℕ) (unit : u%3≠0) :
    P (1+2^22*u) ↔ P u := by
  obtain ⟨d, phase⟩ := unit_phase u unit
  let f := 2^(25+d)*u
  let k := f/243
  have fk : f=17+243*k := by
    have eqn := Nat.mod_add_div f 243
    rw [show f%243=17 from phase] at eqn
    exact eqn.symm
  have height : 2^25 ∣ f := ⟨2^d*u, by dsimp [f]; rw [pow_add]; ring⟩
  have heightk : 2^25 ∣ 17+243*k := by rwa [←fk]
  have growth := low0_iff_growth.mp low
  have paid := PhysicalHigh25Low0.high25_low0 hp growth k heightk
  change P (10+144*k) ↔ P (9*(10+144*k)-1) at paid
  have left := lower_entry hp k (dvd_trans (by decide : 8 ∣ 2^25) heightk)
  rw [←fk] at left
  have right := plain hp (89,1296) (101,1458) (digits "OHO") (by decide +kernel) k
  change P (89+1296*k) ↔ P (101+1458*k) at right
  have r1 : 9*(10+144*k)-1=89+1296*k := by omega
  have r2 : 6*f-1=101+1458*k := by omega
  rw [←r1,←r2] at right
  have upper := TheoremUUpperArmLow0.upper_arm_low0 P hp low f phase
    (dvd_trans (by decide : 2^7 ∣ 2^25) height)
  have fshape : f=8*(2^(22+d)*u) := by
    dsimp [f]
    rw [show 25+d=3+(22+d) by omega, pow_add]
    ring
  have halved : f/8=2^(22+d)*u := by rw [fshape, Nat.mul_div_cancel_left _ (by decide)]
  have positive : P (1+f/8) ↔ P (1+2^22*u) := by
    rw [halved]
    exact PositiveCycleGrowth881.halves_from_25 hp growth 0 d u
  exact positive.symm.trans (left.symm.trans
    (paid.trans (right.trans (upper.trans (binary_label hp (25+d) u)))))

private theorem ternary_binary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e u : ℕ) : P (1+3^e*u) ↔ P (1+2^(2*e)*u) := by
  induction e generalizing u with
  | zero => simp
  | succ e ih =>
    have shift := plain hp (1,4) (1,3) (digits "OH") (by decide +kernel) (3^e*u)
    change P (1+4*(3^e*u)) ↔ P (1+3*(3^e*u)) at shift
    have a : 3^(e+1)*u = 3*(3^e*u) := by rw [pow_succ]; ring
    have b : 3^e*(4*u)=4*(3^e*u) := by ring
    have c : 2^(2*(e+1))*u=2^(2*e)*(4*u) := by
      rw [show 2*(e+1)=2*e+2 by omega, pow_add]
      ring
    rw [a,c]
    have next := ih (4*u)
    rw [b] at next
    exact shift.symm.trans next

/-- Every odd ternary unit has its ordinary label at all ternary exponents at least ten. -/
theorem high_scaling {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (low : Low0MinusFiveCompensator.Low0 P) (j u : ℕ)
    (hj : 10≤j) (odd : u%2=1) (unit : u%3≠0) : P (3^j*u) ↔ P u := by
  have powodd : (3^j)%2=1 := by
    clear hj
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
  have oddN : (3^j*u)%2=1 := by rw [Nat.mul_mod, powodd, odd]
  let t := (3^j*u)/2
  have odd_form : 3^j*u=2*t+1 := by dsimp [t]; omega
  have upper_form : 1+3^(j+1)*u=6*t+4 := by
    rw [pow_succ, show 3^j*3*u=3*(3^j*u) by ring, odd_form]
    ring
  have first : P (3^j*u) ↔ P (1+3^(j+1)*u) := by
    rw [upper_form, odd_form]
    exact TheoremUUpperArmLow.odd_iff P hp t
  have grade := PositiveCycleGrowth881.halves_from_25 hp (low0_iff_growth.mp low) 0 (2*(j-10)) u
  rw [show 22+0+2*(j-10)=2*(j+1) by omega] at grade
  exact first.trans ((ternary_binary hp (j+1) u).trans (grade.trans (unit_positive hp low u unit)))

#print axioms low0_iff_growth
#print axioms high_scaling

end CollatzConjecture.TriplingLow0HighScaling
