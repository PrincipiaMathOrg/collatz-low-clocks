import Collatz.Ledger.MinimumScorePhaseArithmetic

/-! # Residue multiplicities for three actual odd shortcut steps -/

namespace CollatzConjecture

open Erdos1135.Tao

/-- The endpoint residue modulo 27, with `h` the total halving exponent. -/
def threeOddEndpointResidue (h e₁ e₂ : ℕ) : ℕ :=
  ((9 + 3 * 2^e₁ + 2^(e₁+e₂)) * 14^h) % 27

/-- The affine endpoint equation fixes the endpoint residue independently
of the initial source. -/
theorem threeOddEndpoint_mod_27 {n y h e₁ e₂ : ℕ}
    (heq : 2^h*y = 27*n + (9 + 3*2^e₁ + 2^(e₁+e₂))) :
    y % 27 = threeOddEndpointResidue h e₁ e₂ := by
  let b := 9 + 3*2^e₁ + 2^(e₁+e₂)
  have hinv : 2^h*14^h ≡ 1 [MOD 27] := by
    simpa only [mul_pow, one_pow] using (show 2*14 ≡ 1 [MOD 27] by decide).pow h
  have hred : 2^h*y ≡ b [MOD 27] := by
    rw [heq]
    have hzero : 27*n ≡ 0 [MOD 27] := by simp [Nat.ModEq]
    simpa only [b, zero_add] using hzero.add (Nat.ModEq.refl b)
  have h : y ≡ b*14^h [MOD 27] := by
    calc
      y = 1*y := (one_mul y).symm
      _ ≡ (2^h*14^h)*y [MOD 27] := hinv.symm.mul_right y
      _ = (2^h*y)*14^h := by ac_rfl
      _ ≡ b*14^h [MOD 27] := hred.mul_right _
  exact h

/-- The three successive accelerated odd steps have the affine equation
used in the residue census. -/
theorem syracuse_three_affine (n : ℕ) :
    let x := syracuse n
    let y := syracuse x
    let e₁ := syracuseExponent n
    let e₂ := syracuseExponent x
    let e₃ := syracuseExponent y
    (2 : ℕ)^(e₁+e₂+e₃) * syracuse y = 27*n + (9+3*2^e₁+2^(e₁+e₂)) := by
  let x := syracuse n
  let y := syracuse x
  let e₁ := syracuseExponent n
  let e₂ := syracuseExponent x
  let e₃ := syracuseExponent y
  have h₁ : (2 : ℕ)^e₁*x = 3*n+1 := two_pow_syracuseExponent_mul_syracuse n
  have h₂ : (2 : ℕ)^e₂*y = 3*x+1 := two_pow_syracuseExponent_mul_syracuse x
  have h₃ : (2 : ℕ)^e₃*syracuse y = 3*y+1 := two_pow_syracuseExponent_mul_syracuse y
  change (2 : ℕ)^(e₁+e₂+e₃)*syracuse y = 27*n+(9+3*2^e₁+2^(e₁+e₂))
  rw [pow_add, pow_add]
  calc
    _ = ((2 : ℕ)^e₁*2^e₂)*(2^e₃*syracuse y) := by ring
    _ = 3*2^e₁*(2^e₂*y)+2^e₁*2^e₂ := by rw [h₃]; ring
    _ = 9*((2 : ℕ)^e₁*x)+3*2^e₁+2^e₁*2^e₂ := by rw [h₂]; ring
    _ = _ := by rw [h₁]; ring

/-- Count positive exponent triples of sum `h` with the prescribed residue.
Once the first two exponents are fixed the third is unique. -/
def threeOddEndpointResidueMultiplicity (h r : ℕ) : ℕ :=
  ((Finset.Icc 1 h ×ˢ Finset.Icc 1 h).filter (fun ij =>
    ij.1 + ij.2 < h ∧ threeOddEndpointResidue h ij.1 ij.2 = r)).card

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
/-- The total-five and total-seven rows have compatible multiplicities.
The only double occurrence in row seven is absent from row five. -/
theorem threeOddEndpointResidueMultiplicity_bounds : ∀ r : Fin 27,
    threeOddEndpointResidueMultiplicity 5 r ≤ 1 ∧
    threeOddEndpointResidueMultiplicity 6 r ≤ 1 ∧
    threeOddEndpointResidueMultiplicity 7 r ≤ 2 ∧
    (1 < threeOddEndpointResidueMultiplicity 7 r →
      r.val = 11 ∧ threeOddEndpointResidueMultiplicity 5 r = 0) ∧
    threeOddEndpointResidueMultiplicity 8 r ≤ 2 ∧
    threeOddEndpointResidueMultiplicity 9 r ≤ 2 := by decide

/-- The four expanding rows finish in distinct residues modulo 27. -/
theorem threeOddEndpointResidue_expanding :
    threeOddEndpointResidue 3 1 1 = 26 ∧
    threeOddEndpointResidue 4 1 1 = 13 ∧
    threeOddEndpointResidue 4 1 2 = 20 ∧
    threeOddEndpointResidue 4 2 1 = 17 := by decide

private theorem choose_nine_two (n : ℕ) :
    (n + 9).choose 2 = (n + 2).choose 2 + 7 * (n+1).choose 1 + 28 * n.choose 0 := by
  have hs (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [hs (n+8), hs (n+7), hs (n+6), hs (n+5), hs (n+4), hs (n+3), hs (n+2),
    Nat.choose_one_right, Nat.choose_zero_right]
  omega

/-- The sum of all squared-slope capacities in the total-at-least-ten
rows, counting every exponent triple as a possible preimage. -/
theorem threeOddEndpoint_losing_tail_eq :
    (27 / (2 : ℝ)^10)^2 * (∑' n : ℕ, ((n+9).choose 2 : ℝ) * (1/4 : ℝ)^n) = 297/8192 := by
  let r := (1/4 : ℝ)
  let f := fun k n : ℕ => ((n+k).choose k : ℝ) * r^n
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have hs (k : ℕ) : Summable (f k) := summable_choose_mul_geometric_of_norm_lt_one k hr
  have ht (k : ℕ) : (∑' n : ℕ, f k n) = 1/(1-r)^(k+1) :=
    tsum_choose_mul_geometric_of_norm_lt_one k hr
  have hf : (∑' n : ℕ, ((n+9).choose 2 : ℝ) * r^n) =
      (∑' n : ℕ, f 2 n) + 7*(∑' n : ℕ, f 1 n) + 28*(∑' n : ℕ, f 0 n) := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hs 2).tsum_add ((hs 1).mul_left 7),
      ← ((hs 2).add ((hs 1).mul_left 7)).tsum_add ((hs 0).mul_left 28)]
    apply tsum_congr
    intro n
    have h := congrArg (fun m : ℕ => (m : ℝ)) (choose_nine_two n)
    push_cast at h
    dsimp [f]
    rw [h]
    ring
  change (27/(2:ℝ)^10)^2 * (∑' n : ℕ, ((n+9).choose 2 : ℝ)*r^n) = _
  rw [hf, ht 2, ht 1, ht 0]
  norm_num [r]

/-- The residue-aware squared-slope capacity of all losing rows has a
strict rational gap below one. -/
theorem threeOddEndpoint_losing_capacity_eq :
    (27/(2:ℝ)^5)^2 + (27/(2:ℝ)^6)^2 + (27/(2:ℝ)^7)^2 +
      2*(27/(2:ℝ)^8)^2 + 2*(27/(2:ℝ)^9)^2 +
      (27/(2:ℝ)^10)^2 * (∑' n : ℕ, ((n+9).choose 2 : ℝ)*(1/4:ℝ)^n) =
      1 - 203/131072 := by
  rw [threeOddEndpoint_losing_tail_eq]
  norm_num

#print axioms threeOddEndpoint_mod_27
#print axioms syracuse_three_affine
#print axioms threeOddEndpointResidueMultiplicity_bounds
#print axioms threeOddEndpointResidue_expanding
#print axioms threeOddEndpoint_losing_tail_eq
#print axioms threeOddEndpoint_losing_capacity_eq

end CollatzConjecture
