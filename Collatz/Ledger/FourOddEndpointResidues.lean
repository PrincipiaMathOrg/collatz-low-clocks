import Collatz.Ledger.ThreeOddEndpointResidues

/-! # Cumulative endpoint capacity for four actual odd steps -/

namespace CollatzConjecture

open Erdos1135.Tao Finset Function

def fourOddFirstExponents (n : ℕ) : ℕ × ℕ × ℕ :=
  (syracuseExponent n, syracuseExponent (syracuse n), syracuseExponent (syracuse (syracuse n)))

def fourOddStepClock (n : ℕ) : ℕ :=
  let e := fourOddFirstExponents n
  e.1 + e.2.1 + e.2.2 + syracuseExponent (syracuse (syracuse (syracuse n)))

def fourOddEndpointOffset (e : ℕ × ℕ × ℕ) : ℕ :=
  27 + 9 * 2^e.1 + 3 * 2^(e.1 + e.2.1) + 2^(e.1 + e.2.1 + e.2.2)

def fourOddEndpointResidue (h : ℕ) (e : ℕ × ℕ × ℕ) : ℕ :=
  (fourOddEndpointOffset e * 41^h) % 81

/-- The four accelerated odd steps have the affine equation used by the
cumulative residue certificate. -/
theorem syracuse_four_affine (n : ℕ) :
    (2 : ℕ)^fourOddStepClock n * syracuse^[4] n = 81*n + fourOddEndpointOffset (fourOddFirstExponents n) := by
  let x := syracuse n
  let y := syracuse x
  let z := syracuse y
  let a := syracuseExponent n
  let b := syracuseExponent x
  let c := syracuseExponent y
  let d := syracuseExponent z
  have h₃ : (2 : ℕ)^(a+b+c) * z = 27*n + (9+3*2^a+2^(a+b)) := syracuse_three_affine n
  have h₄ : (2 : ℕ)^d * syracuse z = 3*z+1 := two_pow_syracuseExponent_mul_syracuse z
  change (2 : ℕ)^(a+b+c+d) * syracuse z =
    81*n + (27+9*2^a+3*2^(a+b)+2^(a+b+c))
  rw [pow_add]
  calc
    _ = (2 : ℕ)^(a+b+c) * (2^d * syracuse z) := by ring
    _ = 3 * ((2 : ℕ)^(a+b+c) * z) + 2^(a+b+c) := by rw [h₄]; ring
    _ = _ := by rw [h₃]; ring

theorem fourOddEndpoint_mod_81 {n y h : ℕ} {e : ℕ × ℕ × ℕ}
    (heq : 2^h*y = 81*n + fourOddEndpointOffset e) :
    y % 81 = fourOddEndpointResidue h e := by
  let b := fourOddEndpointOffset e
  have hinv : 2^h*41^h ≡ 1 [MOD 81] := by
    simpa only [mul_pow, one_pow] using (show 2*41 ≡ 1 [MOD 81] by decide).pow h
  have hred : 2^h*y ≡ b [MOD 81] := by
    rw [heq]
    have hzero : 81*n ≡ 0 [MOD 81] := by simp [Nat.ModEq]
    simpa only [b, zero_add] using hzero.add (Nat.ModEq.refl b)
  have h : y ≡ b*41^h [MOD 81] := by
    calc
      y = 1*y := (one_mul y).symm
      _ ≡ (2^h*41^h)*y [MOD 81] := hinv.symm.mul_right y
      _ = (2^h*y)*41^h := by ac_rfl
      _ ≡ b*41^h [MOD 81] := hred.mul_right _
  exact h

/-- The fourth exponent is the positive remainder after the first three. -/
def fourOddEndpointResidueMultiplicity (h r : ℕ) : ℕ :=
  ((Icc 1 (h-3) ×ˢ (Icc 1 (h-3) ×ˢ Icc 1 (h-3))).filter (fun e =>
    e.1 + e.2.1 + e.2.2 < h ∧ fourOddEndpointResidue h e = r)).card

def fourOddEndpointCumulativeNumerator (h r : ℕ) : ℕ :=
  ∑ j ∈ Icc 7 h, 2^(h-j) * fourOddEndpointResidueMultiplicity j r

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- On each cutoff interval the prior losing rows must be charged at the
same endpoint residue. These are the resulting cumulative numerator bounds. -/
theorem fourOddEndpointCumulativeNumerator_bounds : ∀ r : Fin 81,
    fourOddEndpointCumulativeNumerator 7 r ≤ 1 ∧
    fourOddEndpointCumulativeNumerator 8 r ≤ 4 ∧
    fourOddEndpointCumulativeNumerator 9 r ≤ 10 ∧
    fourOddEndpointCumulativeNumerator 10 r ≤ 23 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fourOddEndpointCumulativeNumerator_attained :
    fourOddEndpointCumulativeNumerator 7 2 = 1 ∧
    fourOddEndpointCumulativeNumerator 8 17 = 4 ∧
    fourOddEndpointCumulativeNumerator 9 17 = 10 ∧
    fourOddEndpointCumulativeNumerator 10 47 = 23 := by decide

def fourOddEndpointExpandingSlots (r : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Icc 4 6 ×ˢ (Icc 1 3 ×ˢ (Icc 1 3 ×ˢ Icc 1 3))).filter (fun q =>
    q.2.1 + q.2.2.1 + q.2.2.2 < q.1 ∧ fourOddEndpointResidue q.1 q.2 = r)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
theorem fourOddEndpointExpandingSlots_card_le_two : ∀ r : Fin 81,
    (fourOddEndpointExpandingSlots r).card ≤ 2 := by decide

/-- Among actual odd starts finishing at a fixed endpoint after four odd
steps, at most two have total halving exponent at most six. -/
theorem card_fourOddEndpoint_expanding_le_two (A : Finset ℕ) (y : ℕ)
    (hA : ∀ n ∈ A, Odd n ∧ fourOddStepClock n ≤ 6 ∧ syracuse^[4] n = y) : A.card ≤ 2 := by
  let r : Fin 81 := ⟨y % 81, Nat.mod_lt _ (by decide)⟩
  let key (n : ℕ) : ℕ × ℕ × ℕ × ℕ := (fourOddStepClock n, fourOddFirstExponents n)
  refine (card_le_card_of_injOn key ?_ ?_).trans (fourOddEndpointExpandingSlots_card_le_two r)
  · intro n hn
    obtain ⟨hodd, hle, hy⟩ := hA n hn
    let e := fourOddFirstExponents n
    let d := syracuseExponent (syracuse (syracuse (syracuse n)))
    have ha : 0 < e.1 := syracuseExponent_pos_of_odd hodd
    have hb : 0 < e.2.1 := syracuseExponent_pos_of_odd (syracuse_odd n)
    have hc : 0 < e.2.2 := syracuseExponent_pos_of_odd (syracuse_odd (syracuse n))
    have hd : 0 < d := syracuseExponent_pos_of_odd (syracuse_odd (syracuse (syracuse n)))
    have hsum : fourOddStepClock n = e.1 + e.2.1 + e.2.2 + d := rfl
    have hres := fourOddEndpoint_mod_81 (syracuse_four_affine n)
    rw [hy] at hres
    change (fourOddStepClock n, e) ∈ fourOddEndpointExpandingSlots (y % 81)
    simp only [fourOddEndpointExpandingSlots, mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨by omega, hle⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩,
      by omega, hres.symm⟩
  · intro n hn v hv hk
    have hclock : fourOddStepClock n = fourOddStepClock v := congrArg Prod.fst hk
    have hexp : fourOddFirstExponents n = fourOddFirstExponents v := congrArg Prod.snd hk
    have h₁ := syracuse_four_affine n
    have h₂ := syracuse_four_affine v
    rw [(hA n hn).2.2, hclock, hexp] at h₁
    rw [(hA v hv).2.2] at h₂
    omega

private theorem choose_ten_three (n : ℕ) :
    (n+10).choose 3 = (n+3).choose 3 + 7*(n+2).choose 2 + 28*(n+1).choose 1 + 84 := by
  have h₃ (m : ℕ) : (m+1).choose 3 = m.choose 3 + m.choose 2 := by
    rw [Nat.choose_succ_succ, add_comm]
  have h₂ (m : ℕ) : (m+1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [h₃ (n+9), h₃ (n+8), h₃ (n+7), h₃ (n+6), h₃ (n+5), h₃ (n+4), h₃ (n+3)]
  rw [h₂ (n+8), h₂ (n+7), h₂ (n+6), h₂ (n+5), h₂ (n+4), h₂ (n+3), h₂ (n+2)]
  rw [Nat.choose_one_right]
  omega

/-- Exact unrestricted squared-slope capacity of the totals eleven and above. -/
theorem fourOddEndpoint_losing_tail_eq :
    (81/(2 : ℝ)^11)^2 * (∑' n : ℕ, ((n+10).choose 3 : ℝ) * (1/4 : ℝ)^n) = 74439/262144 := by
  let r := (1/4 : ℝ)
  let f := fun k n : ℕ => ((n+k).choose k : ℝ) * r^n
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have hs (k : ℕ) : Summable (f k) := summable_choose_mul_geometric_of_norm_lt_one k hr
  have ht (k : ℕ) : (∑' n : ℕ, f k n) = 1/(1-r)^(k+1) :=
    tsum_choose_mul_geometric_of_norm_lt_one k hr
  have hf : (∑' n : ℕ, ((n+10).choose 3 : ℝ) * r^n) =
      (∑' n : ℕ, f 3 n) + 7*(∑' n : ℕ, f 2 n) + 28*(∑' n : ℕ, f 1 n) +
        84*(∑' n : ℕ, f 0 n) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs 3).tsum_add ((hs 2).mul_left 7),
      ← ((hs 3).add ((hs 2).mul_left 7)).tsum_add ((hs 1).mul_left 28),
      ← (((hs 3).add ((hs 2).mul_left 7)).add ((hs 1).mul_left 28)).tsum_add ((hs 0).mul_left 84)]
    apply tsum_congr
    intro n
    have h := congrArg (fun m : ℕ => (m : ℝ)) (choose_ten_three n)
    push_cast at h
    dsimp [f]
    rw [h, Nat.choose_zero_right]
    push_cast
    ring
  change (81/(2:ℝ)^11)^2 * (∑' n : ℕ, ((n+10).choose 3 : ℝ)*r^n) = _
  rw [hf, ht 3, ht 2, ht 1, ht 0]
  norm_num [r]

/-- The coefficient from the four cumulative cutoffs plus the unrestricted
tail has a strict rational gap below one. -/
theorem fourOddEndpoint_losing_capacity_eq :
    (81/(2:ℝ)^7)^2 + ((81*4)/(2:ℝ)^8 - 81/(2:ℝ)^7)*(81/(2:ℝ)^8) +
      ((81*10)/(2:ℝ)^9 - (81*4)/(2:ℝ)^8)*(81/(2:ℝ)^9) +
      ((81*23)/(2:ℝ)^10 - (81*10)/(2:ℝ)^9)*(81/(2:ℝ)^10) +
      (81/(2:ℝ)^11)^2 * (∑' n : ℕ, ((n+10).choose 3 : ℝ)*(1/4:ℝ)^n) =
      999783/1048576 := by
  rw [fourOddEndpoint_losing_tail_eq]
  norm_num

#print axioms syracuse_four_affine
#print axioms fourOddEndpoint_mod_81
#print axioms fourOddEndpointCumulativeNumerator_bounds
#print axioms fourOddEndpointCumulativeNumerator_attained
#print axioms fourOddEndpointExpandingSlots_card_le_two
#print axioms card_fourOddEndpoint_expanding_le_two
#print axioms fourOddEndpoint_losing_tail_eq
#print axioms fourOddEndpoint_losing_capacity_eq

end CollatzConjecture
