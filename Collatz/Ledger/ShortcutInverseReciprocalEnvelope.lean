import Collatz.Ledger.ShortcutIncomingOddReindex

/-! # A reciprocal envelope for the genuine odd inverse row -/

namespace CollatzConjecture

open Erdos1135.Tao
open scoped BigOperators

/-- A positive weight on unit classes modulo nine, vanishing on nonunits. -/
def shortcutInverseReciprocalPhase (n : ℕ) : ℕ :=
  match n % 9 with
  | 1 => 4
  | 2 => 8
  | 4 => 5
  | 5 => 2
  | 7 => 1
  | 8 => 10
  | _ => 0

private def shortcutInverseReciprocalTail (n : ℕ) : ℕ :=
  match n % 9 with
  | 0 => 75660
  | 1 => 302640
  | 2 => 543201
  | 3 => 123666
  | 4 => 494664
  | 5 => 161988
  | 6 => 50334
  | 7 => 201336
  | 8 => 667941
  | _ => 0

/-- The finite residue certificate for summing the legal exponent progression. -/
private theorem shortcutInverseReciprocalTail_step (n : ℕ) :
    4 * shortcutInverseReciprocalTail n =
      262143 * shortcutInverseReciprocalPhase n + shortcutInverseReciprocalTail (4*n+1) := by
  unfold shortcutInverseReciprocalTail shortcutInverseReciprocalPhase
  rw [show (4*n+1)%9 = (4*(n%9)+1)%9 by omega]
  have hn : n % 9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases h : n % 9 <;> decide

private theorem shortcutInverseReciprocalTail_base {y u : ℕ} (hy : y % 3 ≠ 0)
    (hu : u % 3 = shortcutIncomingResidueSeed (y % 9)) :
    1200 * shortcutInverseReciprocalTail u ≤
      153 * 262143 * 2 ^ shortcutIncomingBaseExponent y * shortcutInverseReciprocalPhase y := by
  have hy9 : y % 9 < 9 := Nat.mod_lt _ (by decide)
  have hu9 : u % 9 < 9 := Nat.mod_lt _ (by decide)
  have hym : y%3 = (y%9)%3 := by omega
  have hum : u%3 = (u%9)%3 := by omega
  rw [hym] at hy
  rw [hum] at hu
  unfold shortcutInverseReciprocalTail shortcutInverseReciprocalPhase shortcutIncomingBaseExponent
  rw [hym]
  interval_cases h : y % 9 <;> interval_cases h' : u % 9
  all_goals norm_num at hy
  all_goals norm_num [shortcutIncomingResidueSeed] at hu
  all_goals decide

private theorem incoming_predecessor_succ_for_reciprocal {y : ℕ} (hy : Odd y) (hu : y%3 ≠ 0)
    (k : ℕ) :
    shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y + 2 * (k+1)) =
      4 * shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y + 2*k) + 1 := by
  let b := shortcutIncomingBaseExponent y
  let u := fun k => shortcutIncomingPredecessor y (b + 2*k)
  have hdata (k : ℕ) : syracuse (u k) = y ∧ syracuseExponent (u k) = b + 2*k :=
    (shortcutIncomingPredecessor_odd_hit hy hu k).2
  have ha (k : ℕ) : 2 ^ (b + 2*k) * y = 3 * u k + 1 := by
    simpa only [(hdata k).1, (hdata k).2] using two_pow_syracuseExponent_mul_syracuse (u k)
  have hp : (2 : ℕ)^(b+2*(k+1))*y = 4 * (2^(b+2*k)*y) := by
    rw [show b+2*(k+1) = b+2*k+2 by omega, pow_add]
    ring
  rw [ha k, ha (k+1)] at hp
  change u (k+1) = 4 * u k + 1
  omega

private theorem weighted_geometric_range_tail (u : ℕ → ℕ)
    (hstep : ∀ k, u (k+1) = 4*u k+1) (N : ℕ) :
    (∑ k ∈ Finset.range N, (shortcutInverseReciprocalPhase (u k) : ℝ) / 4^k) +
      (4 * (shortcutInverseReciprocalTail (u N) : ℝ) / 262143) / 4^N =
      4 * (shortcutInverseReciprocalTail (u 0) : ℝ) / 262143 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hnat := shortcutInverseReciprocalTail_step (u N)
    rw [← hstep N] at hnat
    have h : (4:ℝ) * (shortcutInverseReciprocalTail (u N):ℝ) =
        262143 * (shortcutInverseReciprocalPhase (u N):ℝ) + shortcutInverseReciprocalTail (u (N+1)) :=
      by exact_mod_cast hnat
    have hpow : (4:ℝ)^N ≠ 0 := by positivity
    have hlocal : (shortcutInverseReciprocalPhase (u N):ℝ) / 4^N +
        (4 * (shortcutInverseReciprocalTail (u (N+1)):ℝ) / 262143) / 4^(N+1) =
        (4 * (shortcutInverseReciprocalTail (u N):ℝ) / 262143) / 4^N := by
      rw [pow_succ]
      field_simp
      linarith only [h]
    rw [Finset.sum_range_succ, add_assoc, hlocal, ih]

/-- The geometric weights on every finite legal incoming prefix have the
explicit row bound `153/100`. The weights vanish at nonunit parents. -/
theorem shortcutIncoming_geometric_modNine_le {y : ℕ} (hy : Odd y) (hu : y%3 ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      let e := shortcutIncomingBaseExponent y + 2*k
      let x := shortcutIncomingPredecessor y e
      3 * (shortcutInverseReciprocalPhase x : ℝ) / 2^e) ≤
      (153/100 : ℝ) * shortcutInverseReciprocalPhase y := by
  let b := shortcutIncomingBaseExponent y
  let u := fun k => shortcutIncomingPredecessor y (b + 2*k)
  have hsum := weighted_geometric_range_tail u (incoming_predecessor_succ_for_reciprocal hy hu) N
  have hle : (∑ k ∈ Finset.range N, (shortcutInverseReciprocalPhase (u k) : ℝ) / 4^k) ≤
      4 * (shortcutInverseReciprocalTail (u 0) : ℝ) / 262143 := by
    have hn : 0 ≤ (4*(shortcutInverseReciprocalTail (u N):ℝ)/262143)/4^N := by positivity
    linarith only [hsum, hn]
  have hseed : u 0 % 3 = shortcutIncomingResidueSeed (y%9) := by
    have hr := shortcutIncomingPredecessor_residue_cycle hu 0
    have hb : shortcutIncomingResidueSeed (y%9) < 3 := by
      unfold shortcutIncomingResidueSeed
      split_ifs <;> decide
    simpa only [u, b, add_zero, Nat.mod_eq_of_lt hb] using hr
  have hn := shortcutInverseReciprocalTail_base hu hseed
  have hbound : 1200 * (shortcutInverseReciprocalTail (u 0):ℝ) ≤
      153 * 262143 * (2:ℝ)^b * (shortcutInverseReciprocalPhase y:ℝ) := by
    exact_mod_cast hn
  have hpow : (0:ℝ) < 2^b := by positivity
  have hrow : (3 / (2:ℝ)^b) * (4 * (shortcutInverseReciprocalTail (u 0):ℝ) / 262143) ≤
      153/100 * (shortcutInverseReciprocalPhase y:ℝ) := by
    field_simp [hpow.ne']
    linarith only [hbound]
  change (∑ k ∈ Finset.range N, 3*(shortcutInverseReciprocalPhase (u k):ℝ)/2^(b+2*k)) ≤ _
  calc
    _ = (3/(2:ℝ)^b) * ∑ k ∈ Finset.range N, (shortcutInverseReciprocalPhase (u k):ℝ)/4^k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add, pow_mul]
      norm_num
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hle (by positivity)).trans hrow

/-- A finite row of actual odd predecessors obeys a corrected reciprocal bound.
Every legal exponent is indexed once by `e₀+2k`. The numerator is zero on the
predecessors divisible by three. -/
theorem shortcutIncoming_reciprocal_modNine_le {y : ℕ} (hy : Odd y) (hu : y%3 ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      let x := shortcutIncomingPredecessor y (shortcutIncomingBaseExponent y + 2*k)
      (shortcutInverseReciprocalPhase x : ℝ) / x) ≤
      ((153/100 : ℝ) * shortcutInverseReciprocalPhase y) / ((y:ℝ) - 1/2) := by
  let b := shortcutIncomingBaseExponent y
  let u := fun k => shortcutIncomingPredecessor y (b + 2*k)
  have hy' : (0:ℝ) < (y:ℝ) - 1/2 := by have := (show (1:ℝ) ≤ y by exact_mod_cast hy.pos); linarith
  change (∑ k ∈ Finset.range N, (shortcutInverseReciprocalPhase (u k):ℝ) / (u k:ℝ)) ≤ _
  calc
    _ ≤ ∑ k ∈ Finset.range N,
      (3 * (shortcutInverseReciprocalPhase (u k):ℝ) / 2^(b+2*k)) / ((y:ℝ) - 1/2) := by
      apply Finset.sum_le_sum
      intro k _
      let e := b + 2*k
      let x := u k
      have hdata : Odd x ∧ syracuse x = y ∧ syracuseExponent x = e :=
        shortcutIncomingPredecessor_odd_hit hy hu k
      have hn : 2^e * y = 3*x+1 := by
        simpa only [hdata.2.1, hdata.2.2] using two_pow_syracuseExponent_mul_syracuse x
      have h : (2:ℝ)^e * y = 3*(x:ℝ)+1 := by exact_mod_cast hn
      have he : 1 ≤ e := by unfold e b shortcutIncomingBaseExponent; split_ifs <;> omega
      have h2 : (2:ℝ) ≤ 2^e := by
        simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
      have hx : (0:ℝ) < x := by exact_mod_cast hdata.1.pos
      have hden : (2:ℝ)^e * ((y:ℝ) - 1/2) ≤ 3*(x:ℝ) := by
        have hh := sub_le_sub_left (show (1:ℝ) ≤ (2:ℝ)^e / 2 by linarith only [h2])
          ((2:ℝ)^e * (y:ℝ))
        linarith only [hh, h]
      change (shortcutInverseReciprocalPhase x:ℝ) / x ≤
        (3*(shortcutInverseReciprocalPhase x:ℝ)/2^e)/((y:ℝ)-1/2)
      rw [div_div]
      have hw : 0 ≤ (shortcutInverseReciprocalPhase x:ℝ) := by positivity
      have hc := mul_le_mul_of_nonneg_left hden hw
      exact (div_le_div_iff₀ hx (by positivity)).mpr (by nlinarith only [hc])
    _ = (∑ k ∈ Finset.range N, 3 * (shortcutInverseReciprocalPhase (u k):ℝ) / 2^(b+2*k)) /
        ((y:ℝ) - 1/2) := (Finset.sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right (shortcutIncoming_geometric_modNine_le hy hu N) hy'.le

#print axioms shortcutIncoming_geometric_modNine_le
#print axioms shortcutIncoming_reciprocal_modNine_le

end CollatzConjecture
