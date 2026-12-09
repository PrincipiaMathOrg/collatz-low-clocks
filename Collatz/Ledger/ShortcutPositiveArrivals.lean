import Collatz.Ledger.FourOddEndpointResidues
import Collatz.Ledger.MinimumScorePhaseArithmetic

/-! # Positive incoming residue classes on actual short paths -/

namespace CollatzConjecture

open Erdos1135.Tao Function Finset

/-- The two short expanding patterns end in the two positive incoming classes. -/
theorem syracuse_two_exponents_one_then_small_mod_nine {n : ℕ}
    (h₁ : syracuseExponent n = 1)
    (h₂ : syracuseExponent (syracuse n) = 1 ∨ syracuseExponent (syracuse n) = 2) :
    syracuse (syracuse n) % 9 = 4 ∨ syracuse (syracuse n) % 9 = 8 := by
  have hx := two_pow_syracuseExponent_mul_syracuse n
  have hy := two_pow_syracuseExponent_mul_syracuse (syracuse n)
  rw [h₁, pow_one] at hx
  rcases h₂ with h | h
  · rw [h, pow_one] at hy
    right
    omega
  · rw [h, show (2 : ℕ)^2 = 4 by decide] at hy
    left
    omega

/-- The same two short expanding patterns from a ternary unit avoid the
two paid residues modulo twenty-seven. -/
theorem syracuse_two_exponents_unit_residual_mod_twentySeven {n : ℕ}
    (hunit : n % 3 ≠ 0) (h₁ : syracuseExponent n = 1)
    (h₂ : syracuseExponent (syracuse n) = 1 ∨ syracuseExponent (syracuse n) = 2) :
    let r := syracuse (syracuse n) % 27
    r = 13 ∨ r = 17 ∨ r = 22 ∨ r = 26 := by
  dsimp
  have hx := two_pow_syracuseExponent_mul_syracuse n
  have hy := two_pow_syracuseExponent_mul_syracuse (syracuse n)
  rw [h₁, pow_one] at hx
  rcases h₂ with h | h
  · rw [h, pow_one] at hy
    omega
  · rw [h, show (2 : ℕ)^2 = 4 by decide] at hy
    omega

/-- A marked four-odd run necessarily contains a two-step prefix segment
whose arrival has positive incoming residue. -/
theorem syracuse_four_marked_has_positive_incoming_arrival {n : ℕ}
    (hn : Odd n) (hclock : fourOddStepClock n ≤ 6) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧
      (syracuse^[j] n % 9 = 4 ∨ syracuse^[j] n % 9 = 8) := by
  let a := syracuseExponent n
  let b := syracuseExponent (syracuse n)
  let c := syracuseExponent (syracuse (syracuse n))
  let d := syracuseExponent (syracuse (syracuse (syracuse n)))
  have ha : 0 < a := syracuseExponent_pos_of_odd hn
  have hb : 0 < b := syracuseExponent_pos_of_odd (syracuse_odd n)
  have hc : 0 < c := syracuseExponent_pos_of_odd (syracuse_odd (syracuse n))
  have hd : 0 < d := syracuseExponent_pos_of_odd (syracuse_odd (syracuse (syracuse n)))
  change a + b + c + d ≤ 6 at hclock
  have h : (a = 1 ∧ (b = 1 ∨ b = 2)) ∨ (b = 1 ∧ (c = 1 ∨ c = 2)) ∨
      (c = 1 ∧ (d = 1 ∨ d = 2)) := by omega
  rcases h with h | h | h
  · exact ⟨2, by decide, by decide, syracuse_two_exponents_one_then_small_mod_nine h.1 h.2⟩
  · exact ⟨3, by decide, by decide, syracuse_two_exponents_one_then_small_mod_nine h.1 h.2⟩
  · exact ⟨4, by decide, by decide, syracuse_two_exponents_one_then_small_mod_nine h.1 h.2⟩

private theorem positiveArrival_affine_step {n y e : ℕ} (hy : Odd y) (h : 2 ^ e * y = 3 * n + 1) :
    syracuse n = y ∧ syracuseExponent n = e := by
  obtain ⟨he, hy'⟩ := two_pow_mul_odd_cancel (syracuse_odd n) hy
    ((two_pow_syracuseExponent_mul_syracuse n).trans h.symm)
  exact ⟨hy', he⟩

/-- Every odd arrival in a positive class has the actual two-step inverse
pattern and therefore a lower bound in terms of its component minimum. -/
theorem exists_positiveIncoming_twoOdd_ancestor {y : ℕ}
    (hy : Odd y) (hr : y % 9 = 4 ∨ y % 9 = 8) :
    ∃ n : ℕ, Odd n ∧ n < y ∧ syracuseExponent n = 1 ∧ syracuse (syracuse n) = y ∧
      ((y % 9 = 4 ∧ 8 * y = 9 * n + 5 ∧ syracuseExponent (syracuse n) = 2) ∨
        (y % 9 = 8 ∧ 4 * y = 9 * n + 5 ∧ syracuseExponent (syracuse n) = 1)) := by
  have hyo := Nat.odd_iff.mp hy
  rcases hr with h | h
  · let k := y / 18
    have hyf : y = 18 * k + 13 := by dsimp [k]; omega
    let n := 16 * k + 11
    let x := 24 * k + 17
    have hn : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
    have hx : Odd x := Nat.odd_iff.mpr (by dsimp [x]; omega)
    have h₁ : 2 ^ 1 * x = 3 * n + 1 := by dsimp [x, n]; omega
    have h₂ : 2 ^ 2 * y = 3 * x + 1 := by rw [hyf]; dsimp [x]; omega
    obtain ⟨h₁', he₁⟩ := positiveArrival_affine_step hx h₁
    obtain ⟨h₂', he₂⟩ := positiveArrival_affine_step hy h₂
    refine ⟨n, hn, ?_, he₁, by rw [h₁', h₂'], Or.inl ⟨h, ?_, by rw [h₁', he₂]⟩⟩
    · rw [hyf]; dsimp [n]; omega
    · rw [hyf]; dsimp [n]; omega
  · let k := y / 18
    have hyf : y = 18 * k + 17 := by dsimp [k]; omega
    let n := 8 * k + 7
    let x := 12 * k + 11
    have hn : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
    have hx : Odd x := Nat.odd_iff.mpr (by dsimp [x]; omega)
    have h₁ : 2 ^ 1 * x = 3 * n + 1 := by dsimp [x, n]; omega
    have h₂ : 2 ^ 1 * y = 3 * x + 1 := by rw [hyf]; dsimp [x]; omega
    obtain ⟨h₁', he₁⟩ := positiveArrival_affine_step hx h₁
    obtain ⟨h₂', he₂⟩ := positiveArrival_affine_step hy h₂
    refine ⟨n, hn, ?_, he₁, by rw [h₁', h₂'], Or.inr ⟨h, ?_, by rw [h₁', he₂]⟩⟩
    · rw [hyf]; dsimp [n]; omega
    · rw [hyf]; dsimp [n]; omega

/-- A small total exponent forces adjacent pairs starting with one and
ending with one or two. A large successor can absorb at most one missed pair. -/
theorem shortOddPair_count_add_exponent_sum {e : ℕ → ℕ} (he : ∀ i, 0 < e i) (N : ℕ) :
    2*N ≤ (∑ i ∈ range N, e i) +
      ((range N).filter (fun i => e i = 1 ∧ e (i+1) ≤ 2)).card + 1 := by
  let hi (i : ℕ) : ℕ := if 3 ≤ e i then 1 else 0
  let lo (i : ℕ) : ℕ := if e i = 1 ∧ e (i+1) ≤ 2 then 1 else 0
  have hpoint (i : ℕ) : 2 + hi i ≤ e i + lo i + hi (i+1) := by
    by_cases h₁ : e i = 1
    · by_cases h₂ : 3 ≤ e (i+1)
      · have h₃ : ¬e (i+1) ≤ 2 := by omega
        simp [hi, lo, h₁, h₂, h₃]
      · have h₃ : e (i+1) ≤ 2 := by omega
        simp [hi, lo, h₁, h₂, h₃]
    · have he' := he i
      by_cases h₂ : 3 ≤ e i
      · simp only [hi, h₂, ite_eq_left]
        omega
      · simp only [hi, h₂, ite_false]
        omega
  have hshift : (∑ i ∈ range N, hi (i+1)) + hi 0 = (∑ i ∈ range N, hi i) + hi N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ]
      omega
  have hsum := sum_le_sum (fun i (_ : i ∈ range N) => hpoint i)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  change N*2 + (∑ i ∈ range N, hi i) ≤ (∑ i ∈ range N, e i) +
    (∑ i ∈ range N, lo i) + ∑ i ∈ range N, hi (i+1) at hsum
  have hlast : hi N ≤ 1 := by unfold hi; split_ifs <;> decide
  have hb : 2*N ≤ (∑ i ∈ range N, e i) + (∑ i ∈ range N, lo i) + 1 := by omega
  simpa [lo] using hb

private theorem syracuse_incoming_count_add_clock_of_shortPairs {n : ℕ} (hn : Odd n) (N : ℕ)
    (P : ℕ → Prop) [DecidablePred P]
    (hmark : ∀ i : ℕ, syracuseExponent (syracuse^[i] n) = 1 →
      (syracuseExponent (syracuse (syracuse^[i] n)) = 1 ∨
        syracuseExponent (syracuse (syracuse^[i] n)) = 2) →
      P (syracuse (syracuse (syracuse^[i] n)))) :
    2*N ≤ (∑ i ∈ range N, syracuseExponent (syracuse^[i] n)) +
      ((range N).filter (fun i => P (syracuse^[i+2] n))).card + 1 := by
  let e (i : ℕ) := syracuseExponent (syracuse^[i] n)
  have hodd (i : ℕ) : Odd (syracuse^[i] n) := by
    cases i with
    | zero => exact hn
    | succ i => rw [iterate_succ_apply']; exact syracuse_odd _
  have h := shortOddPair_count_add_exponent_sum (e := e)
    (fun i => syracuseExponent_pos_of_odd (hodd i)) N
  have hc : ((range N).filter (fun i => e i = 1 ∧ e (i+1) ≤ 2)).card ≤
      ((range N).filter (fun i => P (syracuse^[i+2] n))).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hir, his⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    refine ⟨hir, ?_⟩
    have h₂ : syracuseExponent (syracuse (syracuse^[i] n)) = 1 ∨
        syracuseExponent (syracuse (syracuse^[i] n)) = 2 := by
      have hp := syracuseExponent_pos_of_odd (syracuse_odd (syracuse^[i] n))
      have hle := his.2
      rw [show e (i+1) = syracuseExponent (syracuse (syracuse^[i] n)) by
        simp only [e, iterate_succ_apply']] at hle
      omega
    rw [Nat.add_comm i 2, iterate_add_apply]
    exact hmark i his.1 h₂
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_left hc _) _)

/-- The excess of twice the odd depth over the shortcut clock forces visits
to the positive incoming classes. The visits are counted at their actual clocks. -/
theorem syracuse_positiveIncoming_count_add_clock {n : ℕ} (hn : Odd n) (N : ℕ) :
    2*N ≤ (∑ i ∈ range N, syracuseExponent (syracuse^[i] n)) +
      ((range N).filter (fun i => syracuse^[i+2] n % 9 = 4 ∨ syracuse^[i+2] n % 9 = 8)).card + 1 :=
  syracuse_incoming_count_add_clock_of_shortPairs hn N (fun x => x % 9 = 4 ∨ x % 9 = 8)
    (fun _ h₁ h₂ => syracuse_two_exponents_one_then_small_mod_nine h₁ h₂)

/-- Starting on a unit odd ray, the same compulsory visits are already in
the four unpaid positive classes after the residue-five payment. -/
theorem syracuse_residualIncoming_count_add_clock {n : ℕ} (hn : Odd n) (hunit : n % 3 ≠ 0) (N : ℕ) :
    2*N ≤ (∑ i ∈ range N, syracuseExponent (syracuse^[i] n)) +
      ((range N).filter (fun i => let r := syracuse^[i+2] n % 27;
        r = 13 ∨ r = 17 ∨ r = 22 ∨ r = 26)).card + 1 := by
  refine syracuse_incoming_count_add_clock_of_shortPairs hn N
    (fun x => let r := x % 27; r = 13 ∨ r = 17 ∨ r = 22 ∨ r = 26) ?_
  intro i h₁ h₂
  have hu : syracuse^[i] n % 3 ≠ 0 := by
    cases i with
    | zero => exact hunit
    | succ i =>
      rw [iterate_succ_apply']
      exact fun h => syracuse_phase_unit _ (Nat.dvd_of_mod_eq_zero h)
  exact syracuse_two_exponents_unit_residual_mod_twentySeven hu h₁ h₂

#print axioms syracuse_two_exponents_one_then_small_mod_nine
#print axioms syracuse_two_exponents_unit_residual_mod_twentySeven
#print axioms syracuse_four_marked_has_positive_incoming_arrival
#print axioms exists_positiveIncoming_twoOdd_ancestor
#print axioms shortOddPair_count_add_exponent_sum
#print axioms syracuse_positiveIncoming_count_add_clock
#print axioms syracuse_residualIncoming_count_add_clock

end CollatzConjecture
