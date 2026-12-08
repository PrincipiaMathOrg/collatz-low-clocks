import Collatz.Ledger.ShortcutPositiveArrivals
import Collatz.Ledger.ShortcutStationaryPrimitiveCounts

/-! # Detecting marked odd transitions modulo sixteen -/

namespace CollatzConjecture

open Erdos1135.Tao Function Finset

/-- A division by two followed by at most two divisions is detected at the
initial odd state by three residues modulo sixteen. -/
theorem syracuse_shortOddPair_iff_mod_sixteen (n : ℕ) :
    (syracuseExponent n = 1 ∧ syracuseExponent (syracuse n) ≤ 2) ↔
      n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx := two_pow_syracuseExponent_mul_syracuse n
    rw [h₁, pow_one] at hx
    have hy := Nat.odd_iff.mp (syracuse_odd n)
    have hnot : syracuse n % 8 ≠ 5 := by
      intro h
      have hlarge := syracuseExponent_ge_three_iff_mod_eight_five.mpr h
      omega
    omega
  · intro h
    let y := (3 * n + 1) / 2
    have hy : Odd y := Nat.odd_iff.mpr (by dsimp [y]; omega)
    have hx : (2 : ℕ) ^ 1 * y = 3 * n + 1 := by
      dsimp [y]
      omega
    obtain ⟨he, hy'⟩ := two_pow_mul_odd_cancel (syracuse_odd n) hy
      ((two_pow_syracuseExponent_mul_syracuse n).trans hx.symm)
    refine ⟨he, ?_⟩
    rw [hy']
    by_contra! hlarge
    have hmod := syracuseExponent_ge_three_iff_mod_eight_five.mp
      (show 3 ≤ syracuseExponent y by omega)
    dsimp [y] at hmod
    omega

/-- The odd-depth and shortcut-clock bound counts the marked transitions
by their initial states, with no condition on the later endpoint. -/
theorem syracuse_markedModSixteen_count_add_clock {n : ℕ} (hn : Odd n) (N : ℕ) :
    2 * N ≤ (∑ i ∈ range N, syracuseExponent (syracuse^[i] n)) +
      ((range N).filter (fun i => let r := syracuse^[i] n % 16;
        r = 7 ∨ r = 11 ∨ r = 15)).card + 1 := by
  let e (i : ℕ) := syracuseExponent (syracuse^[i] n)
  have hodd (i : ℕ) : Odd (syracuse^[i] n) := by
    cases i with
    | zero => exact hn
    | succ i => rw [iterate_succ_apply']; exact syracuse_odd _
  have h := shortOddPair_count_add_exponent_sum (e := e)
    (fun i => syracuseExponent_pos_of_odd (hodd i)) N
  have hf : (range N).filter (fun i => e i = 1 ∧ e (i+1) ≤ 2) =
      (range N).filter (fun i => let r := syracuse^[i] n % 16;
        r = 7 ∨ r = 11 ∨ r = 15) := by
    ext i
    simp only [mem_filter, e, iterate_succ_apply', syracuse_shortOddPair_iff_mod_sixteen]
  rw [hf] at h
  simpa only [e] using h

/-- The sum of the first `N` halving exponents is the shortcut clock of
the `N`th odd visit and records precisely `N` odd inputs. -/
private theorem shortcut_clock_of_syracuse_exponent_sum {n : ℕ} (hn : Odd n) (N : ℕ) :
    let E := ∑ i ∈ range N, syracuseExponent (syracuse^[i] n)
    shortcutStep^[E] n = syracuse^[N] n ∧ shortcutOddCount E n = N := by
  induction N with
  | zero => simp [shortcutOddCount]
  | succ N ih =>
    obtain ⟨hstep, hcount⟩ := ih
    have hodd : Odd (syracuse^[N] n) := by
      cases N with
      | zero => exact hn
      | succ i => rw [iterate_succ_apply']; exact syracuse_odd _
    obtain ⟨hnext, hnextCount⟩ := shortcut_syracuse_return hodd
    dsimp only
    rw [sum_range_succ]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, iterate_add_apply, hstep, iterate_succ_apply']
      exact hnext
    · rw [shortcutOddCount_add, hstep, hcount, hnextCount]

/-- Every forward critical odd start has a marked count above the rational
threshold `41/100`, with a one-visit boundary allowance. -/
theorem forward_critical_markedModSixteen_lower {n : ℕ} (hn : Odd n)
    (hcritical : ∀ t, (2 : ℕ)^t ≤ 3^shortcutOddCount t n) {N : ℕ} (hN : 0 < N) :
    41*N < 100*(((range N).filter (fun i => let r := syracuse^[i] n % 16;
      r = 7 ∨ r = 11 ∨ r = 15)).card + 1) := by
  let E := ∑ i ∈ range N, syracuseExponent (syracuse^[i] n)
  let M := ((range N).filter (fun i => let r := syracuse^[i] n % 16;
    r = 7 ∨ r = 11 ∨ r = 15)).card
  change 41*N < 100*(M+1)
  by_contra! hsmall
  have hclock : 2*N ≤ E+M+1 := syracuse_markedModSixteen_count_add_clock hn N
  have hoddCount : shortcutOddCount E n = N := (shortcut_clock_of_syracuse_exponent_sum hn N).2
  have hpow : (2 : ℕ)^E ≤ 3^N := by simpa only [hoddCount] using hcritical E
  have hslow : (2 : ℕ)^(E*100) ≤ 3^(N*100) := by
    simpa only [pow_mul] using Nat.pow_le_pow_left hpow 100
  have hfast : (3 : ℕ)^(N*100) < 2^(159*N) := by
    rw [Nat.mul_comm N 100, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) hN.ne'
  have hle : 159*N ≤ E*100 := by omega
  exact hfast.not_ge ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle).trans hslow)

/-- Finding one sufficiently low marked count on each forward critical
unit would discharge the divergence open step. -/
theorem noDivergentOrbit_of_markedModSixteen_upper
    (hupper : ∀ n, Odd n → ¬3 ∣ n → (∀ t, (2 : ℕ)^t ≤ 3^shortcutOddCount t n) →
      ∃ N : ℕ, 0 < N ∧ 100*(((range N).filter (fun i => let r := syracuse^[i] n % 16;
        r = 7 ∨ r = 11 ∨ r = 15)).card + 1) ≤ 41*N) : NoDivergentOrbit := by
  intro n hn
  by_contra hbounded
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hbounded
  obtain ⟨y, hyo, hyunit, hcritical, _⟩ := exists_unit_critical_in_both_directions_of_unbounded hn hu
  obtain ⟨N, hN, hlow⟩ := hupper y hyo hyunit hcritical
  exact (forward_critical_markedModSixteen_lower hyo hcritical hN).not_ge hlow

#print axioms syracuse_shortOddPair_iff_mod_sixteen
#print axioms syracuse_markedModSixteen_count_add_clock
#print axioms forward_critical_markedModSixteen_lower
#print axioms noDivergentOrbit_of_markedModSixteen_upper

end CollatzConjecture
