import Collatz.Community.Ledger.PeriodicStateConvergence

/-!
# Certified finite convergence for the ordinary Collatz map

The checker tests for a visit to one at any clock up to H, including zero.
It preserves the official map, under which one continues through 4 and 2.
The finite certificate uses ordinary kernel reduction of the Boolean checker.
The concrete result covers exactly the positive starts 1 through 4096.
-/

namespace CollatzConjecture.FiniteConvergence

/-- Whether the ordinary orbit reaches one at some clock at most H. -/
def hitsOneWithin : ℕ → ℕ → Bool
  | 0, n => n == 1
  | H + 1, n => n == 1 || hitsOneWithin H (collatzStep n)

theorem hitsOneWithin_spec (H n : ℕ) :
    hitsOneWithin H n = true ↔ ∃ k ≤ H, collatzStep^[k] n = 1 := by
  induction H generalizing n with
  | zero => simp [hitsOneWithin]
  | succ H ih =>
    simp only [hitsOneWithin, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨k, hk, he⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨k + 1, by omega, by
          simpa only [Function.iterate_succ_apply] using he⟩
    · rintro ⟨k, hk, he⟩
      cases k with
      | zero => exact Or.inl (by simpa using he)
      | succ k =>
        exact Or.inr ⟨k, by omega, by
          simpa only [Function.iterate_succ_apply] using he⟩

theorem hitsOneWithin_mono {H K n : ℕ} (hHK : H ≤ K)
    (h : hitsOneWithin H n = true) : hitsOneWithin K n = true := by
  obtain ⟨k, hk, he⟩ := (hitsOneWithin_spec H n).mp h
  exact (hitsOneWithin_spec K n).mpr ⟨k, hk.trans hHK, he⟩

/-- Check all starts lo, lo+1, ..., lo+count-1. -/
def intervalCheck (H lo count : ℕ) : Bool :=
  (List.range count).all (fun j => hitsOneWithin H (lo + j))

theorem intervalCheck_spec (H lo count : ℕ) :
    intervalCheck H lo count = true ↔
      ∀ j < count, ∃ k ≤ H, collatzStep^[k] (lo + j) = 1 := by
  simp only [intervalCheck, List.all_eq_true, List.mem_range, hitsOneWithin_spec]

/-- Adjacent certified intervals can be concatenated with the same clock bound. -/
theorem intervalCheck_concat {H lo a b : ℕ}
    (ha : intervalCheck H lo a = true)
    (hb : intervalCheck H (lo + a) b = true) :
    intervalCheck H lo (a + b) = true := by
  apply (intervalCheck_spec H lo (a + b)).mpr
  intro j hj
  by_cases hja : j < a
  · exact (intervalCheck_spec H lo a).mp ha j hja
  · have hjb : j - a < b := by omega
    have he : lo + j = (lo + a) + (j - a) := by omega
    rw [he]
    exact (intervalCheck_spec H (lo + a) b).mp hb (j - a) hjb

theorem bounded_hit_of_intervalCheck {H lo count : ℕ}
    (hc : intervalCheck H lo count = true) {n : ℕ}
    (hlo : lo ≤ n) (hhi : n < lo + count) :
    ∃ k ≤ H, collatzStep^[k] n = 1 := by
  have hj : n - lo < count := by omega
  obtain ⟨k, hk, he⟩ := (intervalCheck_spec H lo count).mp hc (n - lo) hj
  have hn : lo + (n - lo) = n := by omega
  exact ⟨k, hk, by simpa only [hn] using he⟩

theorem reachesOne_of_intervalCheck {H lo count : ℕ}
    (hc : intervalCheck H lo count = true) {n : ℕ}
    (hlo : lo ≤ n) (hhi : n < lo + count) : ReachesOne n := by
  obtain ⟨k, _, he⟩ := bounded_hit_of_intervalCheck hc hlo hhi
  exact ⟨k, he⟩


/- Finite certificate checked by ordinary kernel reduction. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem check_1_4096 : intervalCheck 300 1 4096 = true := by decide

theorem bounded_hit_le_4096 (n : ℕ) (hn : 0 < n) (hB : n ≤ 4096) :
    ∃ k ≤ 300, collatzStep^[k] n = 1 :=
  bounded_hit_of_intervalCheck check_1_4096 (by omega) (by omega)

theorem reachesOne_le_4096 (n : ℕ) (hn : 0 < n) (hB : n ≤ 4096) :
    ReachesOne n := by
  obtain ⟨k, _, hk⟩ := bounded_hit_le_4096 n hn hB
  exact ⟨k, hk⟩

theorem cycleRoot_eq_one_of_cycleValue_le_4096 {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hB : cycleValue w ≤ 4096) :
    cycleRoot w = 1 :=
  PeriodicStateConvergence.cycleRoot_eq_one_of_finite_convergence
    reachesOne_le_4096 ha hd hi hB

theorem nontrivial_cycleValue_gt_4096 {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    4096 < cycleValue w :=
  PeriodicStateConvergence.nontrivial_cycleValue_gt_of_finite_convergence
    reachesOne_le_4096 ha hd hi hne

#print axioms hitsOneWithin_spec
#print axioms hitsOneWithin_mono
#print axioms intervalCheck_spec
#print axioms intervalCheck_concat
#print axioms bounded_hit_of_intervalCheck
#print axioms reachesOne_of_intervalCheck
#print axioms check_1_4096
#print axioms bounded_hit_le_4096
#print axioms reachesOne_le_4096
#print axioms cycleRoot_eq_one_of_cycleValue_le_4096
#print axioms nontrivial_cycleValue_gt_4096

end CollatzConjecture.FiniteConvergence
