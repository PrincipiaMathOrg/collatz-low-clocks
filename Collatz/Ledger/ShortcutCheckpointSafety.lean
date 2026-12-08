import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Ledger.RawExitFirstWindow
import Collatz.Ledger.ShortcutReboundCertificate
import Collatz.Ledger.SignedShortcutClock

/-! # A finite outgoing safety test for the dyadic contracting checkpoint -/

namespace CollatzConjecture

open Filter Finset Function
open scoped Classical Topology

/-- An unbounded orbit must cross height \(R\) in its first \(R+1\) shortcut
states. Otherwise those states would give an injection from \(R+1\) to \(R\). -/
theorem shortcutPrefixMaximum_ge_of_hasUnboundedOrbit {a R : ℕ} (hR : 0 < R)
    (hu : HasUnboundedOrbit a) : R ≤ shortcutPrefixMaximum a (R+1) := by
  by_contra! hsmall
  have hinj := injective_shortcutIterates_of_hasUnboundedOrbit hu
  have hbelow := (shortcutPrefixMaximum_lt_iff hR).1 hsmall
  have hc : (range (R+1)).card ≤ (range R).card := by
    apply card_le_card_of_injOn (fun j => shortcutStep^[j] a)
    · exact fun j hj => mem_range.mpr (hbelow j (mem_range.mp hj))
    · exact hinj.injOn
  simp at hc

/-- The finite test counts every source whose checkpoint exceeds the label
budget or whose low label subsequently crosses the source cutoff. -/
def shortcutCheckpointFailureCount (X s A : ℕ) : ℕ :=
  ((range X).filter fun n =>
    let a := shortcutStep^[s] n
    A ≤ a ∨ X ≤ shortcutPrefixMaximum a (X+1)).card

/-- The exact finite count bounds all positive unbounded starts below (X)
for any choice of shortcut clock and checkpoint label budget. -/
theorem unboundedOrbitFraction_mul_le_checkpointFailureCount {X : ℕ} (hXge : 2 ≤ X) (s A : ℕ) :
    unboundedOrbitFraction (X-1) * ((X-1 : ℕ) : ℝ) ≤ shortcutCheckpointFailureCount X s A := by
  let S := (range (X-1)).filter (fun j => HasUnboundedOrbit (j+1))
  have hXR : (0 : ℝ) < (X-1 : ℕ) := by exact_mod_cast (show 0 < X-1 by omega)
  have hcard : S.card ≤ shortcutCheckpointFailureCount X s A := by
    unfold shortcutCheckpointFailureCount
    apply card_le_card_of_injOn (fun j => j+1)
    · intro j hj
      obtain ⟨hj,hu⟩ := mem_filter.mp hj
      have hjX : j+1 < X := by have := mem_range.mp hj; omega
      obtain ⟨t,ht⟩ := exists_collatzIterate_eq_shortcutIterate s (j+1)
      have ha : HasUnboundedOrbit (shortcutStep^[s] (j+1)) := by
        rw [← ht]
        exact hasUnboundedOrbit_iterate hu t
      exact mem_filter.mpr ⟨mem_range.mpr hjX,
        Or.inr (shortcutPrefixMaximum_ge_of_hasUnboundedOrbit (by omega) ha)⟩
    · exact (fun _ _ _ _ h => Nat.add_right_cancel h)
  rw [show unboundedOrbitFraction (X-1) = (S.card : ℝ)/((X-1 : ℕ) : ℝ) from rfl,
    div_mul_cancel₀ _ hXR.ne']
  exact_mod_cast hcard

/-- A cofinally sublinear exact count, with arbitrary finite choices of
checkpoint clock and label budget, excludes divergence. -/
theorem noDivergentOrbit_of_cofinal_small_checkpointFailureCount
    (hsmall : ∀ e : ℝ, 0 < e → ∀ N, ∃ X ≥ N, ∃ s A,
      (shortcutCheckpointFailureCount X s A : ℝ) ≤ e*(X : ℝ)) :
    NoDivergentOrbit := by
  intro n hn
  by_contra! hu
  obtain ⟨d,hd,N,hN⟩ :=
    unboundedOrbitFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn hu
  obtain ⟨X,hX,s,A,hcount⟩ := hsmall (d/4) (by positivity) (max (N+1) 2)
  have hXge : 2 ≤ X := (le_max_right _ _).trans hX
  have hXN : N+1 ≤ X := (le_max_left _ _).trans hX
  have hXR : (0 : ℝ) < (X-1 : ℕ) := by exact_mod_cast (show 0 < X-1 by omega)
  have hX2 : (X : ℝ) ≤ 2*((X-1 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2*(X-1) by omega)
  have hlo := mul_le_mul_of_nonneg_right (hN (X-1) (by omega)) hXR.le
  have hup := unboundedOrbitFraction_mul_le_checkpointFailureCount hXge s A
  have hscale := mul_le_mul_of_nonneg_left hX2 (show 0 ≤ d/4 by positivity)
  have hpos := mul_pos hd hXR
  linarith only [hcount,hlo,hup,hscale,hpos]

/-- Count starts landing at a low checkpoint whose finite outgoing test
sees a crossing. The count and every outgoing test are executable. -/
def shortcutUnsafeCheckpointCount (m : ℕ) : ℕ :=
  let X := (2 : ℕ)^(10*m)
  ((range X).filter fun n =>
    let a := shortcutStep^[5*m] n
    a < 2*864^m ∧ X ≤ shortcutPrefixMaximum a (X+1)).card

/-- A uniform upper on unbounded starts from the exact finite checkpoint
tests and the existing unconditional geometric parity error. -/
theorem unboundedOrbitFraction_mul_le_unsafeCheckpointCount {m : ℕ} (hm : 0 < m) :
    unboundedOrbitFraction (2^(10*m)-1) * ((2^(10*m)-1 : ℕ) : ℝ) ≤
      (2 : ℝ)^(10*m)*(3125/3456 : ℝ)^m + (shortcutUnsafeCheckpointCount m : ℝ) := by
  let X := (2 : ℕ)^(10*m)
  let E := (range X).filter (fun n => 3*m < shortcutOddCount (5*m) n)
  let U := (range X).filter (fun n => shortcutStep^[5*m] n < 2*864^m ∧
    X ≤ shortcutPrefixMaximum (shortcutStep^[5*m] n) (X+1))
  have hXge : 2 ≤ X := by
    exact (show (2 : ℕ)^1 ≤ 2^(10*m) from Nat.pow_le_pow_right (by decide) (by omega))
  have hcard : shortcutCheckpointFailureCount X (5*m) (2*864^m) ≤ (E ∪ U).card := by
    unfold shortcutCheckpointFailureCount
    apply card_le_card
    intro n hn
    obtain ⟨hn, hfailure⟩ := mem_filter.mp hn
    by_cases hhigh : 3*m < shortcutOddCount (5*m) n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hhigh⟩)
    · have hl := shortcut_firstWindow_endpoint_lt (mem_range.mp hn) (Nat.le_of_not_gt hhigh)
      exact mem_union_right _ (mem_filter.mpr ⟨hn,hl,hfailure.resolve_left (not_le_of_gt hl)⟩)
  have hcardR : (shortcutCheckpointFailureCount X (5*m) (2*864^m) : ℝ) ≤ E.card + U.card := by
    exact_mod_cast hcard.trans (card_union_le E U)
  have hE : (E.card : ℝ) ≤ (2 : ℝ)^(10*m)*(3125/3456 : ℝ)^m := by
    simpa only [X,E,Nat.cast_pow,Nat.cast_ofNat] using shortcutOddCount_high_card_le m
  change unboundedOrbitFraction (X-1) * ((X-1 : ℕ) : ℝ) ≤ _ + (U.card : ℝ)
  exact (unboundedOrbitFraction_mul_le_checkpointFailureCount hXge _ _).trans
    (hcardR.trans (add_le_add hE le_rfl))

/-- If the weighted unsafe checkpoint count is sublinear at cofinally many
dyadic cutoffs, no positive orbit diverges. Mazur's positive predecessor
mass enters through the already verified campaign theorem. -/
theorem noDivergentOrbit_of_cofinal_small_unsafeCheckpointCount
    (hsmall : ∀ e : ℝ, 0 < e → ∀ M, ∃ m ≥ M,
      (shortcutUnsafeCheckpointCount m : ℝ) ≤ e*(2 : ℝ)^(10*m)) :
    NoDivergentOrbit := by
  intro n hn
  by_contra! hu
  obtain ⟨d,hd,N,hN⟩ :=
    unboundedOrbitFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn hu
  have hlim : Tendsto (fun m : ℕ => (3125/3456 : ℝ)^m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdt : 0 < d/8 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hdt))
  obtain ⟨m,hm,hmass⟩ := hsmall (d/8) hdt (max M (N+1))
  have hNM : N+1 ≤ m := (le_max_right _ _).trans hm
  have hmpos : 0 < m := by omega
  let X := (2 : ℕ)^(10*m)
  have hmx : m < X :=
    (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hNX : N ≤ X-1 := by omega
  have hXR : (0 : ℝ) < (X-1 : ℕ) := by exact_mod_cast (show 0 < X-1 by omega)
  have hX2 : (X : ℝ) ≤ 2*((X-1 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2*(X-1) by omega)
  have hmargin : (3125/3456 : ℝ)^m ≤ d/8 :=
    (hM m ((le_max_left _ _).trans hm)).le
  have hpowX : (X : ℝ) = (2 : ℝ)^(10*m) := by simp [X]
  rw [← hpowX] at hmass
  have hlo := mul_le_mul_of_nonneg_right (hN (X-1) hNX) hXR.le
  have hup := unboundedOrbitFraction_mul_le_unsafeCheckpointCount hmpos
  rw [← hpowX] at hup
  change unboundedOrbitFraction (X-1) * ((X-1 : ℕ) : ℝ) ≤
    (X : ℝ)*(3125/3456 : ℝ)^m + (shortcutUnsafeCheckpointCount m : ℝ) at hup
  have hpow := mul_le_mul_of_nonneg_left hmargin (Nat.cast_nonneg X)
  have hscale := mul_le_mul_of_nonneg_left hX2 (show 0 ≤ d/4 by positivity)
  have hpos := mul_pos hd hXR
  linarith only [hlo,hup,hmass,hpow,hscale,hpos]

#print axioms shortcutPrefixMaximum_ge_of_hasUnboundedOrbit
#print axioms unboundedOrbitFraction_mul_le_checkpointFailureCount
#print axioms noDivergentOrbit_of_cofinal_small_checkpointFailureCount
#print axioms unboundedOrbitFraction_mul_le_unsafeCheckpointCount
#print axioms noDivergentOrbit_of_cofinal_small_unsafeCheckpointCount

end CollatzConjecture
