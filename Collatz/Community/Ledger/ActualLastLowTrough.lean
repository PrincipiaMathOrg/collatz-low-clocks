import Collatz.Community.Ledger.ActualTrueTroughBridge
import Collatz.Community.Ledger.Uniform169Bridge

/-!
The actual trough data from ActualTrueTroughBridge instantiate the whole-path
growth bound in Uniform169Bridge. Growth is paid once over a high interval.
The low prefix and high-path growth remain explicit inputs.
-/

namespace CollatzConjecture.ActualLastLowTrough

open Finset Fin.CommRing HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough

variable (w : List ℕ) [NeZero (heavy w).card]

/-- Increasing enumeration of troughs, starting at zero and skipping no trough. -/
def TroughIndices (s : Fin (heavy w).card) (a : ℕ → ℕ) : Prop :=
  StrictMono a ∧ a 0 = 0 ∧ (∀ r, trough w s (a r)) ∧
    (∀ r i, a r < i → i < a (r + 1) → ¬trough w s i)

variable (ha : ∀ b ∈ w, 0 < b) (hd : 0 < cycleDenominator w)
  (hi : (cycleRoot w).den = 1)
include ha hd hi

omit [NeZero (heavy w).card] in
private theorem endpoint_floor (hne : cycleRoot w ≠ 1) (i : Fin (heavy w).card) :
    2 ≤ endpoint w i := by
  have hpos : 0 < endpoint w i := BinaryAlphabet.phaseHeight_pos w hd _
  by_contra! hn
  have he : endpoint w i = 1 := by omega
  exact endpoint_not_reachesOne w ha hd hi hne i ⟨0, by simpa using he⟩

/-- The least shortcut minimum starts an unwrapped enumeration of actual troughs. -/
theorem least_has_troughIndices (hne : cycleRoot w ≠ 1) (s : Fin (heavy w).card)
    (hs : ∀ i, endpoint w s ≤ endpoint w i) : ∃ a, TroughIndices w s a := by
  classical
  have hzero := least_is_trough w ha hd hi s (endpoint_floor w ha hd hi hne) hs
  have hnext (j : ℕ) : ∃ i, j < i ∧ trough w s i := by
    refine ⟨(j + 1) * (heavy w).card, ?_, ?_⟩
    · have hcard := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
      calc
        j < j + 1 := Nat.lt_succ_self _
        _ = (j + 1) * 1 := by simp
        _ ≤ (j + 1) * (heavy w).card := Nat.mul_le_mul_left _ hcard
    · unfold trough rise phase at hzero ⊢
      simpa using hzero
  let next (j : ℕ) := @Nat.findX (fun i => j < i ∧ trough w s i)
    (fun i => Classical.propDecidable (j < i ∧ trough w s i)) (hnext j)
  let a : ℕ → ℕ := Nat.rec 0 (fun _ j => (next j).val)
  refine ⟨a, strictMono_nat_of_lt_succ (fun r => (next (a r)).property.1.1), rfl, ?_, ?_⟩
  · intro r
    cases r with
    | zero => exact hzero
    | succ r => exact (next (a r)).property.1.2
  · intro r i hri hi' hti
    exact (next (a r)).property.2 i hi' ⟨hri, hti⟩

/-- Pay the geometric charge at true troughs and charge exactly one at other minima. -/
theorem period_le_of_last_low_trough (hne : cycleRoot w ≠ 1)
    (s : Fin (heavy w).card) {a : ℕ → ℕ} (ht : TroughIndices w s a)
    {t : ℕ} (htpos : 0 < t)
    (hprefix : ∀ j < t, height w s j < Uniform169.H)
    (hgrowth : ∀ b r, b ≤ r →
      (∀ k, b ≤ k → k ≤ r → Uniform169.H ≤ height w s (a k)) →
      height w s (a r) ≤ Uniform169.osc * Uniform169.mu ^ (r - b) * height w s (a b)) :
    (w.length : ℝ) ≤ ∑ j ∈ range (heavy w).card,
      if 2 ≤ rise w s j then Uniform169.profile t j else 1 := by
  classical
  have hfloor := endpoint_floor w ha hd hi hne
  have hbetween (r i : ℕ) (hri : a r < i) (hi' : i ≤ a (r + 1)) :
      height w s i ≤ Uniform169.theta * height w s (a r) := by
    have hspan := interior_span_bound w ha hd hi s hfloor hri
      (fun k hkr hki => interior_rise w s k (ht.2.2.2 r k hkr (hki.trans_le hi')))
    exact hspan.trans (mul_le_mul_of_nonneg_right
      (delta_crude.2.trans (by norm_num [Uniform169.theta])) (actualClock_pos w hd _).le)
  have henv (j : ℕ) (hj : t ≤ j) :
      height w s j ≤ 2 * Uniform169.H * Uniform169.mu ^ (j - t) :=
    Uniform169.lastLowEnvelope ht.1 ht.2.1 (fun k => (actualClock_pos w hd _).le)
      hbetween hgrowth htpos hprefix hj
  rw [← total_rises w s]
  apply Finset.sum_le_sum
  intro j _
  by_cases htr : 2 ≤ rise w s j
  · rw [ite_eq_left htr]
    have hlength : (rise w s j : ℝ) ≤ height w s j := length_le_clock w ha hd hi _
    apply hlength.trans
    by_cases hlt : j < t
    · simpa [Uniform169.profile, hlt] using (hprefix j hlt).le
    · simpa [Uniform169.profile, hlt] using henv j (Nat.le_of_not_gt hlt)
  · simp [interior_rise w s j htr]

/-- The published geometric budget bounds the total rises in an actual integral word. -/
theorem period_lt_of_last_low_trough (hne : cycleRoot w ≠ 1)
    (s : Fin (heavy w).card) {a : ℕ → ℕ} (ht : TroughIndices w s a)
    {t : ℕ} (htpos : 0 < t) (htcard : t ≤ (heavy w).card) {K : ℝ}
    (hprefix : ∀ j < t, height w s j < Uniform169.H)
    (hgrowth : ∀ b r, b ≤ r →
      (∀ k, b ≤ k → k ≤ r → Uniform169.H ≤ height w s (a k)) →
      height w s (a r) ≤ Uniform169.osc * Uniform169.mu ^ (r - b) * height w s (a b))
    (hbudget : (t : ℝ) * Uniform169.H + 2 * Uniform169.H *
      (∑ j ∈ range ((heavy w).card - t), Uniform169.mu ^ j) < K) :
    (w.length : ℝ) < K := by
  classical
  have hperiod := period_le_of_last_low_trough w ha hd hi hne s ht htpos hprefix hgrowth
  refine hperiod.trans_lt (lt_of_le_of_lt ?_ hbudget)
  rw [← Uniform169.sum_profile, Nat.add_sub_of_le htcard]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact le_rfl
  · by_cases hj : j < t
    · norm_num [Uniform169.profile, hj, Uniform169.H]
    · have hpow := one_le_pow₀ (n := j - t) (by norm_num [Uniform169.mu] : 1 ≤ Uniform169.mu)
      simp only [Uniform169.profile, hj, ite_false]
      norm_num [Uniform169.H]
      linarith

#print axioms least_has_troughIndices
#print axioms period_le_of_last_low_trough
#print axioms period_lt_of_last_low_trough

end CollatzConjecture.ActualLastLowTrough
