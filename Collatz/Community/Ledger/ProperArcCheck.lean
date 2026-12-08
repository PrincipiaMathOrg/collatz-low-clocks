import Collatz.Community.Ledger.PrimePowerArcWitness

namespace CollatzConjecture.ProperArcCheck

/-- Search all forward pairs of proper prefix indices. -/
def arcCheck (w : List ℕ) (m : ℕ) : Bool :=
  (List.range w.length).any fun i =>
    (List.range w.length).any fun j =>
      decide (i < j ∧
        ¬ (m ∣ wordNumerator ((w.drop i).take (j - i)) ↔
          m ∣ wordNumerator (w.drop j ++ w.take i)))

theorem arcCheck_eq_true_iff_indices (w : List ℕ) (m : ℕ) :
    arcCheck w m = true ↔
      ∃ i, i < w.length ∧ ∃ j, j < w.length ∧ i < j ∧
        ¬ (m ∣ wordNumerator ((w.drop i).take (j - i)) ↔
          m ∣ wordNumerator (w.drop j ++ w.take i)) := by
  simp [arcCheck, List.any_eq_true]

/-- At the two split lengths, indexed arcs are exactly the chosen arcs. -/
theorem arcs_at_split (a u v : List ℕ) :
    (((a ++ u ++ v).drop a.length).take
      (a.length + u.length - a.length)) = u ∧
    (a ++ u ++ v).drop (a.length + u.length) ++
      (a ++ u ++ v).take a.length = v ++ a := by
  constructor
  · simp [List.append_assoc]
  · have hd : (a ++ u ++ v).drop (a.length + u.length) = v := by
      rw [← List.length_append]
      simp
    rw [hd]
    simp [List.append_assoc]

theorem arcCheck_sound {w : List ℕ} {m : ℕ} (h : arcCheck w m = true) :
    ∃ a u v : List ℕ, w = a ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ a)) := by
  obtain ⟨i, hi, j, hj, hij, hmis⟩ :=
    (arcCheck_eq_true_iff_indices w m).mp h
  obtain ⟨a, u, v, hw, ha, hau, hu, hv⟩ :=
    PrefixGraphExtraction.split_at_pair w hij hj
  have haLen : a.length = i := by
    rw [← ha, List.length_take, Nat.min_eq_left (by omega)]
  have hauLen : a.length + u.length = j := by
    have ht := congrArg List.length hau
    simp only [List.length_take, List.length_append,
      Nat.min_eq_left (Nat.le_of_lt hj)] at ht
    exact ht.symm
  have hmid : (w.drop i).take (j - i) = u := by
    rw [hw, ← haLen, ← hauLen]
    exact (arcs_at_split a u v).1
  have hcomp : w.drop j ++ w.take i = v ++ a := by
    rw [hw, ← haLen, ← hauLen]
    exact (arcs_at_split a u v).2
  exact ⟨a, u, v, hw, hu, hv, by simpa only [hmid, hcomp] using hmis⟩

theorem arcCheck_complete {w : List ℕ} {m : ℕ}
    (h : ∃ a u v : List ℕ, w = a ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
      ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ a))) :
    arcCheck w m = true := by
  obtain ⟨a, u, v, hw, hu, hv, hmis⟩ := h
  have hupos : 0 < u.length := by cases u <;> simp_all
  have hvpos : 0 < v.length := by cases v <;> simp_all
  apply (arcCheck_eq_true_iff_indices w m).mpr
  refine ⟨a.length, ?_, a.length + u.length, ?_, ?_, ?_⟩
  · simp only [hw, List.length_append]
    omega
  · simp only [hw, List.length_append]
    omega
  · omega
  · rw [hw]
    simpa only [(arcs_at_split a u v).1, (arcs_at_split a u v).2] using hmis

/-- Exact specification for every word and every natural modulus. -/
theorem arcCheck_spec (w : List ℕ) (m : ℕ) :
    arcCheck w m = true ↔
      ∃ a u v : List ℕ, w = a ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
        ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ a)) :=
  ⟨arcCheck_sound, arcCheck_complete⟩

theorem arcCheck_false_iff (w : List ℕ) (m : ℕ) :
    arcCheck w m = false ↔
      ¬ ∃ a u v : List ℕ, w = a ++ u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
        ¬ (m ∣ wordNumerator u ↔ m ∣ wordNumerator (v ++ a)) := by
  rw [← arcCheck_spec]
  cases arcCheck w m <;> simp

theorem arcCheck_of_threshold (w : List ℕ) (m : ℕ)
    (hmpos : 0 < m) (hd : 0 < cycleDenominator w)
    (hm : m ∣ cycleDenominatorNat w) (hnot : ¬ m ∣ wordNumerator w)
    (hlarge : m - Nat.gcd m (wordNumerator w) < w.length) :
    arcCheck w m = true :=
  arcCheck_complete (ProperArcThreshold.exists_proper_arc_mismatch
    w m hmpos hd hm hnot hlarge)

theorem arcCheck_of_prime_power (w : List ℕ) (p r : ℕ)
    (hd : 0 < cycleDenominator w) (hp : Nat.Prime p)
    (hpd : p ∣ (cycleRoot w).den) (hr : p ^ r ∣ wordNumerator w)
    (hnext : ¬ p ^ (r + 1) ∣ wordNumerator w)
    (hlarge : p ^ r * (p - 1) < w.length) :
    arcCheck w (p ^ (r + 1)) = true :=
  arcCheck_complete (PrimePowerArcWitness.exists_prime_power_arc_witness
    w p r hd hp hpd hr hnext hlarge)

theorem arcCheck_short (w : List ℕ) (m : ℕ) (h : w.length ≤ 1) :
    arcCheck w m = false := by
  cases hc : arcCheck w m with
  | false => rfl
  | true =>
    obtain ⟨i, hi, j, hj, hij, _⟩ :=
      (arcCheck_eq_true_iff_indices w m).mp hc
    omega

theorem arcCheck_one (w : List ℕ) : arcCheck w 1 = false := by
  simp [arcCheck]

theorem wordNumerator_pos_of_nonempty {w : List ℕ} (hw : w ≠ []) :
    0 < wordNumerator w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
    change 0 < 3 ^ w.length + 2 ^ a * wordNumerator w
    positivity

theorem arcCheck_zero (w : List ℕ) : arcCheck w 0 = false := by
  apply (arcCheck_false_iff w 0).mpr
  rintro ⟨a, u, v, _, hu, hv, hmis⟩
  have hupos := wordNumerator_pos_of_nonempty hu
  have hva : v ++ a ≠ [] := by cases v <;> simp_all
  have hvapos := wordNumerator_pos_of_nonempty hva
  simp [Nat.ne_of_gt hupos, Nat.ne_of_gt hvapos] at hmis

theorem six_letter_check : arcCheck [1, 2, 1, 2, 2, 2] 5 = true := by
  decide

theorem valuation_one_check :
    arcCheck PrimePowerArcWitness.valuationOneExample 25 = true :=
  arcCheck_complete PrimePowerArcWitness.prime_twenty_five_example

theorem boundary_checks :
    arcCheck [] 0 = false ∧ arcCheck [1] 5 = false ∧
      arcCheck [0, 0] 0 = false ∧ arcCheck [1, 2, 1, 2, 2, 2] 1 = false := by
  decide

#print axioms arcCheck_eq_true_iff_indices
#print axioms arcs_at_split
#print axioms arcCheck_sound
#print axioms arcCheck_complete
#print axioms arcCheck_spec
#print axioms arcCheck_false_iff
#print axioms arcCheck_of_threshold
#print axioms arcCheck_of_prime_power
#print axioms arcCheck_short
#print axioms arcCheck_one
#print axioms wordNumerator_pos_of_nonempty
#print axioms arcCheck_zero
#print axioms six_letter_check
#print axioms valuation_one_check
#print axioms boundary_checks

end CollatzConjecture.ProperArcCheck
