import Mathlib
open scoped BigOperators

namespace CollatzConjecture.FixedCompositionMass

def mass (k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)

theorem mass_nonneg (k j : ℕ) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ mass k p j := by unfold mass; positivity

theorem mass_sum (k : ℕ) (p : ℝ) : ∑ j ∈ Finset.range (k + 1), mass k p j = 1 := by
  have h := add_pow p (1 - p) k
  have he : p + (1 - p) = 1 := by ring
  rw [he, one_pow] at h
  simpa [mass, mul_comm, mul_left_comm, mul_assoc] using h.symm


theorem mass_succ_relation (k j : ℕ) (p : ℝ) (hj : j < k) :
    mass k p (j + 1) * ((j + 1 : ℕ) : ℝ) * (1 - p) =
      mass k p j * ((k - j : ℕ) : ℝ) * p := by
  have hc : (k.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (k.choose j : ℝ) * ((k - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq k j
  have he : k - j = k - (j + 1) + 1 := by omega
  convert congrArg (fun z : ℝ => z * p ^ j * p *
    (1 - p) ^ (k - (j + 1)) * (1 - p)) hc using 1 <;>
    simp only [mass, he, pow_succ] <;> ring

theorem mass_le_succ (k m j : ℕ) (p : ℝ) (hp : 0 < p) (h1 : p < 1)
    (hmk : m ≤ k) (hmean : (k : ℝ) * p = m) (hj : j < m) :
    mass k p j ≤ mass k p (j + 1) := by
  have hjk : j < k := by omega
  have hrel := mass_succ_relation k j p hjk
  have hc : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((k - j : ℕ) : ℝ) * p := by
    rw [Nat.cast_sub (by omega : j ≤ k)]
    push_cast
    have hbound : (j : ℝ) + 1 ≤ m := by exact_mod_cast (show j + 1 ≤ m by omega)
    nlinarith
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * (1 - p) := by positivity
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ ≤ mass k p j * (((k - j : ℕ) : ℝ) * p) :=
      mul_le_mul_of_nonneg_left hc (mass_nonneg k j p hp.le h1.le)
    _ = _ := by nlinarith only [hrel]

theorem mass_succ_le (k m j : ℕ) (p : ℝ) (hp : 0 < p) (h1 : p < 1)
    (hmean : (k : ℝ) * p = m) (hmj : m ≤ j) (hjk : j < k) :
    mass k p (j + 1) ≤ mass k p j := by
  have hrel := mass_succ_relation k j p hjk
  have hc : ((k - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
    rw [Nat.cast_sub (by omega : j ≤ k)]
    push_cast
    have hbound : (m : ℝ) ≤ j := by exact_mod_cast hmj
    nlinarith
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * (1 - p) := by positivity
  apply (mul_le_mul_iff_left₀ hpos).mp
  calc
    _ = mass k p j * (((k - j : ℕ) : ℝ) * p) := by nlinarith only [hrel]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (mass_nonneg k j p hp.le h1.le)

theorem mode_max (k m j : ℕ) (p : ℝ) (hp : 0 < p) (h1 : p < 1)
    (hmk : m ≤ k) (hmean : (k : ℝ) * p = m) (hjk : j ≤ k) :
    mass k p j ≤ mass k p m := by
  by_cases hjm : j ≤ m
  · have hup : ∀ d : ℕ, d ≤ m → mass k p (m - d) ≤ mass k p m := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro hd
        have ht := mass_le_succ k m (m - (d + 1)) p hp h1 hmk hmean (by omega)
        rw [show m - (d + 1) + 1 = m - d by omega] at ht
        exact ht.trans (ih (by omega))
    simpa only [Nat.sub_sub_self hjm] using hup (m - j) (by omega)
  · have hdown : ∀ d : ℕ, m + d ≤ k → mass k p (m + d) ≤ mass k p m := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro hd
        have ht := mass_succ_le k m (m + d) p hp h1 hmean (by omega) (by omega)
        rw [show m + (d + 1) = m + d + 1 by omega]
        exact ht.trans (ih (by omega))
    have he : m + (j - m) = j := by omega
    simpa only [he] using hdown (j - m) (by omega)

theorem mode_mass_lower (k m : ℕ) (p : ℝ) (hp : 0 < p) (h1 : p < 1)
    (hmk : m ≤ k) (hmean : (k : ℝ) * p = m) :
    1 ≤ (k + 1 : ℕ) * mass k p m := by
  have h := Finset.sum_le_sum (s := Finset.range (k + 1))
    (fun j hj => mode_max k m j p hp h1 hmk hmean
      (by have := Finset.mem_range.mp hj; omega))
  simpa only [mass_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

#print axioms mass_succ_relation
#print axioms mode_max
#print axioms mode_mass_lower


end CollatzConjecture.FixedCompositionMass
