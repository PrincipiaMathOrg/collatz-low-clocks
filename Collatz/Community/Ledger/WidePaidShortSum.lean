import Mathlib
import Collatz.Community.Ledger.WidePaidShortClasses
import Collatz.Community.Ledger.WidePaidWordMass

/-! Count the actual indices allowed by the phase and growth of a short prefix. -/
namespace CollatzConjecture.WidePaidShortSum
open Finset Function WidePaidEnumeration WidePaidShortClasses WidePaidWordMass

noncomputable def indices (m c u z s e r : ℕ) : Finset ℕ := by
  classical
  let b := shortcutOddCount e r
  exact (range (count m)).filter fun t => 10000*z*2^e ≤ 3^b ∧
    z+2^s*(c*(u+2^(1000*m+110)*t)) ≡ shortcutStep^[e] r [MOD 3^b]

theorem indices_bound {m c u z s e r : ℕ} (hm : 4 ≤ m) (coef : c=1 ∨ c=3) (short : e ≤ 100*m) :
    ((indices m c u z s e r).card:ℝ) ≤ (count m:ℝ)*6*
      (if (10000*(z:ℝ))*2^e ≤ (3:ℝ)^shortcutOddCount e r
        then ((3:ℝ)^shortcutOddCount e r)⁻¹ else 0) := by
  classical
  let b := shortcutOddCount e r
  have power : 3^b ≤ 2^(2*e) := by
    rw [pow_mul]; exact (Nat.pow_le_pow_right (by decide : 0 < 3) (shortcutOddCount_le e r)).trans (Nat.pow_le_pow_left (by decide) e)
  have size := power.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*e ≤ 200*m by omega)).trans (count_lower hm))
  split_ifs with h
  · have bound := multiplicity (b := b) (s := s) (A := 1000*m+110) (z := z) (u := u) (r := shortcutStep^[e] r) (indices m c u z s e r) coef size (fun t ht => mem_range.mp (mem_filter.mp ht).1) (fun t ht => (mem_filter.mp ht).2.2)
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm 6] using bound : (indices m c u z s e r).card * 3^b ≤ count m*6)
  · have empty : indices m c u z s e r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h (by exact_mod_cast (mem_filter.mp ht).2.1)
    simp [empty]

noncomputable def centerIndices (m c u : ℕ) (length : ℕ → ℕ) (Z : Finset ℕ) : Finset ℕ :=
  Z.biUnion fun z => (range (100*m+1)).biUnion fun e =>
    (range (2^e)).biUnion (indices m c u z (length z) e)

private theorem union_sum (K : Finset ℕ) (V : ℕ → Finset ℕ) :
    ((K.biUnion V).card : ℝ) ≤ ∑ i ∈ K, ((V i).card:ℝ) := by
  exact_mod_cast (card_biUnion_le (s := K) (t := V))

theorem center_bound {m c u : ℕ} (hm : 4 ≤ m) (coef : c=1 ∨ c=3)
    (length : ℕ → ℕ) (Z : Finset ℕ) :
    ((centerIndices m c u length Z).card:ℝ) ≤ (count m:ℝ) *
      ∑ z ∈ Z, ∑ e ∈ range (100*m+1), 6*WideShortClockCount.eligibleSum e (10000*(z:ℝ)) := by
  classical
  let V (z e : ℕ) := indices m c u z (length z) e
  have prefix_bound (z e : ℕ) (he : e ≤ 100*m) : (((range (2^e)).biUnion (V z e)).card:ℝ) ≤ (count m:ℝ)*6*WideShortClockCount.eligibleSum e (10000*(z:ℝ)) := by
    apply (union_sum _ _).trans
    rw [←residue_sum, Finset.mul_sum]
    exact sum_le_sum (fun r _ => indices_bound hm coef he)
  have lengths (z : ℕ) : (((range (100*m+1)).biUnion (fun e => (range (2^e)).biUnion (V z e))).card:ℝ) ≤ (count m:ℝ)*(∑ e ∈ range (100*m+1), 6*WideShortClockCount.eligibleSum e (10000*(z:ℝ))) := by
    apply (union_sum _ _).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro e he
    rw [←mul_assoc]
    exact prefix_bound z e (by have := mem_range.mp he; omega)
  unfold centerIndices
  apply (union_sum _ _).trans
  rw [Finset.mul_sum]
  exact sum_le_sum (fun z _ => lengths z)

/-- The two predecessor centers together cover less than one percent of the full progression. -/
theorem two_center_bound {m u : ℕ} (hm : 4 ≤ m) (l₁ l₂ : ℕ → ℕ) (Z : Finset ℕ)
    (hZ : ∀ z ∈ Z, 1 ≤ z) :
    100*(centerIndices m 1 u l₁ Z ∪ centerIndices m 3 u l₂ Z).card < count m := by
  have b₁ := center_bound (u := u) hm (Or.inl rfl : (1:ℕ)=1 ∨ 1=3) l₁ Z
  have b₂ := center_bound (u := u) hm (Or.inr rfl : (3:ℕ)=1 ∨ 3=3) l₂ Z
  have sum := WideShortClockCount.short_clock_total_lt Z Z hZ hZ (100*m+1)
  have positive : 0 < count m := (by positivity : 0 < 2^(200*m)).trans_le (count_lower hm)
  have nr : (0:ℝ) < count m := by exact_mod_cast positive
  have bound := (add_le_add b₁ b₂).trans_lt (by rw [←mul_add]; exact mul_lt_mul_of_pos_left sum nr)
  have packed := card_union_le (centerIndices m 1 u l₁ Z) (centerIndices m 3 u l₂ Z)
  have real_card : (((centerIndices m 1 u l₁ Z ∪ centerIndices m 3 u l₂ Z).card:ℕ):ℝ) ≤ (centerIndices m 1 u l₁ Z).card + ((centerIndices m 3 u l₂ Z).card:ℝ) := by exact_mod_cast packed
  exact_mod_cast (by linarith only [real_card.trans_lt bound] : (100:ℝ)*(centerIndices m 1 u l₁ Z ∪ centerIndices m 3 u l₂ Z).card < count m)

#print axioms indices_bound
#print axioms center_bound
#print axioms two_center_bound

end CollatzConjecture.WidePaidShortSum
