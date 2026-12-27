import Collatz.Community.Ledger.Receipt46324

/-!
# Affine density cap `814 / 177147` for the depth-12 donor

Part `lean-018fd2d6e79f`, from note `n-4876e222ec`.

The Foot residue set `F` modulo `177147` (classes `506, 669, 183`
mod `729`; `1600` mod `2187`; `154743` mod `177147`; `56647`
mod `59049`) has exactly `814 = 3*243 + 81 + 1 + 3` elements, the
classes being pairwise disjoint.  For any `a` and `m ≥ 1`, the
residues mod `lcm(m, 177147)` with `r ≡ a (mod m)` and `r mod 177147
∈ F` number at most `814` (injection `r ↦ r mod 177147`, by CRT
uniqueness), so their absolute density is at most `814 / 177147`.
Finite unions of affine subfamilies are subsets of the full Foot
lift, whose count over a period `L` divisible by `177147` is exactly
`814 * (L / 177147)`, same density cap.  Affine widening gains
nothing.
-/

namespace CollatzConjecture.AffineDensityCap814

open Finset

def period : ℕ := 177147

def classSet (r m : ℕ) : Finset ℕ :=
  (range period).filter (fun t => t % m = r % m)

def A0 : Finset ℕ := classSet 506 729
def A1 : Finset ℕ := classSet 669 729
def A2 : Finset ℕ := classSet 183 729
def A3 : Finset ℕ := classSet 1600 2187
def A4 : Finset ℕ := classSet 154743 177147
def A5 : Finset ℕ := classSet 56647 59049

def footSet : Finset ℕ := A0 ∪ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5

theorem card_A0 : A0.card = 243 := by
  unfold A0 classSet period
  rw [Receipt46324.card_residue_class (by decide) (by decide) (by decide)]

theorem card_A1 : A1.card = 243 := by
  unfold A1 classSet period
  rw [Receipt46324.card_residue_class (by decide) (by decide) (by decide)]

theorem card_A2 : A2.card = 243 := by
  unfold A2 classSet period
  rw [Receipt46324.card_residue_class (by decide) (by decide) (by decide)]

theorem card_A3 : A3.card = 81 := by
  unfold A3 classSet period
  rw [Receipt46324.card_residue_class (by decide) (by decide) (by decide)]

theorem card_A4 : A4.card = 1 := by
  unfold A4 classSet period
  rw [Receipt46324.card_residue_class (by decide) (by decide) (by decide)]

theorem card_A5 : A5.card = 3 := by
  unfold A5 classSet period
  rw [Receipt46324.card_residue_class (by decide) (by decide) (by decide)]

theorem disjoint_A0_A1 : Disjoint A0 A1 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A1, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A2 : Disjoint A0 A2 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A2, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A3 : Disjoint A0 A3 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A3, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A4 : Disjoint A0 A4 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A4, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A0_A5 : Disjoint A0 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A0, A5, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A2 : Disjoint A1 A2 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A2, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A3 : Disjoint A1 A3 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A3, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A4 : Disjoint A1 A4 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A4, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A1_A5 : Disjoint A1 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A1, A5, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A2_A3 : Disjoint A2 A3 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A2, A3, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A2_A4 : Disjoint A2 A4 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A2, A4, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A2_A5 : Disjoint A2 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A2, A5, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A3_A4 : Disjoint A3 A4 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A3, A4, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A3_A5 : Disjoint A3 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A3, A5, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem disjoint_A4_A5 : Disjoint A4 A5 := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [A4, A5, classSet, mem_filter, mem_range] at ht1 ht2
  omega

theorem footSet_card : footSet.card = 814 := by
  unfold footSet
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨disjoint_A0_A5, disjoint_A1_A5⟩, disjoint_A2_A5⟩, disjoint_A3_A5⟩, disjoint_A4_A5⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨disjoint_A0_A4, disjoint_A1_A4⟩, disjoint_A2_A4⟩, disjoint_A3_A4⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨disjoint_A0_A3, disjoint_A1_A3⟩, disjoint_A2_A3⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disjoint_A0_A2, disjoint_A1_A2⟩)]
  rw [Finset.card_union_of_disjoint (disjoint_A0_A1)]
  rw [card_A0, card_A1, card_A2, card_A3, card_A4, card_A5]

/-- CRT injection cap: at most `814` residues mod `lcm(m, 177147)`
lie in one affine class mod `m` and in the Foot set mod `177147`. -/
theorem affine_count_le (a m : ℕ) (hm : 1 ≤ m) :
    ((range (Nat.lcm m period)).filter
      (fun r => r % m = a % m ∧ r % period ∈ footSet)).card ≤ 814 := by
  rw [← footSet_card]
  apply Finset.card_le_card_of_injOn (fun r => r % period)
  · intro r hr
    exact (Finset.mem_filter.mp hr).2.2
  · intro r1 hr1 r2 hr2 heq
    replace hr1 := Finset.mem_filter.mp hr1
    replace hr2 := Finset.mem_filter.mp hr2
    replace hr1 : r1 < Nat.lcm m period ∧
        (r1 % m = a % m ∧ r1 % period ∈ footSet) :=
      ⟨Finset.mem_range.mp hr1.1, hr1.2⟩
    replace hr2 : r2 < Nat.lcm m period ∧
        (r2 % m = a % m ∧ r2 % period ∈ footSet) :=
      ⟨Finset.mem_range.mp hr2.1, hr2.2⟩
    have hm_eq : r1 ≡ r2 [MOD m] := by
      rw [Nat.ModEq, hr1.2.1, hr2.2.1]
    have hp_eq : r1 ≡ r2 [MOD period] := heq
    rcases le_total r1 r2 with hle | hle
    · have hm_dvd : m ∣ r2 - r1 := by
        have h := hm_eq.dvd
        rw [← Int.natCast_sub hle] at h
        exact Int.natCast_dvd_natCast.mp h
      have hp_dvd : period ∣ r2 - r1 := by
        have h := hp_eq.dvd
        rw [← Int.natCast_sub hle] at h
        exact Int.natCast_dvd_natCast.mp h
      have hdvd : Nat.lcm m period ∣ r2 - r1 :=
        Nat.lcm_dvd hm_dvd hp_dvd
      have hzero : r2 - r1 = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hm_dvd : m ∣ r1 - r2 := by
        have h := hm_eq.symm.dvd
        rw [← Int.natCast_sub hle] at h
        exact Int.natCast_dvd_natCast.mp h
      have hp_dvd : period ∣ r1 - r2 := by
        have h := hp_eq.symm.dvd
        rw [← Int.natCast_sub hle] at h
        exact Int.natCast_dvd_natCast.mp h
      have hdvd : Nat.lcm m period ∣ r1 - r2 :=
        Nat.lcm_dvd hm_dvd hp_dvd
      have hzero : r1 - r2 = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega

/-- Absolute density cap `814 / 177147`. -/
theorem affine_density_le (a m : ℕ) (hm : 1 ≤ m) :
    (((range (Nat.lcm m period)).filter
      (fun r => r % m = a % m ∧ r % period ∈ footSet)).card : ℚ) /
      (Nat.lcm m period : ℚ) ≤ 814 / 177147 := by
  have hcount := affine_count_le a m hm
  have hlcm_pos : 0 < Nat.lcm m period :=
    Nat.lcm_pos (by omega) (by unfold period; norm_num)
  have hlcm_ge : period ≤ Nat.lcm m period :=
    Nat.le_lcm_right period (by omega)
  have hcount_q : (((range (Nat.lcm m period)).filter
        (fun r => r % m = a % m ∧ r % period ∈ footSet)).card : ℚ) ≤ 814 := by
    exact_mod_cast hcount
  have hlcm_ge_q : (177147 : ℚ) ≤ (Nat.lcm m period : ℚ) := by
    have : 177147 ≤ Nat.lcm m period := hlcm_ge
    exact_mod_cast this
  have hlcm_pos_q : (0 : ℚ) < (Nat.lcm m period : ℚ) := by
    exact_mod_cast hlcm_pos
  gcongr

set_option maxRecDepth 40000

/-- Full Foot lift count over any period divisible by `177147`:
exactly `814 * (L / 177147)`.  Finite unions of affine subfamilies,
being subsets of this lift, inherit the density cap. -/
theorem foot_lift_card {L : ℕ} (hL : period ∣ L) :
    ((range L).filter (fun r => r % period ∈ footSet)).card =
      814 * (L / period) := by
  have hperiod_pos : 0 < period := by unfold period; norm_num
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (range L).filter (fun r => r % period ∈ footSet))
    (t := footSet) (f := fun r => r % period) (by
      intro r hr
      exact (Finset.mem_filter.mp hr).2)
  rw [hsum]
  have hfiber : ∀ s ∈ footSet,
      (((range L).filter (fun r => r % period ∈ footSet)).filter
        (fun r => r % period = s)).card = L / period := by
    intro s hs
    have hs_lt : s < period := by
      have hsub : footSet ⊆ range period := by
        unfold footSet A0 A1 A2 A3 A4 A5 classSet
        apply Finset.union_subset
        apply Finset.union_subset
        apply Finset.union_subset
        apply Finset.union_subset
        apply Finset.union_subset
        all_goals exact Finset.filter_subset _ _
      exact Finset.mem_range.mp (hsub hs)
    have heq : ((range L).filter (fun r => r % period ∈ footSet)).filter
          (fun r => r % period = s) =
        (range L).filter (fun r => r % period = s) := by
      ext r
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hs⟩, h2⟩
    rw [heq]
    exact Receipt46324.card_residue_class hperiod_pos hs_lt
      (Nat.mul_div_cancel' hL)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, footSet_card,
    smul_eq_mul]

#print axioms footSet_card
#print axioms affine_count_le
#print axioms affine_density_le
#print axioms foot_lift_card

end CollatzConjecture.AffineDensityCap814
