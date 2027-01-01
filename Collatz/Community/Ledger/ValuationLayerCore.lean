import Mathlib

/- Small-price mass valuation layers: abstract core.
Staged slice of lean-6a29cc2e5151. The signed-port congruence
for R at arbitrary gain, the 214 explicit g=0 tables, and the
identification of genuine ports/receivers with the layers below
are NOT established here. This file proves the disjoint
valuation-layer mechanism for v3(3199029553 + s): layers
k = 0..18 (3^k divides, 3^(k+1) does not) are pairwise
disjoint, so their counts add; and the containment case
v3 >= 19 is exactly one residue class modulo 3^19, with
explicit first positive representative. Exact arithmetic:
3^19 = 1162261467 and 3199029553 = 2 * 3^19 + 874506619, so
3^19 | 3199029553 + s iff s % 3^19 = 287754848.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.ValuationLayerCore

/-- Valuation layer k for the shifted constant. -/
def Layer (k s : ℕ) : Prop :=
  3 ^ k ∣ 3199029553 + s ∧ ¬ 3 ^ (k + 1) ∣ 3199029553 + s

/-- Layers are pairwise disjoint: a higher layer forces the
divisibility the lower layer excludes. -/
theorem layers_disjoint {k l s : ℕ} (hk : Layer k s)
    (hl : Layer l s) : k = l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hk.2 (dvd_trans (pow_dvd_pow 3 h) hl.1)
  · exact hl.2 (dvd_trans (pow_dvd_pow 3 h) hk.1)

/-- Disjoint layer counts add over any finite index set of
layers inside a finite window: no double counting. -/
theorem layer_count_add {ι : Type} [DecidableEq ι]
    (S : Finset ι) (A : ι → Finset ℕ)
    (hdisj : (S : Set ι).PairwiseDisjoint A) :
    (S.biUnion A).card = ∑ i ∈ S, (A i).card :=
  Finset.card_biUnion hdisj

/-- Exact constants. -/
theorem three_pow_19 : 3 ^ 19 = 1162261467 := by norm_num

theorem const_decomp :
    3199029553 = 2 * 3 ^ 19 + 874506619 := by norm_num

/-- Containment characterization: v3(3199029553 + s) >= 19,
i.e. 3^19 divides the sum, iff s lies in the single residue
class 287754848 modulo 3^19. -/
theorem containment_iff (s : ℕ) :
    3 ^ 19 ∣ 3199029553 + s ↔ s % 3 ^ 19 = 287754848 := by
  rw [three_pow_19]
  constructor
  · intro h
    have h0 : (3199029553 + s) % 1162261467 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp h
    omega
  · intro h
    rw [Nat.dvd_iff_mod_eq_zero]
    omega

/-- Dichotomy: every s is either in some layer k < 19 or in
the containment class. Stated usable form: if s is in no
layer below 19 then 3^19 divides the sum. -/
theorem containment_of_no_layer {s : ℕ}
    (h : ∀ k < 19, ¬ Layer k s) :
    3 ^ 19 ∣ 3199029553 + s := by
  by_contra hcon
  -- take the least k with 3^(k+1) not dividing; k = 0 works
  -- unless 3 | sum, and inductively some k < 19 must fail
  -- because 3^19 does not divide.
  have key : ∀ k : ℕ, k ≤ 19 → ¬ 3 ^ k ∣ 3199029553 + s →
      ∃ j < 19, Layer j s := by
    intro k
    induction k with
    | zero =>
      intro _ hk
      exact absurd (one_dvd _) hk
    | succ k ih =>
      intro hk19 hk
      by_cases hd : 3 ^ k ∣ 3199029553 + s
      · exact ⟨k, by omega, hd, hk⟩
      · exact ih (by omega) hd
  obtain ⟨j, hj, hlayer⟩ := key 19 le_rfl hcon
  exact h j hj hlayer

/-- First positive representative of the containment class:
287754848 itself, and every member is at least that large.
This is the explicit finite lower cutoff for the first
positive donor in the containment case. -/
theorem containment_lower_cutoff {s : ℕ}
    (h : 3 ^ 19 ∣ 3199029553 + s) : 287754848 ≤ s := by
  have hmod := (containment_iff s).mp h
  rw [three_pow_19] at hmod
  omega

theorem containment_first :
    3 ^ 19 ∣ 3199029553 + 287754848 := by
  rw [containment_iff]
  norm_num [three_pow_19]

/-- Members of one layer agree modulo 3^k: the layer is
contained in a single residue class at its own scale. -/
theorem layer_same_residue {k s t : ℕ} (hs : Layer k s)
    (ht : Layer k t) : s ≡ t [MOD 3 ^ k] := by
  have h1 : 3199029553 + s ≡ 0 [MOD 3 ^ k] :=
    (Nat.modEq_zero_iff_dvd).mpr hs.1
  have h2 : 3199029553 + t ≡ 0 [MOD 3 ^ k] :=
    (Nat.modEq_zero_iff_dvd).mpr ht.1
  have := h1.trans h2.symm
  exact Nat.ModEq.add_left_cancel' 3199029553 this

end CollatzConjecture.ValuationLayerCore
