import Collatz.Ledger.ExitLowLanding

/-! # Exact dependence of two nested first odd landings -/

namespace CollatzConjecture

open Finset Function
open scoped Classical

/-- Restarting before (or at) the first eligible visit preserves its label. -/
theorem firstOddLanding_iterate_eq_of_no_earlier {R n t : ℕ}
    (hbefore : ∀ j < t, ¬ (collatzStep^[j] n ≤ R ∧ Odd (collatzStep^[j] n))) :
    firstOddLanding R (collatzStep^[t] n) = firstOddLanding R n := by
  classical
  let P (j : ℕ) := collatzStep^[j] n ≤ R ∧ Odd (collatzStep^[j] n)
  let Q (j : ℕ) := collatzStep^[j] (collatzStep^[t] n) ≤ R ∧
    Odd (collatzStep^[j] (collatzStep^[t] n))
  have hshift (j : ℕ) : Q j ↔ P (j+t) := by simp only [P,Q,iterate_add_apply]
  by_cases hP : ∃ j, P j
  · have ht : t ≤ Nat.find hP := by
      by_contra! h
      exact hbefore _ h (Nat.find_spec hP)
    have hQ : ∃ j, Q j := by
      refine ⟨Nat.find hP-t,(hshift _).2 ?_⟩
      simpa only [Nat.sub_add_cancel ht] using Nat.find_spec hP
    have hf : Nat.find hQ + t = Nat.find hP := by
      apply le_antisymm
      · have hb := Nat.find_min' hQ (show Q (Nat.find hP-t) from
          (hshift _).2 (by simpa only [Nat.sub_add_cancel ht] using Nat.find_spec hP))
        omega
      · exact Nat.find_min' hP ((hshift _).1 (Nat.find_spec hQ))
    change (if h : ∃ j, Q j then some (collatzStep^[Nat.find h] (collatzStep^[t] n)) else none) =
      (if h : ∃ j, P j then some (collatzStep^[Nat.find h] n) else none)
    rw [dite_eq_left hQ,dite_eq_left hP,← iterate_add_apply,hf]
  · have hQ : ¬ ∃ j, Q j := fun ⟨j,hj⟩ => hP ⟨j+t,(hshift _).1 hj⟩
    change (if h : ∃ j, Q j then some (collatzStep^[Nat.find h] (collatzStep^[t] n)) else none) =
      (if h : ∃ j, P j then some (collatzStep^[Nat.find h] n) else none)
    rw [dite_eq_right hQ,dite_eq_right hP]

/-- The lower first odd landing is the deterministic continuation of the
higher landing, including its failure value. -/
theorem firstOddLanding_bind_firstOddLanding {S R n : ℕ} (hle : S ≤ R) :
    (firstOddLanding R n).bind (firstOddLanding S) = firstOddLanding S n := by
  classical
  by_cases hR : ∃ j, collatzStep^[j] n ≤ R ∧ Odd (collatzStep^[j] n)
  · rw [firstOddLanding,dite_eq_left hR]
    exact firstOddLanding_iterate_eq_of_no_earlier (fun j hj hjS =>
      (not_le_of_gt hj) (Nat.find_min' hR ⟨hjS.1.trans hle,hjS.2⟩))
  · have hS : ¬ ∃ j, collatzStep^[j] n ≤ S ∧ Odd (collatzStep^[j] n) :=
      fun ⟨j,hj,ho⟩ => hR ⟨j,hj.trans hle,ho⟩
    simp [firstOddLanding,hR,hS]

/-- The output mass of a deterministic finite observation. -/
noncomputable def landingPushMass {ι κ : Type*} (I : Finset ι) (w : ι → ℝ)
    (f : ι → κ) (b : κ) : ℝ := ∑ i ∈ I, if f i = b then w i else 0

/-- For an exact label and its deterministic continuation the distance
from the product law is one minus the squared mass of the continuations.
The sum-of-absolute-masses convention gives twice this distance. -/
theorem sum_abs_deterministicLanding_joint_sub_product {ι κ : Type*}
    (I : Finset ι) (B : Finset κ) (w : ι → ℝ) (f : ι → κ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (htotal : ∑ i ∈ I, w i = 1)
    (hf : ∀ i ∈ I, f i ∈ B) :
    (∑ i ∈ I, ∑ b ∈ B, |(if f i = b then w i else 0) -
        w i * landingPushMass I w f b|) =
      2*(1-∑ b ∈ B, (landingPushMass I w f b)^2) := by
  classical
  let p := landingPushMass I w f
  have hnonneg (b : κ) : 0 ≤ p b := by
    apply sum_nonneg
    intro i hi
    split_ifs <;> simp [hw i hi]
  have htotalP : ∑ b ∈ B, p b = 1 := by
    unfold p landingPushMass
    rw [sum_comm, ← htotal]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_eq_single_of_mem (f i) (hf i hi)]
    · simp
    · intro b _ hn
      exact ite_eq_right (Ne.symm hn)
  have hrow (i : ι) (hi : i ∈ I) :
      ∑ b ∈ B, |(if f i = b then w i else 0) - w i * p b| = 2*(w i-w i*p (f i)) := by
    have hpb : p (f i) ≤ 1 := htotalP ▸ single_le_sum (fun b _ => hnonneg b) (hf i hi)
    rw [← sum_erase_add _ _ (hf i hi)]
    have hother : (∑ b ∈ B.erase (f i), |(if f i = b then w i else 0) - w i * p b|) =
        ∑ b ∈ B.erase (f i), w i * p b := by
      refine sum_congr rfl fun b hb => ?_
      rw [ite_eq_right (Ne.symm (ne_of_mem_erase hb)), zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (hw i hi) (hnonneg b))]
    have hmass : ∑ b ∈ B.erase (f i), p b = 1-p (f i) := by
      linarith only [sum_erase_add B p (hf i hi), htotalP]
    rw [hother, ite_eq_left rfl, abs_of_nonneg, ← mul_sum, hmass]
    · ring
    · exact sub_nonneg.mpr (mul_le_of_le_one_right (hw i hi) hpb)
  have hsq : ∑ i ∈ I, w i*p (f i) = ∑ b ∈ B, (p b)^2 := by
    calc
      _ = ∑ i ∈ I, ∑ b ∈ B, (if f i = b then w i else 0) * p b := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_eq_single_of_mem (f i) (hf i hi)]
        · simp
        · intro b _ hb
          rw [ite_eq_right (Ne.symm hb),zero_mul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← sum_mul]
        exact (pow_two (p b)).symm
  change (∑ i ∈ I, ∑ b ∈ B, |(if f i = b then w i else 0)-w i*p b|) =
    2*(1-∑ b ∈ B, (p b)^2)
  calc
    _ = ∑ i ∈ I, 2*(w i-w i*p (f i)) := sum_congr rfl hrow
    _ = _ := by rw [← mul_sum,sum_sub_distrib,htotal,hsq]

#print axioms firstOddLanding_iterate_eq_of_no_earlier
#print axioms firstOddLanding_bind_firstOddLanding
#print axioms sum_abs_deterministicLanding_joint_sub_product

end CollatzConjecture
