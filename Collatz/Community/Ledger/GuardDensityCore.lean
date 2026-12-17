import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace GuardDensityCore

/-- The first two exclusion clauses in `Live314` (the Guard predicate). -/
def FirstTwo (h : ℕ) : Prop :=
  ¬ (2 ^ 6 ∣ 46 + 162 * h ∨ 2 ^ 7 ∣ 56 + 216 * h)

instance (h : ℕ) : Decidable (FirstTwo h) := by
  unfold FirstTwo; infer_instance

theorem residue_ne_of_firstTwo {h : ℕ} (hh : FirstTwo h) :
    h % 32 ≠ 11 ∧ h % 32 ≠ 25 ∧ h % 32 ≠ 27 := by
  unfold FirstTwo at hh
  push Not at hh
  constructor
  · intro hr
    apply hh.2
    have hq := Nat.div_add_mod h 32
    refine ⟨54 * (h / 32) + 19, ?_⟩
    omega
  constructor
  · intro hr
    apply hh.1
    have hq := Nat.div_add_mod h 32
    refine ⟨81 * (h / 32) + 64, ?_⟩
    omega
  · intro hr
    apply hh.2
    have hq := Nat.div_add_mod h 32
    refine ⟨54 * (h / 32) + 46, ?_⟩
    omega

/-- In each complete block of 32 consecutive `h`, at most 29 satisfy the
first two Guard clauses: residues 11, 25, 27 mod 32 are excluded. -/
theorem card_firstTwo_blocks (k : ℕ) :
    ((Finset.range (32 * k)).filter FirstTwo).card ≤ 29 * k := by
  classical
  let allowed : Finset ℕ :=
    (Finset.range 32).filter (fun r => r ≠ 11 ∧ r ≠ 25 ∧ r ≠ 27)
  have hallowed : allowed.card = 29 := by decide
  have hle := Finset.card_le_card_of_injOn
    (s := (Finset.range (32 * k)).filter FirstTwo)
    (t := Finset.range k ×ˢ allowed)
    (f := fun h => (h / 32, h % 32))
    (by
      intro h hh
      obtain ⟨hhlt, hhfirst⟩ := Finset.mem_filter.mp hh
      rw [Finset.mem_range] at hhlt
      apply Finset.mem_product.mpr
      constructor
      · simp only [Finset.mem_range]
        exact Nat.div_lt_of_lt_mul (by omega : h < 32 * k)
      · show h % 32 ∈ allowed
        simp only [allowed, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt h (by omega), residue_ne_of_firstTwo hhfirst⟩)
    (by
      intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have ha := Nat.div_add_mod a 32
      have hb := Nat.div_add_mod b 32
      omega)
  rw [Finset.card_product, Finset.card_range, hallowed] at hle
  omega

/-- Finite density form with an explicit boundary error:
`32 * #{h < N : FirstTwo h} ≤ 29 * N + 928`, i.e. density at most
29/32 = 90.625% up to the stated finite error. -/
theorem card_firstTwo_finite (N : ℕ) :
    32 * ((Finset.range N).filter FirstTwo).card ≤ 29 * N + 928 := by
  classical
  have hsub : (Finset.range N).filter FirstTwo ⊆
      (Finset.range (32 * (N / 32 + 1))).filter FirstTwo := by
    apply Finset.filter_subset_filter
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    have h := Nat.div_add_mod N 32
    have hm := Nat.mod_lt N (show 0 < 32 by omega)
    omega
  have hcard := Finset.card_le_card hsub
  have hblock := card_firstTwo_blocks (N / 32 + 1)
  have hdiv : 32 * (N / 32) ≤ N := Nat.mul_div_le N 32
  omega

end GuardDensityCore
