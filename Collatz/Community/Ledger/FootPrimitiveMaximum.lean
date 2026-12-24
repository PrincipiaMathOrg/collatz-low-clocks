import Mathlib
import Collatz.Community.Ledger.Row314FootData

/-! Catalogue-only optimum on primitive donor rays. This proves admission by Foot,
without assuming or asserting any meeting of the donor and buyer arms. -/
namespace CollatzConjecture.FootPrimitiveMaximum
open Row314FootRank
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

theorem single (c : ℕ) (hc : c % 147456 = 51346) : Foot c := by
  refine ⟨b81_28, .of81_28, ⟨⟨198802,147456⟩,14,true⟩, ?_, ?_⟩
  · exact List.mem_of_getElem? (i := 0) rfl
  · exact hc

/-- All three ternary children of a second dyadic address are covered. -/
theorem triple (c : ℕ) (hc : c % 38654705664 = 36375869746) : Foot c := by
  have h : c % 115964116992 = 36375869746 ∨
      c % 115964116992 = 75030575410 ∨ c % 115964116992 = 113685281074 := by omega
  rcases h with h | h | h
  · exact ⟨b19683_6174, .of19683_6174, ⟨⟨152339986738,115964116992⟩,32,false⟩,
      List.mem_of_getElem? (i := 0) rfl, h⟩
  · exact ⟨b19683_12735, .of19683_12735, ⟨⟨190994692402,115964116992⟩,32,false⟩,
      List.mem_of_getElem? (i := 0) rfl, h⟩
  · exact ⟨b19683_19296, .of19683_19296, ⟨⟨229649398066,115964116992⟩,32,false⟩,
      List.mem_of_getElem? (i := 0) rfl, h⟩

theorem primitive (p : ℕ) (hp : 35 ≤ p) (a z : ℕ) (ha : a % 9 = 1)
    (addr : a % 16384 = 2194 ∨ a % 4294967296 = 2016131378) :
    Foot (a + 9 * 2^p * z) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add, ← mul_assoc, mul_assoc (9 * 2^35)]
  rcases addr with h | h
  · apply single
    omega
  · apply triple
    omega

open scoped Classical
noncomputable def hits (p a N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun z => Foot (a + 9 * 2^p * z))

theorem all_hits (p : ℕ) (hp : 35 ≤ p) (N : ℕ) :
    hits p 198802 N = Finset.range N := by
  ext z
  simp only [hits, Finset.mem_filter, and_iff_left_iff_imp]
  exact fun _ => primitive p hp 198802 z (by decide) (.inl (by decide))

/-- The optimum is attained at every positive prefix length, without a limit error. -/
theorem optimum (p : ℕ) (hp : 35 ≤ p) (N : ℕ) (hN : 0 < N) :
    IsGreatest {d : ℚ | ∃ a : ℕ, a < 2^35 ∧ a % 9 = 1 ∧
      d = ((hits p a N).card : ℚ) / N} 1 := by
  have pos : (0 : ℚ) < N := by exact_mod_cast hN
  constructor
  · refine ⟨198802, by decide, by decide, ?_⟩
    rw [all_hits p hp, Finset.card_range, div_self pos.ne']
  · rintro d ⟨a, _, _, rfl⟩
    have le : (hits p a N).card ≤ N := by
      simpa only [Finset.card_range] using
        Finset.card_le_card (show hits p a N ⊆ Finset.range N from Finset.filter_subset _ _)
    apply (div_le_iff₀ pos).mpr
    rw [one_mul]
    exact_mod_cast le

theorem beats : (814 : ℚ) / 177147 < 1 := by norm_num

#print axioms primitive
#print axioms optimum
end CollatzConjecture.FootPrimitiveMaximum
