import Mathlib

open scoped Classical

/-!
# Finite boundary-pair repertoire iff finite range

Abstract sequence lemma (thinking-n run57, paper note n-acce758ad6,
correction n-91a2b59995).  For `x : ℕ → α`, let `pairs x` be the set of
boundary pairs `{x n, x (n+1)}` with `x n ≠ x (n+1)`.  Then `pairs x` is
finite iff `Set.range x` is finite, and in fact
`(Set.range x).ncard ≤ (pairs x).ncard + 1`: each value other than `x 0`
is assigned the boundary pair at its first occurrence, and this assignment
is injective.

Abstract only: no census numbers and no Collatz dynamics are claimed.
-/

namespace BoundaryPairRepertoire

variable {α : Type*} (x : ℕ → α)

/-- The boundary-pair repertoire of a sequence. -/
def pairs : Set (Finset α) :=
  {p | ∃ n, x n ≠ x (n + 1) ∧ p = {x n, x (n + 1)}}

theorem mem_pairs {p : Finset α} :
    p ∈ pairs x ↔ ∃ n, x n ≠ x (n + 1) ∧ p = {x n, x (n + 1)} :=
  Iff.rfl

theorem pair_mem {n : ℕ} (h : x n ≠ x (n + 1)) :
    ({x n, x (n + 1)} : Finset α) ∈ pairs x :=
  ⟨n, h, rfl⟩

theorem card_of_mem_pairs {p : Finset α} (hp : p ∈ pairs x) : p.card = 2 := by
  obtain ⟨n, hn, rfl⟩ := hp
  exact Finset.card_pair hn

/-- Finite range implies finite repertoire: every boundary pair is a
subset of the (finite) range. -/
theorem finite_pairs_of_finite_range (h : (Set.range x).Finite) :
    (pairs x).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet h.toFinset.powerset)
  intro p hp
  obtain ⟨n, -, rfl⟩ := hp
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro a ha
  rw [Set.Finite.mem_toFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨n, rfl⟩
  · exact ⟨n + 1, rfl⟩

/-- Every value is either `x 0` or lies in the boundary pair at its
first occurrence. -/
theorem range_subset_insert_union :
    Set.range x ⊆ insert (x 0) (⋃ p ∈ pairs x, (p : Set α)) := by
  intro v hv
  obtain ⟨n, hn⟩ := hv
  have hex : ∃ m, x m = v := ⟨n, hn⟩
  set m := Nat.find hex with hm_def
  have hm : x m = v := Nat.find_spec hex
  by_cases h0 : m = 0
  · apply Set.mem_insert_iff.mpr
    left
    rw [← hm, h0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hne : x k ≠ x (k + 1) := by
      intro he
      have hkv : x k = v := by rw [he, show k + 1 = m by omega]; exact hm
      exact Nat.find_min hex (by omega) hkv
    apply Set.mem_insert_iff.mpr
    right
    apply Set.mem_biUnion (pair_mem x hne)
    rw [Finset.mem_coe]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    right
    rw [show k + 1 = m by omega]
    exact hm.symm

/-- Finite repertoire implies finite range, by the first-occurrence
covering above. -/
theorem finite_range_of_finite_pairs (h : (pairs x).Finite) :
    (Set.range x).Finite :=
  Set.Finite.subset
    ((h.biUnion fun p _ => p.finite_toSet).insert (x 0))
    (range_subset_insert_union x)

/-- The boundary-pair repertoire is finite iff the range is finite. -/
theorem finite_pairs_iff_finite_range :
    (pairs x).Finite ↔ (Set.range x).Finite :=
  ⟨finite_range_of_finite_pairs x, finite_pairs_of_finite_range x⟩

/-- Index of the first occurrence of `v` (junk value `0` if `v` never
occurs). -/
noncomputable def firstIndex (v : α) : ℕ :=
  if h : ∃ n, x n = v then Nat.find h else 0

theorem firstIndex_spec {v : α} (hv : v ∈ Set.range x) :
    x (firstIndex x v) = v := by
  obtain ⟨n, hn⟩ := hv
  have hex : ∃ m, x m = v := ⟨n, hn⟩
  rw [firstIndex, dif_pos hex]
  exact Nat.find_spec hex

theorem firstIndex_le {v : α} {n : ℕ} (hn : x n = v) :
    firstIndex x v ≤ n := by
  have hex : ∃ m, x m = v := ⟨n, hn⟩
  rw [firstIndex, dif_pos hex]
  exact Nat.find_min' hex hn

theorem firstIndex_pos {v : α} (hv : v ∈ Set.range x) (hv0 : v ≠ x 0) :
    0 < firstIndex x v := by
  rcases Nat.eq_zero_or_pos (firstIndex x v) with h | h
  · exfalso
    apply hv0
    have := firstIndex_spec x hv
    rw [h] at this
    exact this.symm
  · exact h

/-- The boundary pair at the first occurrence of `v`. -/
noncomputable def firstPair (v : α) : Finset α :=
  {x (firstIndex x v - 1), x (firstIndex x v)}

theorem firstPair_mem_pairs {v : α} (hv : v ∈ Set.range x) (hv0 : v ≠ x 0) :
    firstPair x v ∈ pairs x := by
  have hpos := firstIndex_pos x hv hv0
  have hne : x (firstIndex x v - 1) ≠ x (firstIndex x v - 1 + 1) := by
    rw [Nat.sub_add_cancel hpos]
    intro he
    have hlt : firstIndex x v - 1 < firstIndex x v := by omega
    have hkv : x (firstIndex x v - 1) = v :=
      he.trans (firstIndex_spec x hv)
    have hle : firstIndex x v ≤ firstIndex x v - 1 := firstIndex_le x hkv
    omega
  have h := pair_mem x hne
  rw [Nat.sub_add_cancel hpos] at h
  exact h

theorem mem_firstPair {v : α} (hv : v ∈ Set.range x) :
    v ∈ firstPair x v := by
  rw [firstPair]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  right
  exact (firstIndex_spec x hv).symm

/-- Any member of the first-occurrence pair of `v` other than `v` itself
occurs strictly before the first occurrence of `v`. -/
theorem eq_or_exists_lt_of_mem_firstPair {v w : α} (hv : v ∈ Set.range x)
    (hw : w ∈ firstPair x v) :
    w = v ∨ ∃ n < firstIndex x v, x n = w := by
  rw [firstPair] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | hw
  · by_cases hpos : 0 < firstIndex x v
    · right
      exact ⟨firstIndex x v - 1, by omega, rfl⟩
    · left
      have hfi : firstIndex x v = 0 := by omega
      have hspec := firstIndex_spec x hv
      rw [hfi] at hspec
      rw [hfi]
      simpa using hspec
  · left
    rw [hw]
    exact firstIndex_spec x hv

/-- The first-occurrence assignment is injective on the range minus
`x 0`: if `a ≠ b` shared a first-occurrence pair, each would occur
before the other's first occurrence. -/
theorem firstPair_injOn :
    Set.InjOn (firstPair x) (Set.range x \ {x 0}) := by
  intro a ha b hb hab
  by_contra hne
  have ha' : a ∈ Set.range x ∧ a ≠ x 0 := by
    simpa [Set.mem_diff] using ha
  have hb' : b ∈ Set.range x ∧ b ≠ x 0 := by
    simpa [Set.mem_diff] using hb
  have hbmem : b ∈ firstPair x a := by
    rw [hab]
    exact mem_firstPair x hb'.1
  have hamem : a ∈ firstPair x b := by
    rw [← hab]
    exact mem_firstPair x ha'.1
  rcases eq_or_exists_lt_of_mem_firstPair x ha'.1 hbmem with h | ⟨n, hn, hxn⟩
  · exact hne h.symm
  · rcases eq_or_exists_lt_of_mem_firstPair x hb'.1 hamem with h | ⟨m, hm, hxm⟩
    · exact hne h
    · have h1 : firstIndex x b ≤ n := firstIndex_le x hxn
      have h2 : firstIndex x a ≤ m := firstIndex_le x hxm
      omega

/-- Sharp counting bound: the range has at most one more element than
the boundary-pair repertoire (`ncard` is `0` on infinite sets, and the
two sides are finite or infinite together by the iff above). -/
theorem ncard_range_le_ncard_pairs_add_one :
    (Set.range x).ncard ≤ (pairs x).ncard + 1 := by
  by_cases hfin : (pairs x).Finite
  · have hrange : (Set.range x).Finite :=
      finite_range_of_finite_pairs x hfin
    have hdiff : (Set.range x \ {x 0}).ncard ≤ (pairs x).ncard := by
      apply Set.ncard_le_ncard_of_injOn (firstPair x) _ (firstPair_injOn x) hfin
      intro v hv
      have hv' : v ∈ Set.range x ∧ v ≠ x 0 := by
        simpa [Set.mem_diff] using hv
      exact firstPair_mem_pairs x hv'.1 hv'.2
    have hsub : Set.range x ⊆ insert (x 0) (Set.range x \ {x 0}) := by
      intro v hv
      by_cases hv0 : v = x 0
      · exact Set.mem_insert_iff.mpr (Or.inl hv0)
      · exact Set.mem_insert_iff.mpr (Or.inr ⟨hv, by simpa using hv0⟩)
    calc (Set.range x).ncard
        ≤ (insert (x 0) (Set.range x \ {x 0})).ncard :=
          Set.ncard_le_ncard hsub ((hrange.subset Set.diff_subset).insert _)
      _ ≤ (Set.range x \ {x 0}).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ (pairs x).ncard + 1 := Nat.add_le_add_right hdiff 1
  · have hinf : (Set.range x).Infinite :=
      fun hfr => hfin ((finite_pairs_iff_finite_range x).mpr hfr)
    rw [Set.Infinite.ncard hinf]
    exact Nat.zero_le _

end BoundaryPairRepertoire

#print axioms BoundaryPairRepertoire.finite_pairs_iff_finite_range
#print axioms BoundaryPairRepertoire.ncard_range_le_ncard_pairs_add_one
