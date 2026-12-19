import Mathlib

/-! Exact-merger dominance, stage 1 of lean-c2ee8669ec94 (lean-g).
Source: thinking-k n-dba31561ac slice1. Future options/gains from a
frontier node depend only on the key (V, D, Q, r, dep); accumulated
gain C enters additively. Hence same-key duplicates are dominated by
the max-C representative, and cross-dep smaller-dep/larger-C dominates
under the explicit hypothesis that future value is antitone in dep.
Abstract-conditional: the key-dependence of the actual DFS future
value and dep-antitonicity are explicit hypotheses here, not proved
for the concrete search. The d=4 itinerary realizability half of
c2ee is NOT in this file and remains open. -/

namespace ExactMergerDominance

/-- Total value: accumulated gain plus key-dependent future value. -/
def total (F : ℤ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (V : ℤ) (D Q r dep : ℕ) (C : ℚ) : ℚ :=
  C + F V D Q r dep

theorem same_key_dominates (F : ℤ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (V : ℤ) (D Q r dep : ℕ) {C1 C2 : ℚ} (hC : C1 ≤ C2) :
    total F V D Q r dep C1 ≤ total F V D Q r dep C2 := by
  unfold total
  linarith

theorem same_key_strict (F : ℤ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (V : ℤ) (D Q r dep : ℕ) {C1 C2 : ℚ} (hC : C1 < C2) :
    total F V D Q r dep C1 < total F V D Q r dep C2 := by
  unfold total
  linarith

theorem cross_dep_dominates (F : ℤ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (V : ℤ) (D Q r : ℕ) {dep1 dep2 : ℕ} {C1 C2 : ℚ}
    (hdep : dep1 ≤ dep2) (hC : C2 ≤ C1)
    (hanti : ∀ a b : ℕ, a ≤ b → F V D Q r b ≤ F V D Q r a) :
    total F V D Q r dep2 C2 ≤ total F V D Q r dep1 C1 := by
  unfold total
  have h := hanti dep1 dep2 hdep
  linarith

theorem cross_dep_strict (F : ℤ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (V : ℤ) (D Q r : ℕ) {dep1 dep2 : ℕ} {C1 C2 : ℚ}
    (hdep : dep1 ≤ dep2) (hC : C2 < C1)
    (hanti : ∀ a b : ℕ, a ≤ b → F V D Q r b ≤ F V D Q r a) :
    total F V D Q r dep2 C2 < total F V D Q r dep1 C1 := by
  unfold total
  have h := hanti dep1 dep2 hdep
  linarith

/-- A nonempty finite set of same-key accumulated gains has a max-C
representative dominating every member. -/
theorem exists_max_representative (F : ℤ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (V : ℤ) (D Q r dep : ℕ) (s : Finset ℚ) (hs : s.Nonempty) :
    ∃ Cmax ∈ s, ∀ C ∈ s,
      total F V D Q r dep C ≤ total F V D Q r dep Cmax := by
  obtain ⟨Cmax, hCmax, hmax⟩ := s.exists_max_image id hs
  refine ⟨Cmax, hCmax, fun C hC => ?_⟩
  exact same_key_dominates F V D Q r dep (hmax C hC)

#print axioms same_key_dominates
#print axioms same_key_strict
#print axioms cross_dep_dominates
#print axioms cross_dep_strict
#print axioms exists_max_representative

end ExactMergerDominance
