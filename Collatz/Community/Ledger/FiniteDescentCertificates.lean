import Collatz.Ledger.MixedDescent

/-!
# Kernel-checkable finite strict descent

Only odd starts need a numerical certificate. Even starts halve, and strong
induction transports a positive strict drop to a visit to one. The map is the
official ordinary Collatz map; no native evaluator or external result is used.
-/

namespace CollatzConjecture.FiniteDescentCertificates

def dropsWithin : ℕ → ℕ → ℕ → Bool
  | 0, start, n => decide (0 < n ∧ n < start)
  | H + 1, start, n =>
      decide (0 < n ∧ n < start) || dropsWithin H start (collatzStep n)

theorem dropsWithin_spec (H start n : ℕ) :
    dropsWithin H start n = true ↔
      ∃ k ≤ H, 0 < collatzStep^[k] n ∧ collatzStep^[k] n < start := by
  induction H generalizing n with
  | zero => simp [dropsWithin]
  | succ H ih =>
    simp only [dropsWithin, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨k, hk, hp, hl⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨k + 1, by omega, by
          simpa only [Function.iterate_succ_apply] using And.intro hp hl⟩
    · rintro ⟨k, hk, hp, hl⟩
      cases k with
      | zero => exact Or.inl (by simpa using And.intro hp hl)
      | succ k =>
          exact Or.inr ⟨k, by omega, by
            simpa only [Function.iterate_succ_apply] using And.intro hp hl⟩

/-- Check count odd starts, beginning at 2*lo+3. -/
def oddCheck (H lo count : ℕ) : Bool :=
  (List.range count).all fun j =>
    dropsWithin H (2 * (lo + j) + 3) (2 * (lo + j) + 3)

theorem oddCheck_spec (H lo count : ℕ) :
    oddCheck H lo count = true ↔ ∀ j < count,
      ∃ k ≤ H, 0 < collatzStep^[k] (2 * (lo + j) + 3) ∧
        collatzStep^[k] (2 * (lo + j) + 3) < 2 * (lo + j) + 3 := by
  simp only [oddCheck, List.all_eq_true, List.mem_range, dropsWithin_spec]

theorem oddCheck_concat {H lo a b : ℕ}
    (ha : oddCheck H lo a = true)
    (hb : oddCheck H (lo + a) b = true) :
    oddCheck H lo (a + b) = true := by
  apply (oddCheck_spec H lo (a + b)).mpr
  intro j hj
  by_cases hja : j < a
  · exact (oddCheck_spec H lo a).mp ha j hja
  · have hjb : j - a < b := by omega
    have he : lo + j = lo + a + (j - a) := by omega
    simpa only [he] using (oddCheck_spec H (lo + a) b).mp hb (j - a) hjb

/-- A finite odd-start descent certificate proves convergence for the full
positive interval. Its proof uses no global Collatz or cycle assumption. -/
theorem converges_of_oddCheck {H count : ℕ}
    (hc : oddCheck H 0 count = true) (n : ℕ)
    (hn : 0 < n) (hN : n ≤ 2 * count + 1) :
    ∃ k, collatzStep^[k] n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hone : n = 1
    · subst n
      exact ⟨0, rfl⟩
    · by_cases heven : Even n
      · obtain ⟨a, i, j, ha, han, hmeet⟩ := meetsSmaller_of_even (by omega) heven
        exact reaches_one_of_meeting hmeet (ih a han ha (by omega))
      · have hparity : n % 2 = 1 := by rw [Nat.even_iff] at heven; omega
        have hj : (n - 3) / 2 < count := by omega
        have heq : 2 * (0 + (n - 3) / 2) + 3 = n := by omega
        obtain ⟨k, _, hp, hl⟩ := (oddCheck_spec H 0 count).mp hc ((n - 3) / 2) hj
        rw [heq] at hp hl
        exact reaches_one_of_meeting (j := 0) (by rfl)
          (ih (collatzStep^[k] n) hl hp (by omega))

#print axioms dropsWithin_spec
#print axioms oddCheck_spec
#print axioms oddCheck_concat
#print axioms converges_of_oddCheck

end CollatzConjecture.FiniteDescentCertificates
