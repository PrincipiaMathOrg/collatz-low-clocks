import Collatz.Community.Ledger.ProtectedCrestMerger

/-!
# Terminal cycle phase parity

`shortcutStep` cycles `1 -> 2 -> 1` with period 2:
`shortcutStep^[n] 1 = 1` for even `n`, `2` for odd `n`.
Hence phase-aligned (equal-clock) merger of two terminal orbits
holds iff their hitting-time offset is even.
-/

namespace CollatzConjecture.TerminalPhaseParity

theorem step_one : shortcutStep 1 = 2 := by
  have hodd : ¬ Even (1 : ℕ) := by decide
  simp only [shortcutStep, if_neg hodd]

theorem step_two : shortcutStep 2 = 1 := by
  have heven : Even (2 : ℕ) := ⟨1, by norm_num⟩
  simp only [shortcutStep, if_pos heven]

theorem iterate_one (n : ℕ) :
    shortcutStep^[n] 1 = if Even n then 1 else 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [step_one]
  | more n ih1 ih2 =>
    have h2 : shortcutStep^[2] 1 = 1 := by
      simp [Function.iterate_succ, step_one, step_two]
    rw [Function.iterate_add_apply, h2]
    by_cases hn : Even n
    · have : Even (n + 2) := hn.add ⟨1, by norm_num⟩
      simp [hn, this, ih1]
    · have : ¬ Even (n + 2) := by
        intro h
        apply hn
        obtain ⟨r, hr⟩ := h
        exact ⟨r - 1, by omega⟩
      simp [hn, this, ih1]

#print axioms iterate_one

end CollatzConjecture.TerminalPhaseParity
