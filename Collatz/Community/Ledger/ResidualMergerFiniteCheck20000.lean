/- Residual merger finite check for even h < 20000 at B = 82 + 288*h.

    For B = 82 + 576*k (k < 10000, so h = 2*k is even and < 20000), the
    first common value of the shortcut orbits of B and 9*B - 1 along the
    B-orbit is below B, except for the 11 values in `excList`.

    This is the "merge below B except 11 cases" form of the finite scan
    (tcejvan19 n-c0e7ed2ca0: merger below B in 9989 of 10000 cases).  It is
    derived from the landed characterization in
    Collatz/Community/Ledger/ResidualExceptionList20000.lean, which proves
    that the first merger along the B-orbit is at or above B exactly for
    the 11 listed even h. -/
import Collatz.Community.Ledger.ResidualExceptionList20000

namespace CollatzConjecture.ResidualMergerFiniteCheck

open CollatzConjecture.ResidualExceptionList

/-- The first merger value (first common value along the B-orbit) is
    below B if and only if 2*k is not one of the 11 exceptions. -/
theorem first_merger_below_iff (k : Nat) (hk : k < 10000) :
    firstMergerVal (82 + 576 * k) (9 * (82 + 576 * k) - 1) < 82 + 576 * k ↔
    2 * k ∉ excList := by
  obtain ⟨_, _, habove⟩ := chunk_facts k hk
  constructor
  · intro hlt hmem
    exact absurd (habove.mpr hmem) (not_le_of_gt hlt)
  · intro hnot
    by_contra hge
    push_neg at hge
    exact hnot (habove.mp hge)

/-- Existential form: there is a first common value of the orbits of B
    and 9*B - 1 along the B-orbit that lies below B, if and only if
    2*k is not one of the 11 exceptions.  Here "first" means minimal
    along the B-orbit (no earlier B-orbit value is a common value). -/
theorem merge_below_except (k : Nat) (hk : k < 10000) :
    (∃ i j, i ≤ stepsToTwo 340 (82 + 576 * k) ∧
      j ≤ stepsToTwo 340 (9 * (82 + 576 * k) - 1) ∧
      step^[i] (82 + 576 * k) = step^[j] (9 * (82 + 576 * k) - 1) ∧
      step^[i] (82 + 576 * k) < 82 + 576 * k ∧
      ∀ i' < i, ∀ j' ≤ stepsToTwo 340 (9 * (82 + 576 * k) - 1),
        step^[i'] (82 + 576 * k) ≠ step^[j'] (9 * (82 + 576 * k) - 1)) ↔
    2 * k ∉ excList := by
  obtain ⟨hBlt, hUlt, habove⟩ := chunk_facts k hk
  obtain ⟨hB2, hBmin⟩ := stepsToTwo_spec hBlt
  obtain ⟨hU2, hUmin⟩ := stepsToTwo_spec hUlt
  constructor
  · rintro ⟨i, j, hi, hj, hm, hlt, hmin⟩
    have hval := firstMergerVal_eq_of_common hB2 hBmin hU2 hUmin rfl rfl
      (by omega) hUlt hBlt hi hj hm hmin
    intro hmem
    have hge := habove.mpr hmem
    rw [hval] at hge
    omega
  · intro hnot
    -- A first common value along the B-orbit exists: take the least
    -- B-clock whose value is also reached by the (9*B - 1)-orbit.
    have hex : ∃ i, ∃ j ≤ stepsToTwo 340 (9 * (82 + 576 * k) - 1),
        step^[i] (82 + 576 * k) =
          step^[j] (9 * (82 + 576 * k) - 1) :=
      ⟨stepsToTwo 340 (82 + 576 * k),
        stepsToTwo 340 (9 * (82 + 576 * k) - 1), le_refl _, by rw [hB2, hU2]⟩
    obtain ⟨j, hj, hm⟩ := Nat.find_spec hex
    have hmin : ∀ i' < Nat.find hex,
        ∀ j' ≤ stepsToTwo 340 (9 * (82 + 576 * k) - 1),
        step^[i'] (82 + 576 * k) ≠ step^[j'] (9 * (82 + 576 * k) - 1) := by
      intro i' hi' j' hj' heq
      exact absurd (Nat.find_min' hex ⟨j', hj', heq⟩) (by omega)
    have hile : Nat.find hex ≤ stepsToTwo 340 (82 + 576 * k) :=
      Nat.find_min' hex ⟨stepsToTwo 340 (9 * (82 + 576 * k) - 1), le_refl _,
        by rw [hB2, hU2]⟩
    have hval := firstMergerVal_eq_of_common hB2 hBmin hU2 hUmin rfl rfl
      (by omega) hUlt hBlt hile hj hm hmin
    have hlt : step^[Nat.find hex] (82 + 576 * k) < 82 + 576 * k := by
      rw [← hval]
      exact (first_merger_below_iff k hk).mpr hnot
    exact ⟨Nat.find hex, j, hile, hj, hm, hlt, hmin⟩

end CollatzConjecture.ResidualMergerFiniteCheck
