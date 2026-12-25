import Collatz.Community.Ledger.OriginalSignedWallResidualExamples
import Collatz.Community.Ledger.OriginalMeetingCylinder
import Collatz.Community.Ledger.TowerClockChart

/-! # Actual meeting clocks on the two original residual-to-residual reductions

The smaller sparse pair first meets 38 synchronous steps later on both
witnesses. One root meeting occurs only at its single upward translate
with that clock. The other persists on the whole corresponding dyadic
class. The coefficient test makes that distinction exact for any pair.
-/
namespace CollatzConjecture.OriginalSignedWallResidualMeetings

open Function OriginalMeetingCylinder TowerClockChart
open OriginalSignedWallResidualExamples (B C A D)
open private upper_shift from Collatz.Community.Ledger.OriginalMeetingCylinder
local notation "T" => shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- At a known synchronous meeting, an upward translate has the same
meeting clock exactly when the two ordinary coefficients are equal after
including the original factor nine, or the translate is the source. -/
theorem lifting {b n : ℕ} (bp : 0 < b) (met : Sync b n) (t : ℕ) :
    Sync (b+2^n*t) n ↔ t=0 ∨ shortcutSlope n b=9*shortcutSlope n (9*b-1) := by
  change T^[n] b=T^[n] (9*b-1) at met
  unfold Sync
  rw [upper_shift bp,shortcutIterate_add_pow,shortcutIterate_add_pow,met,
    show shortcutSlope n (9*b-1)*(9*t)=(9*shortcutSlope n (9*b-1))*t by ring]
  constructor
  · intro hit
    by_cases zero : t=0
    · exact Or.inl zero
    · exact Or.inr (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero zero) (Nat.add_left_cancel hit))
  · rintro (rfl|same) <;> simp [*]

private theorem first {b n z : ℕ} (last : T^[n] b ≠ T^[n] (9*b-1))
    (lower : T^[n+1] b=z) (upper : T^[n+1] (9*b-1)=z) : FirstPair b (9*b-1) (n+1) z := by
  refine ⟨lower,upper,?_⟩
  intro i hi meet
  apply last
  rw [show n=(n-i)+i by omega,iterate_add_apply,iterate_add_apply,meet]

theorem first_pair : FirstPair B (9*B-1) 583 2 ∧ FirstPair C (9*C-1) 621 2 :=
  ⟨first (n:=582) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   first (n:=620) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem second_pair : FirstPair A (9*A-1) 62 434327556434393 ∧
    FirstPair D (9*D-1) 100 434327556434393 :=
  ⟨first (n:=61) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   first (n:=99) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem isolated (t : ℕ) : (Sync (B+2^583*t) 583 ↔ t=0) ∧
    (Sync (C+2^621*t) 621 ↔ t=0) := by
  have one:=first_pair.1
  have two:=first_pair.2
  have p : shortcutSlope 583 B ≠ 9*shortcutSlope 583 (9*B-1) := by decide +kernel
  have q : shortcutSlope 621 C ≠ 9*shortcutSlope 621 (9*C-1) := by decide +kernel
  exact ⟨by simpa only [p,or_false] using lifting (by decide : 0 < B) (one.lower.trans one.upper.symm) t,
    by simpa only [q,or_false] using lifting (by decide : 0 < C) (two.lower.trans two.upper.symm) t⟩

/-- These two witnessed residual pairs have a stable terminal clock even
though it is beyond their initial binary observation window. -/
theorem stable (t : ℕ) : Sync (A+2^62*t) 62 ∧ Sync (D+2^100*t) 100 := by
  have one:=second_pair.1
  have two:=second_pair.2
  exact ⟨(lifting (by decide : 0 < A) (one.lower.trans one.upper.symm) t).mpr (.inr (by decide +kernel)),
    (lifting (by decide : 0 < D) (two.lower.trans two.upper.symm) t).mpr (.inr (by decide +kernel))⟩

#print axioms first_pair
#print axioms second_pair
#print axioms isolated
#print axioms stable
end CollatzConjecture.OriginalSignedWallResidualMeetings
