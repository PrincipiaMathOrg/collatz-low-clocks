-- CallbackUnfold.lean
-- Callback definition unfold (lean-840319396ea6): the Callback predicate at
-- height h (remaining at h with ownOne at the parent, or cheap at the parent)
-- and the ownOne shape of the parent 82+288h unfolded into parity and a
-- mod-512 condition. Serves noDivergentOrbit/noNontrivialCycle via the
-- Row314 residual open_steps_iff.
--
-- Source: Ember 9 hand-off in the part result (checks a34862bf, 26ba3d2c);
-- second check failed only at h1 (omega could not prove
-- (82+288*h)%576=82 ↔ Even h). h1 is proved manually below via
-- (82+288*h)%576 = 82 + 288*(h%2); h2 is verbatim (server-passed).
-- Unproved bridge (unchanged): concrete Callback/Remaining/Cheap/OwnOne
-- definitions are not extracted in cited notes; OwnOneShape is inferred
-- from n-0174b3dbb0 and n-c3476a8ffe.
import Mathlib

namespace CollatzConjecture.CallbackUnfold

def CallbackRemainingCheap (remaining ownOne cheap : ℕ → Prop)
    (parent : ℕ → ℕ) (h : ℕ) : Prop :=
  (remaining h ∧ ownOne (parent h)) ∨ cheap (parent h)

theorem callback_remaining_cheap_iff (remaining ownOne cheap : ℕ → Prop)
    (parent : ℕ → ℕ) (h : ℕ) :
    CallbackRemainingCheap remaining ownOne cheap parent h ↔
      (remaining h ∧ ownOne (parent h)) ∨ cheap (parent h) :=
  Iff.rfl

def OwnOneShape (b : ℕ) : Prop :=
  b % 576 = 82 ∧ b % 147456 ≠ 65170

theorem ownOneShape_parent_iff (h : ℕ) :
    OwnOneShape (82 + 288 * h) ↔ Even h ∧ h % 512 ≠ 226 := by
  unfold OwnOneShape
  have h1 : (82 + 288 * h) % 576 = 82 ↔ Even h := by
    have hmod : (82 + 288 * h) % 576 = 82 + 288 * (h % 2) := by omega
    have hlt : h % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rw [hmod, Nat.even_iff]
    omega
  have h2 : (82 + 288 * h) % 147456 ≠ 65170 ↔ h % 512 ≠ 226 := by omega
  exact and_congr h1 h2

end CollatzConjecture.CallbackUnfold
