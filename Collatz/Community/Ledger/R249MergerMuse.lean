import Collatz.Community.Ledger.R249CandidateMuse
import Collatz.Community.Ledger.OriginalPaidRayResidual

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-!
# R249 c-merger implies Merged B at clock +38

On the caller-ray R249 family of the landed `R249CandidateMuse`
(`B(w)`, `c(w)`, `T^38 (B w) = c w`, `T^44 (9 * B w - 1) = T^6 (9 * c w - 1)`):

- `shift_eq`: if `T^k (c w) = T^k (9 * c w - 1)` with `k >= 6`, then
  `T^(38+k) (B w) = T^(38+k) (9 * B w - 1)`, by splitting iterates
  (`Function.iterate_add_apply`) around the landed meetings.
- `merged_of_cmerger`: hence `OriginalPaidRayResidual.Merged (B w)`
  (equal-clock merger, the first `Paid` disjunct; the crossed Source
  field, which requires not-Merged, is refuted on this hypothesis).
- Concrete class `w = 733 + 1024 * t`: `c733_merge16` proves the c-arm
  merger at `k = 16` (both arms affine in `t`, meeting at
  `1326739882024676 + 1853020188851841 * t`), and `clock54_733` / `merged_733` give the B-merger
  at clock `54 = 38 + 16`.

Serves `Row314Ray40ThreeGates.Remaining/open_steps_iff` toward
`noDivergentOrbit` and `noNontrivialCycle` (R249 merger vacuity on this
class). Neither row-314 callback is discharged; Source membership,
the complement merger locus, and rank/price links remain unproved.
-/

namespace CollatzConjecture.R249MergerMuse

theorem shift_eq (w k : ℕ) (hk : 6 ≤ k)
    (h : shortcutStep^[k] (R249CandidateMuse.cOf w) =
      shortcutStep^[k] (9 * R249CandidateMuse.cOf w - 1)) :
    shortcutStep^[38 + k] (R249CandidateMuse.bOf w) =
      shortcutStep^[38 + k] (9 * R249CandidateMuse.bOf w - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc shortcutStep^[38 + (6 + j)] (R249CandidateMuse.bOf w)
      = shortcutStep^[6 + j] (shortcutStep^[38] (R249CandidateMuse.bOf w)) := by
        rw [show 38 + (6 + j) = (6 + j) + 38 by omega, Function.iterate_add_apply]
    _ = shortcutStep^[6 + j] (R249CandidateMuse.cOf w) := by
        rw [R249CandidateMuse.bOrb38]
    _ = shortcutStep^[6 + j] (9 * R249CandidateMuse.cOf w - 1) := h
    _ = shortcutStep^[j] (shortcutStep^[6] (9 * R249CandidateMuse.cOf w - 1)) := by
        rw [show 6 + j = j + 6 by omega, Function.iterate_add_apply]
    _ = shortcutStep^[j] (shortcutStep^[44] (9 * R249CandidateMuse.bOf w - 1)) := by
        rw [R249CandidateMuse.meet]
    _ = shortcutStep^[38 + (6 + j)] (9 * R249CandidateMuse.bOf w - 1) := by
        rw [show 38 + (6 + j) = j + 44 by omega, Function.iterate_add_apply]

theorem merged_of_cmerger (w k : ℕ) (hk : 6 ≤ k)
    (h : shortcutStep^[k] (R249CandidateMuse.cOf w) =
      shortcutStep^[k] (9 * R249CandidateMuse.cOf w - 1)) :
    CollatzConjecture.OriginalPaidRayResidual.Merged (R249CandidateMuse.bOf w) :=
  ⟨38 + k, shift_eq w k hk h⟩

/-- c on the subclass w = 733 + 1024t, as an affine form in t. -/
def c733 (t : ℕ) : ℕ := 13252434828283666 + 18509302102818816 * t

/-- Upper arm of c733. -/
def u733 (t : ℕ) : ℕ := 9 * c733 t - 1

theorem c733_eq (t : ℕ) :
    R249CandidateMuse.cOf (733 + 1024 * t) = c733 t := by
  unfold R249CandidateMuse.cOf c733; ring

theorem u733_eq (t : ℕ) :
    u733 t = 119271913454552993 + 166583718925369344 * t := by
  unfold u733 c733; omega

theorem c733Orb16 (t : ℕ) :
    shortcutStep^[16] (c733 t) = 1326739882024676 + 1853020188851841 * t := by
  have e : c733 t = 13252434828283666 + 2 ^ 16 * (282429536481 * t) := by unfold c733; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[16] 13252434828283666 = 1326739882024676 by decide,
    show shortcutSlope 16 13252434828283666 = 6561 by decide]
  ring

theorem u733Orb16 (t : ℕ) :
    shortcutStep^[16] (u733 t) = 1326739882024676 + 1853020188851841 * t := by
  have e : u733 t = 119271913454552993 + 2 ^ 16 * (2541865828329 * t) := by rw [u733_eq]; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[16] 119271913454552993 = 1326739882024676 by decide,
    show shortcutSlope 16 119271913454552993 = 729 by decide]
  ring

theorem c733_merge16 (t : ℕ) :
    shortcutStep^[16] (R249CandidateMuse.cOf (733 + 1024 * t)) =
      shortcutStep^[16] (9 * R249CandidateMuse.cOf (733 + 1024 * t) - 1) := by
  rw [c733_eq]
  show shortcutStep^[16] (c733 t) = shortcutStep^[16] (u733 t)
  rw [c733Orb16, u733Orb16]

theorem clock54_733 (t : ℕ) :
    shortcutStep^[54] (R249CandidateMuse.bOf (733 + 1024 * t)) =
      shortcutStep^[54] (9 * R249CandidateMuse.bOf (733 + 1024 * t) - 1) :=
  shift_eq (733 + 1024 * t) 16 (by norm_num) (c733_merge16 t)

theorem merged_733 (t : ℕ) :
    CollatzConjecture.OriginalPaidRayResidual.Merged
      (R249CandidateMuse.bOf (733 + 1024 * t)) :=
  ⟨54, clock54_733 t⟩

#print axioms shift_eq
#print axioms merged_of_cmerger
#print axioms c733_merge16
#print axioms clock54_733
#print axioms merged_733

end CollatzConjecture.R249MergerMuse
