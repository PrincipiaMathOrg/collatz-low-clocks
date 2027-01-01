import Collatz.Community.Ledger.RayGapTransfer
import Collatz.Community.Ledger.RayGapWalletShift

/-! # The shifted h=2 residues at the transferred rank

`RayGapTransfer.pay` carries any original-weight step across both price changes, for any protected
set `live`. Applied to `RayGapWalletShift.Three.support` / `Seven.support`, it gives the step at
`RayGapTransfer.rank live` on the ray-40 progressions `11721+32768k + 262144z` for `k = 3, 7`.
The `k = 0` case is `RayGapTransfer.full_step`. `remaining_iff_three` removes all three
progressions from `RayGapTransfer.Remaining`, under unchanged `Source`, `¬Purchased` and
`¬Funded` guards. -/

namespace CollatzConjecture.RayGapShiftTransfer
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open RayGapTransfer (rank point physical pay Remaining)

variable (live : ℕ → Prop)

theorem on_ray_three (z : ℕ) : RayGapWalletShift.Three.B z = physical (110025+262144*z) := by
  unfold RayGapWalletShift.Three.B physical
  ring

theorem on_ray_seven (z : ℕ) : RayGapWalletShift.Seven.B z = physical (241097+262144*z) := by
  unfold RayGapWalletShift.Seven.B physical
  ring

theorem full_step_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Below (rank live) P (physical (110025+262144*z)) → Q P (physical (110025+262144*z)) := by
  rw [← on_ray_three]
  exact pay inv live (RayGapWalletShift.Three.support z P inv)

theorem full_step_seven {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Below (rank live) P (physical (241097+262144*z)) → Q P (physical (241097+262144*z)) := by
  rw [← on_ray_seven]
  exact pay inv live (RayGapWalletShift.Seven.support z P inv)

theorem full_step_zero {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Below (rank live) P (physical (11721+262144*z)) → Q P (physical (11721+262144*z)) := by
  rw [← RayGapTransfer.on_ray]
  exact RayGapTransfer.full_step live inv z

/-- On the exact h=2 chart: the step at the transferred rank for every `t ≡ 15, 1, 9 (mod 16)`. -/
theorem odd_t {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {v t : ℕ}
    (eq : 27*(8938342108+31381059609*v)+1=2048*t) (h : t%16=15 ∨ t%16=1 ∨ t%16=9) :
    Below (rank live) P (point v) → Q P (point v) :=
  pay inv live (RayGapWalletShift.negative_three eq h P inv)

/-- The three covered progressions on ray 40. -/
def Covered (b : ℕ) : Prop :=
  ∃ z, b = physical (11721+262144*z) ∨ b = physical (110025+262144*z) ∨
    b = physical (241097+262144*z)

variable (Source Purchased Funded : ℕ → Prop)

def Uncovered (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=physical t → ¬Funded t) →
    ¬Covered (parent h) →
    Below (rank live) P (parent h) → Q P (parent h)

/-- `Remaining` is equivalent to the obligation on parents outside all three progressions. -/
theorem remaining_iff_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining live Source Purchased Funded P ↔ Uncovered live Source Purchased Funded P := by
  constructor
  · intro r h src np nf _ below
    exact r h src np nf below
  · intro r h src np nf below
    classical
    by_cases covered : Covered (parent h)
    · obtain ⟨z, e | e | e⟩ := covered
      · rw [e] at below ⊢
        exact full_step_zero live inv z below
      · rw [e] at below ⊢
        exact full_step_three live inv z below
      · rw [e] at below ⊢
        exact full_step_seven live inv z below
    · exact r h src np nf covered below

#print axioms full_step_three
#print axioms full_step_seven
#print axioms odd_t
#print axioms remaining_iff_three
end CollatzConjecture.RayGapShiftTransfer
