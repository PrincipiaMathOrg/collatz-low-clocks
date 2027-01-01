import Collatz.Community.Ledger.ThreePhysicalFirstMeetings
import Collatz.Community.Ledger.OriginalPaidRayResidual

namespace CollatzConjecture.ThreeOriginalFirstClock

open Function OriginalCallbackMixedTower OriginalPaidRayResidual ThreePhysicalFirstMeetings

open private controls from Collatz.Community.Ledger.OriginalPaidRayResidual

/-- The positive quantity A has exact two-adic valuation j. -/
def ExactOwnHeight (A j : ℕ) : Prop := ∃ q : ℕ, q % 2 = 1 ∧ A = 2^j*q

/-- In each physical row, every requested clock bound is exceeded by the exact first
clock on an entire ray. The `(T,T)` meeting is unique in the closed clock square.
All parents on the three rays have unfunded own heights 3, 6, and 1, respectively. -/
theorem first_clocks_above (d : ℕ) :
    (∃ e s T, d < T ∧ FirstRay 288 244 (d+3) 0 e s T ∧
      ∀ n, ExactOwnHeight (56 + 72*(2^(d+3)*(2^e*n+s))) 3) ∧
    (∃ e s T, d < T ∧ FirstRay 144 91 (d+3) 1 e s T ∧
      ∀ n, ExactOwnHeight (272 + 432*(2^(d+3)*(2^e*n+s)+1)) 6) ∧
    (∃ e s T, d < T ∧ FirstRay 288 82 (d+3) 0 e s T ∧
      ∀ n, ExactOwnHeight (46 + 162*(2^(d+3)*(2^e*n+s))) 1) := by
  obtain ⟨⟨e₁, s₁, T₁, ray₁⟩, _, ⟨e₃, s₃, T₃, ray₃⟩⟩ := every_prefix (d+3) 0
  obtain ⟨_, ⟨e₂, s₂, T₂, ray₂⟩, _⟩ := every_prefix (d+3) 1
  have h₁ := clock_gt_of_unmerged ray₁.paid (by simpa using controls.1)
  have h₂ := clock_gt_of_unmerged ray₂.paid (by simpa using controls.2.1)
  have h₃ := clock_gt_of_unmerged ray₃.paid (by simpa using controls.2.2)
  refine ⟨⟨e₁, s₁, T₁, by omega, ray₁, ?_⟩,
    ⟨e₂, s₂, T₂, by omega, ray₂, ?_⟩, ⟨e₃, s₃, T₃, by omega, ray₃, ?_⟩⟩
  · intro n
    refine ⟨7 + 72*(2^d*(2^e₁*n+s₁)), by omega, ?_⟩
    rw [pow_add]
    norm_num
    ring
  · intro n
    refine ⟨11 + 54*(2^d*(2^e₂*n+s₂)), by omega, ?_⟩
    rw [pow_add]
    norm_num
    ring
  · intro n
    refine ⟨23 + 648*(2^d*(2^e₃*n+s₃)), by omega, ?_⟩
    rw [pow_add]
    norm_num
    ring

/-- Exact first-clock rays pay the published mixed comparisons under the original
Three-rank Below hypothesis, since the ordinary orbit already supplies the comparison. -/
theorem mixed_on_first_rays {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (d r e s T n : ℕ) :
    let k := 2^d*(2^e*n+s)+r
    (FirstRay 288 244 d r e s T →
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244+288*k) →
      Mixed P 4 (61+72*k)) ∧
    (FirstRay 144 91 d r e s T →
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91+144*k) →
      Mixed P 2 (91+144*k)) ∧
    (FirstRay 288 82 d r e s T →
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k) →
      Mixed P 3 (41+144*k)) := by
  dsimp only
  obtain ⟨q₁, q₂, q₃⟩ := bottom_iff hp (2^d*(2^e*n+s)+r)
  refine ⟨fun ray _ => q₁.mp ?_, fun ray _ => q₂.mp ?_, fun ray _ => q₃.mp ?_⟩
  · simpa only [Nat.add_comm 244] using ray.paid.callback (fun x _ => hp x) n
  · simpa only [Nat.add_comm 91] using ray.paid.callback (fun x _ => hp x) n
  · simpa only [Nat.add_comm 82] using ray.paid.callback (fun x _ => hp x) n

#print axioms first_clocks_above
#print axioms mixed_on_first_rays

end CollatzConjecture.ThreeOriginalFirstClock
