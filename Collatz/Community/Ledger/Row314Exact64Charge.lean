import Collatz.Community.Ledger.Row314Exact64OriginalClient
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314Exact64Charge

open Row314CofactorCharge (reading stride)

/-- The reading at the original buyer degree singles out exactly the settled signed ray. -/
theorem exact_ray (b : ℕ) :
    reading 0 0 0 (82+576*26974251279251552843) 72 2 b ↔
      ∃ n : ℕ, b = 82+576*(26974251279251552843+2^66*n) := by
  have witness := Row314CofactorCharge.decode 0 0 0 b (82+576*26974251279251552843) 72 2
  simp only [stride, pow_zero, one_mul, zero_add] at witness
  rw [witness]
  constructor <;> rintro ⟨n,h⟩ <;> exact ⟨n,by omega⟩

theorem paid {b : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (hit : reading 0 0 0 (82+576*26974251279251552843) 72 2 b)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P b) :
    P b ↔ P (9*b-1) := by
  obtain ⟨n,rfl⟩ := (exact_ray _).mp hit
  exact Row314Exact64OriginalClient.literal n inv below

#print axioms exact_ray
#print axioms paid
end CollatzConjecture.Row314Exact64Charge
