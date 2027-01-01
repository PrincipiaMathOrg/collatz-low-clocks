import Collatz.Community.Ledger.OneFamilyRetainedArmContacts

/-! # `HardPaid` holds unconditionally (part lean-61eddbfa8eab)

`OneFamilyRetainedArmContacts` proves `live_arms` / `not_support` on the five retained Sparse
families except for ray `hard = ⟨659455, 497664, 600250618, 452984832⟩`. For that ray it stated the
single residual `HardPaid`. That checker only uses donors of the form `T^i(arm)` (`j = 0`).

Here both arms of `P = parent hard t = 600250618 + 452984832 t` are paid by one donor with `j = 1`.
Write `u = 322 + 243 t`.
* `T^24 P = T^24 (9P - 1) = 704213 + 531441 t = 2187 u - 1`. The two arms already merge at step 16,
  at `60092840 + 45349632 t`. The parity words do not depend on `t`: `2^24` divides both slopes.
* `w = 469475 + 354294 t = 1458 u - 1` is odd with `T w = 2187 u - 1`, `w % 3 = 2` (so `Keep w`),
  and `0 < w < source hard t = 659455 + 497664 t`.

So `ArmPaid (source hard t) (parent hard t)` holds for every `t`, with clocks `i = 24` and `j = 1` on
both arms, and no `live` hypothesis is needed. Hence `HardPaid`, and the requested `live_arms` and
`not_support` hold on all five families with no residual. -/

namespace CollatzConjecture.OneFamilyHardPaidDonor

open TriplingOneFamilySparseRequests (RequestRay source parent)
open OneFamilySourceArmPayment (ArmPaid)
open OneFamilyRetainedArmContacts (hard HardPaid families live_arms_of_hard not_support_of_hard)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

theorem source_hard (t : ℕ) : source hard t = 659455 + 497664 * t := rfl

theorem parent_hard (t : ℕ) : parent hard t = 600250618 + 452984832 * t := rfl

theorem lower_endpoint : endpoint ⟨600250618, 452984832⟩ 24 = ⟨704213, 531441⟩ := by decide

theorem upper_endpoint : endpoint (upper ⟨600250618, 452984832⟩) 24 = ⟨704213, 531441⟩ := by
  decide

theorem lower_merge_endpoint : endpoint ⟨600250618, 452984832⟩ 16 = ⟨60092840, 45349632⟩ := by
  decide

theorem upper_merge_endpoint :
    endpoint (upper ⟨600250618, 452984832⟩) 16 = ⟨60092840, 45349632⟩ := by
  decide

theorem donor_endpoint : endpoint ⟨469475, 354294⟩ 1 = ⟨704213, 531441⟩ := by decide

/-- (1) The lower arm after 24 steps. -/
theorem lower_arm (t : ℕ) : shortcutStep^[24] (parent hard t) = 704213 + 531441 * t := by
  have h := endpoint_value ⟨600250618, 452984832⟩ 24 t ⟨27, rfl⟩
  rw [lower_endpoint] at h
  exact h

/-- (2) The upper arm after 24 steps: the same point. -/
theorem upper_arm (t : ℕ) : shortcutStep^[24] (9 * parent hard t - 1) = 704213 + 531441 * t := by
  have h := endpoint_value (upper ⟨600250618, 452984832⟩) 24 t ⟨243, rfl⟩
  rw [upper_endpoint, upper_value _ _ (by decide)] at h
  exact h

/-- The two arms already meet after 16 steps. -/
theorem lower_merge (t : ℕ) : shortcutStep^[16] (parent hard t) = 60092840 + 45349632 * t := by
  have h := endpoint_value ⟨600250618, 452984832⟩ 16 t ⟨6912, rfl⟩
  rw [lower_merge_endpoint] at h
  exact h

theorem upper_merge (t : ℕ) :
    shortcutStep^[16] (9 * parent hard t - 1) = 60092840 + 45349632 * t := by
  have h := endpoint_value (upper ⟨600250618, 452984832⟩) 16 t ⟨62208, rfl⟩
  rw [upper_merge_endpoint, upper_value _ _ (by decide)] at h
  exact h

/-- (3) The donor `w = 1458 u - 1` steps once onto the common point `2187 u - 1`. -/
theorem donor_step (t : ℕ) : shortcutStep (469475 + 354294 * t) = 704213 + 531441 * t := by
  have h := endpoint_value ⟨469475, 354294⟩ 1 t ⟨177147, rfl⟩
  rw [donor_endpoint] at h
  exact h

theorem donor_mod_three (t : ℕ) : (469475 + 354294 * t) % 3 = 2 := by omega

theorem donor_keep (t : ℕ) : OneFamilyRetainedSource.Keep (469475 + 354294 * t) :=
  Or.inr (Or.inl (by omega))

theorem donor_pos (t : ℕ) : 0 < 469475 + 354294 * t := by omega

theorem donor_lt (t : ℕ) : 469475 + 354294 * t < source hard t := by
  rw [source_hard]
  omega

/-- (4) Both arms paid at every parameter of ray `hard`, with clocks `i = 24` and `j = 1`. -/
theorem hard_armPaid (t : ℕ) : ArmPaid (source hard t) (parent hard t) := by
  refine ⟨⟨469475 + 354294 * t, ⟨donor_pos t, donor_lt t, donor_keep t⟩, 24, 1, ?_⟩,
    ⟨469475 + 354294 * t, ⟨donor_pos t, donor_lt t, donor_keep t⟩, 24, 1, ?_⟩⟩
  · rw [lower_arm]
    exact (donor_step t).symm
  · rw [upper_arm]
    exact (donor_step t).symm

/-- (5) The residual of `OneFamilyRetainedArmContacts` holds. -/
theorem hardPaid : HardPaid := fun t _ => hard_armPaid t

/-- The requested `live_arms`, for all five retained families, with no residual. -/
theorem live_arms {a s : ℕ} (tile : (a, s) ∈ families) (v : ℕ)
    {q : RequestRay} (member : q ∈ TriplingMersenneSupport.paperRequests) {t : ℕ}
    (address : parent q t = a + s * v)
    (alive : OneFamilyRetainedSource.live (source q t)) :
    ArmPaid (source q t) (a + s * v) :=
  live_arms_of_hard hardPaid tile v member address alive

/-- The requested `not_support`, for all five retained families, with no residual. -/
theorem not_support {a s : ℕ} (tile : (a, s) ∈ families) (v : ℕ) :
    ¬OneFamilySourceArmPayment.Support (a + s * v) :=
  not_support_of_hard hardPaid tile v

#print axioms hard_armPaid
#print axioms hardPaid
#print axioms live_arms
#print axioms not_support
end CollatzConjecture.OneFamilyHardPaidDonor
