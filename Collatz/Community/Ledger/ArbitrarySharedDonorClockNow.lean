import Collatz.Community.Ledger.PreparedDirectArmFloorNow
import Collatz.Community.Ledger.PreparedOneWayClockNow

namespace CollatzConjecture.ArbitrarySharedDonorClockNow
open Function
open PureIntegerRelayTail (a B)

/-- Any two contacts with one donor align by padding the shorter donor clock.
There is no rank, row, positivity or shrink condition on the donor. -/
theorem align (t C r s i j : ℕ)
    (lo : shortcutStep^[r] C = shortcutStep^[i] (B t))
    (hi : shortcutStep^[s] C = shortcutStep^[j] (9*B t-1)) :
    ∃ I J : ℕ, i ≤ I ∧ j ≤ J ∧
      max I J ≤ max i j + (max r s-min r s) ∧
      max I J-min I J ≤ max i j-min i j + (max r s-min r s) ∧
      shortcutStep^[I] (B t) = shortcutStep^[J] (9*B t-1) := by
  rcases le_total r s with hrs | hsr
  · refine ⟨i+(s-r), j, by omega, le_rfl, by omega, by omega, ?_⟩
    have h := congrArg (shortcutStep^[s-r]) lo
    rw [← iterate_add_apply, ← iterate_add_apply,
      show s-r+r=s by omega, Nat.add_comm (s-r) i] at h
    exact h.symm.trans hi
  · refine ⟨i, j+(r-s), le_rfl, by omega, by omega, by omega, ?_⟩
    have h := congrArg (shortcutStep^[r-s]) hi
    rw [← iterate_add_apply, ← iterate_add_apply,
      show r-s+s=r by omega, Nat.add_comm (r-s) j] at h
    exact lo.symm.trans h

private theorem late_original_floor (t I J : ℕ)
    (hl : a t ≤ I) (hu : a t ≤ J)
    (hit : shortcutStep^[I] (B t) = shortcutStep^[J] (9*B t-1)) :
    1109+90*t ≤ max I J := by
  have h := hit
  rw [show I=I-a t+a t by omega, show J=J-a t+a t by omega,
    iterate_add_apply, iterate_add_apply,
    PurePreparedLowerAnyClock.lower_exit, PureUpperMersenneEntry.upper_exit] at h
  have ha : a t-4=808+66*t := by unfold a; omega
  rw [ha] at h
  change shortcutStep^[I-a t] (PreparedDirectArmFloorNow.lower t) =
    shortcutStep^[J-a t] (PreparedDirectArmFloorNow.upper t) at h
  have hf := PreparedDirectArmFloorNow.direct_floor t (I-a t) (J-a t) h
  unfold a at hl hu hf
  omega

theorem late_shared_floor (t C r s i j M : ℕ)
    (hl : a t ≤ i) (hu : a t ≤ j) (capL : i ≤ a t+M) (capU : j ≤ a t+M)
    (lo : shortcutStep^[r] C = shortcutStep^[i] (B t))
    (hi : shortcutStep^[s] C = shortcutStep^[j] (9*B t-1)) :
    297+24*t ≤ M+(max r s-min r s) := by
  obtain ⟨I,J,hI,hJ,hcap,_,hit⟩ := align t C r s i j lo hi
  have hf := late_original_floor t I J (hl.trans hI) (hu.trans hJ) hit
  unfold a at capL capU
  omega

theorem near_synchronous_shared_floor (t C r s i j : ℕ)
    (small : 3339*(max i j-min i j+(max r s-min r s)) ≤ 2403219+196560*t)
    (lo : shortcutStep^[r] C = shortcutStep^[i] (B t))
    (hi : shortcutStep^[s] C = shortcutStep^[j] (9*B t-1)) :
    1109+90*t ≤ max i j+(max r s-min r s) := by
  obtain ⟨I,J,_,_,hcap,hgap,hit⟩ := align t C r s i j lo hi
  have late : a t ≤ min I J := by
    by_contra! h
    have he := PreparedOneWayClockNow.original_early_gap t I J (by omega) hit
    omega
  have hf := late_original_floor t I J (by omega) (by omega) hit
  omega

#print axioms align
#print axioms late_shared_floor
#print axioms near_synchronous_shared_floor
end CollatzConjecture.ArbitrarySharedDonorClockNow
