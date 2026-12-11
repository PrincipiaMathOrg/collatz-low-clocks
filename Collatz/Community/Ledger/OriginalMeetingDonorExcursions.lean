import Collatz.Community.Ledger.OriginalShiftedDivisorDonorPlacement
import Collatz.Community.Ledger.OriginalPositiveCenterExcursion

/-! # Unconditional meetings accompanied by necessary excursions

The two affordable ancestors exist at the same genuine original sparse
pair whose first independent meeting is known exactly. Every affordable
incoming route to either original arm exceeds the prescribed height
through a whole block of clocks, including the routes that actually pay.
-/
namespace CollatzConjecture.OriginalMeetingDonorExcursions

open Function
open OriginalSinglePairReduction (upper)
open OriginalPositiveCenterTwoDonors (Donors)
open OriginalShiftedDivisorSparse (depth)
open TriplingMersenneSupport (S)
local notation "T" => shortcutStep

theorem cofinal (M width H : ℕ) :
    ∃ J, ∀ L, ∃ i>L, ∃ B k m l n A D C E, L<B ∧ S B ∧ B ≡ 1135 [MOD 3^H] ∧
      Donors k m l n B A D C E ∧ B.log2=depth i+5 ∧
      T^[depth i+15] B=T^[depth i+15] (upper B) ∧
      (∀ u v, T^[u] B=T^[v] (upper B) → depth i+15≤ max u v) ∧
      (∀ u v, T^[u] B=T^[v] (upper B) → max u v≤depth i+15 → M*B<T^[u] B) ∧
      ∀ c X t, 0<c → 196609*c≤B → (X=B ∨ X=upper B) → T^[t] c=X →
        J+width<t ∧ ∀ j, J≤j → j≤J+width → M*B<T^[t-j] c := by
  obtain ⟨J,both⟩ := OriginalPositiveCenterExcursion.paid_pair 196609 M 1135 (by decide) (by decide)
  let h := J+width
  refine ⟨J,?_⟩
  intro L
  let floor := max (max L 2270) (2*M)
  obtain ⟨i,large,B,k,m,l,n,A,D,C,E,big,sparse,_,near,_,_,donors,log,hit,crest,first⟩ :=
    OriginalShiftedDivisorDonorPlacement.cofinal (max H (h+2)) floor L
  have sizes : max L 2270≤floor := le_max_left ..
  have wide : 2*1135≤B := (le_max_right ..).trans (sizes.trans big.le)
  have factor : 2*M≤2^i := ((le_max_right ..).trans large.le).trans Nat.lt_two_pow_self.le
  have atMeeting : M*B<T^[depth i+15] B := by
    have fee := (Nat.mul_le_mul_right B factor).trans_lt crest
    rw [Nat.mul_assoc 2] at fee
    omega
  have place := near.of_dvd (pow_dvd_pow 3 (le_max_right ..))
  refine ⟨i,(le_max_left ..).trans_lt (sizes.trans_lt large),B,k,m,l,n,A,D,C,E,
    (le_max_left ..).trans_lt (sizes.trans_lt big),sparse,
    near.of_dvd (pow_dvd_pow 3 (le_max_left ..)),donors,log,hit,first,?_,?_⟩
  · intro u v equal clock
    have exactTime := first u v equal
    have side : u=depth i+15 ∨ v=depth i+15 := by omega
    rcases side with l|r
    · simpa only [l] using atMeeting
    · rwa [equal,r,←hit]
  intro c X t cp cash arm path
  exact both wide place (Nat.le_add_right J width) cp cash arm path

#print axioms cofinal
end CollatzConjecture.OriginalMeetingDonorExcursions
