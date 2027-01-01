import Collatz.Community.Ledger.IndependentParentEndpoints
import Collatz.Community.Ledger.CommonRankIndependentWall
import Collatz.Community.Ledger.SignedOrbitRatio
namespace CollatzConjecture.ReverseParentMinimum
open Function MixedNamedEvenHelper IndependentParentEndpoints
open private rate lift from Collatz.Community.Ledger.CommonRankIndependentWall
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

private theorem splitpow (t k : ℕ) (bound : k≤a t) : (2:ℕ)^(a t)=2^k*2^(a t-k) := by
  rw [←pow_add];congr 1;omega

theorem limit (t : ℕ) : horizon (B t)<a t := by
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 8≤a t by unfold a;omega)
  have fine : (B t).log2<a t := (Nat.log2_lt (by unfold B;omega)).mpr (by unfold B;omega)
  unfold horizon a at *;omega

private theorem persists {n d k : ℕ} (hd : 0<d) (div : 2^k ∣ n+d)
    (floor : d≤SignedOrbitRatio.neg^[k] d) : n ≤ shortcutStep^[k] n := by
  have paid:=SignedOrbitRatio.ratio hd div
  exact Nat.le_of_mul_le_mul_left
    (by simpa only [Nat.mul_comm n d] using (Nat.mul_le_mul_left n floor).trans paid) hd

theorem low (t : ℕ) :
    shortcutStep^[5] (B t)=3*2^(a t-5)-1 ∧
      least (B t) (horizon (B t))=shortcutStep^[5] (B t) := by
  let u:=(2:ℕ)^(a t-5)
  have pu : 0<u := Nat.two_pow_pos _
  have form : B t=20+2^5*(u-1) := by
    have h:=splitpow t 5 (by unfold a;omega)
    unfold B;change 2^(a t)-12=20+32*(u-1);change 2^(a t)=32*u at h;omega
  have eq : shortcutStep^[5] (B t)=3*u-1 := by
    rw [form,shortcutIterate_add_pow,show shortcutStep^[5] 20=2 by decide,show shortcutSlope 5 20=3 by decide];omega
  refine ⟨eq,le_antisymm (minimal _ _ 5 (by unfold horizon;omega)) ?_⟩
  obtain ⟨j,lim,hj⟩:=attains (B t) (horizon (B t))
  rw [←hj]
  by_cases early : j≤5
  · have table : ∀ i : Fin 6, 2 ≤ shortcutStep^[i.val] 20 ∧ 3≤rate 5 20 i.val := by decide +kernel
    obtain ⟨minval,mincoef⟩:=table ⟨j,by omega⟩
    dsimp only at minval mincoef
    rw [eq,form,lift 5 20 j (u-1) early]
    have slope:=Nat.mul_le_mul_right (u-1) mincoef
    omega
  obtain ⟨k,ek⟩:=Nat.exists_eq_add_of_le (show 5≤j by omega)
  have la:=limit t
  have dv : 2^k ∣ (3*u-1)+1 := by
    have mul : 2^k ∣ u:=pow_dvd_pow 2 (by omega : k≤a t-5)
    rw [Nat.sub_add_cancel (by omega : 1≤3*u)]
    exact mul.trans (dvd_mul_left ..)
  have fixed (r : ℕ) : SignedOrbitRatio.neg^[r] 1=1 := by
    induction r with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply',ih];decide
  have stay:=persists (by decide : 0<1) dv (fixed k).ge
  rw [show j=k+5 by omega,iterate_add_apply,eq]
  exact stay

theorem high (t : ℕ) :
    shortcutStep^[9] (9*B t-1)=729*2^(a t-9)-17 ∧
      least (9*B t-1) (horizon (B t))=shortcutStep^[9] (9*B t-1) := by
  let u:=(2:ℕ)^(a t-9)
  have pu : 0<u := Nat.two_pow_pos _
  have form : 9*B t-1=4499+2^9*(9*(u-1)) := by
    have h:=splitpow t 9 (by unfold a;omega)
    unfold B;change 9*(2^(a t)-12)-1=4499+512*(9*(u-1));change 2^(a t)=512*u at h;omega
  have eq : shortcutStep^[9] (9*B t-1)=729*u-17 := by
    rw [form,shortcutIterate_add_pow,show shortcutStep^[9] 4499=712 by decide,show shortcutSlope 9 4499=81 by decide];omega
  refine ⟨eq,le_antisymm (minimal _ _ 9 (by unfold horizon;omega)) ?_⟩
  obtain ⟨j,lim,hj⟩:=attains (9*B t-1) (horizon (B t))
  rw [←hj]
  by_cases early : j≤9
  · have table : ∀ i : Fin 10, 712 ≤ shortcutStep^[i.val] 4499 ∧ 81≤rate 9 4499 i.val := by decide +kernel
    obtain ⟨minval,mincoef⟩:=table ⟨j,by omega⟩
    dsimp only at minval mincoef
    rw [eq,form,lift 9 4499 j (9*(u-1)) early]
    have slope:=Nat.mul_le_mul_right (9*(u-1)) mincoef
    omega
  obtain ⟨k,ek⟩:=Nat.exists_eq_add_of_le (show 9≤j by omega)
  have la:=limit t
  have dv : 2^k ∣ (729*u-17)+17 := by
    have mul : 2^k ∣ u:=pow_dvd_pow 2 (by omega : k≤a t-9)
    rw [Nat.sub_add_cancel (by omega : 17≤729*u)]
    exact mul.trans (dvd_mul_left ..)
  have stay:=persists (by decide : 0<17) dv (SignedOrbitRatio.seventeen (Or.inr rfl) k)
  rw [show j=k+9 by omega,iterate_add_apply,eq]
  exact stay

theorem cap_gt (t : ℕ) : B t < IndependentParentEndpoints.cap (B t) := by
  obtain ⟨v,h⟩:=high t
  have shape:=splitpow t 9 (by unfold a;omega)
  have pp:=Nat.two_pow_pos (a t-9)
  apply lt_of_lt_of_le _ (le_max_right ..)
  rw [h,v];unfold B;omega

#print axioms low
#print axioms high
#print axioms cap_gt
end CollatzConjecture.ReverseParentMinimum
