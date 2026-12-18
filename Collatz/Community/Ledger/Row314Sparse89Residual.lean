import Collatz.Community.Ledger.Row314Sparse89
import Collatz.Community.Ledger.Row314Packed89

namespace CollatzConjecture.Row314Sparse89Residual
open Row314SparseTransport (Relay Transfer)
open Row314Sparse89 (B C)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open SparseReversePaid (Paid)
open private affine_run Prefix prefix_ge from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

theorem transfer (t : ℕ) : Transfer (B t) (C t) :=
  Row314Sparse89.transfer (t:=t) (fun s => Row314Incoming89.sources (t:=t) s)

theorem payment (t : ℕ) : Paid (B t) ∧ (S (B t) → S (C t) ∧ V (C t)<V (B t)) :=
  ⟨(transfer t).paid, (transfer t).price⟩

abbrev A (t : ℕ) := 270650026+322486272*t
abbrev D (t : ℕ) := 253448218+301989888*t

theorem low (t : ℕ) : shortcutStep^[14] (A t)=shortcutStep^[25] (D t) := by
  unfold A D
  rw [affine_run 14 270650026 322486272 t (by decide),
      affine_run 25 253448218 301989888 t (by decide),
      show shortcutStep^[14] 270650026=shortcutStep^[25] 253448218 by decide +kernel,
      show shortcutSlope 14 270650026*(322486272/2^14)=
        shortcutSlope 25 253448218*(301989888/2^25) by decide +kernel]

theorem high (t : ℕ) : 9*A t-1=shortcutStep^[11] (9*D t-1) := by
  rw [show 9*D t-1=2281033961+2717908992*t by unfold D; omega,
      affine_run 11 2281033961 2717908992 t (by decide),
      show shortcutStep^[11] 2281033961=2435850233 by decide +kernel,
      show shortcutSlope 11 2281033961*(2717908992/2^11)=2902376448 by decide +kernel]
  unfold A
  omega

theorem relay (t : ℕ) : Relay (4*A t-1) (4*D t-1) := by
  rw [show 4*A t-1=1082600103+1289945088*t by unfold A; omega,
      show 4*D t-1=1013792871+1207959552*t by unfold D; omega]
  refine ⟨by omega,13,2,by decide,?_,?_⟩
  · have ok : Prefix 13 1013792871 1207959552 := by unfold Prefix; decide +kernel
    exact fun i le _ => prefix_ge ok t i le
  rw [affine_run 13 1013792871 1207959552 t (by decide),
      affine_run 2 1082600103 1289945088 t (by decide),
      show shortcutStep^[13] 1013792871=shortcutStep^[2] 1082600103 by decide +kernel,
      show shortcutSlope 13 1013792871*(1207959552/2^13)=
        shortcutSlope 2 1082600103*(1289945088/2^2) by decide +kernel]

theorem transfer881 (t : ℕ) : Transfer (A t) (D t) := by
  refine ⟨by unfold D A; omega,⟨by unfold A; omega,by unfold A; omega⟩,
      ?_,⟨14,25,low t⟩,⟨0,11,high t⟩⟩
  intro s
  have e : D t=154+144*(1760056+2097152*t) := by unfold D; omega
  rw [e]
  apply Row314SparseTransport.support
  rw [←e]
  exact (relay t).preserve (Row314Incoming881.sources (t:=t) s)

theorem payment881 (t : ℕ) : Paid (A t) ∧ (S (A t) → S (D t) ∧ V (D t)<V (A t)) :=
  ⟨(transfer881 t).paid, (transfer881 t).price⟩

def Remaining : Prop :=
  ∀ b, Row314SparseTransport.Old b → (∀ t, b≠B t) → (∀ t, b≠A t) → Paid b

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining := by
  refine (show (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ n, 0<n → ReachesOne n from
    ⟨fun x => collatz_of_open_steps x.1 x.2,open_steps_of_collatz⟩).trans
      (SparseLinearPurchase.collatz_iff.trans ⟨?_,?_⟩)
  · rintro solve b ⟨p,s,a,d,e,f,g,h⟩ _ _
    exact solve b p s a d e f g h
  intro solve b p s a d e f g h
  by_cases addr : ∃ t, b=B t
  · obtain ⟨t,rfl⟩ := addr
    exact (payment t).1
  by_cases addr2 : ∃ t, b=A t
  · obtain ⟨t,rfl⟩ := addr2
    exact (payment881 t).1
  exact solve b ⟨p,s,a,d,e,f,g,h⟩ (fun t eq => addr ⟨t,eq⟩) (fun t eq => addr2 ⟨t,eq⟩)

#print axioms transfer
#print axioms payment
#print axioms relay
#print axioms transfer881
#print axioms payment881
#print axioms open_steps_iff
end CollatzConjecture.Row314Sparse89Residual

namespace CollatzConjecture.Row314Sparse89Cofinal
open private binaryPower binaryPower_spec affine_run Prefix prefix_ge odd_run survives from
  Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
open Row314Sparse89 (U B C at_live)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open SparseReversePaid (Paid)
open OneFamilyRetainedSource (live)

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

abbrev top (t : ℕ) := 931385618+7625597484987*t

theorem prefix_ok : Prefix 22 90750567 743008370688 := by
  unfold Prefix
  decide +kernel

theorem top_eq (t : ℕ) : shortcutStep^[22] (U t)=top t := by
  unfold U top
  rw [affine_run 22 90750567 743008370688 t (by decide),
    show shortcutStep^[22] 90750567=931385618 by decide +kernel,
    show shortcutSlope 22 90750567*(743008370688/2^22)=7625597484987 by decide +kernel]

private abbrev modulus : ℕ := 847288609443
private abbrev target : ℕ := 103487291
private abbrev base : ℕ := 490335587529
private abbrev period : ℕ := 564859072962

private theorem powers (k : ℕ) : 2^(base+period*k) ≡ target [MOD modulus] := by
  have a := binaryPower_spec modulus 41 base (by decide)
  have d := binaryPower_spec modulus 41 period (by decide)
  rw [show binaryPower modulus 41 base=target by decide +kernel] at a
  rw [show binaryPower modulus 41 period=1 by decide +kernel] at d
  rw [pow_add,pow_mul]
  simpa only [one_pow,mul_one] using a.symm.mul (d.symm.pow k)

theorem parameters (M : ℕ) : ∃ t h, M<t ∧ top t+1=9*2^h := by
  let k := target+modulus*(M+1)
  let h := base+period*k
  have eq := powers k
  change 2^h%modulus=target%modulus at eq
  rw [show target%modulus=target by decide] at eq
  have z := Nat.mod_add_div (2^h) modulus
  rw [eq] at z
  have ge : k ≤ 2^h := by
    apply le_trans (b:=h) _ (Nat.lt_two_pow_self.le)
    dsimp [h,base,period]
    omega
  refine ⟨2^h/modulus,h,?_,?_⟩
  · dsimp [k,modulus,target] at ge
    dsimp [modulus,target] at z ⊢
    omega
  unfold top
  dsimp [modulus,target] at z ⊢
  omega

theorem survives_shape {t h : ℕ} (shape : top t+1=9*2^h) : live (U t) := by
  have early (i : ℕ) (le : i≤22) : U t ≤ shortcutStep^[i] (U t) :=
    prefix_ge prefix_ok t i le
  have low := early 22 le_rfl
  rw [top_eq] at low
  have horizon : Nat.size (U t) ≤ h+22 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    change U t < 2^h*4194304
    omega
  apply survives
  intro i hi
  by_cases small : i≤22
  · exact early i small
  let z := i-22
  have hz : z≤h := by dsimp [z]; omega
  have clock : i=z+22 := by dsimp [z]; omega
  let v := 9*2^(h-z)
  have vp : 0<v := by unfold v; positivity
  have form : 2^z*v=9*2^h := by
    unfold v
    rw [←Nat.mul_assoc,Nat.mul_comm (2^z) 9,Nat.mul_assoc,←pow_add,
      Nat.add_sub_of_le hz]
  have eq : top t=2^z*v-1 := by omega
  rw [clock,Function.iterate_add_apply,top_eq,eq,odd_run z _ vp]
  have ge := Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2≤3) z)
  omega

theorem cofinal (M : ℕ) :
    ∃ t, M<t ∧ S (B t) ∧ S (C t) ∧ V (C t)<V (B t) ∧ Paid (B t) := by
  obtain ⟨t,h,lt,shape⟩ := parameters M
  exact ⟨t,lt,at_live (survives_shape shape)⟩

#print axioms prefix_ok
#print axioms top_eq
#print axioms parameters
#print axioms survives_shape
#print axioms cofinal
end CollatzConjecture.Row314Sparse89Cofinal
