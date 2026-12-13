import Collatz.Community.Ledger.OneFamilySourceArmPayment
import Collatz.Community.Ledger.SparseMixedPhase
import Collatz.Community.Ledger.ForwardFreeHalving

namespace CollatzConjecture.OneFamilyKraftSuffixArmOmission

open Function SparseReverseBlocks TriplingOneFamilySparseRequests
open OneFamilyRetainedSource OneFamilySourceArmPayment

set_option maxHeartbeats 750000
set_option maxRecDepth 4096

-- Keep E abstract here: this theorem is opaque when the caller specializes
-- E to4*N+80. No congruence tactic unfolds that specialized power/iteration.
private theorem upper_power_normalization (E a : ℕ) (positive : 0<a) :
    shortcutStep^[E+22] (2^(E+22)*a-1)=3^22*(3^E*a)-1 := by
  have algebra : (3:ℕ)^(E+22)*a=3^22*(3^E*a) := by
    calc
      (3:ℕ)^(E+22)*a=(3^E*3^22)*a :=
        congrArg (fun n : ℕ => n*a) (pow_add (3:ℕ) E 22)
      _ = 3^22*(3^E*a) :=
        (Nat.mul_assoc (3^E) (3^22) a).trans
          (Nat.mul_left_comm (3^E) (3^22) a)
  exact (ForwardFreeHalving.iterate_pow_two (E+22) a positive).trans
    (congrArg (fun n : ℕ => n-1) algebra)

/-- The original Kraft height is H=4N+100. The cheaper upper donor is
`2^(H-20)*a-1`; the suffix compares its endpoint with the original upper arm.
All original request occurrences at the buyer are paid at their own source. -/
theorem arms_and_omission {N k a r : ℕ}
    (address : 17+243*k = 2^(4*N+100)*a)
    (suffix : shortcutStep^[r] (3^(4*N+80)*a-1) =
      shortcutStep^[r] (3^22*(3^(4*N+80)*a)-1)) :
    (∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t : ℕ,
      parent q t=10+144*k →
      OneFamilySourceArmPayment.ArmPaid (source q t) (10+144*k)) ∧
    ¬ OneFamilySourceArmPayment.Support (10+144*k) := by
  let E := 4*N+80
  let d := 2^E*a-1
  have ap : 0<a := by
    by_contra h
    have zero : a=0 := by omega
    simp only [zero,mul_zero] at address
    omega
  have height_factor : 2^(4*N+100)*a = 1048576*(2^E*a) := by
    dsimp [E]
    rw [show 4*N+100=(4*N+80)+20 by omega,pow_add]
    norm_num
    ring
  have scaled : 1048576*(2^E*a)=17+243*k := (address.trans height_factor).symm
  have two : 2≤2^E := by
    calc
      2 = (2:ℕ)^1 := rfl
      _ ≤ 2^E := Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega)
  have product : 2≤2^E*a := by
    have h := Nat.mul_le_mul_left (2^E) (show 1≤a by omega)
    simp only [mul_one] at h
    omega
  have dp : 0<d := by dsimp [d]; omega
  have du : d%3≠0 := by dsimp [d]; omega
  have price : 196609*d≤10+144*k := by dsimp [d]; omega
  have upper_two : shortcutStep^[2] (9*(10+144*k)-1)=4*(17+243*k)-1 := by
    rw [show 9*(10+144*k)-1=89+2^2*(324*k) by omega,
      shortcutIterate_add_pow,
      show shortcutStep^[2] 89=67 by decide,
      show shortcutSlope 2 89=3 by decide]
    omega
  have power_upper : 4*(17+243*k)=2^(E+22)*a := by
    rw [address]
    dsimp [E]
    rw [show 4*N+80+22=(4*N+100)+2 by omega,pow_add]
    ring
  have upper_iter : shortcutStep^[E+24] (9*(10+144*k)-1) =
      3^22*(3^E*a)-1 := by
    rw [show E+24=(E+22)+2 by omega,iterate_add_apply,upper_two,power_upper]
    exact upper_power_normalization E a ap
  have donor_iter : shortcutStep^[E] d=3^E*a-1 :=
    ForwardFreeHalving.iterate_pow_two E a ap
  have upper_meet : shortcutStep^[r+(E+24)] (9*(10+144*k)-1) =
      shortcutStep^[r+E] d := by
    rw [iterate_add_apply shortcutStep r (E+24) (9*(10+144*k)-1),
      iterate_add_apply shortcutStep r E d,upper_iter,donor_iter]
    exact suffix.symm
  have phase : 2^77∣tower k := by
    change 2^77∣17+243*k
    refine ⟨2^(4*N+23)*a,?_⟩
    rw [address,←mul_assoc,←pow_add]
    congr 2 <;> omega
  obtain ⟨i,lower_pos,lower_price⟩ := SparseMixedPhase.deep phase
  dsimp [buyer] at lower_pos lower_price
  have lower_unit : (shortcutStep^[i] (10+144*k))%3≠0 :=
    OneFamilyRetainedSource.iterate_unit (by omega) i
  have paid : ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t : ℕ,
      parent q t=10+144*k → ArmPaid (source q t) (10+144*k) := by
    intro q mem t eq
    obtain ⟨_,bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds q mem
    obtain ⟨_,_,budget⟩ := bounds t
    rw [eq] at budget
    have left_lt : shortcutStep^[i] (10+144*k)<source q t := by omega
    have right_lt : d<source q t := by omega
    exact ⟨⟨shortcutStep^[i] (10+144*k),
      ⟨lower_pos,left_lt,Or.inr (Or.inl lower_unit)⟩,i,0,rfl⟩,
      ⟨d,⟨dp,right_lt,Or.inr (Or.inl du)⟩,r+(E+24),r+E,upper_meet⟩⟩
  refine ⟨paid,?_⟩
  rintro ⟨q,member,t,_,atParent,_,_,_,_,_,_,_,_,_,unpaid⟩
  exact unpaid (paid q member t atParent)

private theorem suffix_cylinder {z : ℕ} (phase : z%2^115=8220) :
    shortcutStep^[115] (z-1)=shortcutStep^[115] (3^22*z-1) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ,z=8220+2^115*t :=
    ⟨z/2^115,by have h := Nat.mod_add_div z (2^115); omega⟩
  have left_base : shortcutStep^[115] 8219=20 := by decide +kernel
  have right_base : shortcutStep^[115] 257952309985979=20 := by decide +kernel
  have slopes : shortcutSlope 115 8219 =
      shortcutSlope 115 257952309985979*3^22 := by decide +kernel
  rw [show 8220+2^115*t-1=8219+2^115*t by omega,
    show 3^22*(8220+2^115*t)-1=257952309985979+2^115*(3^22*t) by
      norm_num
      omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,left_base,right_base,slopes]
  ring

/-- A concrete whole dyadic suffix cylinder discharges the suffix premise.
No liveness, Keep, or original-support membership is asserted. -/
theorem cylinder_arms_and_omission {N k a : ℕ}
    (address : 17+243*k = 2^(4*N+100)*a)
    (phase : (3^(4*N+80)*a)%2^115=8220) :
    (∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t : ℕ,
      parent q t=10+144*k →
      OneFamilySourceArmPayment.ArmPaid (source q t) (10+144*k)) ∧
    ¬ OneFamilySourceArmPayment.Support (10+144*k) :=
  arms_and_omission address (suffix_cylinder phase)

#print axioms arms_and_omission
#print axioms cylinder_arms_and_omission
end CollatzConjecture.OneFamilyKraftSuffixArmOmission
