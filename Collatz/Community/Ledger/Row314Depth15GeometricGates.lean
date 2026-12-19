import Collatz.Community.Ledger.Row314Depth15ReverseSquareContacts
import Collatz.Community.Ledger.Row314Ray40ThreeGates

set_option maxHeartbeats 50000000

namespace CollatzConjecture.Row314Depth15GeometricGates

open ThreeHeightSixGateCertificates (Avoids value)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CommonRank (Guard parent)
open Row314Depth15ReverseSquareContacts (base parentStep physical)

abbrev index (v : ℕ) := 440167633289216+641959232274432*v

theorem address (v : ℕ) : parent (index v)=physical v := by
  unfold parent index physical base parentStep
  ring

theorem guard (v : ℕ) : Guard (index v) := by
  intro hit
  rcases hit with one|two|⟨g,w,eq,_⟩
  · change (2:ℕ)^6∣46+162*(440167633289216+641959232274432*v) at one
    norm_num at one
    omega
  · change (2:ℕ)^7∣56+216*(440167633289216+641959232274432*v) at two
    norm_num at two
    omega
  · have div : 64∣(4:ℕ)^(g+11) := by
      refine ⟨4^(g+8),?_⟩
      rw [show g+11=3+(g+8) by omega,pow_add]
      rfl
    change 3*parent (index v)=278+4^(g+11)*w at eq
    have bad := congrArg (fun n : ℕ => n%64) eq
    rw [address] at bad
    have residue : (3*physical v)%64=54 := by unfold physical base parentStep; omega
    rw [residue,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left div w)] at bad
    norm_num at bad

private theorem no_chart (v m r : ℕ) (mem : (m,r)∈Row314BatchShieldGeometry.charts) :
    physical v % m ≠ r := by
  have checked : Row314BatchShieldGeometry.charts.all
      (fun item => decide (Avoids base parentStep item.1 item.2))=true := by decide +kernel
  exact avoids_at (of_decide_eq_true (List.all_eq_true.mp checked (m,r) mem)) v

theorem no_ray_cut (v : ℕ) : ¬Row314BatchFloorRay16.Cut (physical v) := by
  rintro ⟨_,_,m,r,mem,eq⟩
  exact no_chart v m r mem eq

theorem no_scale_cut (v : ℕ) :
    ¬((physical v)%576=82 ∧ Row314BatchFloorAllScales.Covered (physical v) ∧
      ∃ m r, (m,r) ∈ Row314BatchShieldGeometry.charts ∧ physical v%m=r) := by
  rintro ⟨_,_,m,r,mem,eq⟩
  exact no_chart v m r mem eq

private theorem avoids_ray (v a d : ℕ) (away : Avoids base parentStep d (a%d)) :
    ∀ z, physical v≠a+d*z := by
  intro z eq
  apply avoids_at away v
  change physical v%d=a%d
  rw [eq,Nat.add_mul_mod_self_left]

theorem no_quarter (v : ℕ) : ¬Row314BatchJointFrontier.Quarter (physical v) := by
  rintro ⟨z,eq,_⟩
  exact avoids_ray v _ _ (by decide +kernel) z eq

theorem no_special_caller (v : ℕ) (z : ℕ) :
    physical v≠value Row314FloorTerminalAudit.caller z :=
  avoids_ray v _ _ (by decide +kernel) z

theorem no_ray40_caller (v : ℕ) (z : ℕ) :
    physical v≠value Row314Ray40Expanded.caller z :=
  avoids_ray v _ _ (by decide +kernel) z

theorem no_nested (v : ℕ) : ¬Row314NestedPhysicalFamilies.Whole (physical v) := by
  rintro (⟨z,eq⟩|⟨z,eq⟩)
  · exact avoids_ray v 460135862761352914 547187354725515264 (by decide +kernel) z eq
  · exact avoids_ray v 194437884514605082346386 306354878664883681886208 (by decide +kernel) z eq

#print axioms guard
#print axioms no_ray_cut
#print axioms no_scale_cut
#print axioms no_nested
end CollatzConjecture.Row314Depth15GeometricGates
