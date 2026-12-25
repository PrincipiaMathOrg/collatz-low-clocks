import Collatz.Community.Ledger.Row314SmallerPaths
import Collatz.Community.Ledger.OriginalPaidRayResidual

/-! A two-helper path with different ordinary clocks on both sides of a gate.
Each helper is affine, and its stated price is only required at the actual gate. -/
namespace CollatzConjecture.Row314Cell27TwoFloor
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private endpoints_labels mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

def caller : Form := ⟨228299610910199708560690, 2^566*3^22⟩
def first : Form := ⟨160938906418, 2^419*3^111⟩
def second : Form := ⟨159251309362, 2^588*3^2⟩

def index (z : ℕ) : ℕ := 792706982327082321391 + (2^561*3^20)*z

theorem caller_index (z : ℕ) : value caller z = 82+288*index z := by
  change 228299610910199708560690+(2^566*3^22)*z = _
  unfold index
  norm_num
  omega

private theorem valid : Safe caller ∧ Safe first ∧ Safe second := by decide +kernel

private theorem live_of_safe {f : Form} (ok : Safe f)
    (residue : f.constant%288=82) (period : f.slope%288=0) (z : ℕ) : Live (value f z) :=
  ThreeRow224Price.live_of_cheap (safe_at ok z).1 (Or.inr (mod_val f z _ _ residue period))

theorem forms_live (z : ℕ) : Live (value caller z) ∧ Live (value first z) ∧ Live (value second z) :=
  ⟨live_of_safe valid.1 (by decide) (by decide) z,
    live_of_safe valid.2.1 (by decide) (by decide) z,
    live_of_safe valid.2.2 (by decide) (by decide) z⟩

theorem first_gate (z : ℕ) :
    value first z = 102956847922+57982058496*(1+(first.slope/57982058496)*z) := by
  have scale : first.slope = 57982058496*(first.slope/57982058496) := by decide +kernel
  change 160938906418+first.slope*z = _
  conv_lhs => rw [scale]
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

theorem second_gate (z : ℕ) :
    value second z = 14296163122+9663676416*(15+(second.slope/9663676416)*z) := by
  have scale : second.slope = 9663676416*(second.slope/9663676416) := by decide +kernel
  change 159251309362+second.slope*z = _
  conv_lhs => rw [scale]
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

private theorem lower_join : endpoint caller 566 = endpoint (upper first) 419 := by decide +kernel
private theorem middle_join : endpoint first 149 = endpoint (upper second) 318 := by decide +kernel
private theorem upper_join : endpoint second 317 = endpoint (upper caller) 295 := by decide +kernel

private theorem lower_size (z : ℕ) : value first z < value caller z := by
  apply Nat.add_lt_add_of_lt_of_le (by decide +kernel)
  exact Nat.mul_le_mul_right z (by decide +kernel)

private theorem upper_size (z : ℕ) : value second z < value caller z := by
  apply Nat.add_lt_add_of_lt_of_le (by decide +kernel)
  exact Nat.mul_le_mul_right z (by decide +kernel)

theorem two_helpers {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (minimum : value caller z ≤ W (value caller z))
    (one : W (value first z) ≤ value first z) (two : W (value second z) ≤ value second z)
    (below : TriplingAgreementBelowWith W P (value caller z)) : Q P (value caller z) := by
  have l := (endpoints_labels inv (f:=caller) (j:=566) (k:=z) (by decide) (by decide +kernel)).1
  have m := (endpoints_labels inv (f:=first) (j:=419) (k:=z) (by decide) (by decide +kernel)).2
  have n := (endpoints_labels inv (f:=first) (j:=149) (k:=z) (by decide) (by decide +kernel)).1
  have o := (endpoints_labels inv (f:=second) (j:=318) (k:=z) (by decide) (by decide +kernel)).2
  have p := (endpoints_labels inv (f:=second) (j:=317) (k:=z) (by decide) (by decide +kernel)).1
  have r := (endpoints_labels inv (f:=caller) (j:=295) (k:=z) (by decide) (by decide +kernel)).2
  have pos1 : 0<value first z := (by decide : 0<first.constant).trans_le (Nat.le_add_right _ _)
  have pos2 : 0<value second z := (by decide : 0<second.constant).trans_le (Nat.le_add_right _ _)
  have onePaid := below _ pos1 (safe_at valid.2.1 z).2.2 (one.trans_lt ((lower_size z).trans_le minimum))
  have twoPaid := below _ pos2 (safe_at valid.2.2 z).2.2 (two.trans_lt ((upper_size z).trans_le minimum))
  rw [lower_join] at l
  rw [middle_join] at n
  rw [upper_join] at p
  exact l.trans (m.symm.trans (onePaid.symm.trans (n.trans (o.symm.trans (twoPaid.symm.trans (p.trans r.symm))))))

theorem centre_unmerged : ¬ OriginalPaidRayResidual.Merged (value caller 0) := by
  apply not_merged_of_phases (s:=566)
  exact Or.inl (by decide +kernel)

#print axioms caller_index
#print axioms forms_live
#print axioms first_gate
#print axioms second_gate
#print axioms two_helpers
#print axioms centre_unmerged
end CollatzConjecture.Row314Cell27TwoFloor
