import Collatz.Community.Ledger.Row314SmallerPaths
import Collatz.Community.Ledger.OriginalPaidRayResidual

/-! A two-helper path with different ordinary clocks on both sides of a gate.
Each helper is affine, and its stated price is only required at the actual gate. -/
namespace CollatzConjecture.Row314Cell33TwoFloor
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private endpoints_labels mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

def caller : Form := ⟨7373831338946464614010162, 2^392*3^22⟩
def first : Form := ⟨31129325362, 2^297*3^52⟩
def second : Form := ⟨296230376242, 2^267*3^73⟩

def index (z : ℕ) : ℕ := 25603581038008557687535 + (2^387*3^20)*z

theorem caller_index (z : ℕ) : value caller z = 82+288*index z := by
  change 7373831338946464614010162+(2^392*3^22)*z = _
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
    value first z = 31129325362+19327352832*((first.slope/19327352832)*z) := by
  have scale : first.slope = 19327352832*(first.slope/19327352832) := by decide +kernel
  change 31129325362+first.slope*z = _
  conv_lhs => rw [scale]
  rw [Nat.mul_assoc]

theorem second_gate (z : ℕ) :
    value second z = 64302142258+57982058496*(4+(second.slope/57982058496)*z) := by
  have scale : second.slope = 57982058496*(second.slope/57982058496) := by decide +kernel
  change 296230376242+second.slope*z = _
  conv_lhs => rw [scale]
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

private theorem lower_join : endpoint caller 295 = endpoint first 200 := by decide +kernel
private theorem middle_join : endpoint (upper first) 192 = endpoint second 162 := by decide +kernel
private theorem upper_join : endpoint (upper second) 267 = endpoint (upper caller) 392 := by decide +kernel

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
  have l := (endpoints_labels inv (f:=caller) (j:=295) (k:=z) (by decide) (by decide +kernel)).1
  have m := (endpoints_labels inv (f:=first) (j:=200) (k:=z) (by decide) (by decide +kernel)).1
  have n := (endpoints_labels inv (f:=first) (j:=192) (k:=z) (by decide) (by decide +kernel)).2
  have o := (endpoints_labels inv (f:=second) (j:=162) (k:=z) (by decide) (by decide +kernel)).1
  have p := (endpoints_labels inv (f:=second) (j:=267) (k:=z) (by decide) (by decide +kernel)).2
  have r := (endpoints_labels inv (f:=caller) (j:=392) (k:=z) (by decide) (by decide +kernel)).2
  have pos1 : 0<value first z := (by decide : 0<first.constant).trans_le (Nat.le_add_right _ _)
  have pos2 : 0<value second z := (by decide : 0<second.constant).trans_le (Nat.le_add_right _ _)
  have onePaid := below _ pos1 (safe_at valid.2.1 z).2.2 (one.trans_lt ((lower_size z).trans_le minimum))
  have twoPaid := below _ pos2 (safe_at valid.2.2 z).2.2 (two.trans_lt ((upper_size z).trans_le minimum))
  rw [lower_join] at l
  rw [middle_join] at n
  rw [upper_join] at p
  exact l.trans (m.symm.trans (onePaid.trans (n.trans (o.symm.trans (twoPaid.trans (p.trans r.symm))))))

theorem centre_unmerged : ¬ OriginalPaidRayResidual.Merged (value caller 0) := by
  apply not_merged_of_phases (s:=392)
  exact Or.inr (by decide +kernel)

#print axioms caller_index
#print axioms forms_live
#print axioms first_gate
#print axioms second_gate
#print axioms two_helpers
#print axioms centre_unmerged
end CollatzConjecture.Row314Cell33TwoFloor
