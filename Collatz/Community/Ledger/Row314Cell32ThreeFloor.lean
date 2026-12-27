import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.OriginalPaidRayResidual

namespace CollatzConjecture.Row314Cell32ThreeFloor
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private endpoints_labels mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private not_merged_of_phases from Collatz.Community.Ledger.OriginalPaidRayResidual

set_option exponentiation.threshold 4096
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

def caller : Form := ⟨14790700093153121709930802,2^628*3^19⟩
def first : Form := ⟨856723608370,2^419*3^142⟩
def second : Form := ⟨982588990258,2^516*3^81⟩
def third : Form := ⟨3925884588850,2^640*3^4⟩

def index (z : ℕ) : ℕ := 51356597545670561492815+(2^623*3^17)*z

theorem original_chart (z : ℕ) :
    value caller z=117780056455474+158329674399744*(93417106737+(2^584*3^17)*z) := by
  change 14790700093153121709930802+(2^628*3^19)*z=_
  norm_num
  omega

theorem caller_index (z : ℕ) : value caller z=82+288*index z := by
  change 14790700093153121709930802+(2^628*3^19)*z=_
  unfold index
  norm_num
  omega

private theorem valid : Safe caller ∧ Safe first ∧ Safe second ∧ Safe third := by decide +kernel

private theorem live_of_safe {f : Form} (ok : Safe f)
    (residue : f.constant%288=82) (period : f.slope%288=0) (z : ℕ) : Live (value f z) :=
  ThreeRow224Price.live_of_cheap (safe_at ok z).1 (Or.inr (mod_val f z _ _ residue period))

theorem forms_live (z : ℕ) :
    Live (value caller z) ∧ Live (value first z) ∧ Live (value second z) ∧ Live (value third z) :=
  ⟨live_of_safe valid.1 (by decide) (by decide) z, live_of_safe valid.2.1 (by decide) (by decide) z,
    live_of_safe valid.2.2.1 (by decide) (by decide) z, live_of_safe valid.2.2.2 (by decide) (by decide) z⟩

theorem first_gate (z : ℕ) :
    value first z = 102956847922+57982058496*(13+(first.slope/57982058496)*z) := by
  have scale : first.slope = 57982058496*(first.slope/57982058496) := by decide +kernel
  change 856723608370+first.slope*z = _
  conv_lhs => rw [scale]
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

theorem second_gate (z : ℕ) :
    value second z = 132185465650+77309411328*(11+(second.slope/77309411328)*z) := by
  have scale : second.slope = 77309411328*(second.slope/77309411328) := by decide +kernel
  change 982588990258+second.slope*z = _
  conv_lhs => rw [scale]
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

theorem third_gate (z : ℕ) :
    value third z = 678889313074+463856467968*(7+(third.slope/463856467968)*z) := by
  have scale : third.slope = 463856467968*(third.slope/463856467968) := by decide +kernel
  change 3925884588850+third.slope*z = _
  conv_lhs => rw [scale]
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

private theorem join1 : endpoint caller 628 = endpoint (upper first) 419 := by decide +kernel
private theorem join2 : endpoint first 94 = endpoint (upper second) 191 := by decide +kernel
private theorem join3 : endpoint second 88 = endpoint (upper third) 212 := by decide +kernel
private theorem join4 : endpoint third 255 = endpoint (upper caller) 243 := by decide +kernel

private theorem smaller {f : Form} (head : f.constant<caller.constant) (rate : f.slope≤caller.slope)
    (z : ℕ) : value f z < value caller z :=
  Nat.add_lt_add_of_lt_of_le head (Nat.mul_le_mul_right z rate)

private theorem phase_buy {W : ℕ → ℕ} {P : ℕ → Prop} {z : ℕ}
    (below : TriplingAgreementBelowWith W P (value caller z)) {f : Form}
    (ok : Safe f) (pos : 0<f.constant) (cheap : W (value f z)<W (value caller z)) :
    Q P (value f z) := by
  have positive : 0<value f z := pos.trans_le (Nat.le_add_right _ _)
  exact below _ positive (safe_at ok z).2.2 cheap

/-- Each gate is compared with the original caller on this unbounded affine family. -/
theorem three_helpers {W : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (minimum : value caller z ≤ W (value caller z))
    (p1 : W (value first z) ≤ value first z)
    (p2 : W (value second z) ≤ value second z)
    (p3 : W (value third z) ≤ value third z)
    (below : TriplingAgreementBelowWith W P (value caller z)) : Q P (value caller z) := by
  have q1 := phase_buy below valid.2.1 (by decide)
    (p1.trans_lt ((smaller (f:=first) (by decide) (by decide +kernel) z).trans_le minimum))
  have q2 := phase_buy below valid.2.2.1 (by decide)
    (p2.trans_lt ((smaller (f:=second) (by decide) (by decide +kernel) z).trans_le minimum))
  have q3 := phase_buy below valid.2.2.2 (by decide)
    (p3.trans_lt ((smaller (f:=third) (by decide) (by decide +kernel) z).trans_le minimum))
  have b0 := (endpoints_labels inv (f:=caller) (j:=628) (k:=z) (by decide) (by decide +kernel)).1
  have a1 := (endpoints_labels inv (f:=first) (j:=419) (k:=z) (by decide) (by decide +kernel)).2
  have b1 := (endpoints_labels inv (f:=first) (j:=94) (k:=z) (by decide) (by decide +kernel)).1
  have a2 := (endpoints_labels inv (f:=second) (j:=191) (k:=z) (by decide) (by decide +kernel)).2
  have b2 := (endpoints_labels inv (f:=second) (j:=88) (k:=z) (by decide) (by decide +kernel)).1
  have a3 := (endpoints_labels inv (f:=third) (j:=212) (k:=z) (by decide) (by decide +kernel)).2
  have b3 := (endpoints_labels inv (f:=third) (j:=255) (k:=z) (by decide) (by decide +kernel)).1
  have a0 := (endpoints_labels inv (f:=caller) (j:=243) (k:=z) (by decide) (by decide +kernel)).2
  rw [join1] at b0
  rw [join2] at b1
  rw [join3] at b2
  rw [join4] at b3
  calc
    P (value caller z) ↔ P (value (endpoint (upper first) 419) z) := b0
    _ ↔ P (9*value first z-1) := a1.symm
    _ ↔ P (value first z) := q1.symm
    _ ↔ P (value (endpoint (upper second) 191) z) := b1
    _ ↔ P (9*value second z-1) := a2.symm
    _ ↔ P (value second z) := q2.symm
    _ ↔ P (value (endpoint (upper third) 212) z) := b2
    _ ↔ P (9*value third z-1) := a3.symm
    _ ↔ P (value third z) := q3.symm
    _ ↔ P (value (endpoint (upper caller) 243) z) := b3
    _ ↔ P (9*value caller z-1) := a0.symm

/-- The equal-clock ordinary-merger clause does not pay the chosen center. -/
theorem centre_unmerged : ¬ OriginalPaidRayResidual.Merged (value caller 0) := by
  apply not_merged_of_phases (s:=629)
  exact Or.inl (by decide +kernel)

#print axioms original_chart
#print axioms caller_index
#print axioms forms_live
#print axioms first_gate
#print axioms second_gate
#print axioms third_gate
#print axioms three_helpers
#print axioms centre_unmerged
end CollatzConjecture.Row314Cell32ThreeFloor
