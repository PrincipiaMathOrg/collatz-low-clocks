import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilyWedgeNormalizedPurchase

namespace CollatzConjecture.OneFamilyWedgeJacobiOriginal

open HeightOneSparseJacobiOriginal (Accepts Hits)
open OneFamilyWedgeNormalizedPurchase (buyer frontier)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 16384

/-- Native stride for a fixed shell height 74+k and 84 specified unit bits. -/
def width (k : ℕ) : ℕ := 2^(74+k)*2^84

private theorem physical_index (k s j : ℕ) :
    buyer (s+width k*j) = buyer s + 2^(186+k)*3^16*j := by
  unfold buyer width
  rw [show 186+k = 28+((74+k)+84) by omega, pow_add (2:ℕ) 28 ((74+k)+84),
      pow_add (2:ℕ) (74+k) 84]
  rw [show (11555266180939776:ℕ) = 2^28*3^16 by decide +kernel]
  ring

/-- Read the actual coefficient at physical degree b, starting at buyer s. -/
theorem coefficient_chart (b k s : ℕ) :
    Accepts b (buyer s) (2^(186+k)*3^16) ↔ ∃ j, b = buyer (s+width k*j) := by
  rw [HeightOneSparseJacobiOriginal.actual_membership]
  simp only [physical_index]

/-- Numerical shell and unit conditions at a native start. -/
def Start (k s : ℕ) : Prop :=
  ∃ n t : ℕ, 0 < n ∧ frontier s+1=2^(74+k)*n ∧
    3^(52+k)*n=11135+19342813113834066795298816*t

private theorem lift_start {k s : ℕ} (start : Start k s) (j : ℕ) :
    Start k (s+width k*j) := by
  obtain ⟨n,t,hn,hs,hu⟩ := start
  refine ⟨n+2^84*150094635296999121*j, t+3^(52+k)*150094635296999121*j, by omega, ?_, ?_⟩
  · calc
      frontier (s+width k*j)+1 = (frontier s+1)+150094635296999121*width k*j := by unfold OneFamilyWedgeNormalizedPurchase.frontier; ring
      _ = _ := by rw [hs]; unfold width; ring
  · rw [Nat.mul_add, hu]
    rw [show (2:ℕ)^84=19342813113834066795298816 by decide +kernel]
    ring

/-- An accepted coefficient in one of the licensed variable-height charges. -/
def Reads (b : ℕ) : Prop :=
  ∃ k s : ℕ, Start k s ∧ Accepts b (buyer s) (2^(186+k)*3^16)

/-- The union of coefficient readouts is precisely the union of the original shells. -/
theorem reads_iff (b : ℕ) :
    Reads b ↔ ∃ k s : ℕ, Start k s ∧ b = buyer s := by
  constructor
  · rintro ⟨k,s,start,selected⟩
    obtain ⟨j,eqn⟩ := (coefficient_chart b k s).mp selected
    exact ⟨k,s+width k*j,lift_start start j,eqn⟩
  · rintro ⟨k,s,start,rfl⟩
    exact ⟨k,s,start,(coefficient_chart _ k s).mpr ⟨0, by rw [Nat.mul_zero, Nat.add_zero]⟩⟩

/-- Original Sparse endpoints, under the actual earlier-price premise at this buyer. -/
theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (selected : Reads b) (below : TriplingAgreementBelowWith V P b) : P b ↔ P (9*b-1) := by
  obtain ⟨k,s,⟨n,t,hn,hs,hu⟩,rfl⟩ := (reads_iff b).mp selected
  exact OneFamilyWedgeNormalizedPurchase.original s k n t hn hs hu P inv below

def first74 : ℕ := 47546270480471514492651988643426544378716023119

theorem start74 : Start 0 first74 := by
  exact ⟨377799994631200210762174114514580008322191,126196571754900029727997331124054223862881,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- K=74. Its charge is the first natural physical buyer, including lift j=0. -/
theorem original74 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (coefficient : Accepts b 549409811312807685757376980884977342853011197952247628353012154 (2^186*3^16))
    (below : TriplingAgreementBelowWith V P b) : P b ↔ P (9*b-1) :=
  original inv ⟨0,first74,start74,coefficient⟩ below

/-- The complement left by the old physical books and these additional coefficient tests. -/
theorem remaining : StepOn Residual4 ↔
    StepOn (fun b => (Residual4 b ∧ ¬ Hits b) ∧ ¬ Reads b) := by
  refine HeightOneSparseJacobiOriginal.original_remaining.trans ?_
  constructor
  · intro old P inv b pos src req below
    exact old P inv b pos src req.1 below
  · intro rest P inv b pos src req below
    by_cases selected : Reads b
    · exact original inv selected below
    · exact rest P inv b pos src ⟨req,selected⟩ below

end CollatzConjecture.OneFamilyWedgeJacobiOriginal

#print axioms CollatzConjecture.OneFamilyWedgeJacobiOriginal.coefficient_chart
#print axioms CollatzConjecture.OneFamilyWedgeJacobiOriginal.reads_iff
#print axioms CollatzConjecture.OneFamilyWedgeJacobiOriginal.original
#print axioms CollatzConjecture.OneFamilyWedgeJacobiOriginal.start74
#print axioms CollatzConjecture.OneFamilyWedgeJacobiOriginal.original74
#print axioms CollatzConjecture.OneFamilyWedgeJacobiOriginal.remaining
