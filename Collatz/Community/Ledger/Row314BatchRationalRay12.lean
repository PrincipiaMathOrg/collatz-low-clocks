import Collatz.Community.Ledger.Row314BatchRationalReturns

namespace CollatzConjecture.Row314BatchRationalRay12

open Row314BatchRationalReturns (Chart)
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (Paid Below parent)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

abbrev base : ℕ := 173067324562
abbrev stride : ℕ := 97844723712
abbrev initial : ℕ := 210247968628631160818464
abbrev smaller : ℕ := 59132241176802513980192

def ray (t : ℕ) := base+stride*t
def form (u v : ℕ) : Form := ⟨ray u,stride*v⟩
def chart : Chart := ⟨23,849517306142,102,5,2,form initial (2^80),
  form smaller (9*2^75),2916,16767⟩

theorem valid : chart.Valid := by decide +kernel

private theorem on_ray (u v z : ℕ) : value (form u v) z=ray (u+v*z) := by
  unfold form ray value
  ring

private theorem shield (t : ℕ) : Shield (ray t) :=
  Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray12 t)

def idx (z : ℕ) := (base-82)/288+(stride/288)*(initial+2^80*z)

private theorem address (z : ℕ) : parent (idx z)=value chart.caller z := by
  change parent (idx z)=value (form initial (2^80)) z
  rw [on_ray]
  unfold idx ray parent base stride
  omega

/-- Both rational paths return in five steps with two odd steps. Their
    rational cycles are different, and their physical helper lies on ray 12. -/
theorem paid (extra : ℕ → Prop) (z : ℕ) :
    Paid (Row314BatchShieldCrossed.cost extra) (idx z) := by
  have b := on_ray initial (2^80) z
  have c := on_ray smaller (9*2^75) z
  change value chart.caller z=_ at b
  change value chart.helper z=_ at c
  have congruences (x : ℕ) :
      ray x%10871635968=9992785042 ∧ ray x%576=82 ∧ ray x%9=1 := by
    unfold ray base stride
    omega
  have low := congruences (initial+2^80*z)
  have hi := congruences (smaller+9*2^75*z)
  apply Chart.paid valid z _ (address z) (c ▸ hi.2.2)
  exact Chart.cheaper valid z extra (m:=10871635968) (r:=9992785042) (by decide)
    (b ▸ low.1) (b ▸ low.2.1) (c ▸ hi.2.1) (b ▸ shield _) (c ▸ shield _)

theorem successor_pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ) :
    Below Row314CrossedFloorBatchCriterion.weight P (parent (idx z)) → Q P (parent (idx z)) :=
  Row314CommonRank.pay inv (paid _ z)

#print axioms valid
#print axioms paid
#print axioms successor_pay
end CollatzConjecture.Row314BatchRationalRay12
