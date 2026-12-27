import Collatz.Community.Ledger.TriplingProfile214Core
import Collatz.Community.Ledger.TriplingBinarySurvivalRays

/-! A literal, single-fee comparison from TSV row 4955 of Anton's original
one-family certificate. The lower fee is available from the original
requesting source when that source survives. Row 564 supplies a different
retained requesting source in the revised fixed policy at the displayed point.
The comparison below takes its single physical fee as an explicit hypothesis. -/

namespace CollatzConjecture.TriplingOneFamily4955SingleFee
open TriplingProfile214 TriplingAffineRoute TriplingBinarySurvivalRays
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

def parent : Form := (241250122,150994944)
def fee : Form := (180937594,113246208)
def source : Form := (795135,497664)
def upper : Form := (2171251097,1358954496)
def buys (x : Form) : Bool := decide (x=fee)

/-- HOHHHODDIDGOHOOOHHOHHOHHHHHHOOOHODDIIIIIIDDDDDDIDDIDDIIDI -/
def word : List ℕ := [1, 2, 1, 1, 1, 2, 0, 0, 3, 0, 4, 2, 1, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 0, 0, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 3, 3, 0, 3]

theorem checked_word : follow buys parent word = some upper := by decide +kernel

theorem single_fee {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (peer : Q P (value fee t)) : Q P (value parent t) := by
  have gate : ∀ c : Form, 0 < value c t → value c t % 9 = 1 → buys c = true →
      (P (value c t) ↔ P (9*value c t-1)) := by
    intro c _ _ good
    have eq : c=fee := of_decide_eq_true good
    simpa only [eq,Q] using peer
  have e : value upper t = 9*value parent t-1 := by
    simp only [value,upper,parent]
    omega
  unfold Q
  rw [← e]
  exact walk_label hp gate word parent upper checked_word

theorem strict_price (t : ℕ) :
    value fee t < value parent t ∧ value parent t < 1769481*value fee t := by
  simp only [value,fee,parent]
  omega

/-- In original row 4955, the R prefix reaches 9C-1 and the later G prefix
reaches B. The second prefix requires just that same C. -/
theorem original_records :
    follow buys source [2, 2, 2, 2, 2, 2, 0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 3, 3, 2, 0, 0, 3, 3, 2, 0, 0, 3, 3, 3, 0, 3] = some (1628438345,1019215872) ∧
    follow buys source [2, 2, 2, 2, 2, 2, 0, 0, 3, 2, 0, 0, 3, 2, 0, 0, 3, 3, 2, 0, 0, 3, 3, 2, 0, 0, 3, 3, 3, 0, 3, 5, 1, 2, 1, 1, 3, 0, 3, 2, 0, 0, 3, 0] = some parent := by decide +kernel

/-- The original row 564 begins its first G at its displayed affine fee. -/
theorem retained_record564 :
    follow (fun _ => false) (107823,82944) [2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 0, 0, 3, 0] = some (1228186,944784) := by
  decide +kernel

theorem retained_fee_formula (z : ℕ) :
    value fee (238+2187*z) = 1228186+944784*(28718+262144*z) := by
  simp only [fee,value]
  ring

private theorem finite_survival (n : ℕ)
    (checked : ∀ i : Fin (n.size+1), n ≤ shortcutStep^[i.val] n) : Survives n := by
  intro i hi
  exact checked ⟨i, by omega⟩

/-- Both original sources at the first independently un-replaced retained
cofee example meet the literal bit-length test. -/
theorem original_and_retained_at238 :
    Survives (value source 238) ∧ Survives (107823+82944*28718) :=
  ⟨finite_survival _ (by decide +kernel), finite_survival _ (by decide +kernel)⟩

/-- The two actual original requesters of the target at t = 486. -/
theorem two_sources_at486 :
    Survives (value source 486) ∧ Survives (14959+13824*499299) :=
  ⟨finite_survival _ (by decide +kernel), finite_survival _ (by decide +kernel)⟩

#print axioms single_fee
#print axioms strict_price
#print axioms original_records
#print axioms retained_record564
#print axioms retained_fee_formula
#print axioms original_and_retained_at238
#print axioms two_sources_at486
end CollatzConjecture.TriplingOneFamily4955SingleFee
