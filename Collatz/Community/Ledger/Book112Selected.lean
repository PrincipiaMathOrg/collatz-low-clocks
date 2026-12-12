import Collatz.Community.Ledger.Row314SixWithoutFive
import Collatz.Community.Ledger.Book112Clocks

namespace CollatzConjecture.Book112Selected
open Row314SixWithoutFive
open Book112Clocks
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
private theorem miss0 {v : ℕ} (p : Part0 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss1 {v : ℕ} (p : Part1 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss2 {v : ℕ} (p : Part2 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss3 {v : ℕ} (p : Part3 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss4 {v : ℕ} (p : Part4 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss5 {v : ℕ} (p : Part5 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss6 {v : ℕ} (p : Part6 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss7 {v : ℕ} (p : Part7 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss8 {v : ℕ} (p : Part8 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss9 {v : ℕ} (p : Part9 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss10 {v : ℕ} (p : Part10 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss11 {v : ℕ} (p : Part11 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss12 {v : ℕ} (p : Part12 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss13 {v : ℕ} (p : Part13 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss14 {v : ℕ} (p : Part14 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss15 {v : ℕ} (p : Part15 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss16 {v : ℕ} (p : Part16 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss17 {v : ℕ} (p : Part17 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss18 {v : ℕ} (p : Part18 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss19 {v : ℕ} (p : Part19 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss20 {v : ℕ} (p : Part20 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss21 {v : ℕ} (p : Part21 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss22 {v : ℕ} (p : Part22 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss23 {v : ℕ} (p : Part23 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss24 {v : ℕ} (p : Part24 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss25 {v : ℕ} (p : Part25 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss26 {v : ℕ} (p : Part26 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss27 {v : ℕ} (p : Part27 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss28 {v : ℕ} (p : Part28 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss29 {v : ℕ} (p : Part29 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss30 {v : ℕ} (p : Part30 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss31 {v : ℕ} (p : Part31 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss32 {v : ℕ} (p : Part32 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss33 {v : ℕ} (p : Part33 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss34 {v : ℕ} (p : Part34 v) : v%81≠31 := by
  cases p <;> omega

private theorem miss35 {v : ℕ} (p : Part35 v) : v%81≠31 := by
  cases p <;> omega

theorem off {v : ℕ} (r : v%81=31) : ¬Selected v := by
  intro p
  cases p with
  | of0 h => exact miss0 h r
  | of1 h => exact miss1 h r
  | of2 h => exact miss2 h r
  | of3 h => exact miss3 h r
  | of4 h => exact miss4 h r
  | of5 h => exact miss5 h r
  | of6 h => exact miss6 h r
  | of7 h => exact miss7 h r
  | of8 h => exact miss8 h r
  | of9 h => exact miss9 h r
  | of10 h => exact miss10 h r
  | of11 h => exact miss11 h r
  | of12 h => exact miss12 h r
  | of13 h => exact miss13 h r
  | of14 h => exact miss14 h r
  | of15 h => exact miss15 h r
  | of16 h => exact miss16 h r
  | of17 h => exact miss17 h r
  | of18 h => exact miss18 h r
  | of19 h => exact miss19 h r
  | of20 h => exact miss20 h r
  | of21 h => exact miss21 h r
  | of22 h => exact miss22 h r
  | of23 h => exact miss23 h r
  | of24 h => exact miss24 h r
  | of25 h => exact miss25 h r
  | of26 h => exact miss26 h r
  | of27 h => exact miss27 h r
  | of28 h => exact miss28 h r
  | of29 h => exact miss29 h r
  | of30 h => exact miss30 h r
  | of31 h => exact miss31 h r
  | of32 h => exact miss32 h r
  | of33 h => exact miss33 h r
  | of34 h => exact miss34 h r
  | of35 h => exact miss35 h r

theorem buyer (j : ℕ) : ¬Selected ((B j-946)/4608) := off (by unfold B; omega)
#print axioms buyer
end CollatzConjecture.Book112Selected
