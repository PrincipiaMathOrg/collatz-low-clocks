import Collatz.Community.Ledger.Row224Clock33Application
import Collatz.Community.Ledger.Row224NewWholeClass

namespace CollatzConjecture.Row224NewWholeClassIntegration

open Function TriplingNineStackedThree
open Row224NewWholeClass (roots19 roots21)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def remainingRoots19 : List ℕ :=
  Row224FiveMoreRootsIntegration.remainingRoots19.filter (fun r => !roots19.contains r)

def remainingRoots21 : List ℕ :=
  Row224FiveMoreRootsIntegration.remainingRoots21.filter (fun r => !roots21.contains r)

theorem root_counts19 : (Row224FiveMoreRootsIntegration.remainingRoots19.length,
    remainingRoots19.length) = (167, 164) := by decide +kernel

theorem root_counts21 : (Row224FiveMoreRootsIntegration.remainingRoots21.length,
    remainingRoots21.length) = (61, 56) := by decide +kernel

/-- A physical row-224 value lies at exact height j with a selected cofactor. -/
def Selected (j modulus : ℕ) (roots : List ℕ) (b : ℕ) : Prop :=
  let a := 56+72*(b/288)
  b%288=244 ∧ a%2^j=0 ∧ (a/2^j)%2=1 ∧ (a/2^j)%modulus ∈ roots

instance (j modulus : ℕ) (roots : List ℕ) (b : ℕ) : Decidable (Selected j modulus roots b) := by
  unfold Selected
  infer_instance

private theorem selected_data {j modulus b : ℕ} {roots : List ℕ}
    (hit : Selected j modulus roots b) :
    ∃ k n, b=244+288*k ∧ 56+72*k=2^j*n ∧ n%modulus ∈ roots := by
  obtain ⟨row, fac, _, root⟩ := hit
  have form := Nat.mod_add_div b 288
  have a := Nat.mod_add_div (56+72*(b/288)) (2^j)
  rw [row] at form
  rw [fac, Nat.zero_add] at a
  exact ⟨b/288, (56+72*(b/288))/2^j, form.symm, a.symm, root⟩

abbrev New19 := Selected 19 75497472 roots19
abbrev New21 := Selected 21 9663676416 roots21

def Remaining (extra : List ℕ) (b : ℕ) : Prop :=
  Row224Clock33Application.Remaining extra b ∧ ¬New19 b ∧ ¬New21 b

instance (extra : List ℕ) (b : ℕ) : Decidable (Remaining extra b) := by
  unfold Remaining
  infer_instance

/-- Each selected root has a physical witness in the immediately preceding
residual. The explicit cofactor also identifies the class made whole. -/
theorem strict19 (r : ℕ) (root : r ∈ roots19) :
    ∃ b, Row224Clock33Application.Remaining [] b ∧ New19 b ∧
      ((56+72*(b/288))/2^19)%75497472=r := by
  simp [roots19] at root
  rcases root with rfl | rfl | rfl
  · exact ⟨82422052193042452, by decide +kernel⟩
  · exact ⟨2407253581758484, by decide +kernel⟩
  · exact ⟨323425152373096468, by decide +kernel⟩

theorem strict21 (r : ℕ) (root : r ∈ roots21) :
    ∃ b, Row224Clock33Application.Remaining [] b ∧ New21 b ∧
      ((56+72*(b/288))/2^21)%9663676416=r := by
  simp [roots21] at root
  rcases root with rfl | rfl | rfl | rfl | rfl
  · exact ⟨43873242085509300244, by decide +kernel⟩
  · exact ⟨258144590362868449300, by decide +kernel⟩
  · exact ⟨33141047285950447636, by decide +kernel⟩
  · exact ⟨97644418986999283732, by decide +kernel⟩
  · exact ⟨171784643289527877652, by decide +kernel⟩

theorem collatz_of_remaining (extra : List ℕ)
    (cb : ∀ b, Remaining extra b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n > 0, ∃ m : ℕ, collatzStep^[m] n = 1 := by
  apply Row224Clock33Application.collatz_of_remaining extra
  intro b prior below
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
    (reachesOne_iff_shortcut x).trans
      ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
  by_cases h19 : New19 b
  · obtain ⟨k, n, rfl, height, root⟩ := selected_data h19
    exact Row224NewWholeClass.callback19 hp k n height root below
  by_cases h21 : New21 b
  · obtain ⟨k, n, rfl, height, root⟩ := selected_data h21
    exact Row224NewWholeClass.callback21 hp k n height root below
  exact cb b ⟨prior, h19, h21⟩ below

#print axioms root_counts19
#print axioms root_counts21
#print axioms strict19
#print axioms strict21
#print axioms collatz_of_remaining

end CollatzConjecture.Row224NewWholeClassIntegration
