import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row224GradeZeroTariffReceipt
open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private label endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def parent : Form := ⟨37088055028,235092492288⟩
def helper : Form := ⟨6244499366452,39582418599936⟩

theorem parent_class (u : ℕ) : value parent u = 244+576*(64388984+408146688*u) := by
  change 37088055028+235092492288*u = _
  omega

theorem helper_class (u : ℕ) : value helper u = 244+576*(10841144733+68719476736*u) := by
  change 6244499366452+39582418599936*u = _
  omega

theorem cost (u : ℕ) : value helper u < 169 * value parent u := by
  change 6244499366452+39582418599936*u < 169*(37088055028+235092492288*u)
  omega

private theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a b : Form} {i j : ℕ} (da : 2^i ∣ a.slope) (db : 2^j ∣ b.slope)
    (same : endpoint a i = endpoint b j) (u : ℕ) :
    P (value a u) ↔ P (value b u) := by
  have ha := label inv i (value a u)
  have hb := label inv j (value b u)
  rw [endpoint_value _ _ _ da,same] at ha
  rw [endpoint_value _ _ _ db] at hb
  exact ha.trans hb.symm

theorem comparison {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (paid : P (value helper u) ↔ P (9*value helper u-1)) :
    P (value parent u) ↔ P (9*value parent u-1) := by
  have lo := transport inv (by decide : 2^6 ∣ parent.slope) (by decide : 2^34 ∣ helper.slope)
    (by decide +kernel : endpoint parent 6 = endpoint helper 34) u
  have hi := transport inv (by decide : 2^4 ∣ (upper parent).slope) (by decide : 2^32 ∣ (upper helper).slope)
    (by decide +kernel : endpoint (upper parent) 4 = endpoint (upper helper) 32) u
  rw [upper_value _ _ (by decide : 0 < parent.constant),
    upper_value _ _ (by decide : 0 < helper.constant)] at hi
  exact lo.trans (paid.trans hi.symm)

#print axioms parent_class
#print axioms helper_class
#print axioms cost
#print axioms comparison
end CollatzConjecture.Row224GradeZeroTariffReceipt
