import Collatz.Community.Ledger.OriginalGate54Contacts
namespace CollatzConjecture.FifthShieldContacts
open Function
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
def b (t : ℕ) := 577049537164434757714+1514571848868138319872*t
def d (t : ℕ) := 963922373853334930+2529990231179046912*t
def h (t : ℕ) := 2003644226265398464+5258930030792146944*t
def q (t : ℕ) := 2201269291551341+5777633090469888*t

theorem lower (t : ℕ) : shortcutStep^[33] (b t)=9*d t-1 := by
  have chart : b t=577049537164434757714+2^33*(176319369216*t) := by unfold b;omega
  rw [chart,shortcutIterate_add_pow,
    show shortcutStep^[33] 577049537164434757714=8675301364680014369 by decide +kernel,
    show shortcutSlope 33 577049537164434757714=129140163 by decide +kernel]
  unfold d
  omega

theorem upper (t : ℕ) : shortcutStep^[33] (9*b t-1)=d t := by
  have chart : 9*b t-1=5193445834479912819425+2^33*(1586874322944*t) := by unfold b;omega
  rw [chart,shortcutIterate_add_pow,
    show shortcutStep^[33] 5193445834479912819425=963922373853334930 by decide +kernel,
    show shortcutSlope 33 5193445834479912819425=1594323 by decide +kernel]
  unfold d
  omega

theorem source (t : ℕ) : b t=82+288*h t ∧ h t%2=0 ∧ h t%32768≠20871 ∧
    0<d t ∧ d t%9=1 ∧ 500*d t<b t ∧
    b t%11019960576=11341110610%11019960576 ∧
    d t%26873856=37129618%26873856 ∧ b t%576=82 ∧ d t%576=82 := by
  unfold b d h;omega

theorem purchase {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (helper : P (d t) ↔ P (9*d t-1)) : P (b t) ↔ P (9*b t-1) := by
  have lo:=OriginalGate54Contacts.labels inv 33 (b t)
  have hi:=OriginalGate54Contacts.labels inv 33 (9*b t-1)
  rw [lower] at lo
  rw [upper] at hi
  exact lo.trans (helper.symm.trans hi.symm)

#print axioms lower
#print axioms upper
#print axioms source
#print axioms purchase
end CollatzConjecture.FifthShieldContacts
