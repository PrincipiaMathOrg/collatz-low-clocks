import Collatz.Community.Ledger.OriginalRoot1958Contacts
namespace CollatzConjecture.OriginalMiddleShieldArithmetic
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
def t (q : ℕ) := 762426+1048576*q
def b : Form := ⟨379432229842,521838526464⟩
def d : Form := ⟨245872084938130,338151365148672⟩
theorem shape (q : ℕ) : value b q=256978+497664*t q :=by unfold b value t;ring
theorem contact (q : ℕ) : shortcutStep^[23] (9*value b q-1)=shortcutStep^[26] (9*value d q-1) :=by
  have x:=endpoint_value (upper b) 23 q (by decide)
  have y:=endpoint_value (upper d) 26 q (by decide)
  rw [upper_value _ _ (by decide)] at x y
  have sheet : endpoint (upper b) 23=endpoint (upper d) 26 :=by decide_cbv
  exact x.trans ((congrArg (fun f=>value f q) sheet).trans y.symm)
theorem lower (q : ℕ) : 0<shortcutStep^[33] (value d q) ∧ shortcutStep^[33] (value d q)≤2*value b q :=by
  have x:=endpoint_value d 33 q (by decide)
  have sheet : endpoint d 33=⟨410712752570,564859072962⟩ :=by decide_cbv
  rw [x,sheet];change 0<410712752570+564859072962*q ∧ 410712752570+564859072962*q≤2*(379432229842+521838526464*q);omega
theorem cheap (q : ℕ) : 2^30*value d q<2^65*(1156402+2239488*t q) :=by
  change 2^30*(245872084938130+338151365148672*q)<2^65*(1156402+2239488*(762426+1048576*q))
  omega
#print axioms contact
#print axioms lower
#print axioms cheap
end CollatzConjecture.OriginalMiddleShieldArithmetic
