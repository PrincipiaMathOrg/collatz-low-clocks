import Collatz.Community.Ledger.WalletWholeCalledExit
namespace CollatzConjecture.WalletNonpositiveExceptions
open WalletWholeCalledExit (B O Y)
set_option exponentiation.threshold 500

def m149 : ℕ :=
  1196399277092224325747163495990176004860141392906140709186912862523014666
def m151 : ℕ :=
  2639457544207866633444127513614816439177931519405430067583948661913861498

theorem self {v U X C : ℕ} (h : Y v+112=2^199*U) (sh : 3^130*U=5+X)
    (row : 3^149*C+m149=2^225*X) : C=O v := by
  unfold Y at h
  unfold O m149 at *
  norm_num at h sh row ⊢
  linarith only [h,sh,row]

theorem buyer {v U X C : ℕ} (h : Y v+112=2^199*U) (sh : 3^130*U=5+X)
    (row : 3^151*C+m151=2^226*X) : C=B v := by
  unfold Y at h
  unfold B m151 at *
  norm_num at h sh row ⊢
  linarith only [h,sh,row]

theorem costs (v : ℕ) (W : ℕ → ℕ) (stock : ∀ c,64*c≤W c ∨ c%576=370) :
    O v≤W (B v) := by
  have notother : B v%576≠370 := by unfold B;omega
  have cost := (stock (B v)).resolve_right notother
  exact (show O v≤64*B v by unfold O B;omega).trans cost

#print axioms self
#print axioms buyer
#print axioms costs
end CollatzConjecture.WalletNonpositiveExceptions
