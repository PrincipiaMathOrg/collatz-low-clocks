import Collatz.Community.Ledger.WalletRayFortyTwoForms
import Collatz.Community.Ledger.WalletOptimalSlopes
namespace CollatzConjecture.WalletRayFortyLimits
open WalletRayFortyTwoForms (n q)
open WalletWholeH1 (low high)
open WalletCashSlope (Pass)
open WalletWholePairBook (coeff start)
open WalletSuffixKernel (M)
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 9000
def Case (R : ℕ) := 27 ≤ shortcutSlope 8 (n R) ∨ 9 ≤ shortcutSlope 8 (3*n R-4) ∨
    (shortcutSlope 8 (n R)=9 ∧ 256*shortcutStep^[8] (n R)=9*n R+20)
instance (R : ℕ) : Decidable (Case R):=by unfold Case;infer_instance
private theorem finite : ∀ r : Fin 256,Case r:=by decide_cbv
theorem classify (R : ℕ) : Case R:=by
  let a:=R%256
  let k:=R/256
  have add : a+256*k=R:=Nat.mod_add_div .. 
  have ll : n R=n a+2^8*(31381059609*k):=by dsimp [n];omega
  have hh : 3*n R-4=(3*n a-4)+2^8*(94143178827*k):=by dsimp [n];omega
  rcases finite ⟨a,Nat.mod_lt _ (by decide)⟩ with l|h|⟨s,fee⟩
  · left;rw [ll,WalletProfileSlopes.periodic];exact l
  · right;left;rw [hh,WalletProfileSlopes.periodic];exact h
  · right;right;rw [ll,WalletProfileSlopes.periodic,s,shortcutIterate_add_pow,s,Nat.mul_add 256,fee]
    exact ⟨rfl,by ring⟩
private theorem limit {j d R c z w : ℕ} (hi : j ≤ d) (big : 576*2^d ≤ R*(w*c))
    (pass : R*(z*c)<576*2^j) : z<w :=by
  by_contra! le
  have first:=Nat.mul_le_mul_left 576 (Nat.pow_le_pow_right (by decide : 0<2) hi)
  exact (not_lt_of_ge (first.trans (big.trans (Nat.mul_le_mul_left R (Nat.mul_le_mul_right c le))))) pass
private theorem late {a u j} (pass : Pass a u j) : 32 ≤ j:=by
  by_contra! early
  have pos : 1 ≤ shortcutSlope j (start a u):=by have h:=WalletProfileSlopes.one_or_three j (start a u);omega
  exact (not_lt_of_ge pos) (limit (d:=32) (by omega) (by cases a <;> decide +kernel : 576*2^32 ≤ M*(1*coeff a)) pass)
theorem necessary {R i j : ℕ} (li : i ≤ 2150) (uj : j ≤ 2150)
    (lo : Pass false (q R) i) (hi : Pass true (q R) j) : 2^2125∣9*n R+20 :=by
  have lcap : shortcutSlope i (low (q R))<3^12:=
    limit (d:=2150) li (by decide +kernel : 576*2^2150 ≤ M*((3^12)*729)) lo
  have hcap : shortcutSlope j (high (q R))<3^10:=
    limit (d:=2150) uj (by decide +kernel : 576*2^2150 ≤ M*((3^10)*6561)) hi
  have ll : shortcutSlope 32 (low (q R)) ≤ shortcutSlope i (low (q R)):=WalletProfileSlopes.mono (late lo) _
  have hh : shortcutSlope 32 (high (q R)) ≤ shortcutSlope j (high (q R)):=WalletProfileSlopes.mono (late hi) _
  obtain ⟨l,sl,h,sh⟩:=WalletRayFortyTwoForms.chart R
  rw [show 32=24+8 by decide,WalletProfileSlopes.product,l,sl] at ll
  rw [show 32=24+8 by decide,WalletProfileSlopes.product,h,sh] at hh
  rcases classify R with lfail|hfail|⟨s,fee⟩
  · omega
  · omega
  rw [s] at ll
  have depth : 2149 ≤ i:=by
    by_contra! early
    exact (not_lt_of_ge ll) (limit (d:=2148) (by omega) (by decide +kernel : 576*2^2148 ≤ M*((3^9*9)*729)) lo)
  obtain ⟨z,eq⟩:=Nat.exists_eq_add_of_le (late lo)
  have product:=WalletProfileSlopes.product 32 z (low (q R))
  have value : shortcutStep^[32] (low (q R))=shortcutStep^[8] (n R):=by
    rw [show 32=8+24 by decide,Function.iterate_add_apply,l]
  rw [←eq,value,show 32=24+8 by decide,WalletProfileSlopes.product,l,sl,s] at product
  have unit : shortcutSlope z (shortcutStep^[8] (n R))=1:=by
    rcases WalletProfileSlopes.one_or_three z (shortcutStep^[8] (n R)) with e|e
    · exact e
    · omega
  obtain ⟨u,cut⟩:=(pow_dvd_pow 2 (show 2117 ≤ z by omega)).trans (WalletProfileSlopes.constant unit)
  exact ⟨u,fee.symm.trans ((congrArg (256*·) cut).trans (by rw [←Nat.mul_assoc,show (256:ℕ)*2^2117=2^2125 by decide +kernel]))⟩
#print axioms necessary
end CollatzConjecture.WalletRayFortyLimits
