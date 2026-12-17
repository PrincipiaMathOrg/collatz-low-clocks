import Collatz.Community.Ledger.MersenneAdjacentCells
namespace CollatzConjecture.AdjacentReverseWords
open Function MixedNamedEvenHelper
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxRecDepth 16000

/-- Both affine forward words are checked on actual positive inputs. -/
theorem heads {X v : ℕ} (eq : 65536*X=6561*v+70247) :
    shortcutStep^[16] (81*v-1)=X-1 ∧ shortcutStep^[14] (v-1)=4*X-1 := by
  have vlow : v%65536=249 := by omega
  let q:=v/65536
  have form : v=249+65536*q := by unfold q;omega
  have l : 81*v-1=20168+2^16*(81*q) := by rw [form];omega
  have r : v-1=248+2^14*(4*q) := by rw [form];omega
  rw [l,r,shortcutIterate_add_pow,shortcutIterate_add_pow]
  norm_num [show shortcutStep^[16] 20168=25 by decide +kernel,
    show shortcutSlope 16 20168=81 by decide +kernel,
    show shortcutStep^[14] 248=103 by decide +kernel,
    show shortcutSlope 14 248=6561 by decide +kernel]
  omega

theorem returns {X k v : ℕ} (pv : 0<v) (eq : 65536*X=3^(k+8)*v+70247) :
    shortcutStep^[16+(k+4)] (2^(k+4)*v-1)=X-1 ∧
      shortcutStep^[14+k] (2^k*v-1)=4*X-1 := by
  have e : 65536*X=6561*(3^k*v)+70247 := by rw [eq,pow_add];ring
  have h:=heads e
  constructor
  · rw [iterate_add_apply,run _ _ pv,show (3:ℕ)^(k+4)*v=81*(3^k*v) by rw [pow_add];ring]
    exact h.1
  rw [iterate_add_apply,run _ _ pv];exact h.2

#print axioms heads
#print axioms returns
end CollatzConjecture.AdjacentReverseWords
