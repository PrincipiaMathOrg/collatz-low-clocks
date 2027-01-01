import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Row314DirectChainPrices

/-! # A crossed DirectSupport purchase on the b729_591 H1 pencil at k ≡ 2798106 (mod 2^23)

The H1 pencil of `Row314ShieldCatalogueCoverage` is `h = 1382042 + 2985984 k`, with caller
`B = 82 + 288 h = 398028178 + 859963392 k`. On the class `k = 2798106 + 2^23 z` the caller is
bought crossed by the single helper `C = 31129325362 + 19327352832 (177266 + 3^12 z)`, which lies
on `Row314DirectSupport` gate 0 for every `z`:
`T^40 B = T^31 (9C - 1)` and `T^40 (9B - 1) = T^31 C`.
Every contact is one affine identity in `z`. `C < 2 B` for every `z`, so any caller fee `≥ 2`
against the unit Floor fee of `C` pays it (`swapped_at_middle`).
-/

namespace CollatzConjecture.Row314B729CrossedClass23
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def caller : Form := ⟨2406269124963730,2^40*3^8⟩
def helper : Form := ⟨3426113656442674,2^31*3^14⟩

theorem chart (z : ℕ) : value caller z=398028178+859963392*(2798106+2^23*z) := by
  change 2406269124963730+(2^40*3^8)*z=_
  norm_num
  omega

theorem index_chart (z : ℕ) :
    value caller z=82+288*(1382042+2985984*(2798106+2^23*z)) := by
  rw [chart]
  ring

theorem helper_gate (z : ℕ) : value helper z=31129325362+19327352832*(177266+3^12*z) := by
  change 3426113656442674+(2^31*3^14)*z=_
  norm_num
  omega

theorem helper_donor (z : ℕ) : Row314DirectSupport.Donors (value helper z) := by
  rw [helper_gate]
  exact .gate0 _

theorem helper_mod (z : ℕ) : value helper z%9=1 :=
  mod_val helper z _ _ (by decide) (by decide)

private theorem low_contact : endpoint caller 40=endpoint (upper helper) 31 := by decide +kernel
private theorem high_contact : endpoint (upper caller) 40=endpoint helper 31 := by decide +kernel

theorem contacts (z : ℕ) :
    shortcutStep^[40] (9*value caller z-1)=shortcutStep^[31] (value helper z) ∧
    shortcutStep^[40] (value caller z)=shortcutStep^[31] (9*value helper z-1) := by
  constructor
  · rw [← upper_value caller z (by decide),endpoint_value _ _ _ (by decide +kernel),
      endpoint_value _ _ _ (by decide +kernel),high_contact]
  · rw [← upper_value helper z (by decide),endpoint_value _ _ _ (by decide +kernel),
      endpoint_value _ _ _ (by decide +kernel),low_contact]

/-- The crossed purchase at every rank `W` where the helper is cheaper. -/
theorem swapped {W : ℕ → ℕ} (z : ℕ) (cheaper : W (value helper z)<W (value caller z)) :
    Original54CrossedRank.Swapped W (value caller z) := by
  obtain ⟨up,low⟩ := contacts z
  refine ⟨value helper z,40,31,40,31,?_,helper_mod z,cheaper,up,low⟩
  change 0<3426113656442674+(2^31*3^14)*z
  omega

/-- Exact least uniform caller fee against a unit helper fee. -/
theorem uniform_fee_iff (p : ℕ) :
    (∀ z, value helper z<p*value caller z) ↔ 2≤p := by
  constructor
  · intro pays
    have e := pays 0
    change 3426113656442674<p*(2406269124963730+(2^40*3^8)*0) at e
    omega
  · intro hp z
    have base : helper.constant<2*caller.constant := by decide
    have step : helper.slope≤2*caller.slope := by decide
    have strict := Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right z step)
    rw [Nat.mul_assoc,←Nat.mul_add] at strict
    exact strict.trans_le (Nat.mul_le_mul_right (value caller z) hp)

/-- At every Middle promotion `E` (hence at `Row314BuyerFootprints.weight`), the helper is a
unit-price Floor ticket; a caller fee of at least `2` buys the whole class crossed. -/
theorem swapped_at_middle (E : ℕ → Prop) (L z : ℕ)
    (fee : 2*value caller z≤Row314MiddleRaise.weight E L (value caller z)) :
    Original54CrossedRank.Swapped (Row314MiddleRaise.weight E L) (value caller z) := by
  apply swapped z
  rw [Row314DirectChainPrices.unit (helper_donor z) E L]
  exact ((uniform_fee_iff 2).mpr le_rfl z).trans_le fee

#print axioms contacts
#print axioms swapped
#print axioms uniform_fee_iff
#print axioms swapped_at_middle
end CollatzConjecture.Row314B729CrossedClass23
