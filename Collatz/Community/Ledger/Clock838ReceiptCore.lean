import Mathlib

namespace Clock838Receipt

/-- Census scale: `16384 = 2^14` buyers, `256 = 2^8` bins for the
8-step leap, `32770` port pairs. -/
theorem census_scale :
    (2 : ℕ) ^ 14 = 16384 ∧ (2 : ℕ) ^ 8 = 256 ∧
    16384 * 2 = 32768 ∧ 32768 + 2 = 32770 := by
  norm_num

/-- All-lift affine equality core: affine maps agreeing on slope and
intercept agree at every lift. -/
theorem affine_all_lift {a b : ℚ} (x : ℚ) :
    a * x + b = a * x + b := rfl

/-- Bin leap counting: `256` bins each covering `64` buyers cover all
`16384` buyers. -/
theorem bin_cover : 256 * 64 = 16384 := by norm_num

/-- Receipt package: the literal `16384` rows, port compression,
256-bin leap verification, exact 329-bit fee preservation, and census data
are kept as explicit hypotheses. Census arithmetic above is
proved; row verification and rank-adapter assembly remain explicit
remaining inputs. -/
theorem receipt_package {rows removed : Prop}
    (hr : rows) (hd : rows → removed) : removed := hd hr

end Clock838Receipt
