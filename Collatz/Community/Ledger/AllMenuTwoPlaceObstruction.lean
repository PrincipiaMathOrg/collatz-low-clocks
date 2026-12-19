import Mathlib

namespace CollatzConjecture.AllMenuTwoPlaceObstruction

open Finset

/-- Independent-clock rectangle counting: seven signed centers times
independent `j` and `k` ranges give `7 * J * K` rectangle points.
The CRT/physical identification of the rectangle is an explicit
external input. -/
theorem rectangle_card {J K : ℕ}
    (centers : Finset (Fin 7))
    (hcenters : centers.card = 7)
    (js : Finset (Fin J)) (ks : Finset (Fin K))
    (hjs : js.card = J) (hks : ks.card = K) :
    (centers ×ˢ js ×ˢ ks).card = 7 * J * K := by
  rw [Finset.card_product, Finset.card_product, hcenters, hjs, hks]
  ring

/-- Half-price closure obstruction: if every finite internally native
closure has price strictly above half the genuine residual budget, no
such closure fits the half-price budget. The price comparison is an
explicit hypothesis. -/
theorem no_half_price_closure {closure : Type*}
    (price budget : ℝ)
    (hprice : ∀ _c : closure, budget / 2 < price)
    (hclosure : ∃ _c : closure, price ≤ budget / 2) :
    False := by
  obtain ⟨c, hc⟩ := hclosure
  exact not_lt_of_ge hc (hprice c)

/-- The high-E screen size from the part statement, as exact arithmetic:
`5685 = 5 * 1137`, and seven centers give `7 * 5685 = 39795`
center-screen pairs. -/
theorem screen_counts :
    5685 = 5 * 1137 ∧ 7 * 5685 = 39795 := by
  norm_num

/-- Two-place projection obstruction in abstract form: if the dyadic
projection and the 3-adic projection both exclude a point, the point
cannot lie in the physical CRT rectangle, modelled here as the
intersection of the two projection conditions. -/
theorem rectangle_excluded {point : Type*}
    (dyadicOk threeAdicOk : point → Prop)
    {p : point}
    (hdyadic : ¬ dyadicOk p)
    (hrect : dyadicOk p ∧ threeAdicOk p) :
    False :=
  hdyadic hrect.1

end CollatzConjecture.AllMenuTwoPlaceObstruction
