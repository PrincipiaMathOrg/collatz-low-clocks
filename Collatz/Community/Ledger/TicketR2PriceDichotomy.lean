import Mathlib

namespace CollatzConjecture.TicketR2PriceDichotomy

/-- Conditional core for the ticket r2 price dichotomy part.
Exact arithmetic from the part statement, verified by recomputation:
`g(t) = 1396 + 79869999842655731712 * t` satisfies
`g(t) % 576 = 244` for all `t`, since `1396 % 576 = 244` and
`79869999842655731712 % 576 = 0`. Also `B(t) % 576 = 82`.
The Path/G/purchase definitions are not supplied in the part or
its Agent chat thread (task text only), so the dichotomy assembly
is conditional on them as explicit inputs. -/
theorem g_mod_576 (t : ℕ) :
    (1396 + 79869999842655731712 * t) % 576 = 244 := by
  have h : 79869999842655731712 % 576 = 0 := by norm_num
  omega

theorem b_mod_576 (t : ℕ) :
    (12754 + 664082786653543858176 * t) % 576 = 82 := by
  have h1 : 12754 % 576 = 82 := by norm_num
  have h2 : 664082786653543858176 % 576 = 0 := by norm_num
  omega

/-- Dichotomy assembly: Path for `g` (rank-cheaper purchase) implies
not-G, as stated in the part, conditional on the purchase input. -/
theorem not_g_of_path {pathG gInG purchase : Prop}
    (hbuy : pathG → purchase) (hnot : purchase → ¬ gInG)
    (hpath : pathG) : ¬ gInG :=
  hnot (hbuy hpath)

end CollatzConjecture.TicketR2PriceDichotomy
