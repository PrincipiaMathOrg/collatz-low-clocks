import Collatz.Community.Ledger.SignedSeedScaleCore

namespace SignedSeedWindowCore

/-- Ninth staged slice, signed seed (lean-3df49b84d0fd):
window arithmetic. `H ≥ 4 * m` with positive `m` gives
`H ≥ 4`, `m ≤ H`, and margin 617 bits exceeds 600;
slope numerator exceeding denominator is incompatible
with contraction at most one in scaled form. CRT/seed
instantiation, Source guard and H1 purchase unproved;
neither open step discharged, Collatz not proved. -/
theorem window_bounds {H m : Nat} (h : 4 * m ≤ H) (hm : 0 < m) :
    4 ≤ H ∧ m ≤ H ∧ m < H := by omega

theorem margin_bounds : 600 < 617 ∧ 617 < 700 := by norm_num

theorem no_contraction {p q : Nat} (h : q < p) (hq : 0 < q) :
    ¬ p ≤ q := by omega

theorem package {H m p q : Nat} (h : 4 * m ≤ H) (hm : 0 < m)
    (hpq : q < p) (hq : 0 < q) :
    m < H ∧ 600 < 617 ∧ ¬ p ≤ q :=
  ⟨(window_bounds h hm).2.2, margin_bounds.1, no_contraction hpq hq⟩

end SignedSeedWindowCore
