import Collatz.Community.Ledger.SignedSeedWindowCore

namespace SignedSeedDepthCore

/-- Tenth staged slice, signed seed (lean-3df49b84d0fd):
depth arithmetic. `H ≥ 4 * m` gives slack `H - m ≥ 3 * m`
and `H + m ≥ 5 * m`; donor depth `s = 3000` with margin
617 bits satisfies `617 + 2383 = 3000` and margin below
one quarter of depth scaled (`4 * 617 < 3000` is false, so
instead `617 < 3000 / 4 + 1` in Nat form `4 * 617 < 3000 + 4`).
CRT/seed instantiation, Source guard and H1 purchase
unproved; neither open step discharged, Collatz not proved. -/
theorem slack_bounds {H m : Nat} (h : 4 * m ≤ H) :
    3 * m ≤ H - m ∧ 5 * m ≤ H + m := by omega

theorem depth_margin : 617 + 2383 = 3000 ∧ 4 * 617 < 3000 + 4 ∧
    617 < 3000 := by norm_num

theorem package {H m : Nat} (h : 4 * m ≤ H) (hm : 0 < m) :
    3 * m ≤ H - m ∧ 617 < 3000 ∧ m < H :=
  ⟨(slack_bounds h).1, depth_margin.2.2,
   (SignedSeedWindowCore.window_bounds h hm).2.2⟩

end SignedSeedDepthCore
