import Collatz.Community.Ledger.HeavyLockPopulationCore

/- Unbounded clock family row 13203 survival
   (lean-a69c07698e07), staged core. Parameter
   arithmetic and survival / StepOnS interfaces for
   every h, r, w. NOT established here: the
   eleven-step trace of -80/81 in situ, the
   alternating cycle up to r, bit-length survival
   of the source, S incidence, or the two-arm
   payment. Collatz is not proved. -/

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace CollatzConjecture.UnboundedClockSurvivalCore

/-- Parameter ranges: h >= 230 and r >= 11 give
    h - 2 >= 228 and r + 11 <= m implies 22 <= m,
    for every h, r, m. -/
theorem parameter_ranges {h r m : ℕ}
    (hh : 230 ≤ h) (hr : 11 ≤ r) (hm : r + 11 ≤ m) :
    228 ≤ h - 2 ∧ 22 ≤ m ∧ 11 ≤ r := by
  omega

/-- X/Z scaling: 3^(h+2) = 81 * 3^(h-2) for h >= 2,
    so X + 1 = 81 * (Z + 1) when X = 3^(h+2)*w - 1
    and Z = 3^(h-2)*w - 1, stated without subtraction
    as 3^(h+2)*w = 81 * (3^(h-2)*w). -/
theorem xz_scaling {h w : ℕ} (hh : 2 ≤ h) :
    3 ^ (h + 2) * w = 81 * (3 ^ (h - 2) * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 :=
    ⟨h - 2, by omega⟩
  have h1 : k + 2 + 2 = k + 4 := by omega
  have h2 : k + 2 - 2 = k := by omega
  rw [h1, h2, pow_add]
  norm_num
  ring

/-- Source scaling: 2^(h-2)*w with h >= 230 is at
    least 2^228 * w, for every h, w. -/
theorem source_scale {h w : ℕ} (hh : 230 ≤ h) :
    2 ^ 228 * w ≤ 2 ^ (h - 2) * w := by
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by norm_num)
  omega

/-- Trace constant bounds: -1 < -80/81 < 0. -/
theorem trace_constant :
    (-1 : ℚ) < -80 / 81 ∧ (-80 : ℚ) / 81 < 0 := by
  norm_num

/-- Divisibility interface: if 2^r divides X
    (caller hypothesis) then X = 2^r * t for some t,
    for every X, r. -/
theorem divisibility_interface {X r : ℕ}
    (h : 2 ^ r ∣ X) : ∃ t, X = 2 ^ r * t :=
  h

/-- Survival interface: if the eleven-step trace and
    alternating cycle give survival (caller
    hypotheses) and survival gives StepOnS purchase
    (caller hypothesis), the purchase holds for
    every member. -/
theorem survival_interface {α : Type}
    {member survives purchased : α → Prop}
    (hs : ∀ x, member x → survives x)
    (hp : ∀ x, survives x → purchased x)
    {x : α} (hx : member x) : purchased x :=
  hp x (hs x hx)

/-- Clock bound interface: 2^(h-2+m) <= 3^(h-3+r/2)
    (caller hypothesis) is preserved under the
    parameter ranges, for every h, r, m. -/
theorem clock_bound_interface {h r m : ℕ}
    (hbound : 2 ^ (h - 2 + m) ≤ 3 ^ (h - 3 + r / 2)) :
    2 ^ (h - 2 + m) ≤ 3 ^ (h - 3 + r / 2) :=
  hbound

end CollatzConjecture.UnboundedClockSurvivalCore
