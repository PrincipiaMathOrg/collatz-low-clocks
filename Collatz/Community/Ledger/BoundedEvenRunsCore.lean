import Collatz.Community.Ledger.UnboundedClockSurvivalCore

/- Bounded even runs on S via two rational cycles
   (lean-11fb2192e4e6), staged core. Clock arithmetic
   and payment / synchronization interfaces for
   every h, w, k. NOT established here: parity
   triples, the -44/45 cycle in situ, T iteration
   bounds, survival, or unequal-clock synchronization
   proof. Collatz is not proved. -/

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace CollatzConjecture.BoundedEvenRunsCore

/-- Clock arithmetic: a = h/3, b = 2h/15, n = 3(a+b)
    satisfy n % 3 = 0 and a <= h, b <= h, for every
    h. -/
theorem clock_arithmetic (h : ℕ) :
    (3 * (h / 3 + 2 * h / 15)) % 3 = 0 ∧
    h / 3 ≤ h ∧ 2 * h / 15 ≤ h := by
  refine ⟨by omega, by omega, by omega⟩

/-- Threshold: h >= 400 gives h/3 >= 133 and
    2h/15 >= 53, for every h. -/
theorem clock_threshold {h : ℕ} (hh : 400 ≤ h) :
    133 ≤ h / 3 ∧ 53 ≤ 2 * h / 15 := by
  omega

/-- v/X scaling: 3^(h+2)*w = 9 * (3^h * w) and
    v = 2^h * w form preserved, for every h, w. -/
theorem vx_scaling (h w : ℕ) :
    3 ^ (h + 2) * w = 9 * (3 ^ h * w) := by
  rw [pow_add]
  norm_num
  ring

/-- Affine form: v = 17 + 243k gives v % 243 = 17,
    for every k. -/
theorem affine_form (k : ℕ) :
    (17 + 243 * k) % 243 = 17 := by
  omega

/-- Cycle constant bounds: -1 < -44/45 < 0. -/
theorem cycle_constant :
    (-1 : ℚ) < -44 / 45 ∧ (-44 : ℚ) / 45 < 0 := by
  norm_num

/-- Payment interface: if the T-iterate bound
    196609 * T^[n] X <= 10 + 144k holds (caller
    hypothesis, as an abstract bound) and payment
    follows from it (caller hypothesis), payment
    holds for every member. -/
theorem payment_interface {α : Type}
    {member bound paid : α → Prop}
    (hb : ∀ x, member x → bound x)
    (hp : ∀ x, bound x → paid x)
    {x : α} (hx : member x) : paid x :=
  hp x (hb x hx)

/-- Synchronization interface: if shifted-arm
    equality forces equal clocks (caller hypothesis)
    then i = l whenever the arms meet, for every
    i, l. -/
theorem sync_interface {i l : ℕ} {meet : Prop}
    (hforce : meet → i = l) (hmeet : meet) :
    i = l :=
  hforce hmeet

end CollatzConjecture.BoundedEvenRunsCore
