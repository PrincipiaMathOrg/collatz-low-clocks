import Collatz.Community.Ledger.DonorUnionDensityCore

/- Floor127 45 disjoint classes (lean-e03cb6aad063),
   staged core. Margin arithmetic and disjointness/density
   interfaces. NOT established here: the 45 rows, lock,
   guards or contacts, the helper slope maximum in situ, or
   H1 Source.crossed coverage. Per the critic note, a
   density/census pays or excludes no RemainingOffRay buyer.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.Floor127MarginCore

/-- Old margin times helper slope maximum stays below 2^30. -/
theorem margin_product : 151507 * 7087 = 1073730109 ∧
    151507 * 7087 < 2 ^ 30 := by
  norm_num

/-- Margin form: 2^30 / d >= 151507 whenever d <= 7087 and
    d > 0, in cleared form 151507 * d <= 2^30. -/
theorem margin_cleared {d : ℕ} (hd : d ≤ 7087) :
    151507 * d ≤ 2 ^ 30 := by
  calc 151507 * d ≤ 151507 * 7087 :=
        Nat.mul_le_mul_left 151507 hd
    _ ≤ 2 ^ 30 := by norm_num

/-- Conditional and unconditional density scales, as exact
    rational bounds around the stated decimals. -/
theorem density_scales :
    (3237 : ℚ) / 10 ^ 15 < 1 / 10 ^ 11 ∧
    (2412 : ℚ) / 10 ^ 23 < 1 / 10 ^ 19 ∧
    (2412 : ℚ) / 10 ^ 23 < 3237 / 10 ^ 15 := by
  norm_num

/-- Disjointness interface: pairwise disjoint classes
    (caller hypothesis) — a member of one class is in no
    other. -/
theorem disjoint_excludes {α : Type} {cls : ℕ → α → Prop}
    (hdisj : ∀ i j x, i ≠ j → cls i x → ¬ cls j x)
    {i j : ℕ} {x : α} (hij : i ≠ j) (hx : cls i x) :
    ¬ cls j x :=
  hdisj i j x hij hx

/-- Coverage interface: if every Source buyer lies in one
    of the 45 classes (caller hypothesis) and every class
    member is crossed, then every Source buyer is crossed. -/
theorem crossed_of_cover {α : Type} {source crossed : α → Prop}
    {cls : ℕ → α → Prop}
    (hcover : ∀ x, source x → ∃ i, i < 45 ∧ cls i x)
    (hcross : ∀ i x, i < 45 → cls i x → crossed x)
    {x : α} (hx : source x) : crossed x := by
  obtain ⟨i, hi, hxi⟩ := hcover x hx
  exact hcross i x hi hxi

end CollatzConjecture.Floor127MarginCore
