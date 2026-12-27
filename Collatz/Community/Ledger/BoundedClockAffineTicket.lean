import Mathlib

namespace CollatzConjecture.BoundedClockAffineTicket

/-- Conditional core: bounded clock contacts on
`B_m = 442171 + 75497472 * 2^m` forcing an affine ticket
subsequence. The contact data (Bottom/marked `g`, clocks `≤ C`,
quote window) and the subsequence-extraction / affine-rigidity
step are explicit hypotheses; only exact `B_m` arithmetic and
the assembly are proved here. -/

def B (m : ℕ) : ℕ := 442171 + 75497472 * 2 ^ m

theorem B_odd (m : ℕ) : B m % 2 = 1 := by
  unfold B
  have h : 75497472 * 2 ^ m = 2 * (37748736 * 2 ^ m) := by ring
  omega

theorem B_ge (m : ℕ) : 442171 ≤ B m := by
  unfold B
  omega

theorem B_strictMono : StrictMono B := by
  intro a b hab
  unfold B
  have h : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  omega

theorem B_floor_half (m : ℕ) : B m / 2 = (B m - 1) / 2 := by
  have h := B_odd m
  omega

/-- The quote window `g - C0 ≤ q < floor(B_m / 2)` can only be
nonempty when `g - C0 < (B_m - 1) / 2`. -/
theorem quote_window_bound {m g C0 q : ℕ}
    (hlo : g - C0 ≤ q) (hhi : q < B m / 2) :
    g - C0 < (B m - 1) / 2 := by
  rw [B_floor_half] at hhi
  omega

/-- Assembly: given the extraction hypothesis (an infinite
subsequence on which `g` is affine in `B_m` with slope in
`(0, 1/2]` and the ticket equations hold), the affine ticket
conclusion follows. Extraction itself is not proved here. -/
theorem affine_ticket_of_extraction
    (g : ℕ → ℚ) (ticket : ℕ → Prop)
    (hextract : ∃ (S : Set ℕ) (α β : ℚ),
      S.Infinite ∧ 0 < α ∧ α ≤ 1 / 2 ∧
      ∀ m ∈ S, g m = α * (B m : ℚ) + β ∧ ticket m) :
    ∃ (S : Set ℕ) (α β : ℚ),
      S.Infinite ∧ 0 < α ∧ α ≤ 1 / 2 ∧
      ∀ m ∈ S, g m = α * (B m : ℚ) + β ∧ ticket m :=
  hextract

end CollatzConjecture.BoundedClockAffineTicket
