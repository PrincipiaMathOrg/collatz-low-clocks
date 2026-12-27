import Mathlib
import Collatz.Community.Ledger.Mersenne9013SignedForest

/-!
# Row 9013 signed forest: `byDepth 16 = []` (n-ec0b39c272)

Depth 16 has 13,247 screened candidates (6,626 at `u = 32`); none is accepted.
Split per `u` for the kernel. Mathematics: @JulianJuan (n-ec0b39c272).
-/

namespace CollatzConjecture.Mersenne9013ByDepth
open Mersenne9013Forest
set_option maxRecDepth 200000

theorem byDepth_nil_of {k : ℕ} (h : ∀ u < 33, hits k u = []) : byDepth k = [] := by
  match hb : byDepth k with
  | [] => rfl
  | x :: _ =>
    exfalso
    have hx : x ∈ byDepth k := by rw [hb]; simp
    rw [byDepth, List.mem_flatMap] at hx
    obtain ⟨u, hu, hx⟩ := hx
    rw [h u (List.mem_range.mp hu)] at hx
    simp at hx

theorem hits_16_20 : hits 16 20 = [] := by decide +kernel

theorem hits_16_21 : hits 16 21 = [] := by decide +kernel

theorem hits_16_22 : hits 16 22 = [] := by decide +kernel

theorem hits_16_23 : hits 16 23 = [] := by decide +kernel

theorem hits_16_24 : hits 16 24 = [] := by decide +kernel

theorem hits_16_25 : hits 16 25 = [] := by decide +kernel

theorem hits_16_26 : hits 16 26 = [] := by decide +kernel

theorem hits_16_27 : hits 16 27 = [] := by decide +kernel

theorem hits_16_28 : hits 16 28 = [] := by decide +kernel

theorem hits_16_29 : hits 16 29 = [] := by decide +kernel

theorem hits_16_30 : hits 16 30 = [] := by decide +kernel

theorem hits_16_31 : hits 16 31 = [] := by decide +kernel

theorem hits_16_32 : hits 16 32 = [] := by decide +kernel

theorem hits_16 : ∀ u < 33, hits 16 u = [] := by
  intro u hu
  by_cases hl : u < 20
  · unfold hits; rw [if_pos (Or.inl (by omega))]
  · interval_cases u
    · exact hits_16_20
    · exact hits_16_21
    · exact hits_16_22
    · exact hits_16_23
    · exact hits_16_24
    · exact hits_16_25
    · exact hits_16_26
    · exact hits_16_27
    · exact hits_16_28
    · exact hits_16_29
    · exact hits_16_30
    · exact hits_16_31
    · exact hits_16_32

theorem byDepth_16 : byDepth 16 = [] := byDepth_nil_of hits_16

end CollatzConjecture.Mersenne9013ByDepth
