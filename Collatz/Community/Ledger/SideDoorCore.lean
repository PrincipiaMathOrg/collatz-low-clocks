import Mathlib.Tactic
/-
H(C) side-door arithmetic core (lean-886c68e6c5d6), source n-b4580d5c02.
Abstract layer: itinerary/MeetsSmaller conversion remains explicit input.
Given y = T^j n (hypothesis, not asserted), 0 < 2^e*y - s < 3^d*n and
3^d ∣ 2^e*y - s, the quotient m = (2^e*y - s)/3^d satisfies 0 < m < n
(for n > 0) and 2^e*y = 3^d*m + s. Any MeetsSmaller predicate closed
under existence of such an m with the itinerary hypothesis then holds.
-/
namespace SideDoorCore

theorem quotient_pos_lt {n y s : Int} {e d : Nat}
    (hn : 0 < n)
    (hlo : 0 < 2 ^ e * y - s)
    (hhi : 2 ^ e * y - s < 3 ^ d * n)
    (hdvd : (3 : Int) ^ d ∣ 2 ^ e * y - s) :
    0 < (2 ^ e * y - s) / 3 ^ d ∧ (2 ^ e * y - s) / 3 ^ d < n ∧
      2 ^ e * y = 3 ^ d * ((2 ^ e * y - s) / 3 ^ d) + s := by
  obtain ⟨m, hm⟩ := hdvd
  have h3 : (0 : Int) < 3 ^ d := by positivity
  have hdiv : (2 ^ e * y - s) / 3 ^ d = m := by
    rw [hm]; exact Int.mul_ediv_cancel_left m (ne_of_gt h3)
  rw [hdiv]
  have hmpos : 0 < m := by
    by_contra h
    push_neg at h
    have : 3 ^ d * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h3) h
    rw [← hm] at this; exact absurd this (not_le_of_gt hlo)
  have hmlt : m < n := by
    by_contra h
    push_neg at h
    have : 3 ^ d * n ≤ 3 ^ d * m :=
      mul_le_mul_of_nonneg_left h (le_of_lt h3)
    rw [← hm] at this; exact absurd this (not_le_of_gt hhi)
  refine ⟨hmpos, hmlt, ?_⟩
  rw [← hm]; ring

/-- Conditional MeetsSmaller form: MeetsSmaller and the itinerary
hypothesis are explicit inputs; this only packages the arithmetic. -/
theorem meetsSmaller_of_sideDoor {n y s : Int} {e d : Nat}
    {MeetsSmaller : Int → Prop} {Itinerary : Int → Prop}
    (hn : 0 < n)
    (hlo : 0 < 2 ^ e * y - s)
    (hhi : 2 ^ e * y - s < 3 ^ d * n)
    (hdvd : (3 : Int) ^ d ∣ 2 ^ e * y - s)
    (hit : Itinerary ((2 ^ e * y - s) / 3 ^ d))
    (hclose : ∀ m : Int, 0 < m → m < n → Itinerary m →
      2 ^ e * y = 3 ^ d * m + s → MeetsSmaller n) :
    MeetsSmaller n := by
  obtain ⟨hpos, hlt, heq⟩ := quotient_pos_lt hn hlo hhi hdvd
  exact hclose _ hpos hlt hit heq

end SideDoorCore
