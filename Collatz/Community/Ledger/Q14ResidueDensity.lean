import Mathlib

namespace CollatzConjecture
namespace Q14ResidueDensity

/-- For a branch form `a * V - b` with `a` coprime to `3` (in particular
`a = 2` or `a = 8`, as in `2V-1`, `8V-7`, `8V-5`), there is exactly one
residue class `V` modulo `3^k` with `3^k ∣ a * V - b`, for every `k`.
Hence `v₃(a * V - b) ≥ k` holds for exactly one class modulo `3^k`. -/
theorem unique_solution_class (a b k : ℕ) (ha : Nat.Coprime a 3) :
    ∃! V : ZMod (3 ^ k), (a : ZMod (3 ^ k)) * V = (b : ZMod (3 ^ k)) := by
  have hcop : Nat.Coprime a (3 ^ k) := ha.pow_right k
  have hunit : IsUnit (a : ZMod (3 ^ k)) :=
    (ZMod.isUnit_iff_coprime a (3 ^ k)).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  refine ⟨(u⁻¹ : (ZMod (3 ^ k))ˣ) * (b : ZMod (3 ^ k)), ?_, ?_⟩
  · have : (a : ZMod (3 ^ k)) * ((u⁻¹ : (ZMod (3 ^ k))ˣ) * (b : ZMod (3 ^ k)))
        = ((u : ZMod (3 ^ k)) * (u⁻¹ : (ZMod (3 ^ k))ˣ)) * (b : ZMod (3 ^ k)) := by
      rw [← hu]; ring
    show (a : ZMod (3 ^ k)) * ((u⁻¹ : (ZMod (3 ^ k))ˣ) * (b : ZMod (3 ^ k)))
        = (b : ZMod (3 ^ k))
    rw [this]
    simp
  · intro V hV
    have h1 : (u⁻¹ : (ZMod (3 ^ k))ˣ) * ((a : ZMod (3 ^ k)) * V)
        = (u⁻¹ : (ZMod (3 ^ k))ˣ) * (b : ZMod (3 ^ k)) := by rw [hV]
    have h2 : ((u⁻¹ : (ZMod (3 ^ k))ˣ) * (a : ZMod (3 ^ k))) * V
        = (u⁻¹ : (ZMod (3 ^ k))ˣ) * (b : ZMod (3 ^ k)) := by
      rw [← mul_assoc] at h1; exact h1
    rw [← hu] at h2
    simp at h2
    exact h2

/-- Each fixed class modulo `3` contains exactly `3^13` residue classes
modulo `3^14`.  Combined with `unique_solution_class`, the unique class
with `v₃(form) ≥ 14` is `1` of these `3^13` classes: density `3^(-13)`
inside its modulo-`3` class.  Similarly `q ≥ k` has density `3^(-(k-1))`
by the same two facts at level `k`. -/
theorem card_mod_three_class {r : ℕ} (hr : r < 3) :
    ((Finset.range (3 ^ 14)).filter (fun V => V % 3 = r)).card = 3 ^ 13 := by
  have hpow : 3 ^ 14 = 3 * 3 ^ 13 := by norm_num
  have hset : (Finset.range (3 ^ 14)).filter (fun V => V % 3 = r)
      = (Finset.range (3 ^ 13)).image (fun t => 3 * t + r) := by
    ext V
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hV, hmod⟩
      refine ⟨V / 3, by omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩
      constructor <;> omega
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro x _ y _ h
  simp only [] at h
  omega

/-- Density form of the count above. -/
theorem density_one_in (r : ℕ) (hr : r < 3) :
    (1 : ℚ) / ((Finset.range (3 ^ 14)).filter (fun V => V % 3 = r)).card
      = 1 / 3 ^ 13 := by
  rw [card_mod_three_class hr]
  norm_num

/-- Entry thresholds.  The constants in the task (`14.605` etc.) pin
`L = log₂ 3 - 1 ≈ 0.58496`, not `log₂ 3`; we therefore assume the
explicit rational bounds `0.5849 < L < 0.585` and prove necessity:
if `e ≥ 16` and `e + d - L * q < 8` then `q` is at least
`16, 18, 19, 21` for `d = 1, 2, 3, 4` respectively.  (The task's
`d = 2` bound `q ≥ 17` is true but not sharp; `q = 17` is in fact
impossible, see `threshold_d2_sharp`.) -/
theorem entry_thresholds {L e : ℝ} {d q : ℕ}
    (hL0 : 0 < L) (hL : L < 585 / 1000) (he : 16 ≤ e)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4)
    (hentry : e + d - L * q < 8) :
    (d = 1 → 16 ≤ q) ∧ (d = 2 → 18 ≤ q) ∧ (d = 3 → 19 ≤ q)
      ∧ (d = 4 → 21 ≤ q) := by
  have key : ∀ m : ℕ, (q : ℝ) ≤ m → L * q ≤ 585 / 1000 * m := by
    intro m hm
    calc L * q ≤ L * m := by
          apply mul_le_mul_of_nonneg_left hm (le_of_lt hL0)
      _ ≤ 585 / 1000 * m := by
          apply mul_le_mul_of_nonneg_right (le_of_lt hL)
          positivity
  refine ⟨fun hd1 => ?_, fun hd2 => ?_, fun hd3 => ?_, fun hd4 => ?_⟩ <;>
    by_contra hq <;> push_neg at hq
  · have := key 15 (by exact_mod_cast Nat.le_of_lt_succ hq)
    rw [hd1] at hentry
    norm_num at hentry this ⊢
    linarith
  · have := key 17 (by exact_mod_cast Nat.le_of_lt_succ hq)
    rw [hd2] at hentry
    norm_num at hentry this ⊢
    linarith
  · have := key 18 (by exact_mod_cast Nat.le_of_lt_succ hq)
    rw [hd3] at hentry
    norm_num at hentry this ⊢
    linarith
  · have := key 20 (by exact_mod_cast Nat.le_of_lt_succ hq)
    rw [hd4] at hentry
    norm_num at hentry this ⊢
    linarith

/-- Sharpness at `d = 2`: `q = 17` does not achieve entry from `e = 16`. -/
theorem threshold_d2_sharp {L : ℝ} (hL : L < 585 / 1000) :
    8 < 16 + 2 - L * 17 := by
  linarith

/-- If `q ≤ 13` and entry `e + d - L * q < 8` holds, then
`e < 14.605, 13.605, 12.605, 11.605` for `d = 1, 2, 3, 4`. -/
theorem entry_e_bounds {L e : ℝ} {d q : ℕ}
    (hL0 : 0 < L) (hL : L < 585 / 1000) (hq : q ≤ 13)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4)
    (hentry : e + d - L * q < 8) :
    (d = 1 → e < 14605 / 1000) ∧ (d = 2 → e < 13605 / 1000)
      ∧ (d = 3 → e < 12605 / 1000) ∧ (d = 4 → e < 11605 / 1000) := by
  have hLq : L * q ≤ 585 / 1000 * 13 := by
    calc L * q ≤ L * 13 := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hL0)
          exact_mod_cast hq
      _ ≤ 585 / 1000 * 13 := by
          apply mul_le_mul_of_nonneg_right (le_of_lt hL)
          norm_num
  refine ⟨fun hd1 => ?_, fun hd2 => ?_, fun hd3 => ?_, fun hd4 => ?_⟩
  · rw [hd1] at hentry; norm_num at hentry ⊢; linarith
  · rw [hd2] at hentry; norm_num at hentry ⊢; linarith
  · rw [hd3] at hentry; norm_num at hentry ⊢; linarith
  · rw [hd4] at hentry; norm_num at hentry ⊢; linarith

end Q14ResidueDensity
end CollatzConjecture
