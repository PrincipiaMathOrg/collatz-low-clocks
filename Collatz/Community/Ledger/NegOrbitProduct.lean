import Mathlib

/-!
# Product formula for negative shortcut orbits into `-1`

For a negative integer `v`, put `w = -v`. The shortcut map `T` acts on `w` by
`f w = w / 2` (even) or `(3w - 1) / 2` (odd). Then
`f^[t] w0 = w0 * ∏ r(w_s)` exactly, and on arrival at `1` this gives
`w0 * 3^o / 2^t * ∏_{odd s} (1 - 1/(3 w_s)) = 1` (note n-e4ef47f978).
-/

namespace CollatzConjecture.NegOrbitProduct

/-- The shortcut map on `w = -v` for negative integers `v`. -/
def f (w : ℕ) : ℕ := if w % 2 = 0 then w / 2 else (3 * w - 1) / 2

/-- The one-step ratio `f w / w`. -/
noncomputable def r (w : ℕ) : ℚ :=
  if w % 2 = 0 then 1 / 2 else (3 / 2) * (1 - 1 / (3 * (w : ℚ)))

/-- Indices `s < t` with an odd orbit point. -/
def oddSet (w0 t : ℕ) : Finset ℕ :=
  (Finset.range t).filter (fun s => Odd (f^[s] w0))

/-- The correction product over odd steps. -/
noncomputable def corr (w0 t : ℕ) : ℚ :=
  ∏ s ∈ oddSet w0 t, (1 - 1 / (3 * ((f^[s] w0 : ℕ) : ℚ)))

theorem f_cast (w : ℕ) : ((f w : ℕ) : ℚ) = w * r w := by
  unfold f r
  split_ifs with h
  · obtain ⟨k, hk⟩ : 2 ∣ w := Nat.dvd_of_mod_eq_zero h
    subst hk
    rw [Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
    push_cast; ring
  · have hw0 : w ≠ 0 := by omega
    have hw : (w : ℚ) ≠ 0 := by exact_mod_cast hw0
    have h1 : 1 ≤ 3 * w := by omega
    obtain ⟨k, hk⟩ : 2 ∣ 3 * w - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [hk, Nat.mul_div_cancel_left k (by norm_num : 0 < 2)]
    have hc : ((3 * w - 1 : ℕ) : ℚ) = 3 * (w : ℚ) - 1 := by
      rw [Nat.cast_sub h1]; push_cast; ring
    have hk' : (k : ℚ) = (3 * (w : ℚ) - 1) / 2 := by
      have e := congrArg (Nat.cast : ℕ → ℚ) hk
      rw [hc] at e
      push_cast at e
      linarith
    rw [hk']
    field_simp

/-- Exact product formula along any orbit. -/
theorem iterate_cast (w0 t : ℕ) :
    ((f^[t] w0 : ℕ) : ℚ) = w0 * ∏ s ∈ Finset.range t, r (f^[s] w0) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', f_cast, ih, Finset.prod_range_succ]
    ring

theorem oddSet_eq (w0 t : ℕ) :
    oddSet w0 t = (Finset.range t).filter (fun s => ¬ f^[s] w0 % 2 = 0) := by
  unfold oddSet
  apply Finset.filter_congr
  intro s _
  rw [Nat.odd_iff]
  omega

/-- Splitting the ratio product: `3^o / 2^t` times the odd-step corrections. -/
theorem prod_split (w0 t : ℕ) :
    ∏ s ∈ Finset.range t, r (f^[s] w0) =
      (3 : ℚ) ^ (oddSet w0 t).card / 2 ^ t * corr w0 t := by
  unfold corr
  rw [oddSet_eq]
  unfold r
  rw [Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  have h2 : (2 : ℚ) ^ t =
      2 ^ ((Finset.range t).filter (fun s => f^[s] w0 % 2 = 0)).card *
      2 ^ ((Finset.range t).filter (fun s => ¬ f^[s] w0 % 2 = 0)).card := by
    rw [← pow_add, Finset.card_filter_add_card_filter_not, Finset.card_range]
  rw [h2, div_pow, div_pow, one_pow]
  field_simp

/-- **Arrival identity.** If the orbit of `w0` is at `1` at time `t`, then
`w0 * 3^o / 2^t * ∏_{odd s < t} (1 - 1/(3 w_s)) = 1`. -/
theorem arrival (w0 t : ℕ) (h : f^[t] w0 = 1) :
    (w0 : ℚ) * (3 : ℚ) ^ (oddSet w0 t).card / 2 ^ t * corr w0 t = 1 := by
  have e := iterate_cast w0 t
  rw [h, prod_split] at e
  push_cast at e
  rw [e]
  ring

/-- **Liveness bound.** If moreover the multiplier satisfies
`2^G * 3^o / 2^t > 1/2`, then `w0 * ∏_{odd s} (1 - 1/(3 w_s)) < 2^(G+1)`. -/
theorem live_bound (w0 t G : ℕ) (h : f^[t] w0 = 1)
    (hlive : (1 : ℚ) / 2 < 2 ^ G * ((3 : ℚ) ^ (oddSet w0 t).card / 2 ^ t)) :
    (w0 : ℚ) * corr w0 t < 2 ^ (G + 1) := by
  have e := arrival w0 t h
  have hA : (0 : ℚ) < (3 : ℚ) ^ (oddSet w0 t).card / 2 ^ t := by positivity
  set A := (3 : ℚ) ^ (oddSet w0 t).card / 2 ^ t with hAdef
  have hx : (w0 : ℚ) * corr w0 t * A = 1 := by
    rw [hAdef]; linear_combination e
  have hpos : (0 : ℚ) < 2 ^ G := by positivity
  by_contra hcon
  rw [not_lt] at hcon
  have : (2 : ℚ) ^ (G + 1) * A ≤ (w0 : ℚ) * corr w0 t * A :=
    mul_le_mul_of_nonneg_right hcon hA.le
  rw [hx, pow_succ] at this
  nlinarith

end CollatzConjecture.NegOrbitProduct
