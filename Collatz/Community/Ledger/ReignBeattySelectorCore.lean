import Mathlib
/-!
# Reign Beatty window selector: generic delta core
Pool-exhaustion claim of critic-parked lean-b2c472e9cbca.
Maintainer steer: average/density statement, gives Q at no
single caller, not a link to Remaining ReachesOne. This file
proves only generic window-selector / bounded-delta lemmas
valid for every sequence. No reign/Beatty/Row314 LOCK
identification and neither open step is established.
-/
namespace CollatzConjecture.ReignBeattySelectorCore

/-- Bounded reign delta: if each step gains at most D then
v n <= v 0 + n*D. -/
theorem reign_delta_bound (v : ℕ → ℤ) (D : ℤ)
    (h : ∀ k, v (k + 1) ≤ v k + D) (n : ℕ) :
    v n ≤ v 0 + n * D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h n
    have : ((n + 1 : ℕ) : ℤ) * D = n * D + D := by push_cast; ring
    rw [this]
    linarith

/-- Two-sided delta: |step| <= D gives |v n - v 0| <= n*D
for D >= 0 in the one-sided forms. -/
theorem reign_delta_two_sided (v : ℕ → ℤ) {D : ℤ}
    (h : ∀ k, |v (k + 1) - v k| ≤ D) (n : ℕ) :
    v n ≤ v 0 + n * D ∧ v 0 - n * D ≤ v n := by
  constructor
  · apply reign_delta_bound
    intro k
    have := abs_le.mp (h k)
    linarith [this.2]
  · have hneg : ∀ k, (-v) (k + 1) ≤ (-v) k + D := by
      intro k
      simp only [Pi.neg_apply]
      have := abs_le.mp (h k)
      linarith [this.1]
    have := reign_delta_bound (-v) D hneg n
    simp only [Pi.neg_apply] at this
    linarith

/-- Window selector: a nonempty finite window of indices
has an index minimizing v (the reign selector), and its
value is <= every value in the window. -/
theorem window_selector {s : Finset ℕ} (hs : s.Nonempty)
    (v : ℕ → ℤ) :
    ∃ k ∈ s, ∀ j ∈ s, v k ≤ v j := by
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image v hs
  exact ⟨k, hk, fun j hj => hmin j hj⟩

/-- Beatty floor step bounds: for real a, the floor
increment floor((n+1)a)-floor(na) lies between floor(a)
and floor(a)+1. -/
theorem beatty_step_bounds (a : ℝ) (n : ℕ) :
    ⌊a⌋ ≤ ⌊(n + 1 : ℕ) * a⌋ - ⌊(n : ℕ) * a⌋ ∧
    ⌊(n + 1 : ℕ) * a⌋ - ⌊(n : ℕ) * a⌋ ≤ ⌊a⌋ + 1 := by
  have hcast : ((n + 1 : ℕ) : ℝ) * a = (n : ℝ) * a + a := by
    push_cast; ring
  rw [hcast]
  have hx1 : (⌊(n : ℝ) * a⌋ : ℝ) ≤ (n : ℝ) * a := Int.floor_le _
  have hx2 : (n : ℝ) * a < ⌊(n : ℝ) * a⌋ + 1 := Int.lt_floor_add_one _
  have ha1 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le _
  have ha2 : a < ⌊a⌋ + 1 := Int.lt_floor_add_one _
  have hs1 : (⌊(n : ℝ) * a + a⌋ : ℝ) ≤ (n : ℝ) * a + a := Int.floor_le _
  have hs2 : (n : ℝ) * a + a < ⌊(n : ℝ) * a + a⌋ + 1 :=
    Int.lt_floor_add_one _
  constructor
  · have h1 : ((⌊(n : ℝ) * a⌋ + ⌊a⌋ : ℤ) : ℝ)
        < ((⌊(n : ℝ) * a + a⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h1' : ⌊(n : ℝ) * a⌋ + ⌊a⌋ < ⌊(n : ℝ) * a + a⌋ + 1 := by
      exact_mod_cast h1
    omega
  · have h2 : ((⌊(n : ℝ) * a + a⌋ : ℤ) : ℝ)
        < ((⌊(n : ℝ) * a⌋ + ⌊a⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h2' : ⌊(n : ℝ) * a + a⌋ < ⌊(n : ℝ) * a⌋ + ⌊a⌋ + 2 := by
      exact_mod_cast h2
    omega

/-- Selector interface: if some index in the window has
value <= L then the selected minimum also has value <= L. -/
theorem selector_le_of_mem {s : Finset ℕ} (hs : s.Nonempty)
    (v : ℕ → ℤ) {L : ℤ} (h : ∃ j ∈ s, v j ≤ L) :
    ∃ k ∈ s, v k ≤ L := by
  obtain ⟨k, hk, hmin⟩ := window_selector hs v
  obtain ⟨j, hj, hjL⟩ := h
  exact ⟨k, hk, le_trans (hmin j hj) hjL⟩

end CollatzConjecture.ReignBeattySelectorCore
