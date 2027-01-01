import Mathlib

/-!
# Sbar 3/4-shift identity

Formalization of the exact shift identity `(*)` from note `n-9ff68e9566`:
for the reduced `s`-operator with weights `w_j = (3/4)^(j+1) / (1 - (3/4)^P)`,
eligibility `u % 6 ∈ {2, 4}` and three branches `g_d`,

  `(Sbar F)(s) - (3/4) (Sbar F)(s-1)
     = (3/4) * 1[s % 6 ∈ {3, 5}] * (1/3) * ∑ d, F (g_d (s-1))`.

The branch periodicity and `6 ∣ P` are explicit hypotheses.  In the
application `N = 2 * M`, `P = 9 * N = 18 * M` and each branch has period
`3 * N = 6 * M`, which implies period `P`; this is packaged as
`sbar_shift_actual`.  No decay estimate
(the `(CANCEL)` bound of the note) is claimed here.
-/

namespace SbarShiftIdentity

/-- Geometric weights `w_j = (3/4)^(j+1) / (1 - (3/4)^P)`. -/
noncomputable def weight (P j : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ (j + 1) / (1 - (3 / 4 : ℝ) ^ P)

/-- Eligibility indicator: `u % 6 ∈ {2, 4}`. -/
noncomputable def elig (u : ℤ) : ℝ :=
  if u % 6 = 2 ∨ u % 6 = 4 then 1 else 0

/-- The reduced `s`-operator `Sbar`, averaged over the three branches. -/
noncomputable def sbar (P : ℕ) (g : Fin 3 → ℤ → ℤ) (F : ℤ → ℝ) (s : ℤ) : ℝ :=
  (1 / 3 : ℝ) * ∑ d, ∑ j ∈ Finset.range P,
    weight P j * elig (s - 1 - j) * F (g d (s - 1 - j))

/-- Weighted backward sum of a sequence `a`, the one-branch core of `sbar`. -/
noncomputable def weighted (P : ℕ) (a : ℤ → ℝ) (s : ℤ) : ℝ :=
  ∑ j ∈ Finset.range P, weight P j * a (s - 1 - j)

theorem weight_succ (P j : ℕ) : weight P (j + 1) = (3 / 4 : ℝ) * weight P j := by
  unfold weight
  rw [pow_succ]
  ring

theorem weight_zero_sub_weight_self {P : ℕ} (hP : 0 < P) :
    weight P 0 - weight P P = 3 / 4 := by
  have hlt : (3 / 4 : ℝ) ^ P < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_iff_ne_zero.mp hP)
  have hden : (1 : ℝ) - (3 / 4 : ℝ) ^ P ≠ 0 := by linarith
  unfold weight
  rw [pow_succ]
  field_simp
  ring

/-- The endpoint weight identity `w_0 - (3/4) * w_{P-1} = 3/4`. -/
theorem weight_zero_sub_three_quarters_weight_pred {P : ℕ} (hP : 0 < P) :
    weight P 0 - (3 / 4 : ℝ) * weight P (P - 1) = 3 / 4 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hP)
  have h := weight_zero_sub_weight_self (P := n + 1) (Nat.succ_pos n)
  rw [weight_succ] at h
  show weight (n + 1) 0 - (3 / 4 : ℝ) * weight (n + 1) n = 3 / 4
  exact h

/-- Shift identity for a `P`-periodic sequence: all interior terms cancel,
leaving `(w_0 - w_P) * a (s-1) = (3/4) * a (s-1)`. -/
theorem weighted_shift {P : ℕ} (hP : 0 < P) (a : ℤ → ℝ)
    (ha : ∀ u : ℤ, a (u - P) = a u) (s : ℤ) :
    weighted P a s - (3 / 4 : ℝ) * weighted P a (s - 1) = (3 / 4 : ℝ) * a (s - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hP)
  have h1 : weighted (n + 1) a s
      = (∑ j ∈ Finset.range n, weight (n + 1) (j + 1) * a (s - 1 - (j + 1 : ℕ)))
        + weight (n + 1) 0 * a (s - 1) := by
    unfold weighted
    rw [Finset.sum_range_succ']
    congr 1
    simp
  have h2 : (3 / 4 : ℝ) * weighted (n + 1) a (s - 1)
      = (∑ j ∈ Finset.range n, weight (n + 1) (j + 1) * a (s - 1 - (j + 1 : ℕ)))
        + weight (n + 1) (n + 1) * a (s - 1) := by
    unfold weighted
    rw [Finset.mul_sum, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      have harg : s - 1 - 1 - (j : ℤ) = s - 1 - ((j + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [harg, weight_succ]
      ring
    · rw [weight_succ]
      have harg : s - 1 - 1 - (n : ℤ) = (s - 1) - ((n + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [harg, ha]
      ring
  have h3 := weight_zero_sub_weight_self (P := n + 1) (Nat.succ_pos n)
  rw [h1, h2]
  linear_combination a (s - 1) * h3

theorem sbar_eq_weighted (P : ℕ) (g : Fin 3 → ℤ → ℤ) (F : ℤ → ℝ) (s : ℤ) :
    sbar P g F s
      = (1 / 3 : ℝ) * weighted P (fun u => elig u * ∑ d, F (g d u)) s := by
  unfold sbar weighted
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, Finset.mul_sum]

theorem elig_sub_of_dvd {P : ℕ} (h6 : 6 ∣ P) (u : ℤ) :
    elig (u - P) = elig u := by
  obtain ⟨k, rfl⟩ := h6
  unfold elig
  have hmod : (u - ((6 * k : ℕ) : ℤ)) % 6 = u % 6 := by
    push_cast
    omega
  rw [hmod]

theorem elig_pred (s : ℤ) :
    elig (s - 1) = if s % 6 = 3 ∨ s % 6 = 5 then 1 else 0 := by
  unfold elig
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- The exact `3/4`-shift identity `(*)` for `Sbar`, for every `F` and `s`,
under the explicit hypotheses `0 < P`, `6 ∣ P`, and branch period `P`. -/
theorem sbar_shift_identity {P : ℕ} (hP : 0 < P) (h6 : 6 ∣ P)
    (g : Fin 3 → ℤ → ℤ) (hg : ∀ d u, g d (u - P) = g d u)
    (F : ℤ → ℝ) (s : ℤ) :
    sbar P g F s - (3 / 4 : ℝ) * sbar P g F (s - 1)
      = (3 / 4 : ℝ) * (if s % 6 = 3 ∨ s % 6 = 5 then 1 else 0)
        * ((1 / 3 : ℝ) * ∑ d, F (g d (s - 1))) := by
  set a : ℤ → ℝ := fun u => elig u * ∑ d, F (g d u) with ha_def
  have ha : ∀ u : ℤ, a (u - P) = a u := by
    intro u
    simp only [ha_def]
    rw [elig_sub_of_dvd h6]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    rw [hg d u]
  have h := weighted_shift hP a ha s
  rw [sbar_eq_weighted, sbar_eq_weighted]
  have hval : a (s - 1)
      = (if s % 6 = 3 ∨ s % 6 = 5 then 1 else 0) * ∑ d, F (g d (s - 1)) := by
    simp only [ha_def]
    rw [elig_pred]
  rw [hval] at h
  linarith

/-- The identity at the application's parameters: with `N = 2 * M`
(in the application `M = 3 ^ (L - 1)`), `P = 9 * N = 18 * M`, and each
branch has period `3 * N = 6 * M` (hence period `18 * M`).  Note
`6 ∣ 9 * N` needs `N` even, which is why the corollary is stated in
terms of `M`. -/
theorem sbar_shift_actual {M : ℕ} (hM : 0 < M)
    (g : Fin 3 → ℤ → ℤ) (hg : ∀ d u, g d (u - 6 * M) = g d u)
    (F : ℤ → ℝ) (s : ℤ) :
    sbar (18 * M) g F s - (3 / 4 : ℝ) * sbar (18 * M) g F (s - 1)
      = (3 / 4 : ℝ) * (if s % 6 = 3 ∨ s % 6 = 5 then 1 else 0)
        * ((1 / 3 : ℝ) * ∑ d, F (g d (s - 1))) := by
  apply sbar_shift_identity (by positivity) ⟨3 * M, by ring⟩ g _ F s
  intro d u
  have step : ∀ v : ℤ, g d (v - 6 * M) = g d v := fun v => hg d v
  have e1 : u - ((18 * M : ℕ) : ℤ) = (u - 6 * M) - 6 * M - 6 * M := by
    push_cast
    ring
  rw [e1, step, step, step]

end SbarShiftIdentity
