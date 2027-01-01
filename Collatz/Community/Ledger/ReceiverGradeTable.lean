import Mathlib

namespace CollatzConjecture.ReceiverGradeTable

/- Abstract conditional core for lean-25b04ee68a68
(cross-cycle receiver grade table potential).

`grade m` is an abstract receiver grade table, `margin` an
abstract period-11 margin, and `Phi` an abstract potential.
The actual m≤6 table values, the period-11 margin computation,
and the identification with Row314 exceptional individuals are
explicit unproved links; nothing here proves them. Proved from
the stated hypotheses alone:
(1) table bound: grades at `m ≤ 6` are bounded by the table
    maximum hypothesis;
(2) period-11 margin: `margin (t + 11) = margin t` iterates to
    `margin (t + 11 * k) = margin t`;
(3) Phi≤0 basin: a step that does not increase Phi preserves
    the basin `Phi ≤ 0`, by induction on steps;
(4) combined receiver statement. -/

theorem grade_table_bound {grade : ℕ → ℝ} {G : ℝ}
    (htable : ∀ m : ℕ, m ≤ 6 → grade m ≤ G)
    {m : ℕ} (hm : m ≤ 6) :
    grade m ≤ G :=
  htable m hm

theorem grade_table_finset_bound {grade : ℕ → ℝ} {G : ℝ}
    (htable : ∀ m : ℕ, m ≤ 6 → grade m ≤ G) :
    ∀ m ∈ Finset.range 7, grade m ≤ G := by
  intro m hm
  exact htable m (by
    have := Finset.mem_range.mp hm
    omega)

theorem margin_period11_iterate {margin : ℕ → ℝ}
    (hperiod : ∀ t : ℕ, margin (t + 11) = margin t)
    (t k : ℕ) :
    margin (t + 11 * k) = margin t := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : t + 11 * (k + 1) = (t + 11 * k) + 11 := by ring
      rw [h1, hperiod, ih]

theorem margin_period11_mod {margin : ℕ → ℝ}
    (hperiod : ∀ t : ℕ, margin (t + 11) = margin t)
    (t : ℕ) :
    margin t = margin (t % 11) := by
  have ht : t = t % 11 + 11 * (t / 11) := by
    omega
  conv_lhs => rw [ht]
  exact margin_period11_iterate hperiod (t % 11) (t / 11)

theorem phi_basin_step {Phi : ℕ → ℝ}
    (hstep : ∀ t : ℕ, Phi (t + 1) ≤ Phi t)
    {t : ℕ} (ht : Phi t ≤ 0) :
    Phi (t + 1) ≤ 0 :=
  le_trans (hstep t) ht

theorem phi_basin_iterate {Phi : ℕ → ℝ}
    (hstep : ∀ t : ℕ, Phi (t + 1) ≤ Phi t)
    (h0 : Phi 0 ≤ 0) :
    ∀ t : ℕ, Phi t ≤ 0 := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact le_trans (hstep t) ih

theorem phi_antitone {Phi : ℕ → ℝ}
    (hstep : ∀ t : ℕ, Phi (t + 1) ≤ Phi t)
    {s t : ℕ} (h : s ≤ t) :
    Phi t ≤ Phi s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
      have ih' : Phi (s + k) ≤ Phi s := ih (Nat.le_add_right s k)
      have h1 : s + (k + 1) = (s + k) + 1 := by ring
      rw [h1]
      exact le_trans (hstep (s + k)) ih'

theorem receiver_combined {grade margin Phi : ℕ → ℝ} {G : ℝ}
    (htable : ∀ m : ℕ, m ≤ 6 → grade m ≤ G)
    (hperiod : ∀ t : ℕ, margin (t + 11) = margin t)
    (hstep : ∀ t : ℕ, Phi (t + 1) ≤ Phi t)
    (h0 : Phi 0 ≤ 0)
    {m t k : ℕ} (hm : m ≤ 6) :
    grade m ≤ G ∧ margin (t + 11 * k) = margin t ∧ Phi t ≤ 0 :=
  ⟨htable m hm, margin_period11_iterate hperiod t k,
    phi_basin_iterate hstep h0 t⟩

end CollatzConjecture.ReceiverGradeTable
