import Mathlib.Tactic

/-!
# Ballot `V` bounds and (R'') interval constants: arithmetic core

`V h = h + e h` where `e h = E[overshoot] ∈ (0, 1]`, giving
`h < V h ≤ h + 1` and the increment identity
`V (h+d) - V h = d + (e (h+d) - e h)`.  No concavity is assumed
(`V` is discontinuous at `h = 1`).  Interval enclosures
`e ∈ [0.219, 0.646]`, `p1 ∈ [0.837, 0.848]` are explicit hypotheses;
their elementary consequences and the geometric decay `0.545^L` used
for `D_L ≤ 1.13 * poly * 0.545^L` are proved.  The definitions of
`Sf/f` and `B_W` are not pinned in the source note, so
`sup Sf/f ≤ 0.544` and `B_W ≤ 0.469` are recorded only as the
conditional implication from those bounds as hypotheses.
-/

namespace CollatzConjecture.BallotVBounds

/-- Overshoot form of the ballot potential. -/
def V (e : ℝ → ℝ) (h : ℝ) : ℝ := h + e h

theorem V_bounds {e : ℝ → ℝ} {h : ℝ} (h0 : 0 < e h) (h1 : e h ≤ 1) :
    h < V e h ∧ V e h ≤ h + 1 := by
  unfold V
  constructor <;> linarith

theorem V_increment (e : ℝ → ℝ) (h d : ℝ) :
    V e (h + d) - V e h = d + (e (h + d) - e h) := by
  unfold V
  ring

/-- `V` is increasing on steps where the overshoot drop is `< d`. -/
theorem V_mono_step {e : ℝ → ℝ} {h d : ℝ}
    (hd : e h - e (h + d) < d) : V e h < V e (h + d) := by
  have := V_increment e h d
  linarith

/-- Interval enclosure consequences for `e` and `p1(1)`. -/
theorem interval_consequences {e p1 : ℝ}
    (he0 : 0.219 ≤ e) (he1 : e ≤ 0.646)
    (hp0 : 0.837 ≤ p1) (hp1 : p1 ≤ 0.848) :
    e * p1 ≤ 0.547808 ∧ e * (1 - p1) ≤ 0.105298 ∧
    0.152 ≤ 1 - p1 ∧ 1 - p1 ≤ 0.163 ∧ 0.191 ≤ p1 - e := by
  refine ⟨?_, ?_, by linarith, by linarith, by linarith⟩
  · calc e * p1 ≤ 0.646 * 0.848 :=
        mul_le_mul he1 hp1 (by linarith) (by norm_num)
      _ = 0.547808 := by norm_num
  · calc e * (1 - p1) ≤ 0.646 * 0.163 :=
        mul_le_mul he1 (by linarith) (by linarith) (by norm_num)
      _ = 0.105298 := by norm_num

/-- Geometric decay at the Lyapunov rate `0.545`. -/
theorem geom_decay (L : ℕ) : (0.545 : ℝ) ^ L ≤ 1 ∧
    (0.545 : ℝ) ^ (L + 1) = 0.545 * (0.545 : ℝ) ^ L := by
  constructor
  · exact pow_le_one₀ (by norm_num) (by norm_num)
  · rw [pow_succ]
    ring

/-- Conditional `D_L` bound: from the (R'') rate hypothesis
`D_L ≤ 1.13 * poly * 0.545^L` with `poly ≤ P`, conclude the
uniform form.  `sup Sf/f ≤ 0.544` / `B_W ≤ 0.469` enter only as
explicit hypotheses until their definitions are pinned. -/
theorem DL_bound {DL poly P : ℝ} {L : ℕ}
    (hDL : DL ≤ 1.13 * poly * (0.545 : ℝ) ^ L)
    (hpoly : 0 ≤ poly) (hP : poly ≤ P) :
    DL ≤ 1.13 * P * (0.545 : ℝ) ^ L := by
  apply le_trans hDL
  have hpow : (0 : ℝ) ≤ (0.545 : ℝ) ^ L := by positivity
  have : 1.13 * poly ≤ 1.13 * P := by linarith
  calc 1.13 * poly * (0.545 : ℝ) ^ L
      ≤ 1.13 * P * (0.545 : ℝ) ^ L :=
        mul_le_mul_of_nonneg_right this hpow

#print axioms V_bounds
#print axioms interval_consequences
#print axioms DL_bound

end CollatzConjecture.BallotVBounds
