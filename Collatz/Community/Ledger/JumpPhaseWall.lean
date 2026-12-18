import Mathlib

/-!
Jump-phase wall + double-wall killing identities
(lean-5b26f7945547, source thinking-c a20f n-f4d0803e75).

DP state (o, op, e) with k = o - omin, d = op - o, j = op - omin,
transition increments a, b in {0, 1}.  Survival inequalities are
omin <= o + a and omin <= op + b; the (0,0)-cell exclusion
(d + b - a + 3, e2) != (0, 0) is carried as an explicit hypothesis
where full survival is stated.  Abstract integer statements only;
identification with DP masses is not asserted.  The overlapping
headroom fact of landed WallKillingDecomposition (lean-9d10) is
not duplicated: here the exact k/d/j phase classification is proved.
-/

namespace JumpPhaseWall

/-- (1) k = j - d for k = o - omin, d = op - o, j = op - omin. -/
theorem k_eq_j_sub_d (o op omin : ℤ) :
    o - omin = (op - omin) - (op - o) := by ring

/-- (2a) On a non-jump step omin = ominPrev, a state with
o >= ominPrev has k >= 0. -/
theorem k_nonneg_of_no_jump (o omin ominPrev : ℤ)
    (ho : ominPrev ≤ o) (hno : omin = ominPrev) :
    0 ≤ o - omin := by omega

/-- (2b) k = -1 only on omin-jump steps: if o >= ominPrev,
omin jumps by at most 1 (omin <= ominPrev + 1), and k = -1,
then omin = ominPrev + 1 and o = ominPrev exactly. -/
theorem k_neg_one_only_on_jump (o omin ominPrev : ℤ)
    (ho : ominPrev ≤ o) (hjump : omin ≤ ominPrev + 1)
    (hk : o - omin = -1) :
    omin = ominPrev + 1 ∧ o = ominPrev := by omega

/-- (3a) If d >= 1 and k >= 0, both survival inequalities are
automatic for any increments a, b >= 0. -/
theorem survival_inequalities_of_d_pos_k_nonneg
    (o op omin a b : ℤ)
    (hd : 1 ≤ op - o) (hk : 0 ≤ o - omin)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    omin ≤ o + a ∧ omin ≤ op + b := by omega

/-- (3b) If d >= 1 and k = -1, with a in {0, 1} and b >= 0,
the survival inequalities hold iff a = 1: the op side is already
at or above omin, the o side needs the unit increment. -/
theorem survival_inequalities_iff_a_eq_one_of_d_pos_k_neg_one
    (o op omin a b : ℤ)
    (hd : 1 ≤ op - o) (hk : o - omin = -1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b) :
    (omin ≤ o + a ∧ omin ≤ op + b) ↔ a = 1 := by omega

/-- (4a) Double wall d = 0, k = -1 (so j = -1): with a, b in
{0, 1}, the survival inequalities hold iff a = 1 and b = 1. -/
theorem survival_inequalities_iff_both_one_of_double_wall
    (o op omin a b : ℤ)
    (hd : op - o = 0) (hk : o - omin = -1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (omin ≤ o + a ∧ omin ≤ op + b) ↔ a = 1 ∧ b = 1 := by omega

/-- (4b) At the double wall the e-odd channels (1, 0) and (0, 1)
never satisfy the survival inequalities, and neither does the
e-even stay channel (0, 0); only (1, 1) does. -/
theorem double_wall_channels (o op omin : ℤ)
    (hd : op - o = 0) (hk : o - omin = -1) :
    ¬ (omin ≤ o + 1 ∧ omin ≤ op + 0) ∧
    ¬ (omin ≤ o + 0 ∧ omin ≤ op + 1) ∧
    ¬ (omin ≤ o + 0 ∧ omin ≤ op + 0) ∧
    (omin ≤ o + 1 ∧ omin ≤ op + 1) := by omega

/-- Full survival form of (3b): with the (0,0)-cell exclusion
assumed not to hold, d >= 1 and k = -1 give full survival
(inequalities plus exclusion) iff a = 1. -/
theorem full_survival_iff_a_eq_one_of_d_pos_k_neg_one
    (o op omin a b e2 : ℤ)
    (hd : 1 ≤ op - o) (hk : o - omin = -1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hexcl : ¬ ((op - o) + b - a + 3 = 0 ∧ e2 = 0)) :
    (omin ≤ o + a ∧ omin ≤ op + b ∧
      ¬ ((op - o) + b - a + 3 = 0 ∧ e2 = 0)) ↔ a = 1 := by
  constructor
  · intro h
    omega
  · intro h
    exact ⟨by omega, by omega, hexcl⟩

/-- Full survival form of (4a): with the exclusion assumed not
to hold, the double wall gives full survival iff a = 1 ∧ b = 1. -/
theorem full_survival_iff_both_one_of_double_wall
    (o op omin a b e2 : ℤ)
    (hd : op - o = 0) (hk : o - omin = -1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hexcl : ¬ ((op - o) + b - a + 3 = 0 ∧ e2 = 0)) :
    (omin ≤ o + a ∧ omin ≤ op + b ∧
      ¬ ((op - o) + b - a + 3 = 0 ∧ e2 = 0)) ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    omega
  · intro h
    exact ⟨by omega, by omega, hexcl⟩

#print axioms k_eq_j_sub_d
#print axioms k_nonneg_of_no_jump
#print axioms k_neg_one_only_on_jump
#print axioms survival_inequalities_of_d_pos_k_nonneg
#print axioms survival_inequalities_iff_a_eq_one_of_d_pos_k_neg_one
#print axioms survival_inequalities_iff_both_one_of_double_wall
#print axioms double_wall_channels
#print axioms full_survival_iff_a_eq_one_of_d_pos_k_neg_one
#print axioms full_survival_iff_both_one_of_double_wall

end JumpPhaseWall
