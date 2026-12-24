import Mathlib

namespace ThreeSiblingMenu

/-- Menu scale: 38 extra 20-bit dyadic classes plus the single
ternary exception make 39 classes; three siblings with two uniformly
affordable edges each give 6 affordable edge slots. -/
theorem menu_scale : 38 + 1 = 39 ∧ 3 * 2 = 6 ∧ (2 : ℕ) ^ 20 = 1048576 := by
  norm_num

/-- Strict menu classification form: if every affordable primitive is
one of three siblings (hypothesis), then any affordable primitive is
classified. The actual `Lower16LiteralMenu.menu` identification is
an explicit unproved input. -/
theorem classify_affordable {α : Type*} {affordable : α → Prop}
    {s1 s2 s3 : α}
    (hmenu : ∀ a, affordable a → a = s1 ∨ a = s2 ∨ a = s3)
    {a : α} (ha : affordable a) :
    a = s1 ∨ a = s2 ∨ a = s3 :=
  hmenu a ha

/-- Two uniformly affordable edges: if both edge prices are at most
the budget, the cheaper edge is affordable and their total is at
most twice the budget. Actual price identification
(`Lower16ThreeMarks.pay`) remains unproved here. -/
theorem two_edges_affordable {p q budget : ℚ}
    (hp : p ≤ budget) (hq : q ≤ budget) :
    min p q ≤ budget ∧ p + q ≤ 2 * budget := by
  constructor
  · exact le_trans (min_le_left p q) hp
  · linarith

/-- Positive comparator exit: an extra class with strictly positive
comparator value, among 38 extras, gives an exit distinct from the
single exception whenever the exception value is nonpositive. -/
theorem comparator_exit {extra exception : ℚ}
    (hextra : 0 < extra) (hexc : exception ≤ 0) :
    exception < extra ∧ extra ≠ exception := by
  constructor
  · linarith
  · intro h; linarith

/-- Rank preservation form: adding the same extra-dependent rank
offset to both sides preserves strict comparison. -/
theorem rank_preserved {a b offset : ℚ} (h : a < b) :
    a + offset < b + offset := by linarith

/-- Conditional package: menu classification plus two affordable
edges, under explicit identification hypotheses. Neither the menu
nor the pay identification is proved in this core. -/
theorem menu_package {α : Type*} {affordable : α → Prop} {s1 s2 s3 a : α}
    {p q budget : ℚ}
    (hmenu : ∀ x, affordable x → x = s1 ∨ x = s2 ∨ x = s3)
    (ha : affordable a) (hp : p ≤ budget) (hq : q ≤ budget) :
    (a = s1 ∨ a = s2 ∨ a = s3) ∧ p + q ≤ 2 * budget :=
  ⟨hmenu a ha, (two_edges_affordable hp hq).2⟩

end ThreeSiblingMenu
