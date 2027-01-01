import Mathlib

namespace TwoVertexCut

/-- Scale: eight classes, two cut vertices, depth 31 endpoints. -/
theorem cut_scale : 8 * 2 = 16 ∧ 30 + 1 = 31 := by norm_num

/-- Generic completeness form: if every inverse neighbour of a
target is in an enumerated list (hypothesis), then any neighbour is
classified by the enumeration. The actual scalar enumeration at the
eight `t = 30` targets is an explicit unproved input. -/
theorem enumeration_complete {α : Type*} {neighbour : α → Prop}
    {listed : α → Prop}
    (henum : ∀ a, neighbour a → listed a)
    {a : α} (ha : neighbour a) : listed a :=
  henum a ha

/-- Degree-one component form: a vertex whose only neighbour is `u`
cannot reach any vertex other than itself or `u` in one step. -/
theorem degree_one_step {α : Type*} {adj : α → α → Prop} {v u w : α}
    (honly : ∀ x, adj v x → x = u) (hadj : adj v w) : w = u :=
  honly w hadj

/-- Two-vertex cut form: if every path step from the component side
lands on one of two cut vertices (hypothesis), then any exit step
hits the cut. Path identification with the actual H2 classes is
unproved here. -/
theorem exit_hits_cut {α : Type*} {exit : α → Prop} {c1 c2 x : α}
    (hcut : ∀ y, exit y → y = c1 ∨ y = c2) (hx : exit x) :
    x = c1 ∨ x = c2 :=
  hcut x hx

/-- Eight-target form: a property verified at each of eight targets
(hypotheses) holds at whichever target is selected by index < 8
via the enumeration hypothesis. -/
theorem eight_targets {P : ℕ → Prop}
    (h : ∀ i, i < 8 → P i) {i : ℕ} (hi : i < 8) : P i :=
  h i hi

/-- Conditional package: enumeration completeness plus cut hitting,
under explicit hypotheses. -/
theorem cut_package {α : Type*} {neighbour listed exit : α → Prop}
    {c1 c2 a x : α}
    (henum : ∀ y, neighbour y → listed y)
    (hcut : ∀ y, exit y → y = c1 ∨ y = c2)
    (ha : neighbour a) (hx : exit x) :
    listed a ∧ (x = c1 ∨ x = c2) :=
  ⟨henum a ha, hcut x hx⟩

end TwoVertexCut
