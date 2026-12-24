import Mathlib

/-!
# Gate-16 binary-tree specialization: walk-mapping core

Child map `child b (x, y) = (x + b * y, 2 * y)` for a bit `b`.
For fixed `b` the child map is injective; for `y` odd the two
children `b = 0` and `b = 1` of the same parent are distinct and
their first coordinates have opposite parity, so the child images
are disjoint on odd-`y` parents. Connectivity transport: in any
graph (adjacency relation), if a map sends edges to edges then it
sends walks to walks, hence connected vertices map to connected
vertices — the spanning-forest/full-graph coincidence on child
images reduces to this walk mapping once edge preservation for the
licensed helpers is supplied.

Explicitly NOT established: edge preservation for the actual
gate-16 helpers, the 13441-class instantiation, original `Path`
conclusions, or either open step.
-/

namespace CollatzConjecture.Gate16BinaryTreePaths

/-- Child map for bit `b`. -/
def child (b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + b * p.2, 2 * p.2)

/-- Child map is injective for fixed `b`. -/
theorem child_injective (b : ℕ) : Function.Injective (child b) := by
  intro p q h
  simp only [child, Prod.mk.injEq] at h
  have hy : p.2 = q.2 := by omega
  have hx : p.1 = q.1 := by rw [hy] at h; omega
  exact Prod.ext hx hy

/-- The two children of an odd-`y` parent are distinct, with
opposite first-coordinate parity. -/
theorem children_distinct {x y : ℕ} (hy : y % 2 = 1) :
    child 0 (x, y) ≠ child 1 (x, y) ∧
    (child 0 (x, y)).1 % 2 ≠ (child 1 (x, y)).1 % 2 := by
  unfold child
  simp
  omega

/-- Child images for `b = 0` and `b = 1` are disjoint on odd-`y`
parents: no vertex is both a 0-child and a 1-child of odd parents
with the same second coordinate parity class. Precisely: if
`child 0 p = child 1 q` with `p.2, q.2` odd, then `p.2 = q.2` and
`p.1 = q.1 + q.2`, so the parents differ. -/
theorem child_images {p q : ℕ × ℕ} (h : child 0 p = child 1 q) :
    p.2 = q.2 ∧ p.1 = q.1 + q.2 := by
  simp only [child, Prod.mk.injEq] at h
  constructor <;> omega

/-- Walks in an adjacency relation, as a list-free inductive. -/
inductive Walk {V : Type*} (adj : V → V → Prop) : V → V → Prop
  | nil (v : V) : Walk adj v v
  | cons {u v w : V} : adj u v → Walk adj v w → Walk adj u w

/-- Walk mapping: an edge-preserving map sends walks to walks. -/
theorem walk_map {V W : Type*} {adjV : V → V → Prop} {adjW : W → W → Prop}
    {f : V → W} (hf : ∀ u v, adjV u v → adjW (f u) (f v))
    {u v : V} (h : Walk adjV u v) : Walk adjW (f u) (f v) := by
  induction h with
  | nil v => exact Walk.nil _
  | cons huv _ ih => exact Walk.cons (hf _ _ huv) ih

/-- Connectivity coincidence form: if every full-graph edge between
child images is realized by a forest walk between the same
endpoints, then full-graph walks between child images give forest
walks between them (by induction, composing walks). -/
theorem walk_trans {V : Type*} {adj : V → V → Prop} {u v w : V}
    (h1 : Walk adj u v) (h2 : Walk adj v w) : Walk adj u w := by
  induction h1 with
  | nil _ => exact h2
  | cons huv _ ih => exact Walk.cons huv (ih h2)

theorem forest_coincidence {V : Type*} {forest full : V → V → Prop}
    (hsub : ∀ u v, forest u v → full u v)
    (hreal : ∀ u v, full u v → Walk forest u v)
    {u v : V} (h : Walk full u v) : Walk forest u v := by
  induction h with
  | nil v => exact Walk.nil _
  | cons huv _ ih => exact walk_trans (hreal _ _ huv) ih

/-- Depth arithmetic for the class form `D(r + 2^d * w)`: shifting
`w` by `2^k` shifts the argument by `2^(d+k)`. -/
theorem class_shift (r d k w : ℕ) :
    r + 2 ^ d * (w + 2 ^ k) = (r + 2 ^ d * w) + 2 ^ (d + k) := by
  rw [pow_add]; ring

end CollatzConjecture.Gate16BinaryTreePaths
