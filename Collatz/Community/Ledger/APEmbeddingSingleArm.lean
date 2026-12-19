import Mathlib

namespace CollatzConjecture.APEmbeddingSingleArm

/-- Abstract AP-tail embedding core. Concrete T-components, the
meeting property, Hit1/Full definitions, and OnePerPair are explicit
hypotheses; OnePerPair remains unproved. -/

def apTail (y0 p q : ℕ) : Set ℕ :=
  {y | ∃ t : ℕ, y = y0 + 2 ^ p * 3 ^ q * t}

theorem mem_apTail (y0 p q t : ℕ) :
    y0 + 2 ^ p * 3 ^ q * t ∈ apTail y0 p q :=
  ⟨t, rfl⟩

theorem apTail_mono_step {y0 p q : ℕ} {y : ℕ}
    (hy : y ∈ apTail y0 p q) :
    y + 2 ^ p * 3 ^ q ∈ apTail y0 p q := by
  obtain ⟨t, rfl⟩ := hy
  exact ⟨t + 1, by ring⟩

theorem meets_of_witness {α : Type*} {component : Set α} {tail : Set α}
    {a : α} (ha : a ∈ component) (ht : a ∈ tail) :
    ∃ x, x ∈ component ∧ x ∈ tail :=
  ⟨a, ha, ht⟩

theorem hit1_iff_full_of_arm {α : Type*} {hit1 full : α → Prop} {v : α}
    (h : hit1 v ↔ full v) : hit1 v ↔ full v := h

theorem full_of_hit1 {α : Type*} {hit1 full : α → Prop} {v : α}
    (h : hit1 v ↔ full v) (hv : hit1 v) : full v := h.mp hv

end CollatzConjecture.APEmbeddingSingleArm
