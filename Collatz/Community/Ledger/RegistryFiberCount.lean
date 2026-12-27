import Mathlib

/-! Comparing finite word families fiber by fiber over their common
middle words, with arbitrary rational row weights. -/
namespace CollatzConjecture.RegistryFiberCount

/-- Finite fibers over the image partition their original set. -/
theorem sum_fibers {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (ys : Finset β) :
    ∑ b ∈ ys, (s.filter fun a=>f a=b).card = (s.filter fun a=>f a∈ys).card := by
  classical
  induction ys using Finset.induction_on with
  | empty => simp
  | @insert b bs fresh ih =>
    rw [Finset.sum_insert fresh,ih]
    have dis : Disjoint (s.filter fun a=>f a=b) (s.filter fun a=>f a∈bs) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact fresh ((Finset.mem_filter.mp hx).2 ▸ (Finset.mem_filter.mp hy).2)
    have eq : (s.filter fun a=>f a∈insert b bs)=
        (s.filter fun a=>f a=b)∪(s.filter fun a=>f a∈bs) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_union]
      tauto
    rw [eq,Finset.card_union_of_disjoint dis]

theorem compare {α β γ : Type*} [DecidableEq γ] (s : Finset α) (d : Finset β)
    (f : α → γ) (g : β → γ) (q : ℚ) (qpos : 0≤q)
    (each : ∀ v∈s.image f, ((s.filter fun a=>f a=v).card:ℚ) ≤
      q*((d.filter fun b=>g b=v).card:ℚ)) : (s.card:ℚ) ≤ q*(d.card:ℚ) := by
  classical
  let mids := s.image f
  have cov : (s.filter fun a=>f a∈mids)=s := by
    apply Finset.filter_true_of_mem
    intro a ha
    exact Finset.mem_image_of_mem f ha
  have sc := sum_fibers s f mids
  rw [cov] at sc
  have dc := (sum_fibers d g mids).le.trans (Finset.card_filter_le ..)
  calc
    (s.card:ℚ) = ∑ v∈mids, ((s.filter fun a=>f a=v).card:ℚ) := by exact_mod_cast sc.symm
    _ ≤ ∑ v∈mids, q*((d.filter fun b=>g b=v).card:ℚ) := Finset.sum_le_sum each
    _ = q*(∑ v∈mids, ((d.filter fun b=>g b=v).card:ℚ)) := by rw [Finset.mul_sum]
    _ ≤ q*(d.card:ℚ) := mul_le_mul_of_nonneg_left (by exact_mod_cast dc) qpos

end CollatzConjecture.RegistryFiberCount
