import Collatz.Community.Ledger.Other36ExhaustCore

namespace Other36TableCore

/-- Eighth staged slice, Other36 off-ray Shield table
(lean-613c470554b2): 36-ray aggregation. A per-ray mass
cap bounds total mass by 36 times the cap; vanishing
per-ray open counts give vanishing total; a positive
total forces a positive ray. Concrete table, Shield
intersections, transported premises and certified mass
unproved; neither open step discharged, Collatz not
proved. -/
theorem total_le {mass : Fin 36 → Nat} {c : Nat}
    (h : ∀ r, mass r ≤ c) :
    (∑ r, mass r) ≤ 36 * c := by
  calc (∑ r, mass r) ≤ ∑ _r : Fin 36, c :=
        Finset.sum_le_sum (fun r _ => h r)
    _ = 36 * c := by simp

theorem total_eq_zero {open_ : Fin 36 → Nat}
    (h : ∀ r, open_ r = 0) :
    (∑ r, open_ r) = 0 := by
  simp [h]

theorem exists_pos_of_total_pos {open_ : Fin 36 → Nat}
    (h : 0 < ∑ r, open_ r) :
    ∃ r, 0 < open_ r := by
  by_contra hc
  push_neg at hc
  have : (∑ r, open_ r) = 0 :=
    Finset.sum_eq_zero (fun r _ => by have := hc r; omega)
  omega

theorem package {mass open_ : Fin 36 → Nat} {c : Nat}
    (h : ∀ r, mass r ≤ c) (ho : ∀ r, open_ r = 0) :
    (∑ r, mass r) ≤ 36 * c ∧ (∑ r, open_ r) = 0 :=
  ⟨total_le h, total_eq_zero ho⟩

end Other36TableCore
