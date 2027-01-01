import Mathlib.Tactic

namespace CollatzConjecture.DyadicLeafTernary

/-- Any three consecutive integers contain every residue mod 3. -/
theorem exists_residue_in_three (a r : ℕ) :
    ∃ x, a ≤ x ∧ x ≤ a + 2 ∧ x % 3 = r % 3 := by
  have h1 : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h2 : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : a % 3 <;> interval_cases h' : r % 3
  all_goals
    first
      | exact ⟨a, le_refl a, by omega, by omega⟩
      | exact ⟨a + 1, by omega, by omega, by omega⟩
      | exact ⟨a + 2, by omega, by omega, by omega⟩

/-- A dyadic leaf (interval of length at least 3, i.e. `2^k` points
    with `k ≥ 2` after scaling) therefore contains all ternary
    residues. -/
theorem leaf_contains_all_residues {a L : ℕ} (hL : 3 ≤ L) (r : ℕ) :
    ∃ x, a ≤ x ∧ x < a + L ∧ x % 3 = r % 3 := by
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_residue_in_three a r
  exact ⟨x, hx1, by omega, hx3⟩

/-- Hence a ternary payment consisting of a single residue class
    mod 3 is never the whole leaf: the leaf also contains points
    of the other two classes. -/
theorem payment_not_whole_leaf {a L r : ℕ} (hL : 3 ≤ L) :
    ∃ x, a ≤ x ∧ x < a + L ∧ x % 3 ≠ r % 3 := by
  obtain ⟨x, hx1, hx2, hx3⟩ := leaf_contains_all_residues hL (r + 1)
  refine ⟨x, hx1, hx2, ?_⟩
  rw [hx3]
  have h1 : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h2 : (r + 1) % 3 < 3 := Nat.mod_lt _ (by norm_num)
  omega

/-- Exact fraction in a complete block: among any `3m` consecutive
    integers, exactly `m` lie in each residue class mod 3, so a
    single-class ternary payment covers exactly one third. -/
theorem count_residue_block (a m r : ℕ) :
    ((Finset.Ico a (a + 3 * m)).filter (fun x => x % 3 = r % 3)).card = m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : Finset.Ico a (a + 3 * (m + 1))
          = Finset.Ico a (a + 3 * m) ∪ Finset.Ico (a + 3 * m) (a + 3 * m + 3) := by
        rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
        congr 1
      rw [hsplit, Finset.filter_union]
      have hdisj : Disjoint
          ((Finset.Ico a (a + 3 * m)).filter (fun x => x % 3 = r % 3))
          ((Finset.Ico (a + 3 * m) (a + 3 * m + 3)).filter
            (fun x => x % 3 = r % 3)) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx hx2
        omega
      rw [Finset.card_union_of_disjoint hdisj, ih]
      have hblock : ((Finset.Ico (a + 3 * m) (a + 3 * m + 3)).filter
          (fun x => x % 3 = r % 3)).card = 1 := by
        have hset : Finset.Ico (a + 3 * m) (a + 3 * m + 3)
            = {a + 3 * m, a + 3 * m + 1, a + 3 * m + 2} := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hset]
        have hb : (a + 3 * m) % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have hr : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
        have h2 : (a + 3 * m + 1) % 3 = ((a + 3 * m) % 3 + 1) % 3 := by omega
        have h3 : (a + 3 * m + 2) % 3 = ((a + 3 * m) % 3 + 2) % 3 := by omega
        interval_cases h : (a + 3 * m) % 3 <;> interval_cases h' : r % 3 <;>
          simp [Finset.filter_insert, Finset.filter_singleton, h2, h3, h, h']
      rw [hblock]

end CollatzConjecture.DyadicLeafTernary
