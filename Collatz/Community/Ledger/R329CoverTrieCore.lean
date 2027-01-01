/- R329 cover-trie core: dyadic CoverTrie (r, 2^depth) leaves with
   linear cylinders equality, adapted from R201 CoverTrie design
   (findings n-7450d36c35) to R329 cover/tree_check.  Endpoint-label
   img leaf checker already in R329ForestData.  No callback
   discharged by this file alone. -/
import Collatz.Community.Ledger.R329ForestData

namespace R329Forest

inductive CoverTrie
  | leaf (r p : Nat)
  | node (l r : CoverTrie)

def CoverTrie.cylinders : CoverTrie -> List (Nat × Nat)
  | .leaf r p => [(r, p)]
  | .node l r => l.cylinders ++ r.cylinders

def CoverTrie.check : CoverTrie -> Nat -> Nat -> Bool
  | .leaf r p, r0, d => (r == r0) && (p == 2 ^ d)
  | .node l r, r0, d =>
      if d < 28 then
        l.check r0 (d + 1) && r.check (r0 + 2 ^ d) (d + 1)
      else false

theorem CoverTrie.exists_of_check {t : CoverTrie} :
    ∀ {r d z : Nat}, t.check r d = true -> z % 2 ^ d = r ->
      ∃ rp ∈ t.cylinders, z % rp.2 = rp.1 := by
  induction t with
  | leaf r p =>
      intro r0 d z h hz
      simp only [CoverTrie.check, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨(r, p), by simp [CoverTrie.cylinders], by
        rw [h.2, hz, h.1]⟩
  | node l r ihl ihr =>
      intro r0 d z h hz
      simp only [CoverTrie.check] at h
      by_cases hd : d < 28
      · rw [ite_eq_left hd, Bool.and_eq_true] at h
        have hpow : (2 : Nat) ^ (d + 1) = 2 * 2 ^ d := by
          rw [Nat.pow_succ]; omega
        have hmod : z % 2 ^ (d + 1) = r0 ∨
            z % 2 ^ (d + 1) = r0 + 2 ^ d := by
          have hlt : z % 2 ^ (d + 1) < 2 ^ (d + 1) :=
            Nat.mod_lt z (Nat.pow_pos (by decide))
          have hdvd : (2 : Nat) ^ d ∣ 2 ^ (d + 1) :=
            ⟨2, by rw [hpow]; omega⟩
          have hred : z % 2 ^ (d + 1) % 2 ^ d = r0 := by
            rw [Nat.mod_mod_of_dvd z hdvd]; exact hz
          have hr : r0 < 2 ^ d := by
            have hposd : 0 < (2 : Nat) ^ d := Nat.pow_pos (by decide)
            have := Nat.mod_lt z hposd
            omega
          have hdm := Nat.div_add_mod (z % 2 ^ (d + 1)) (2 ^ d)
          rw [hred] at hdm
          have hq : (z % 2 ^ (d + 1)) / 2 ^ d < 2 :=
            Nat.div_lt_of_lt_mul (by
              have hlt2 : z % 2 ^ (d + 1) < 2 * 2 ^ d := by
                rw [← hpow]; exact hlt
              rw [Nat.mul_comm]; exact hlt2)
          have hq01 : (z % 2 ^ (d + 1)) / 2 ^ d = 0 ∨
              (z % 2 ^ (d + 1)) / 2 ^ d = 1 :=
            (fun q (hq : q < 2) => by omega :
              ∀ q : Nat, q < 2 -> q = 0 ∨ q = 1) _ hq
          rcases hq01 with hqq | hqq <;> rw [hqq] at hdm <;>
            simp at hdm
          · exact Or.inl hdm.symm
          · exact Or.inr (by omega)
        rcases hmod with hm | hm
        · obtain ⟨rp, hrp, hzrp⟩ := ihl h.1 hm
          exact ⟨rp, by simp [CoverTrie.cylinders, hrp], hzrp⟩
        · obtain ⟨rp, hrp, hzrp⟩ := ihr h.2 hm
          exact ⟨rp, by simp [CoverTrie.cylinders, hrp], hzrp⟩
      · rw [ite_eq_right hd] at h
        exact absurd h (by decide)

/-- Group shape from per-chunk local shape + table shape, avoiding a
    group-wide kernel decide over globalized leaves. -/
theorem leavesGlobal_shape_of {g n : Nat}
    {ls : List (Nat × Nat × List Int)}
    {table : Array (Nat × (Form × Form))}
    (hshape : (ls.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1 ∧ leaf.2.1 ≤ 28 ∧
        leaf.1 % 32 = g) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ n)) = true)
    (htable : table.size = n ∧
      (table.all fun row =>
        decide (1 ≤ row.1 ∧ row.1 ≤ 1885)) = true) :
    ((ls.map fun leaf =>
      (leaf.1, leaf.2.1, leaf.2.2.map fun j : Int =>
        if j < 0 then -((table.getD
          (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1 : Int)
        else ((table.getD
          (j.natAbs - 1) (0, ((0, 0), (0, 0)))).1 : Int))).all
      fun leaf =>
        decide (leaf.1 < 2 ^ leaf.2.1) &&
        leaf.2.2.all fun j : Int =>
          decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  rw [List.all_eq_true]
  intro leaf hleaf
  obtain ⟨leaf0, hleaf0, rfl⟩ := List.mem_map.mp hleaf
  have hlocal := List.all_eq_true.mp hshape leaf0 hleaf0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hlocal.1.1, ?_⟩
  rw [List.all_eq_true]
  intro j hj
  obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj
  have hjshape := List.all_eq_true.mp hlocal.2 j0 hj0
  simp only [decide_eq_true_eq] at hjshape
  obtain ⟨row, hrowdef⟩ : ∃ row, row =
      table.getD (j0.natAbs - 1) (0, ((0, 0), (0, 0))) := ⟨_, rfl⟩
  have hidx : j0.natAbs - 1 < table.size := by
    rw [htable.1]; omega
  have hrow_eq : row = table[j0.natAbs - 1] := by
    rw [hrowdef]
    exact (Array.getElem_eq_getD (0, ((0, 0), (0, 0)))).symm
  have hrowshape := Array.all_eq_true.mp htable.2 (j0.natAbs - 1) hidx
  rw [← hrow_eq] at hrowshape
  simp only [decide_eq_true_eq] at hrowshape
  rw [← hrowdef]
  by_cases hjneg : j0 < 0
  · simp only [hjneg, ite_true, decide_eq_true_eq]
    have habs : (-(row.1 : Int)).natAbs = row.1 := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs]; exact hrowshape
  · simp only [hjneg, ite_false, decide_eq_true_eq, Int.natAbs_natCast]
    exact hrowshape

#print axioms CoverTrie.exists_of_check
#print axioms leavesGlobal_shape_of

end R329Forest
