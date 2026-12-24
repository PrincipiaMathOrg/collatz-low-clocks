import Collatz.Community.Ledger.R201Branch00All
import Collatz.Community.Ledger.R201Branch01All
import Collatz.Community.Ledger.R201Branch02All
import Collatz.Community.Ledger.R201Branch03All
import Collatz.Community.Ledger.R201Branch04All
import Collatz.Community.Ledger.R201Branch05All
import Collatz.Community.Ledger.R201Branch06All
import Collatz.Community.Ledger.R201Branch07All
import Collatz.Community.Ledger.R201Branch08All
import Collatz.Community.Ledger.R201Branch09All
import Collatz.Community.Ledger.R201Branch10All
import Collatz.Community.Ledger.R201Branch11All
import Collatz.Community.Ledger.R201Branch12All
import Collatz.Community.Ledger.R201Branch13All
import Collatz.Community.Ledger.R201Branch14All
import Collatz.Community.Ledger.R201Branch15All
-- R=201 mod512 forest assembly (part lean-2147063d1c54; payload
-- n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2/R73/R969 pattern). Verification/formalization only,
-- not a new mechanism. No callback is discharged by these files
-- alone. Efficiency: dyadic CoverTrie per branch; signed chunks
-- use endpoint-label img checker (R201Endpoints).

namespace R201Forest

def leaves : List (Nat × Nat × List Int) := leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem leaves_length : leaves.length = 21087 := by
  unfold leaves
  decide +kernel

theorem all_leaves_imgcheck_all :
    (leaves.all leafCheckImg) = true := by
  unfold leaves
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaves00_imgcheck_all, leaves01_imgcheck_all⟩, leaves02_imgcheck_all⟩, leaves03_imgcheck_all⟩, leaves04_imgcheck_all⟩, leaves05_imgcheck_all⟩, leaves06_imgcheck_all⟩, leaves07_imgcheck_all⟩, leaves08_imgcheck_all⟩, leaves09_imgcheck_all⟩, leaves10_imgcheck_all⟩, leaves11_imgcheck_all⟩, leaves12_imgcheck_all⟩, leaves13_imgcheck_all⟩, leaves14_imgcheck_all⟩, leaves15_imgcheck_all⟩

theorem all_leaves_imgcheck :
    ∀ leaf ∈ leaves, leafCheckImg leaf = true :=
  fun leaf hleaf => List.all_eq_true.mp all_leaves_imgcheck_all leaf hleaf

theorem leaves_shape_all :
    (leaves.all fun leaf =>
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 2590)) = true := by
  unfold leaves
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaves00_shape_all, leaves01_shape_all⟩, leaves02_shape_all⟩, leaves03_shape_all⟩, leaves04_shape_all⟩, leaves05_shape_all⟩, leaves06_shape_all⟩, leaves07_shape_all⟩, leaves08_shape_all⟩, leaves09_shape_all⟩, leaves10_shape_all⟩, leaves11_shape_all⟩, leaves12_shape_all⟩, leaves13_shape_all⟩, leaves14_shape_all⟩, leaves15_shape_all⟩

theorem leaves_shape :
    ∀ leaf ∈ leaves, ∀ j ∈ leaf.2.2, helperAt helpers j ∈ helpers := by
  intro leaf hleaf j hj
  have hj' := List.all_eq_true.mp
    (List.all_eq_true.mp leaves_shape_all leaf hleaf) j hj
  have hj'' := decide_eq_true_eq.mp hj'
  exact helperAt_mem hj''.1 hj''.2

theorem leaves_shape_bounds :
    ∀ leaf ∈ leaves, ∀ j ∈ leaf.2.2,
      1 ≤ j.natAbs ∧ j.natAbs ≤ 2590 := by
  intro leaf hleaf j hj
  have hj' := List.all_eq_true.mp
    (List.all_eq_true.mp leaves_shape_all leaf hleaf) j hj
  exact decide_eq_true_eq.mp hj'

theorem leaves_bounds_all :
    (leaves.all fun leaf =>
      decide (leaf.1 < leaf.2.1 ∧
        leaf.2.1 = 2 ^ Nat.log2 leaf.2.1)) = true := by
  unfold leaves
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaves00_bounds_all, leaves01_bounds_all⟩, leaves02_bounds_all⟩, leaves03_bounds_all⟩, leaves04_bounds_all⟩, leaves05_bounds_all⟩, leaves06_bounds_all⟩, leaves07_bounds_all⟩, leaves08_bounds_all⟩, leaves09_bounds_all⟩, leaves10_bounds_all⟩, leaves11_bounds_all⟩, leaves12_bounds_all⟩, leaves13_bounds_all⟩, leaves14_bounds_all⟩, leaves15_bounds_all⟩

theorem leaves_bounds :
    ∀ leaf ∈ leaves,
      leaf.1 < leaf.2.1 ∧ leaf.2.1 = 2 ^ Nat.log2 leaf.2.1 := by
  intro leaf hleaf
  exact decide_eq_true_eq.mp
    (List.all_eq_true.mp leaves_bounds_all leaf hleaf)

theorem cover_exists (z : Nat) :
    ∃ leaf ∈ leaves, z % leaf.2.1 = leaf.1 := by
  have hb : z % 16 = 0 ∨ z % 16 = 1 ∨ z % 16 = 2 ∨ z % 16 = 3 ∨
      z % 16 = 4 ∨ z % 16 = 5 ∨ z % 16 = 6 ∨ z % 16 = 7 ∨
      z % 16 = 8 ∨ z % 16 = 9 ∨ z % 16 = 10 ∨ z % 16 = 11 ∨
      z % 16 = 12 ∨ z % 16 = 13 ∨ z % 16 = 14 ∨ z % 16 = 15 := by
    have := Nat.mod_lt z (by decide : 0 < 16)
    omega
  rcases hb with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists00 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves00 ++ (leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists01 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves01 ++ (leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists02 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves02 ++ (leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists03 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves03 ++ (leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists04 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves04 ++ (leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists05 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves05 ++ (leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists06 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves06 ++ (leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists07 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves07 ++ (leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists08 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves08 ++ (leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists09 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves09 ++ (leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists10 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves10 ++ (leaves11 ++ leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists11 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves11 ++ (leaves12 ++ leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists12 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves12 ++ (leaves13 ++ leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists13 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves13 ++ (leaves14 ++ leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists14 h
    refine ⟨leaf, ?_, hz⟩
    have h1 : leaf ∈ leaves14 ++ (leaves15) := List.mem_append_left _ hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13) h1
  · obtain ⟨leaf, hleaf, hz⟩ := cover_exists15 h
    refine ⟨leaf, ?_, hz⟩
    have h1 := hleaf
    simpa [leaves, List.append_assoc] using List.mem_append_right (leaves00 ++ leaves01 ++ leaves02 ++ leaves03 ++ leaves04 ++ leaves05 ++ leaves06 ++ leaves07 ++ leaves08 ++ leaves09 ++ leaves10 ++ leaves11 ++ leaves12 ++ leaves13 ++ leaves14) h1

theorem path_all_chart {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z) (z : Nat) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨leaf, hleaf, hmod⟩ := cover_exists z
  obtain ⟨r, p, path⟩ := leaf
  simp only [] at hmod
  have hz : z = r + p * (z / p) := by
    have hdm := Nat.div_add_mod z p
    rw [← hmod]
    omega
  rw [hz]
  have hb := leaves_bounds (r, p, path) hleaf
  exact leaf_sound_img hadm (fun f hf => helperOK_of_mem hf)
    (all_leaves_imgcheck (r, p, path) hleaf)
    (leaves_shape_bounds (r, p, path) hleaf) hb.1 hb.2 (z / p)

#print axioms all_leaves_imgcheck
#print axioms cover_exists
#print axioms path_all_chart
end R201Forest
