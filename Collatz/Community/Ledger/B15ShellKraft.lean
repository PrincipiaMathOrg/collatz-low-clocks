import Mathlib

namespace CollatzConjecture.B15ShellKraft

/-- Index class `i = 3 (mod 6)`: exactly `i = 6k + 3`, hence odd and
divisible by 3. -/
theorem i3mod6 (i : ℕ) (hi : i % 6 = 3) :
    (∃ k : ℕ, i = 6 * k + 3) ∧ Odd i ∧ 3 ∣ i := by
  refine ⟨⟨i / 6, by omega⟩, ?_, by omega⟩
  exact ⟨3 * (i / 6) + 1, by omega⟩

/-- 3-adic shell decomposition: any nonzero `t` is `3 ^ v * u` with
`3 ∤ u` (the `v3` / `t*` split). -/
theorem v3_decomp (t : ℕ) (ht : t ≠ 0) :
    ∃ v u : ℕ, t = 3 ^ v * u ∧ ¬ 3 ∣ u := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h3 : 3 ∣ t
    · obtain ⟨t', rfl⟩ := h3
      have ht' : t' ≠ 0 := by
        intro h
        simp [h] at ht
      obtain ⟨v, u, hu, hnd⟩ := ih t' (by omega) ht'
      exact ⟨v + 1, u, by rw [hu, pow_succ]; ring, hnd⟩
    · exact ⟨0, t, by simp, h3⟩

/-- Shell partition cardinality: disjoint shells covering a finset
have cardinalities summing to the total. -/
theorem shell_card_sum {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (shell : ι → Finset α)
    (hdisj : (s : Set ι).PairwiseDisjoint shell) :
    (s.biUnion shell).card = ∑ i ∈ s, (shell i).card :=
  Finset.card_biUnion hdisj

/-- Kraft shell bound: if the Kraft sum `∑ (1/2) ^ depth ≤ 1` over a
finset, then the depth-`d` shell has at most `2 ^ d` elements. -/
theorem kraft_shell_card_le {α : Type*} [DecidableEq α]
    (s : Finset α) (depth : α → ℕ)
    (hKraft : ∑ x ∈ s, (1 / 2 : ℚ) ^ depth x ≤ 1) (d : ℕ) :
    (s.filter (fun x => depth x = d)).card ≤ 2 ^ d := by
  have hsub : ∑ x ∈ s.filter (fun x => depth x = d), (1 / 2 : ℚ) ^ depth x
      ≤ ∑ x ∈ s, (1 / 2 : ℚ) ^ depth x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun x _ _ => by positivity)
  have hshell : ∑ x ∈ s.filter (fun x => depth x = d), (1 / 2 : ℚ) ^ depth x
      = (s.filter (fun x => depth x = d)).card * (1 / 2 : ℚ) ^ d := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 / 2 : ℚ) ^ d)
      (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hle : ((s.filter (fun x => depth x = d)).card : ℚ) * (1 / 2 : ℚ) ^ d ≤ 1 :=
    le_trans (hshell ▸ hsub) hKraft
  have hpos : (0 : ℚ) < 2 ^ d := by positivity
  have h2 : ((s.filter (fun x => depth x = d)).card : ℚ) ≤ 2 ^ d := by
    have h3 : (1 / 2 : ℚ) ^ d = 1 / 2 ^ d := by rw [div_pow]; norm_num
    rw [h3] at hle
    have := (div_le_iff₀ hpos).mp (by
      have h4 : ((s.filter (fun x => depth x = d)).card : ℚ) / 2 ^ d ≤ 1 := by
        convert hle using 1
        ring
      simpa using h4)
    simpa using this
  exact_mod_cast h2

/-- Depth-12 (`k12`) shell bound: at most `4096` elements. -/
theorem kraft_shell12_card_le {α : Type*} [DecidableEq α]
    (s : Finset α) (depth : α → ℕ)
    (hKraft : ∑ x ∈ s, (1 / 2 : ℚ) ^ depth x ≤ 1) :
    (s.filter (fun x => depth x = 12)).card ≤ 4096 := by
  have h := kraft_shell_card_le s depth hKraft 12
  norm_num at h ⊢
  exact h

/-- Slope-forcing arithmetic: a slope numerator divisible by `3 ^ v`
with cofactor prime to 3 stays in the `i = 3 (mod 6)` class after
multiplication by an odd factor prime to 3, at the level of residues:
if `i % 6 = 3` and `j % 6 = 1` then `(i * j) % 6 = 3`. -/
theorem i3mod6_mul_one (i j : ℕ) (hi : i % 6 = 3) (hj : j % 6 = 1) :
    (i * j) % 6 = 3 := by
  rw [Nat.mul_mod, hi, hj]

end CollatzConjecture.B15ShellKraft
