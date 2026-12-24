import Mathlib

namespace CollatzConjecture
namespace MarkedHellyEnlargement

/-- Abstract feasibility for an exempt type `(A, B)` at `(i, j)`, with
`p = v₂(s)`, `q = v₃(s)` carried as plain naturals. -/
def feas (p q i j A B : ℕ) : Prop :=
  min (p + i) 8 > A ∨ min (q + j) 2 > B

/-- A finite group of types is feasible at `(i, j)` if every type is. -/
def groupFeas (p q i j : ℕ) (types : List (ℕ × ℕ)) : Prop :=
  ∀ t ∈ types, feas p q i j t.1 t.2

theorem feas_dominance {p q i j A₁ B₁ A₂ B₂ : ℕ}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (h : feas p q i j A₂ B₂) :
    feas p q i j A₁ B₁ := by
  rcases h with h | h
  · exact Or.inl (lt_of_le_of_lt hA h)
  · exact Or.inr (lt_of_le_of_lt hB h)

theorem feas_mono {p q i₁ i₂ j₁ j₂ A B : ℕ}
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) (h : feas p q i₁ j₁ A B) :
    feas p q i₂ j₂ A B := by
  rcases h with h | h
  · left
    have h1 : min (p + i₁) 8 ≤ min (p + i₂) 8 :=
      min_le_min (Nat.add_le_add_left hi p) le_rfl
    omega
  · right
    have h1 : min (q + j₁) 2 ≤ min (q + j₂) 2 :=
      min_le_min (Nat.add_le_add_left hj q) le_rfl
    omega

/-- (1) Helly ≤ 3: entries are `(A, B, I, J)` (type with its box). If the
group is infeasible at the common corner `(I, J)` — where `I`, `J` are the
box minima, attained by entries `eI`, `eJ` — then the subfamily
`{eI, eJ, w}` of size ≤ 3 (with `w` an infeasible witness) is already
infeasible at `(I, J)`, and `I`, `J` remain its box minima. -/
theorem helly_le_three {p q I J : ℕ} {entries : List (ℕ × ℕ × ℕ × ℕ)}
    {eI eJ : ℕ × ℕ × ℕ × ℕ}
    (heI : eI ∈ entries) (heJ : eJ ∈ entries)
    (hI : eI.2.2.1 = I) (hJ : eJ.2.2.2 = J)
    (hmin : ∀ e ∈ entries, I ≤ e.2.2.1 ∧ J ≤ e.2.2.2)
    (hinfeas : ¬ ∀ e ∈ entries, feas p q I J e.1 e.2.1) :
    ∃ sub : List (ℕ × ℕ × ℕ × ℕ), sub.length ≤ 3 ∧
      (∀ e ∈ sub, e ∈ entries) ∧
      (∀ e ∈ sub, I ≤ e.2.2.1 ∧ J ≤ e.2.2.2) ∧
      eI ∈ sub ∧ eJ ∈ sub ∧
      ¬ ∀ e ∈ sub, feas p q I J e.1 e.2.1 := by
  push Not at hinfeas
  obtain ⟨w, hw, hnot⟩ := hinfeas
  refine ⟨[eI, eJ, w], by simp, ?_, ?_, by simp, by simp, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · assumption
    · assumption
    · assumption
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨le_of_eq hI.symm, (hmin _ heI).2⟩
    · exact ⟨(hmin _ heJ).1, le_of_eq hJ.symm⟩
    · exact hmin _ hw
  · intro hall
    exact hnot (hall w (by simp))

/-- (2a) An antichain of nondominated types with `A ≤ 8`, `B ≤ 2` has at
most 3 elements: the `B`-coordinate is injective on it and lands in
`{0, 1, 2}`. -/
theorem antichain_card_le_three {s : Finset (ℕ × ℕ)}
    (hB : ∀ t ∈ s, t.2 ≤ 2)
    (hanti : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ (a.1 ≤ b.1 ∧ a.2 ≤ b.2)) :
    s.card ≤ 3 := by
  have hinj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    by_contra hne
    rcases le_total a.1 b.1 with h | h
    · exact hanti a ha b hb hne ⟨h, le_of_eq hab⟩
    · exact hanti b hb a ha (Ne.symm hne) ⟨h, le_of_eq hab.symm⟩
  have h1 : s.card ≤ (Finset.range 3).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_range]
      have := hB t ht
      omega
    · exact hinj
  simpa using h1

/-- (2b) Nondominated types determine feasibility at a fixed corner: if
every type is dominated by a member of `s` and `s` is contained in the
group, group feasibility at `(i, j)` is equivalent to feasibility of `s`. -/
theorem feas_determined_by_nondominated {p q i j : ℕ}
    {types s : List (ℕ × ℕ)}
    (hsub : ∀ t ∈ s, t ∈ types)
    (hdom : ∀ t ∈ types, ∃ a ∈ s, t.1 ≤ a.1 ∧ t.2 ≤ a.2) :
    groupFeas p q i j types ↔ groupFeas p q i j s := by
  constructor
  · intro h t ht
    exact h t (hsub t ht)
  · intro h t ht
    obtain ⟨a, ha, hA, hB⟩ := hdom t ht
    exact feas_dominance hA hB (h a ha)

/-- Enlargement cost of reaching `(i, j)` from the box `(I, J)`:
`2^max(0,i-I) * 3^max(0,j-J)` (natural subtraction). -/
def enlargeCost (I J i j : ℕ) : ℕ :=
  2 ^ (i - I) * 3 ^ (j - J)

/-- Lowering lemma: if `i ≥ 1` is not the threshold `A - p + 1`, feasibility
via the `i`-branch at `i` persists at `i - 1`. -/
theorem feas_lower_i {p q i j A B : ℕ} (hi : 1 ≤ i) (hne : i ≠ A - p + 1)
    (h : feas p q i j A B) : feas p q (i - 1) j A B := by
  rcases h with h | h
  · left
    omega
  · exact Or.inr h

theorem feas_lower_j {p q i j A B : ℕ} (hj : 1 ≤ j) (hne : j ≠ B - q + 1)
    (h : feas p q i j A B) : feas p q i (j - 1) A B := by
  rcases h with h | h
  · exact Or.inl h
  · right
    omega

/-- (3) Enlargement threshold candidates: if some `(i, j)` makes the group
feasible, the enlargement cost from `(I, J)` is minimized at a feasible
point with `i = I` or `i = A - p + 1` for some type, and `j = J` or
`j = B - q + 1` for some type. -/
theorem enlargement_threshold {p q I J : ℕ} {types : List (ℕ × ℕ)}
    (hfeas : ∃ i j, groupFeas p q i j types) :
    ∃ i j, groupFeas p q i j types ∧
      (∀ i' j', groupFeas p q i' j' types →
        enlargeCost I J i j ≤ enlargeCost I J i' j') ∧
      (i = I ∨ ∃ t ∈ types, i = t.1 - p + 1) ∧
      (j = J ∨ ∃ t ∈ types, j = t.2 - q + 1) := by
  classical
  obtain ⟨i₀, j₀, h₀⟩ := hfeas
  -- Normalize to `i ≥ I`, `j ≥ J` at no extra cost.
  have hnorm : groupFeas p q (max i₀ I) (max j₀ J) types := by
    intro t ht
    exact feas_mono (le_max_left _ _) (le_max_left _ _) (h₀ t ht)
  have hcosts : ∃ c, ∃ ij : ℕ × ℕ,
      (groupFeas p q ij.1 ij.2 types ∧ I ≤ ij.1 ∧ J ≤ ij.2) ∧
      enlargeCost I J ij.1 ij.2 = c :=
    ⟨_, (max i₀ I, max j₀ J),
      ⟨hnorm, le_max_right _ _, le_max_right _ _⟩, rfl⟩
  obtain ⟨⟨i, j⟩, hmem, hcost_eq⟩ := Nat.find_spec hcosts
  have hmin : ∀ ij : ℕ × ℕ,
      (groupFeas p q ij.1 ij.2 types ∧ I ≤ ij.1 ∧ J ≤ ij.2) →
      enlargeCost I J i j ≤ enlargeCost I J ij.1 ij.2 := by
    intro ij hij
    rw [hcost_eq]
    exact Nat.find_min' hcosts ⟨ij, hij, rfl⟩
  obtain ⟨hg, hiI, hjJ⟩ := hmem
  refine ⟨i, j, hg, ?_, ?_, ?_⟩
  · intro i' j' hg'
    have h1 := hmin (max i' I, max j' J)
      ⟨fun t ht => feas_mono (le_max_left _ _) (le_max_left _ _) (hg' t ht),
       le_max_right _ _, le_max_right _ _⟩
    have hcost : enlargeCost I J (max i' I) (max j' J) = enlargeCost I J i' j' := by
      unfold enlargeCost
      congr 1 <;> congr 1 <;> omega
    rwa [hcost] at h1
  · by_contra hcon
    push Not at hcon
    obtain ⟨hi_ne, hthresh⟩ := hcon
    have hi_gt : I < i := lt_of_le_of_ne hiI (Ne.symm hi_ne)
    have hlower : groupFeas p q (i - 1) j types := by
      intro t ht
      apply feas_lower_i (by omega) _ (hg t ht)
      intro hEq
      exact hthresh t ht hEq
    have hlt := hmin (i - 1, j) ⟨hlower, by omega, hjJ⟩
    have hcost : enlargeCost I J (i - 1) j < enlargeCost I J i j := by
      unfold enlargeCost
      have hpow : 2 ^ (i - 1 - I) < 2 ^ (i - I) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact (Nat.mul_lt_mul_right (pow_pos (by norm_num : (0:ℕ) < 3) _)).mpr hpow
    exact absurd hlt (not_le_of_gt hcost)
  · by_contra hcon
    push Not at hcon
    obtain ⟨hj_ne, hthresh⟩ := hcon
    have hj_gt : J < j := lt_of_le_of_ne hjJ (Ne.symm hj_ne)
    have hlower : groupFeas p q i (j - 1) types := by
      intro t ht
      apply feas_lower_j (by omega) _ (hg t ht)
      intro hEq
      exact hthresh t ht hEq
    have hlt := hmin (i, j - 1) ⟨hlower, hiI, by omega⟩
    have hcost : enlargeCost I J i (j - 1) < enlargeCost I J i j := by
      unfold enlargeCost
      have hpow : 3 ^ (j - 1 - J) < 3 ^ (j - J) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact (Nat.mul_lt_mul_left (pow_pos (by norm_num : (0:ℕ) < 2) _)).mpr hpow
    exact absurd hlt (not_le_of_gt hcost)

/-- (4) The `(8, 2)` hard filter: no `(i, j)` makes the group feasible iff
some type has `A ≥ 8` and `B ≥ 2`. -/
theorem no_feasible_iff {p q : ℕ} {types : List (ℕ × ℕ)} :
    (¬ ∃ i j, groupFeas p q i j types) ↔
      ∃ t ∈ types, 8 ≤ t.1 ∧ 2 ≤ t.2 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    apply h
    refine ⟨8, 2, fun t ht => ?_⟩
    have ht' := hcon t ht
    by_cases hA : t.1 < 8
    · left
      have h1 : min (p + 8) 8 = 8 := by omega
      omega
    · right
      have hB : t.2 < 2 := ht' (by omega)
      have h1 : min (q + 2) 2 = 2 := by omega
      omega
  · rintro ⟨t, ht, hA, hB⟩ ⟨i, j, hg⟩
    rcases hg t ht with h | h
    · have h1 : min (p + i) 8 ≤ 8 := min_le_right _ _
      omega
    · have h1 : min (q + j) 2 ≤ 2 := min_le_right _ _
      omega

end MarkedHellyEnlargement
end CollatzConjecture
