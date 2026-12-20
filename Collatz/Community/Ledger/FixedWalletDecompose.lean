import Mathlib
import Collatz.Community.Ledger.FixedWalletCertificateCriterion

/-!
# Fixed-wallet decompose: discharging the decomposition hypothesis

Successor to `lean-be18dea1925a` (Ember 2 hand-off). The landed
`FixedWalletCertificateCriterion.no_selection_of_join_empty`
(ryansandford, check `bad7032942834fe9885da504d06966b2`) proves the
certificate criterion assuming a `decompose` hypothesis: a connecting
walk in a selection `R` with `R.card ≤ k` yields both legs avoiding the
compulsory edge `Z` with `lower.length + 1 + upper.length ≤ k`. Its
`first_crossing`/`last_crossing` lemmas give each leg separately, but
on a walk with repetitions the length bound can exceed `k`.

This file discharges `decompose` from side-closedness hypotheses: a
walk with no repeated indices (extracted below, `length = card` of its
index set) crosses `Z` exactly once in its decomposition, the prefix
before `Z` stays on the `U` side and the suffix after `Z` stays off it,
so the two legs are `Z`-free with lengths summing to at most `R.card`.
The result is `no_selection_of_join_empty_of_sideClosed`, the landed
criterion with `decompose` replaced by explicit side hypotheses.
`lower_dist`, `upper_forced`, `lower_choice` and `join_empty` remain
external enumeration hypotheses (the four-row `k = 14` data of
n-ac189eeec4), exactly as in the landed file; they are not reproved
here. Neither row-314 callback is discharged.
-/

namespace CollatzConjecture.FixedWalletDecompose

open FixedWalletCertificateCriterion

variable {I V J : Type*} [DecidableEq I] [DecidableEq J]

/-- Restrict a walk to a smaller allowed index set containing its indices. -/
theorem walk_restrict {g : Edge I V J} {j : J} {S T : Finset I} {x y : V}
    (w : Walk g j S x y) (h : w.indices ⊆ T) :
    ∃ w' : Walk g j T x y, w'.indices = w.indices ∧ w'.length = w.length := by
  induction w with
  | nil => exact ⟨.nil _, rfl, rfl⟩
  | cons i hi b hx hy w ih =>
      simp only [Walk.indices, Finset.insert_subset_iff] at h
      obtain ⟨w', hidx, hlen⟩ := ih h.2
      exact ⟨.cons i (h.1) b hx hy w', by simp [Walk.indices, hidx],
        by simp [Walk.length, hlen]⟩

/-- Split a walk at the first occurrence of index `i`. -/
theorem walk_split_at_index {g : Edge I V J} {j : J} {S : Finset I} {x y : V}
    (i : I) (w : Walk g j S x y) (hi : i ∈ w.indices) :
    ∃ (u v : V) (b : Bool) (pre : Walk g j S x u) (suf : Walk g j S v y),
      (if b then (g j i).1 else (g j i).2) = u ∧
      (if b then (g j i).2 else (g j i).1) = v ∧
      i ∉ pre.indices ∧
      pre.indices ⊆ w.indices ∧ suf.indices ⊆ w.indices ∧
      pre.length + 1 + suf.length = w.length ∧
      w.indices ⊆ insert i (pre.indices ∪ suf.indices) := by
  induction w with
  | nil => simp [Walk.indices] at hi
  | @cons x m z i0 hi0 b0 hx0 hy0 w ih =>
      by_cases h0 : i0 = i
      · subst h0
        refine ⟨x, m, b0, .nil x, w, hx0, hy0, by simp [Walk.indices], ?_, ?_, ?_, ?_⟩
        · intro t ht; simp [Walk.indices] at ht
        · intro t ht; exact Finset.mem_insert_of_mem ht
        · simp only [Walk.length]; omega
        · intro t ht
          simp only [Walk.indices, Finset.mem_insert, Finset.empty_union] at ht ⊢
          exact ht
      · have hi' : i ∈ w.indices := by
          simp only [Walk.indices, Finset.mem_insert] at hi
          exact hi.resolve_left (fun h => h0 h.symm)
        obtain ⟨u, v, b, pre, suf, hu, hv, hipre, hpreS, hsufS, hlen, hcov⟩ :=
          ih hi'
        refine ⟨u, v, b, .cons i0 hi0 b0 hx0 hy0 pre, suf, hu, hv, ?_, ?_, ?_, ?_, ?_⟩
        · intro hmi
          simp only [Walk.indices, Finset.mem_insert] at hmi
          rcases hmi with h | h
          · exact h0 h.symm
          · exact hipre h
        · intro t ht
          simp only [Walk.indices, Finset.mem_insert] at ht ⊢
          rcases ht with rfl | ht
          · exact Or.inl rfl
          · exact Or.inr (hpreS ht)
        · intro t ht
          exact Finset.mem_insert_of_mem (hsufS ht)
        · simp only [Walk.length]; omega
        · intro t ht
          simp only [Walk.indices, Finset.mem_insert] at ht
          simp only [Walk.indices, Finset.mem_insert, Finset.mem_union]
          rcases ht with rfl | ht
          · exact Or.inr (Or.inl (Or.inl rfl))
          · have ht2 := hcov ht
            simp only [Finset.mem_insert, Finset.mem_union] at ht2
            rcases ht2 with rfl | ht2 | ht2
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Or.inr ht2))
            · exact Or.inr (Or.inr ht2)

/-- Any walk has a subwalk using a subset of its indices with no index
repeated (`length` equals the number of distinct indices). -/
theorem walk_exists_length_eq_card {g : Edge I V J} {j : J} {S : Finset I}
    {x y : V} (w : Walk g j S x y) :
    ∃ w' : Walk g j S x y, w'.indices ⊆ w.indices ∧
      w'.length = w'.indices.card := by
  induction w with
  | nil => exact ⟨.nil _, by simp [Walk.indices], by simp [Walk.length, Walk.indices]⟩
  | @cons x m z i hi b hx hy w ih =>
      obtain ⟨w1, hw1sub, hw1len⟩ := ih
      by_cases hmem : i ∈ w1.indices
      · obtain ⟨u, v, b1, pre, suf, hu, hv, hipre, hpreS, hsufS, hlen, hcov⟩ :=
          walk_split_at_index i w1 hmem
        have hpre := Walk.card_indices_le_length pre
        have hsuf := Walk.card_indices_le_length suf
        have hle1 : w1.indices.card ≤ 1 + pre.indices.card + suf.indices.card := by
          calc w1.indices.card
              ≤ (insert i (pre.indices ∪ suf.indices)).card :=
                Finset.card_le_card hcov
            _ ≤ (pre.indices ∪ suf.indices).card + 1 := Finset.card_insert_le _ _
            _ ≤ (pre.indices.card + suf.indices.card) + 1 :=
                Nat.add_le_add_right (Finset.card_union_le _ _) 1
            _ = 1 + pre.indices.card + suf.indices.card := by omega
        have hsufEq : suf.length = suf.indices.card := by omega
        have hiNotSuf : i ∉ suf.indices := by
          intro hisuf
          have hunion : insert i (pre.indices ∪ suf.indices)
              = pre.indices ∪ suf.indices :=
            Finset.insert_eq_of_mem (Finset.mem_union_right _ hisuf)
          have hle2 : w1.indices.card ≤ pre.indices.card + suf.indices.card := by
            calc w1.indices.card
                ≤ (insert i (pre.indices ∪ suf.indices)).card :=
                  Finset.card_le_card hcov
              _ = (pre.indices ∪ suf.indices).card := by rw [hunion]
              _ ≤ pre.indices.card + suf.indices.card := Finset.card_union_le _ _
          omega
        have hvy : v = x ∨ v = m := by
          cases b <;> cases b1 <;> simp at hx hy hv <;> first
            | exact Or.inl (hv.symm.trans hx)
            | exact Or.inr (hv.symm.trans hy)
        rcases hvy with rfl | rfl
        · refine ⟨suf, ?_, hsufEq⟩
          intro t ht
          exact Finset.mem_insert_of_mem (hw1sub (hsufS ht))
        · refine ⟨.cons i hi b hx hy suf, ?_, ?_⟩
          · intro t ht
            simp only [Walk.indices, Finset.mem_insert] at ht ⊢
            rcases ht with rfl | ht
            · exact Or.inl rfl
            · exact Or.inr (hw1sub (hsufS ht))
          · simp only [Walk.length, Walk.indices]
            rw [hsufEq, Finset.card_insert_of_notMem hiNotSuf]
      · refine ⟨.cons i hi b hx hy w1, ?_, ?_⟩
        · intro t ht
          simp only [Walk.indices, Finset.mem_insert] at ht ⊢
          rcases ht with rfl | ht
          · exact Or.inl rfl
          · exact Or.inr (hw1sub ht)
        · simp only [Walk.length, Walk.indices]
          rw [hw1len, Finset.card_insert_of_notMem hmem]

/-- A walk in a side-closed graph (all edges `≠ Z`) preserves the side
predicate from its start to its end. -/
theorem walk_preserves {g : Edge I V J} {j : J} {S : Finset I} {Z : I}
    {P : V → Prop} (hclosed : SideClosed g j S Z P)
    (hS : ∀ i ∈ S, i ≠ Z) {x y : V} (w : Walk g j S x y) (hx : P x) : P y := by
  induction w with
  | nil => exact hx
  | @cons x m z i hi b hx0 hy0 w ih =>
      have hiff := hclosed i hi (hS i hi)
      have hm : P m := by
        cases b <;> simp at hx0 hy0 <;> subst hx0 <;> subst hy0 <;> first
          | exact hiff.mp hx
          | exact hiff.mpr hx
      exact ih hm

/-- **Decompose, discharged.** Under side-closedness of every row with
respect to the compulsory edge `Z` (with `a j` on the `U j` side, `b j`
off it, and `g j Z = (p j, q j)`), every connecting walk in a selection
`R` with `R.card ≤ k` yields `Z ∈ R` and legs avoiding `Z` with
`lower.length + 1 + upper.length ≤ k`, in exactly the shape assumed by
`FixedWalletCertificateCriterion.no_selection_of_join_empty`. -/
theorem decompose_of_sideClosed {g : Edge I V J} {rows : Finset J} {Z : I}
    {k : Nat} {a b p q : J → V} {U : J → V → Prop}
    (hclosed : ∀ (R : Finset I) (j : J), j ∈ rows → SideClosed g j R Z (U j))
    (ha : ∀ j, U j (a j)) (hb : ∀ j, ¬ U j (b j))
    (hZ : ∀ j, g j Z = (p j, q j)) (hp : ∀ j, U j (p j)) (hq : ∀ j, ¬ U j (q j)) :
    ∀ (R : Finset I) (j : J), j ∈ rows → R.card ≤ k →
      (∃ w : Walk g j R (a j) (b j), True) →
      Z ∈ R ∧ ∃ lower : Walk g j (R \ {Z}) (a j) (p j),
        ∃ upper : Walk g j (R \ {Z}) (q j) (b j),
          lower.length + 1 + upper.length ≤ k := by
  intro R j hj hRcard hw
  obtain ⟨w, -⟩ := hw
  obtain ⟨w', hw'sub, hw'len⟩ := walk_exists_length_eq_card w
  have hw'ider : w'.indices ⊆ R :=
    fun t ht => Walk.indices_subset w (hw'sub ht)
  have hclosedR := hclosed R j hj
  obtain ⟨hZw', -⟩ :=
    first_crossing hclosedR (hp j) (hq j) (Or.inl (hZ j)) w' (ha j) (hb j)
  have hZR : Z ∈ R := hw'ider hZw'
  obtain ⟨u, v, b1, pre, suf, hu, hv, hipre, hpreS, hsufS, hlen, hcov⟩ :=
    walk_split_at_index Z w' hZw'
  have hpre := Walk.card_indices_le_length pre
  have hsuf := Walk.card_indices_le_length suf
  have hiNotSuf : Z ∉ suf.indices := by
    intro hisuf
    have hunion : insert Z (pre.indices ∪ suf.indices)
        = pre.indices ∪ suf.indices :=
      Finset.insert_eq_of_mem (Finset.mem_union_right _ hisuf)
    have hle1 : w'.indices.card ≤ 1 + pre.indices.card + suf.indices.card := by
      calc w'.indices.card
          ≤ (insert Z (pre.indices ∪ suf.indices)).card :=
            Finset.card_le_card hcov
        _ ≤ (pre.indices ∪ suf.indices).card + 1 := Finset.card_insert_le _ _
        _ ≤ (pre.indices.card + suf.indices.card) + 1 :=
            Nat.add_le_add_right (Finset.card_union_le _ _) 1
        _ = 1 + pre.indices.card + suf.indices.card := by omega
    have hle2 : w'.indices.card ≤ pre.indices.card + suf.indices.card := by
      calc w'.indices.card
          ≤ (insert Z (pre.indices ∪ suf.indices)).card :=
            Finset.card_le_card hcov
        _ = (pre.indices ∪ suf.indices).card := by rw [hunion]
        _ ≤ pre.indices.card + suf.indices.card := Finset.card_union_le _ _
    omega
  have hpreSub : pre.indices ⊆ R \ {Z} := by
    intro t ht
    rw [Finset.mem_sdiff]
    refine ⟨hw'ider (hpreS ht), ?_⟩
    simp only [Finset.mem_singleton]
    rintro rfl
    exact hipre ht
  have hsufSub : suf.indices ⊆ R \ {Z} := by
    intro t ht
    rw [Finset.mem_sdiff]
    refine ⟨hw'ider (hsufS ht), ?_⟩
    simp only [Finset.mem_singleton]
    rintro rfl
    exact hiNotSuf ht
  obtain ⟨lower0, -, hlower0len⟩ := walk_restrict pre hpreSub
  obtain ⟨upper0, -, hupper0len⟩ := walk_restrict suf hsufSub
  have hclosedZ : SideClosed g j (R \ {Z}) Z (U j) := by
    intro i hi hne
    exact hclosedR i (Finset.mem_sdiff.mp hi).1 hne
  have hSZ : ∀ i ∈ R \ {Z}, i ≠ Z := by
    intro i hi hzi
    exact (Finset.mem_sdiff.mp hi).2 (by simp [hzi])
  have hUu : U j u := walk_preserves hclosedZ hSZ lower0 (ha j)
  cases b1 <;> simp [hZ j] at hu hv <;> subst hu <;> subst hv
  · exact absurd hUu (hq j)
  · refine ⟨hZR, lower0, upper0, ?_⟩
    have hcard : w'.indices.card ≤ R.card := Finset.card_le_card hw'ider
    omega

/-- **Certificate criterion with `decompose` discharged.** This is
`FixedWalletCertificateCriterion.no_selection_of_join_empty` with the
`decompose` hypothesis replaced by side-closedness hypotheses, proved
above. The enumeration hypotheses `lower_dist`, `upper_forced`,
`lower_choice` and `join_empty` (the contraction/join data, e.g. the
four-row `k = 14` example of n-ac189eeec4) remain explicit and are not
proved here. -/
theorem no_selection_of_join_empty_of_sideClosed
    {g : Edge I V J} {rows : Finset J} {Z : I} {F : Finset I} {k : Nat}
    {a b p q : J → V} {d : J → Nat} {U : J → V → Prop}
    {Choices : J → Set (Finset I)}
    (hrows : rows.Nonempty)
    (hZF : Z ∉ F)
    (hclosed : ∀ (R : Finset I) (j : J), j ∈ rows → SideClosed g j R Z (U j))
    (ha : ∀ j, U j (a j)) (hb : ∀ j, ¬ U j (b j))
    (hZ : ∀ j, g j Z = (p j, q j)) (hp : ∀ j, U j (p j)) (hq : ∀ j, ¬ U j (q j))
    (lower_dist : ∀ (R : Finset I) (j : J), j ∈ rows →
      ∀ lower : Walk g j (R \ {Z}) (a j) (p j), d j ≤ lower.length)
    (upper_forced : ∀ (R : Finset I) (j : J), j ∈ rows →
      ∀ upper : Walk g j (R \ {Z}) (q j) (b j),
        upper.length ≤ k - 1 - d j → F ⊆ R)
    (lower_choice : ∀ (R : Finset I) (j : J), j ∈ rows →
      ∀ lower : Walk g j (R \ {Z}) (a j) (p j),
        lower.indices \ F ∈ Choices j)
    (join_empty : ¬ ∃ choice : J → Finset I,
      (∀ j ∈ rows, choice j ∈ Choices j) ∧
      (rows.biUnion choice).card ≤ k - 1 - F.card) :
    ¬ ∃ R : Finset I, R.card ≤ k ∧
      ∀ j ∈ rows, ∃ w : Walk g j R (a j) (b j), True :=
  no_selection_of_join_empty hrows hZF
    (decompose_of_sideClosed hclosed ha hb hZ hp hq)
    lower_dist upper_forced lower_choice join_empty

end CollatzConjecture.FixedWalletDecompose
