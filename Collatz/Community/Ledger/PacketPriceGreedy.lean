import Mathlib

/-!
# The greedy basis by real size, and the triangular replacement (anton n-0cc5c6763d §3)

Mathematics: anton (n-0cc5c6763d, §3 "A basis with the starting coordinates"), checked by
joshuaalsalihi (n-e761b10615). Lean: lean-183. Pure linear algebra over a field.

* `greedy`: a finite set `G` of vectors with a real weight `w`, and a subset `R ⊆ G` whose
  every weight level `R_c` is independent modulo `span G_{<c}`. Then there is an independent
  `B ⊆ G` containing `R` with `span G_{<c} ≤ span B_{<c}` for every `c` (in particular
  `G ⊆ span B`). This is anton's greedy choice in order of increasing `λ`, with priority to
  the starting coordinates on ties.
* `tri`: replacing each `r ∈ R ⊆ B` by `μ r` with `μ r - r ∈ span B_{<w r}` keeps an
  independent family (a triangular change of determinant one).

No sorry, no axiom, no native_decide.
-/

namespace PacketWindow
namespace Price

open Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The elements of `G` of weight `< c`. -/
def below (w : V → ℝ) (G : Set V) (c : ℝ) : Set V := {g | g ∈ G ∧ w g < c}

/-- The elements of `R` of weight exactly `c`. -/
def level (w : V → ℝ) (R : Set V) (c : ℝ) : Set V := {r | r ∈ R ∧ w r = c}

theorem below_mono (w : V → ℝ) {G G' : Set V} (h : G ⊆ G') (c : ℝ) :
    below w G c ⊆ below w G' c := fun _ hg => ⟨h hg.1, hg.2⟩

theorem below_subset (w : V → ℝ) (G : Set V) (c : ℝ) : below w G c ⊆ G := fun _ hg => hg.1

/-- **Greedy basis.** -/
theorem greedy (w : V → ℝ) : ∀ (G : Finset V) (R : Set V), R ⊆ G →
    (∀ c, LinearIndepOn K id (level w R c) ∧
      Disjoint (span K (level w R c)) (span K (below w G c))) →
    ∃ B ⊆ (G : Set V), R ⊆ B ∧ LinearIndepOn K id B ∧ (G : Set V) ⊆ span K B ∧
      ∀ c, span K (below w G c) ≤ span K (below w B c) := by
  classical
  intro G
  induction h : G.card using Nat.strong_induction_on generalizing G with
  | _ N ih =>
  intro R hRG hR
  rcases G.eq_empty_or_nonempty with hG | hne
  · subst hG
    have hR0 : R = ∅ := Set.subset_eq_empty hRG (by simp)
    subst hR0
    refine ⟨∅, by simp, le_rfl, linearIndepOn_empty K id, by simp, fun c => ?_⟩
    simp [below]
  set cs := G.sup' hne w with hcs
  set G' := G.filter (fun g => w g < cs) with hG'
  set R' : Set V := below w R cs with hR'
  have hG'coe : (G' : Set V) = below w (G : Set V) cs := by
    ext g; simp [hG', below]
  have hcard : G'.card < N := by
    rw [← h]
    apply Finset.card_lt_card
    obtain ⟨x, hx, hxs⟩ := Finset.exists_mem_eq_sup' hne w
    refine Finset.filter_ssubset.mpr ⟨x, hx, ?_⟩
    rw [← hcs] at hxs; rw [hxs]; exact lt_irrefl _
  have hRG' : R' ⊆ G' := by
    rw [hG'coe]; exact below_mono w hRG cs
  have hlev : ∀ c, level w R' c ⊆ level w R c := fun c r hr => ⟨hr.1.1, hr.2⟩
  have hbel : ∀ c, below w (G' : Set V) c ⊆ below w (G : Set V) c := fun c =>
    below_mono w (by rw [hG'coe]; exact below_subset w _ _) c
  obtain ⟨B', hB'G', hR'B', hB'ind, hG'B', hB'below⟩ := ih G'.card hcard G' rfl R' hRG'
    (fun c => ⟨(hR c).1.mono (hlev c),
      (hR c).2.mono (span_mono (hlev c)) (span_mono (hbel c))⟩)
  set Rt := level w R cs with hRt
  have hdisj : Disjoint (span K B') (span K Rt) := by
    refine ((hR cs).2.symm).mono (span_mono ?_) le_rfl
    rw [← hG'coe]; exact hB'G'
  have hT := hB'ind.id_union (hR cs).1 hdisj
  have hle : ∀ g ∈ (G : Set V), w g ≤ cs := fun g hg => Finset.le_sup' w hg
  have hTG : B' ∪ Rt ⊆ (G : Set V) := by
    refine Set.union_subset (hB'G'.trans ?_) fun r hr => hRG hr.1
    rw [hG'coe]; exact below_subset w _ _
  obtain ⟨b, hbG, hTb, hGb, hbind⟩ := exists_linearIndepOn_id_extension hT hTG
  refine ⟨b, hbG, fun r hr => ?_, hbind, hGb, fun c => ?_⟩
  · rcases lt_or_eq_of_le (hle r (hRG hr)) with hlt | heq
    · exact hTb (Or.inl (hR'B' ⟨hr, hlt⟩))
    · exact hTb (Or.inr ⟨hr, heq⟩)
  · by_cases hc : c ≤ cs
    · have h1 : below w (G : Set V) c ⊆ below w (G' : Set V) c := by
        intro g hg
        refine ⟨?_, hg.2⟩
        rw [hG'coe]; exact ⟨hg.1, lt_of_lt_of_le hg.2 hc⟩
      refine (span_mono h1).trans ((hB'below c).trans (span_mono ?_))
      exact below_mono w (fun x hx => hTb (Or.inl hx)) c
    · push_neg at hc
      have h2 : below w b c = b := by
        ext x; constructor
        · exact fun hx => hx.1
        · exact fun hx => ⟨hx, lt_of_le_of_lt (hle x (hbG hx)) hc⟩
      rw [h2]
      exact span_le.mpr ((below_subset w _ c).trans hGb)

open Classical in
/-- **Triangular replacement.** -/
theorem tri (w : V → ℝ) (B : Finset V) (hB : LinearIndepOn K id (B : Set V)) (R : Set V)
    (μ : V → V) (hμ : ∀ r ∈ R, r ∈ B → μ r - r ∈ span K (below w (B : Set V) (w r))) :
    LinearIndependent K (fun b : (B : Set V) => if (b : V) ∈ R then μ b else (b : V)) := by
  classical
  set f : ↥(B : Set V) → V := fun b => if (b : V) ∈ R then μ b else (b : V) with hf
  have hfB : ∀ b : ↥(B : Set V), f b ∈ span K (B : Set V) := by
    intro b
    by_cases hb : (b : V) ∈ R
    · simp only [hf, if_pos hb]
      have := hμ b hb b.2
      have h2 : μ b - b ∈ span K (B : Set V) := span_mono (below_subset w _ _) this
      have h3 : (b : V) ∈ span K (B : Set V) := subset_span b.2
      simpa using add_mem h2 h3
    · simp only [hf, if_neg hb]; exact subset_span b.2
  have key : ∀ n, ∀ b ∈ B, (B.filter (fun x => w x < w b)).card = n →
      b ∈ span K (Set.range f) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro b hb hn
    by_cases hbR : b ∈ R
    · have hfb : μ b ∈ span K (Set.range f) := by
        apply subset_span
        exact ⟨⟨b, hb⟩, by simp [hf, hbR]⟩
      have hlow : below w (B : Set V) (w b) ⊆ span K (Set.range f) := by
        intro x hx
        have hxB : x ∈ B := hx.1
        refine ih _ ?_ x hxB rfl
        rw [← hn]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.mpr ⟨x, ?_, ?_⟩
        · simp only [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, lt_trans hy.2 hx.2⟩
        · simp only [Finset.mem_filter]; exact ⟨hxB, hx.2⟩
        · simp
      have := sub_mem hfb (span_le.mpr hlow (hμ b hbR hb))
      simpa using this
    · apply subset_span
      exact ⟨⟨b, hb⟩, by simp [hf, hbR]⟩
  have hspan : span K (Set.range f) = span K (B : Set V) := by
    apply le_antisymm
    · exact span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hfB b)
    · exact span_le.mpr fun b hb => key _ b hb rfl
  rw [linearIndependent_iff_card_eq_finrank_span]
  have hli : LinearIndependent K (fun x : (B : Set V) => (x : V)) := hB
  have := (finrank_span_eq_card hli)
  rw [Set.finrank, hspan]
  rw [show Set.range (fun x : (B : Set V) => (x : V)) = (B : Set V) from Subtype.range_coe]
    at this
  exact this.symm

end Price
end PacketWindow
