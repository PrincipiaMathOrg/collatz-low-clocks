import Collatz.Community.Ledger.EventualOrbitIsolation

/-! # Climbing labels: what the tripling induction can pay, pointwise

For a parent `B` and a label `L`, the induction (shortcut invariance, smaller-weight tripling pairs
and the 38-interval) forces `P L ↔ P 1` for every admissible `P` exactly when `L` is joined to `1`
by orbit meetings and the induction's edges (`forced_iff_chain`, the completeness half of
Theorem K). Every such chain touches the window `[1, 9 * W B + 1]`: the orbit of `L` meets an
edge endpoint there (`window_of_forced`). So while the orbit of `L` and every backward arm hanging
off it stay above `9 * W B + 1`, the induction can pay nothing that plain descent of the
orbit does not. Critique n-b00c55a096 (part m-3fbe573a92bf). -/

namespace CollatzConjecture.ClimbingLabelWindow

open Relation CollatzConjecture.EventualOrbitIsolation

/-- The certificate relation at parent `B`. -/
abbrev R (W : ℕ → ℕ) (B : ℕ) (x y : ℕ) : Prop := Meets shortcutStep x y ∨ tripEdge W B x y

theorem tripEdge_symm {W : ℕ → ℕ} {B x y : ℕ} (h : tripEdge W B x y) : tripEdge W B y x := by
  rcases h with ⟨c, hc, h9, hlt, hxy⟩ | ⟨n, hn, hs, hxy⟩
  · refine Or.inl ⟨c, hc, h9, hlt, ?_⟩
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · refine Or.inr ⟨n, hn, hs, ?_⟩
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

theorem R_symm {W : ℕ → ℕ} {B x y : ℕ} (h : R W B x y) : R W B y x := by
  rcases h with h | h
  · exact Or.inl (meets_symm h)
  · exact Or.inr (tripEdge_symm h)

theorem chain_symm {W : ℕ → ℕ} {B x y : ℕ} (h : ReflTransGen (R W B) x y) :
    ReflTransGen (R W B) y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hyz ih => exact ReflTransGen.head (R_symm hyz) ih

/-- Exactness of certificates (completeness of Theorem K): `L` is forced to agree with `1` by every
shortcut-invariant `P` that agrees below `B` in weight iff `L` is joined to `1` by a chain. -/
theorem forced_iff_chain {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (B L : ℕ) :
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → TriplingAgreementBelowWith W P B →
      (P L ↔ P 1)) ↔
    ReflTransGen (R W B) L 1 := by
  constructor
  · intro h
    let P : ℕ → Prop := fun x => ReflTransGen (R W B) x 1
    have hp : ∀ n, P n ↔ P (shortcutStep n) := by
      intro n
      constructor
      · intro hn
        exact ReflTransGen.head (Or.inl ⟨0, 1, rfl⟩) hn
      · intro hn
        exact ReflTransGen.head (Or.inl ⟨1, 0, rfl⟩) hn
    have hb : TriplingAgreementBelowWith W P B := by
      intro c hc h9 hlt
      constructor
      · intro hcP
        exact ReflTransGen.head (Or.inr (Or.inl ⟨c, hc, h9, hlt, Or.inr ⟨rfl, rfl⟩⟩)) hcP
      · intro hcP
        exact ReflTransGen.head (Or.inr (Or.inl ⟨c, hc, h9, hlt, Or.inl ⟨rfl, rfl⟩⟩)) hcP
    exact (h P hp hb).mpr ReflTransGen.refl
  · intro hc P hp hb
    exact label_of_chain hp (tripEdge_sound hp hw hb) hc

/-- Every endpoint of an induction edge is at most `9 * W B + 1`. -/
theorem tripEdge_endpoint_le {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B x y : ℕ}
    (h : tripEdge W B x y) : x ≤ 9 * W B + 1 ∧ y ≤ 9 * W B + 1 := by
  have hge : ∀ c, c ≤ W c := fun c => (extendedTriplingWeight_ge c).trans (hw.1 c)
  rcases h with ⟨c, hc, h9, hlt, hxy⟩ | ⟨n, hn, hs, hxy⟩
  · have := hge c
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega
  · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> omega

/-- The window theorem: if the induction forces `P L ↔ P 1`, then the orbit of `L` meets a number
at most `9 * W B + 1` (an edge endpoint, or `1` itself). -/
theorem window_of_forced {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B L : ℕ}
    (h : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → TriplingAgreementBelowWith W P B →
      (P L ↔ P 1)) :
    ∃ y, y ≤ 9 * W B + 1 ∧ Meets shortcutStep L y := by
  have hc := chain_symm ((forced_iff_chain hw B L).mp h)
  by_contra hno
  push Not at hno
  have iso : ∀ x y, tripEdge W B x y → ¬ Meets shortcutStep x L ∧ ¬ Meets shortcutStep y L := by
    intro x y hxy
    obtain ⟨hx, hy⟩ := tripEdge_endpoint_le hw hxy
    exact ⟨fun hm => hno x hx (meets_symm hm), fun hm => hno y hy (meets_symm hm)⟩
  have hm : Meets shortcutStep 1 L := (chain_iff shortcutStep (tripEdge W B) L 1 iso).mp hc
  exact (hno 1 (by omega)) (meets_symm hm)

end CollatzConjecture.ClimbingLabelWindow

#print axioms CollatzConjecture.ClimbingLabelWindow.forced_iff_chain
#print axioms CollatzConjecture.ClimbingLabelWindow.window_of_forced
