import Collatz.Ledger.ShortcutOrbitCompression

/-! # Finite outgoing certificates for actual first rebounds -/

namespace CollatzConjecture

open Finset Function
open scoped BigOperators Classical

/-- Maximum of the shortcut states before the specified clock. -/
def shortcutPrefixMaximum (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => max a (shortcutPrefixMaximum (shortcutStep a) h)

theorem shortcutPrefixMaximum_lt_iff {a h q : ℕ} (hq : 0 < q) :
    shortcutPrefixMaximum a h < q ↔ ∀ t < h, shortcutStep^[t] a < q := by
  induction h generalizing a with
  | zero => simp [shortcutPrefixMaximum, hq]
  | succ h ih =>
    rw [shortcutPrefixMaximum, max_lt_iff, ih]
    constructor
    · rintro ⟨ha, ht⟩ t htr
      cases t with
      | zero => simpa using ha
      | succ j => rw [iterate_succ_apply]; exact ht j (by omega)
    · intro ht
      refine ⟨by simpa using ht 0 (by omega), fun j hj => ?_⟩
      simpa only [iterate_succ_apply] using ht (j + 1) (by omega)

/-- The first shortcut visit at or above a height. -/
def shortcutFirstAtLeast (a q t : ℕ) : Prop :=
  q ≤ shortcutStep^[t] a ∧ ∀ j < t, shortcutStep^[j] a < q

/-- A first crossing in the inclusive clock window is determined by two prefix maxima. -/
theorem exists_shortcutFirstAtLeast_iff_prefixMaximum {a q lo hi : ℕ} (hq : 0 < q) :
    (∃ t, lo ≤ t ∧ t ≤ hi ∧ shortcutFirstAtLeast a q t) ↔
      shortcutPrefixMaximum a lo < q ∧ q ≤ shortcutPrefixMaximum a (hi + 1) := by
  constructor
  · rintro ⟨t, hlo, hhi, ht, hprior⟩
    refine ⟨(shortcutPrefixMaximum_lt_iff hq).2 (fun j hj => hprior j (hj.trans_le hlo)),
      le_of_not_gt (fun h => ?_)⟩
    exact (not_lt_of_ge ht) ((shortcutPrefixMaximum_lt_iff hq).1 h t (by omega))
  · rintro ⟨hlo, hhi⟩
    have hex : ∃ t, q ≤ shortcutStep^[t] a := by
      by_contra! h
      exact (not_lt_of_ge hhi) ((shortcutPrefixMaximum_lt_iff hq).2 (fun t _ => h t))
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex, ?_⟩
    · by_contra! h
      exact (not_lt_of_ge (Nat.find_spec hex)) ((shortcutPrefixMaximum_lt_iff hq).1 hlo _ h)
    · by_contra! h
      have hm : shortcutPrefixMaximum a (hi + 1) < q := (shortcutPrefixMaximum_lt_iff hq).2
        (fun t ht => lt_of_not_ge (fun hbad => by have hb := Nat.find_min' hex hbad; omega))
      exact (not_lt_of_ge hhi) hm
    · intro j hj
      exact lt_of_not_ge (fun hbad => (not_le_of_gt hj) (Nat.find_min' hex hbad))

/-- A genuine first rebound to the source height, measured from its first descent. -/
def shortcutReboundWindow (Y lo hi n : ℕ) : Prop :=
  ∃ τ, shortcutStep^[τ] n ≤ Y ∧ (∀ i < τ, Y < shortcutStep^[i] n) ∧
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ shortcutFirstAtLeast (shortcutStep^[τ] n) n t

/-- Sources with the given low landing label whose heights lie in its outgoing interval. -/
noncomputable def shortcutReboundLandingCell (sources : Finset ℕ) (landing : ℕ → ℕ)
    (a lo hi : ℕ) : Finset ℕ :=
  sources.filter fun n =>
    landing n = a ∧ shortcutPrefixMaximum a lo < n ∧
      n ≤ shortcutPrefixMaximum a (hi + 1)

/-- All good sources in a first rebound window are covered by their low labels' outgoing
intervals. The incoming timing certificate and its absolute exception set are explicit. -/
theorem shortcutReboundWindow_card_le (sources labels bad : Finset ℕ) (landing : ℕ → ℕ)
    (Y lo hi dmin dmax : ℕ) (hpos : ∀ n ∈ sources, 0 < n)
    (hcert : ∀ n ∈ sources, ∀ τ, shortcutStep^[τ] n ≤ Y →
      (∀ i < τ, Y < shortcutStep^[i] n) →
      n ∈ bad ∨ (landing n ∈ labels ∧ ∃ d, dmin ≤ d ∧ d ≤ dmax ∧
        shortcutStep^[d] (shortcutStep^[τ] n) = landing n ∧
        ∀ j < d, shortcutStep^[j] (shortcutStep^[τ] n) < n)) :
    ((sources.filter (shortcutReboundWindow Y lo hi)).card) ≤
      bad.card + ∑ a ∈ labels,
        (shortcutReboundLandingCell sources landing a (lo - dmax) (hi - dmin)).card := by
  let cover := labels.biUnion fun a =>
    shortcutReboundLandingCell sources landing a (lo - dmax) (hi - dmin)
  have hsub : sources.filter (shortcutReboundWindow Y lo hi) ⊆ bad ∪ cover := by
    intro n hn
    obtain ⟨hsource, τ, hτ, hfirst, t, htlo, hthi, ht, hprior⟩ := mem_filter.mp hn
    rcases hcert n hsource τ hτ hfirst with hbad | ⟨ha, d, hdmin, hdmax, hhit, hbefore⟩
    · exact mem_union_left _ hbad
    have hdt : d ≤ t := by
      by_contra! h
      exact (not_lt_of_ge ht) (hbefore t h)
    have htail (j : ℕ) : shortcutStep^[j] (landing n) =
        shortcutStep^[j + d] (shortcutStep^[τ] n) := by
      rw [iterate_add_apply, hhit]
    have hafter : shortcutFirstAtLeast (landing n) n (t - d) := by
      refine ⟨?_, ?_⟩
      · rwa [htail, Nat.sub_add_cancel hdt]
      · intro j hj
        rw [htail]
        exact hprior _ (by omega)
    have hints := (exists_shortcutFirstAtLeast_iff_prefixMaximum (hpos n hsource)).1
      ⟨t - d, show lo - dmax ≤ t - d by omega, show t - d ≤ hi - dmin by omega, hafter⟩
    apply mem_union_right
    apply mem_biUnion.mpr
    exact ⟨landing n, ha, mem_filter.mpr ⟨hsource, rfl, hints⟩⟩
  exact (card_le_card hsub).trans <|
    (card_union_le bad cover).trans (Nat.add_le_add_left card_biUnion_le _)

/-- For a physical octave, each outgoing landing cell has at most its clipped width. -/
theorem shortcutReboundLandingCell_card_le_width (X : ℕ) (landing : ℕ → ℕ)
    (a lo hi : ℕ) :
    (shortcutReboundLandingCell (Ico X (2 * X)) landing a lo hi).card ≤
      min (2 * X) (shortcutPrefixMaximum a (hi + 1) + 1) -
        max X (shortcutPrefixMaximum a lo + 1) := by
  rw [← Nat.card_Ico]
  apply card_le_card
  intro n hn
  obtain ⟨hnX, _, hnlo, hnhi⟩ := mem_filter.mp hn
  obtain ⟨hleft, hright⟩ := mem_Ico.mp hnX
  exact mem_Ico.mpr ⟨max_le hleft (by omega), lt_min hright (by omega)⟩

#print axioms shortcutPrefixMaximum_lt_iff
#print axioms exists_shortcutFirstAtLeast_iff_prefixMaximum
#print axioms shortcutReboundWindow_card_le
#print axioms shortcutReboundLandingCell_card_le_width

end CollatzConjecture
