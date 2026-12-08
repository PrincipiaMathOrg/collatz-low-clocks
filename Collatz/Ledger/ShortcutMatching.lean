import Collatz.Ledger.ShortcutComponents

/-! # Weighted directed matching at two shortcut source scales -/

namespace CollatzConjecture

open Filter Function

/-- A partial coupling of uniform starts at two cutoffs. Slot `i` represents start `i + 1`.
Positive weight requires a forward path between the endpoints at the common clock. -/
structure ShortcutSourceMatching (t M N : ℕ) where
  weight : ℕ → ℕ → ℝ
  nonneg : ∀ x y, 0 ≤ weight x y
  row_le : ∀ x ∈ Finset.range M, (∑ y ∈ Finset.range N, weight x y) ≤ (M : ℝ)⁻¹
  col_le : ∀ y ∈ Finset.range N, (∑ x ∈ Finset.range M, weight x y) ≤ (N : ℝ)⁻¹
  forward : ∀ x ∈ Finset.range M, ∀ y ∈ Finset.range N, 0 < weight x y →
    ∃ i, shortcutStep^[i] (shortcutStep^[t] (x + 1)) = shortcutStep^[t] (y + 1)

/-- The total mass of the partial coupling. -/
def ShortcutSourceMatching.mass {t M N : ℕ} (w : ShortcutSourceMatching t M N) : ℝ :=
  ∑ x ∈ Finset.range M, ∑ y ∈ Finset.range N, w.weight x y

/-- The start hits `a` by the dividing time. -/
def shortcutHitsBy (a l n : ℕ) : Prop := ∃ i ≤ l, shortcutStep^[i] n = a

/-- The start hits `a` after the dividing time and by the observation clock. -/
def shortcutHitsAfterBy (a l t n : ℕ) : Prop := ∃ j, l < j ∧ j ≤ t ∧ shortcutStep^[j] n = a

/-- The forward shortcut orbits of the two starts have a common state. -/
def sameShortcutTail (a n : ℕ) : Prop := ∃ i j, shortcutStep^[i] a = shortcutStep^[j] n

private theorem ShortcutSourceMatching.mass_le_not_add {t M N : ℕ}
    (w : ShortcutSourceMatching t M N) (P Q : ℕ → Prop)
    (hsupport : ∀ x ∈ Finset.range M, ∀ y ∈ Finset.range N,
      P (x + 1) → 0 < w.weight x y → Q (y + 1)) :
    w.mass ≤ positiveStartsFraction (fun n => ¬P n) M + positiveStartsFraction Q N := by
  classical
  let L := (Finset.range M).filter (fun x => P (x + 1))
  let R := (Finset.range N).filter (fun y => Q (y + 1))
  have hleft : (∑ x ∈ (Finset.range M).filter (fun x => ¬P (x + 1)),
      ∑ y ∈ Finset.range N, w.weight x y) ≤ positiveStartsFraction (fun n => ¬P n) M := by
    calc
      _ ≤ ∑ _x ∈ (Finset.range M).filter (fun x => ¬P (x + 1)), (M : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro x hx
        exact w.row_le x (Finset.mem_filter.mp hx).1
      _ = _ := by simp [positiveStartsFraction, div_eq_mul_inv]
  have hright : (∑ x ∈ L, ∑ y ∈ Finset.range N, w.weight x y) ≤ positiveStartsFraction Q N := by
    calc
      _ = ∑ x ∈ L, ∑ y ∈ R, w.weight x y := by
        apply Finset.sum_congr rfl
        intro x hx
        symm
        apply Finset.sum_subset (Finset.filter_subset (fun y => Q (y + 1)) (Finset.range N))
        intro y hy hyR
        exact le_antisymm (le_of_not_gt fun hw => hyR (Finset.mem_filter.mpr
          ⟨hy, hsupport x (Finset.mem_filter.mp hx).1 y hy (Finset.mem_filter.mp hx).2 hw⟩))
          (w.nonneg x y)
      _ ≤ ∑ y ∈ R, (N : ℝ)⁻¹ := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro y hy
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun x => P (x + 1)) (Finset.range M))
          (fun x _ _ => w.nonneg x y)).trans (w.col_le y (Finset.mem_filter.mp hy).1)
      _ = positiveStartsFraction Q N := by
        simp [R, positiveStartsFraction, div_eq_mul_inv]
  unfold ShortcutSourceMatching.mass
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun x => P (x + 1))]
  exact (add_le_add hright hleft).trans_eq (add_comm _ _)

/-- Mass from the early packet of an escaping target can only be matched to starts
in the same component outside the late packet. -/
theorem shortcutSourceMatching_mass_le_of_orderedPackets {a l t M N : ℕ}
    (w : ShortcutSourceMatching t M N) (hu : HasUnboundedOrbit a) (hlt : l ≤ t) :
    w.mass ≤ positiveStartsFraction (fun n => ¬shortcutHitsBy a l n) M +
      positiveStartsFraction (fun n => sameShortcutTail a n ∧ ¬shortcutHitsAfterBy a l t n) N := by
  apply w.mass_le_not_add
  rintro x hx y hy ⟨i, hi, he⟩ hw
  obtain ⟨k, hk⟩ := w.forward x hx y hy hw
  constructor
  · refine ⟨k + (t - i), t, ?_⟩
    have hx' : shortcutStep^[t] (x + 1) = shortcutStep^[t - i] a := by
      rw [← he, ← iterate_add_apply, Nat.sub_add_cancel (hi.trans hlt)]
    rwa [hx', ← iterate_add_apply] at hk
  · rintro ⟨j, hjl, hjt, hje⟩
    exact not_forwardMatch_of_orderedShortcutHits hu (hi.trans_lt hjl) hjt he hje ⟨k, hk⟩

/-- The packet deficit and almost full directed match, both stated on finite source samples,
exclude an unbounded orbit if they hold on overlapping tails of the cutoff parameter. -/
theorem noDivergentOrbit_of_cofinalForwardShortcutMatches (M t : ℕ → ℕ)
    (hpacket : ∀ n, 0 < n → HasUnboundedOrbit n →
      ∃ (a : ℕ) (δ : ℝ), HasUnboundedOrbit a ∧ 0 < δ ∧
        ∀ᶠ N in atTop, ∃ l ≤ t N, 0 < M N ∧
          δ + positiveStartsFraction (fun x =>
            sameShortcutTail a x ∧ ¬shortcutHitsAfterBy a l (t N) x) N ≤
          positiveStartsFraction (shortcutHitsBy a l) (M N))
    (hmatch : ∀ δ : ℝ, 0 < δ → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      ∃ w : ShortcutSourceMatching (t N) (M N) N, 1 - δ < w.mass) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  obtain ⟨a, δ, ha, hδ, hpacket⟩ :=
    hpacket n hn ((hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hpacket
  obtain ⟨N, hN, w, hw⟩ := hmatch δ hδ N₀
  obtain ⟨l, hl, hM, hgap⟩ := hN₀ N hN
  have hupper := shortcutSourceMatching_mass_le_of_orderedPackets w ha hl
  have hcomp := positiveStartsFraction_not_add (shortcutHitsBy a l) hM
  linarith only [hw, hgap, hupper, hcomp]

end CollatzConjecture
