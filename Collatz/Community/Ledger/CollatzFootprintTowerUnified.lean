import Collatz.Community.Ledger.CollatzArbitraryDepthFootprint
import Collatz.Community.Ledger.SingleHeightTowerElimination

/-! # Unified arbitrary-depth donor-footprint and `{1, 2}`-cycle tower reduction

Combines `CollatzArbitraryDepthFootprint` and `SingleHeightTowerElimination` on the same
explicit `(37 * D + 41)`-grade well-founded rank `weight D L`:

* Every surviving caller `b = 244 + 576 * t ∈ InFootH3 D` sits at `footGrade D b = 0`
  (`weight D L b = b`), while every `c : ℕ` satisfies `weight D L c ≤ globalMultiplierD D L * c`.
* Hence universal `{1, 2}`-cycle anchor tower elimination applies directly at `grade 0` inside
  `InFootH3 D` with zero rank change.
* `open_steps_iff_unified`: for EVERY `ε > 0` and EVERY `N : ℕ` (and any `L > 2^31`), there
  exists an explicit `D` and well-founded rank `weight D L` reducing
  `NoNontrivialCycle ∧ NoDivergentOrbit` to `FootOffTowers D L ReachesOne`, simultaneously
  eliminating 100% of Row 303, 100% of Row 314, 100% of Row 224 heights ≥ 4, 100% of `[1, N]`,
  all but uniform density `≤ ε` in every `[0, M)`, and the open-dense 2-adic union of
  `{1, 2}`-cycle anchor towers `InAnchorTowerD D L`.
-/

namespace CollatzConjecture.CollatzFootprintTowerUnified

open Function
open ThreeLowPairRank (Q)
open CollatzArbitraryDepthFootprint
  (InFootH3 footGrade weight footGrade_le inFootH3_mod foot_lower_bound foot_card_bound
   FootRemaining residue_agreement_iff_foot collatz_iff_foot open_steps_iff_foot
   open_steps_iff_arbitrary_density_and_cutoff)
open SingleHeightTowerElimination
  (baseMultiplier live_h3 h3_arms tripling_pow3_bridge shortcut_add_pow_exists
   exists_three_four_dominance shortcut_26)
open private bound from Collatz.Community.Ledger.ThreeRow224Price
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private stacked_rank_le inv_iterate spin_to_pow3 from
  Collatz.Community.Ledger.SingleHeightTowerElimination
open private maxDepth_le le_maxDepth from
  Collatz.Community.Ledger.CollatzArbitraryDepthFootprint

open scoped Classical

def globalMultiplierD (D L : ℕ) : ℕ :=
  L ^ (37 * D + 40) * baseMultiplier

theorem weightD_le_mul {D L : ℕ} (lp : 0 < L) (c : ℕ) :
    weight D L c ≤ globalMultiplierD D L * c := by
  have h1 : weight D L c ≤ L ^ (37 * D + 40) * ThreeRow303Closed.weight c :=
    bound (fun b => L ^ footGrade D b) (L ^ (37 * D + 40))
      (fun n => Nat.pow_le_pow_right lp (footGrade_le D n)) c
  have h2 : ThreeRow303Closed.weight c ≤
      (ThreeLowPairRank.step ThreeRow303Closed.budget *
        ThreeLowPairRank.step ThreeRow303Closed.budget) * ThreeHeightSixRank.W c :=
    Nat.mul_le_mul_right _ (factor_bound ThreeRow303Closed.budget c)
  have h3 : ThreeHeightSixRank.W c ≤ cap * TriplingNineStackedThree.rank c := cap_bound c
  have h4 := stacked_rank_le c
  calc weight D L c
      ≤ L ^ (37 * D + 40) * ThreeRow303Closed.weight c := h1
    _ ≤ L ^ (37 * D + 40) * ((ThreeLowPairRank.step ThreeRow303Closed.budget *
          ThreeLowPairRank.step ThreeRow303Closed.budget) * ThreeHeightSixRank.W c) :=
        Nat.mul_le_mul_left _ h2
    _ ≤ L ^ (37 * D + 40) * ((ThreeLowPairRank.step ThreeRow303Closed.budget *
          ThreeLowPairRank.step ThreeRow303Closed.budget) * (cap * TriplingNineStackedThree.rank c)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ ≤ L ^ (37 * D + 40) * ((ThreeLowPairRank.step ThreeRow303Closed.budget *
          ThreeLowPairRank.step ThreeRow303Closed.budget) *
          (cap * ((TriplingNineStackedThree.weight 5 * 152) * c))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4))
    _ = globalMultiplierD D L * c := by
        unfold globalMultiplierD baseMultiplier
        ring

theorem footGrade_inFoot {D t : ℕ} (h : InFootH3 D (244 + 576 * t)) :
    footGrade D (244 + 576 * t) = 0 := by
  have hdep : CollatzArbitraryDepthFootprint.maxDepth InFootH3 D (244 + 576 * t) = D :=
    le_antisymm (maxDepth_le InFootH3 D _) (le_maxDepth InFootH3 D _ D le_rfl h)
  unfold footGrade
  have h1 : (244 + 576 * t) % 288 = 244 := by omega
  have h2 : (244 + 576 * t) % 64 ≠ 20 := by omega
  rw [ite_eq_left h1, ite_eq_left h2, hdep]
  omega

theorem weightD_inFoot {D L t : ℕ} (h : InFootH3 D (244 + 576 * t)) :
    weight D L (244 + 576 * t) = 244 + 576 * t := by
  rw [weight, ThreeRow224Price.at_live (live_h3 t), footGrade_inFoot h, pow_zero, one_mul]

/-- `{1, 2}`-cycle anchor tower predicate calibrated to `weight D L`. -/
def InAnchorTowerD (D L t : ℕ) : Prop :=
  ∃ a A1 A2 g w : ℕ,
    1 ≤ a ∧ 1 ≤ w ∧
    shortcutStep^[A1] a = 1 ∧
    shortcutStep^[A2] (81 * a - 55) = 1 ∧
    max A1 A2 + 6 ≤ g ∧
    globalMultiplierD D L * (9 * 3 ^ (g / 2 + max A1 (A2 + 4) + 1)) < 7 * 2 ^ g ∧
    35 + 81 * t = a + 2 ^ g * w

theorem anchor_towerD_paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {D L t : ℕ} (lp : 0 < L)
    (hfoot : InFootH3 D (244 + 576 * t)) (ht : InAnchorTowerD D L t)
    (below : TriplingAgreementBelowWith (weight D L) P (244 + 576 * t)) :
    Q P (244 + 576 * t) := by
  rcases ht with ⟨a, A1, A2, g, w, ha, hw, hA1, hA2, hg, hgap, heq⟩
  apply (h3_arms inv t).mpr
  let M := g / 2 + max A1 (A2 + 4) + 1
  have hcheap : ∀ c : ℕ, c ≤ 9 * (3 ^ M * w) → weight D L c < weight D L (244 + 576 * t) := by
    intro c hc
    calc weight D L c
        ≤ globalMultiplierD D L * c := weightD_le_mul lp c
      _ ≤ globalMultiplierD D L * (9 * (3 ^ M * w)) := Nat.mul_le_mul_left _ hc
      _ = (globalMultiplierD D L * (9 * 3 ^ M)) * w := by ring
      _ < (7 * 2 ^ g) * w := Nat.mul_lt_mul_of_pos_right hgap (by omega)
      _ = 7 * (2 ^ g * w) := by ring
      _ < 244 + 576 * t := by omega
      _ = weight D L (244 + 576 * t) := (weightD_inFoot hfoot).symm
  have hpay : ∀ k, 2 ≤ k → k < M →
      weight D L (1 + 4 * (3 ^ k * w)) < weight D L (244 + 576 * t) ∧
      weight D L (1 + 8 * (3 ^ k * w)) < weight D L (244 + 576 * t) := by
    intro k _ hlt
    have hpow : 3 ^ k ≤ 3 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 ≤ 3 ^ M * w := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have hmul : 3 ^ k * w ≤ 3 ^ M * w := Nat.mul_le_mul_right w hpow
    exact ⟨hcheap _ (by omega), hcheap _ (by omega)⟩
  obtain ⟨o1, ho1, hstep1⟩ := shortcut_add_pow_exists A1 a
  obtain ⟨o2, ho2, hstep2⟩ := shortcut_add_pow_exists A2 (81 * a - 55)
  have hl1 : P (35 + 81 * t) ↔ P (1 + 2 ^ (g - A1) * (3 ^ o1 * w)) := by
    have hsplit : 35 + 81 * t = a + 2 ^ A1 * (2 ^ (g - A1) * w) := by
      rw [heq, ← Nat.mul_assoc, ← pow_add, show A1 + (g - A1) = g by omega]
    rw [hsplit]
    have h := inv_iterate inv A1 (a + 2 ^ A1 * (2 ^ (g - A1) * w))
    rw [hstep1, hA1] at h
    simpa only [show 3 ^ o1 * (2 ^ (g - A1) * w) = 2 ^ (g - A1) * (3 ^ o1 * w) by ring] using h
  obtain ⟨e1, he1lo, he1hi, hl2⟩ := spin_to_pow3 inv below (d := g - A1) (s := o1) (w := w)
    (by omega) (fun k hk hlt => (hpay k hk (by omega)).2)
  have hr_eq : 2780 + 6561 * t = (81 * a - 55) + 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) := by
    have hmul : 2 ^ A2 * (2 ^ (g - A2) * (81 * w)) = 81 * (2 ^ g * w) := by
      rw [← Nat.mul_assoc, ← pow_add, show A2 + (g - A2) = g by omega]
      ring
    have h81 : 2780 + 6561 * t = 81 * (35 + 81 * t) - 55 := by omega
    rw [h81, heq, hmul]
    omega
  have hr1 : P (2780 + 6561 * t) ↔ P (1 + 2 ^ (g - A2) * (3 ^ (o2 + 4) * w)) := by
    rw [hr_eq]
    have h := inv_iterate inv A2 ((81 * a - 55) + 2 ^ A2 * (2 ^ (g - A2) * (81 * w)))
    rw [hstep2, hA2] at h
    have hexp : 3 ^ o2 * (2 ^ (g - A2) * (81 * w)) = 2 ^ (g - A2) * (3 ^ (o2 + 4) * w) := by
      rw [pow_add, show (3 : ℕ) ^ 4 = 81 by decide]
      ring
    rwa [hexp] at h
  obtain ⟨e2, he2lo, he2hi, hr2⟩ := spin_to_pow3 inv below (d := g - A2) (s := o2 + 4) (w := w)
    (by omega) (fun k hk hlt => (hpay k hk (by omega)).2)
  have hbridge : P (1 + 3 ^ e1 * w) ↔ P (1 + 3 ^ e2 * w) :=
    tripling_pow3_bridge inv below he1lo he2lo (M := M) (by omega) (by omega)
      (fun k hk hlt => hpay k hk (by omega))
  exact (hl1.trans hl2).trans (hbridge.trans (hr1.trans hr2).symm)

theorem exists_anchor_towerD_threshold (D L a : ℕ) (ha : 1 ≤ a)
    (h1 : ReachesOne a) (h2 : ReachesOne (81 * a - 55)) :
    ∃ G : ℕ, ∀ g ≥ G, ∀ w t : ℕ, 1 ≤ w → 35 + 81 * t = a + 2 ^ g * w → InAnchorTowerD D L t := by
  obtain ⟨A1, hA1⟩ := (reachesOne_iff_shortcut a).mp h1
  obtain ⟨A2, hA2⟩ := (reachesOne_iff_shortcut (81 * a - 55)).mp h2
  let B := max A1 (A2 + 4) + 1
  obtain ⟨H, hH⟩ := exists_three_four_dominance (globalMultiplierD D L * 9 * 3 ^ B)
  refine ⟨max (max A1 A2 + 6) (2 * H), fun g hg w t hw heq => ?_⟩
  refine ⟨a, A1, A2, g, w, ha, hw, hA1, hA2, by omega, ?_, heq⟩
  have hdom : (globalMultiplierD D L * 9 * 3 ^ B) * 3 ^ (g / 2) < 4 ^ (g / 2) :=
    hH (g / 2) (by omega)
  have hpow : 4 ^ (g / 2) ≤ 2 ^ g := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc globalMultiplierD D L * (9 * 3 ^ (g / 2 + max A1 (A2 + 4) + 1))
      = (globalMultiplierD D L * 9 * 3 ^ B) * 3 ^ (g / 2) := by
          dsimp [B]
          rw [show g / 2 + max A1 (A2 + 4) + 1 = (max A1 (A2 + 4) + 1) + g / 2 by omega, pow_add]
          ring
    _ < 4 ^ (g / 2) := hdom
    _ ≤ 2 ^ g := hpow
    _ ≤ 7 * 2 ^ g := by omega

/-- Unified residual: ONLY `244 + 576 * t` inside `InFootH3 D` and outside `InAnchorTowerD D L`. -/
def FootOffTowers (D L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t : ℕ, InFootH3 D (244 + 576 * t) → ¬InAnchorTowerD D L t →
    TriplingAgreementBelowWith (weight D L) P (244 + 576 * t) → Q P (244 + 576 * t)

theorem open_steps_iff_foot_off_towers (D : ℕ) {L : ℕ} (big : 2 ^ 31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FootOffTowers D L ReachesOne := by
  rw [open_steps_iff_foot D big]
  constructor
  · intro h t hf _ below
    exact h _ hf below
  · intro h b hb below
    have hm := inFootH3_mod D b hb
    obtain ⟨t, rfl⟩ : ∃ t, b = 244 + 576 * t := ⟨b / 576, by omega⟩
    by_cases ht : InAnchorTowerD D L t
    · exact anchor_towerD_paid invariant (by omega) hb ht below
    · exact h t hb ht below

/-- **Unified Collatz reduction**: simultaneously achieves arbitrary uniform density `≤ ε`,
arbitrary initial cutoff `> N`, and open-dense `{1, 2}`-cycle tower elimination on one explicit
well-founded rank `weight D L`. -/
theorem open_steps_iff_unified (ε : ℝ) (hε : 0 < ε) (N : ℕ) {L : ℕ} (big : 2 ^ 31 < L) :
    ∃ D : ℕ,
      ((NoNontrivialCycle ∧ NoDivergentOrbit) ↔ FootOffTowers D L ReachesOne) ∧
      (∀ b : ℕ, InFootH3 D b → N < b) ∧
      (∀ M : ℕ, (((Finset.range M).filter (InFootH3 D)).card : ℝ) ≤ ε * M) ∧
      (∀ a : ℕ, 1 ≤ a → ReachesOne a → ReachesOne (81 * a - 55) →
        ∃ G : ℕ, ∀ g ≥ G, ∀ w t : ℕ, 1 ≤ w → 35 + 81 * t = a + 2 ^ g * w → InAnchorTowerD D L t) := by
  obtain ⟨D, _, hcut, hdens⟩ := open_steps_iff_arbitrary_density_and_cutoff ε hε N big
  exact ⟨D, open_steps_iff_foot_off_towers D big, hcut, hdens,
    fun a ha h1 h2 => exists_anchor_towerD_threshold D L a ha h1 h2⟩

#print axioms weightD_le_mul
#print axioms anchor_towerD_paid
#print axioms open_steps_iff_foot_off_towers
#print axioms open_steps_iff_unified

end CollatzConjecture.CollatzFootprintTowerUnified
