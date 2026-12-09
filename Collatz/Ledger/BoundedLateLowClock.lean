import Collatz.Ledger.ExitFirstHitClockAtoms

/-! # Bounded last-exit clock cells are paid by late bounded excursions -/

namespace CollatzConjecture

open Finset Function
open scoped Classical

/-- Sources up to \(X\) that are bounded and reach height \(Y\) at or after \(s\). -/
noncomputable def boundedLateShortcutCrossers (X Y s : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n => HasBoundedOrbit n ∧ ∃ h ≥ s, Y ≤ shortcutStep^[h] n

/-- The halving lower bound prevents a low visit on the shell from occurring
before the prescribed checkpoint. -/
theorem lowVisit_after_clock_of_shell {n X R s i : ℕ}
    (hn : X/2 < n) (hR : 2^s*R ≤ X/2) (hi : shortcutStep^[i] n < R) :
    s < i := by
  by_contra! his
  have hp : (2 : ℕ)^i ≤ 2^s := Nat.pow_le_pow_right (by decide) his
  have hs := shortcutSlope_mul_le_shortcutIterate i n
  have hslope := shortcutSlope_pos i n
  have hnl : n ≤ shortcutSlope i n * n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ shortcutSlope i n by omega)
  exact (not_le_of_gt hn) (hnl.trans (hs.trans ((Nat.mul_le_mul hp hi.le).trans hR)))

/-- All low-visit first-hit clocks at a bounded high target are paid once
by the count of late bounded trajectories crossing a common height. -/
theorem sum_oddFirstHitLowClockCell_card_le_boundedLateCrossers
    {X Y s z R : ℕ} (hR : 2^s*R ≤ X/2) (hY : Y ≤ z) (hb : HasBoundedOrbit z)
    (W : Finset ℕ) :
    (∑ h ∈ W, (oddFirstHitLowClockCell X z h R).card) ≤
      (boundedLateShortcutCrossers X Y s).card := by
  classical
  let cells (h : ℕ) := oddFirstHitLowClockCell X z h R
  have hm {h n : ℕ} (hn : n ∈ cells h) :
      (n ∈ Ioc (X/2) X ∧ Odd n ∧ ShortcutFirstHitAt z n h) ∧
        ∃ i < h, Odd (shortcutStep^[i] n) ∧ shortcutStep^[i] n < R := by
    obtain ⟨hnc, hlow⟩ := mem_filter.mp hn
    exact ⟨mem_filter.mp hnc, hlow⟩
  have hd : (W : Set ℕ).PairwiseDisjoint cells := by
    intro h _ k _ hne
    apply disjoint_left.2
    intro n hnh hnk
    have hh := (hm hnh).1.2.2
    have hk := (hm hnk).1.2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hk.2 h hlt hh.1
    · exact hh.2 k hgt hk.1
  have hsub : W.biUnion cells ⊆ boundedLateShortcutCrossers X Y s := by
    intro n hn
    obtain ⟨h,_,hmem⟩ := mem_biUnion.mp hn
    obtain ⟨⟨hshell, hodd, hf⟩, i, hi, _, hilo⟩ := hm hmem
    have hsh := mem_Ioc.mp hshell
    have hc := lowVisit_after_clock_of_shell hsh.1 hR hilo
    have hmeet : shortcutStep^[h] n = shortcutStep^[0] z := by simpa using hf.1
    have hnB := (hasBoundedOrbit_iff_of_commonShortcutEndpoint hmeet).2 hb
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hodd.pos,hsh.2⟩,hnB,h,by omega,?_⟩
    rwa [hf.1]
  change (∑ h ∈ W, (cells h).card) ≤ _
  rw [← card_biUnion hd]
  exact card_le_card hsub

#print axioms lowVisit_after_clock_of_shell
#print axioms sum_oddFirstHitLowClockCell_card_le_boundedLateCrossers

end CollatzConjecture
