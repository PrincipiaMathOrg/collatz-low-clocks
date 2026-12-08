import Mathlib
import Collatz.Community.Ledger.SignedSuffixGate

/-!
# The complement of the companion gate lands in admissible gap-two pairs

Opus 5.5 via Claude Code, for the Mixed descent route (`MixedDescent.remaining_mergers`).

`odd_run_gate` (the classical OEE companion identity, Andaloro 2002, Thm 1) needs
`3^(G+2) m ≡ 1 (mod 4)`. In the complementary case `3^(G+2) m ≡ 3 (mod 4)`, with
`v = 2^(G+1) m − 1` and `b = 2v + 1 = 2^(G+2) m − 1`, put `w = (3^(G+1) m − 1)/4`. Then
(`odd_run_complement`) `T^(G+3) v = w`, `T^(G+4) b = 9w + 2`, and `w ≡ 2 (mod 3)`: the pair is
an *admissible gap-two pair* in the sense of Anton's `GapTwo*` ledger
(`shortcut_gapTwo_minusTen_exit`, `shortcutInvariant_gapTwo_*`).

`meetsSmaller_of_signedSuffix_complete`: at any gated near-return
(`b = T^H (T^H0 a)`, `b + 1 = 2^(G+2) m`, `3^K' ∣ m`, `3·2^K'·2^G·(m/3^K') ≤ a`), `a` meets a
smaller orbit in the companion half unconditionally, and in the complementary half as soon
as the admissible pair `(w, 9w+2)` merges at any clocks. So the residual family of the
signed-suffix transfer is exactly the admissible gap-two pairs that never merge.
Reduces a family to the gap-two merger question; closes no link of `remaining_mergers`.
-/

namespace CollatzConjecture.SignedPrefixGate

open Function

theorem odd_run_complement (G m : ℕ) (hm : 0 < m) (hmod : 3 ^ (G + 2) * m % 4 = 3) :
    shortcutStep^[G + 3] (2 ^ (G + 1) * m - 1) = (3 ^ (G + 1) * m - 1) / 4 ∧
      shortcutStep^[G + 4] (2 ^ (G + 2) * m - 1) = 9 * ((3 ^ (G + 1) * m - 1) / 4) + 2 ∧
      ((3 ^ (G + 1) * m - 1) / 4) % 3 = 2 := by
  have hv := full_odd_run (G + 1) m hm
  have hb := full_odd_run (G + 2) m hm
  have e3 : 3 ^ (G + 2) * m = 3 * (3 ^ (G + 1) * m) := by ring
  have e1 : 3 ^ (G + 1) * m = 3 * (3 ^ G * m) := by ring
  have hY : 0 < 3 ^ G * m := by positivity
  rw [e3] at hb hmod
  generalize hYd : 3 ^ (G + 1) * m = Y at hv hb hmod e1 ⊢
  have h4 : Y % 4 = 1 := by omega
  refine ⟨?_, ?_, by omega⟩
  · rw [show G + 3 = 2 + (G + 1) by omega, iterate_add_apply shortcutStep 2 (G + 1), hv]
    show shortcutStep (shortcutStep (Y - 1)) = (Y - 1) / 4
    rw [TenHalvingMerger.step_of_even (by omega : (Y - 1) % 2 = 0),
      TenHalvingMerger.step_of_even (by omega : ((Y - 1) / 2) % 2 = 0)]
    omega
  · rw [show G + 4 = 2 + (G + 2) by omega, iterate_add_apply shortcutStep 2 (G + 2), hb]
    show shortcutStep (shortcutStep (3 * Y - 1)) = 9 * ((Y - 1) / 4) + 2
    rw [TenHalvingMerger.step_of_even (by omega : (3 * Y - 1) % 2 = 0),
      TenHalvingMerger.step_of_odd (by omega : ((3 * Y - 1) / 2) % 2 = 1)]
    omega

/-- At a gated near-return: the companion half merges outright; the complementary half
merges as soon as its admissible gap-two pair `(w, 9w+2)` does. -/
theorem meetsSmaller_of_signedSuffix_complete (a H0 H G r : ℕ)
    (hK : 1 ≤ oddCount H (shortcutStep^[H0] a))
    (hb : shortcutStep^[H] (shortcutStep^[H0] a) + 1 =
      2 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r))
    (hr : Odd r)
    (hsize : 3 * 2 ^ oddCount H (shortcutStep^[H0] a) * (2 ^ G * r) ≤ a)
    (hmerge : 3 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) % 4 = 3 →
      ∃ s t, shortcutStep^[s] ((3 ^ (G + 1) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) - 1) / 4) =
        shortcutStep^[t]
          (9 * ((3 ^ (G + 1) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) - 1) / 4) + 2)) :
    MeetsSmaller a := by
  have hm : 0 < 3 ^ oddCount H (shortcutStep^[H0] a) * r := by
    rcases Nat.eq_zero_or_pos (3 ^ oddCount H (shortcutStep^[H0] a) * r) with h | h
    · rw [h, mul_zero] at hb; omega
    · exact h
  have h3odd : Odd (3 : ℕ) := by decide
  have hM : (3 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r)) % 2 = 1 :=
    Nat.odd_iff.mp ((h3odd.pow).mul ((h3odd.pow).mul hr))
  rcases (by omega : (3 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r)) % 4 = 1 ∨
      (3 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r)) % 4 = 3) with h1 | h3
  · exact meetsSmaller_of_signedSuffix_oddRun a H0 H G r hK hb h1 hsize
  · obtain ⟨s, t, hst⟩ := hmerge h3
    obtain ⟨hv1, hb1, -⟩ := odd_run_complement G _ hm h3
    refine meetsSmaller_of_signedSuffix 1 1 (t + (G + 4)) (s + (G + 3)) a H0 H (2 ^ G * r)
      le_rfl hK ?_ hsize ?_
    · rw [hb]; ring
    · have hb' : shortcutStep^[H] (shortcutStep^[H0] a) =
          2 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) - 1 := by omega
      have hv : (shortcutStep^[H] (shortcutStep^[H0] a) + 1) / 2 ^ 1 - 1 =
          2 ^ (G + 1) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) - 1 := by
        rw [hb, show 2 ^ (G + 2) * (3 ^ oddCount H (shortcutStep^[H0] a) * r) =
          2 * (2 ^ (G + 1) * (3 ^ oddCount H (shortcutStep^[H0] a) * r)) by ring, pow_one,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hv, hb', iterate_add_apply shortcutStep s (G + 3),
        iterate_add_apply shortcutStep t (G + 4), hv1, hb1]
      exact hst

#print axioms odd_run_complement
#print axioms meetsSmaller_of_signedSuffix_complete

end CollatzConjecture.SignedPrefixGate
