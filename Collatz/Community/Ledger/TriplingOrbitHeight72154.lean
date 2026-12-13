import Collatz.Community.Ledger.TriplingBandSeparation
import Collatz.Community.Ledger.TriplingSubWalletCoverage

namespace CollatzConjecture.TriplingOrbitHeight72154

open TriplingOrbitComponentResidual TriplingBandCapacity TriplingBandForwardTrace
open TriplingBandSeparation TriplingSubWalletCoverage TriplingSubWalletTraceData

/-- The arithmetic trace meets the first peak at step 111 on the upper arm. -/
private def peak : ℕ := 12324038948

private def beforePeak : ℕ := 12324038947

private theorem earlier_cap {B : ℕ} (h : B < 72154) : testedCap B ≤ beforePeak := by
  by_cases base : B = 10
  · subst B
    decide
  · rw [testedCap_eq_square base (by omega)]
    exact (Nat.pow_le_pow_left (show B ≤ 72153 by omega) 2).trans (by decide)

private theorem earlier_connected {sink : Fin beforePeak} (one : value sink = 1)
    (a b : Fin beforePeak) (hit : TriplingMersenneSupport.S (value a))
    (lt : value a < 72154) (hb : value b = upper (value a)) :
    (ordinaryGraph beforePeak).Reachable a sink ∧
      (ordinaryGraph beforePeak).Reachable b sink := by
  have eq : value a = 10 + 144 * (value a/144) := TriplingSparsePivotWallet.sparse_index hit
  obtain ⟨lo, up⟩ := profile_hits (by omega : value a % 144 = 10) (by omega)
  have cap := earlier_cap lt
  exact ⟨ordinary_of_hit (by simpa only [one] using hitWithin_mono cap lo),
    ordinary_of_hit (by simpa only [one, hb] using hitWithin_mono cap up)⟩

private theorem no_join_before_peak : ¬ Join 72154 beforePeak := by
  let x : Fin beforePeak := vertex 72154 (by decide) (by decide)
  let y : Fin beforePeak := vertex 649385 (by decide) (by decide)
  let sink : Fin beforePeak := vertex 1 (by decide) (by decide)
  let exit : Fin beforePeak := vertex 8216025965 (by decide) (by decide)
  have lo : (ordinaryGraph beforePeak).Reachable x sink := by
    apply ordinary_of_hit (fuel := 260)
    decide +kernel
  have hi : (ordinaryGraph beforePeak).Reachable y exit := by
    apply ordinary_of_hit (fuel := 110)
    decide +kernel
  have fixed : stopped exit = exit := stopped_fixed_of_exit (by decide)
  have separate : ¬ (ordinaryGraph beforePeak).Reachable sink exit :=
    separated_from_fixed (by decide) (by decide) fixed
  have redundant : ∀ ⦃a b : Fin beforePeak⦄, Special 72154 a b →
      (ordinaryGraph beforePeak).Reachable a b := by
    intro a b edge
    exact redundant_special_below_wallet (by decide)
      (earlier_connected (sink := sink) (by decide)) edge
  apply not_join_of_separated (x := x) (y := y) (by decide) (by decide) redundant
  intro w
  exact separate (lo.symm.trans (w.trans hi))

private theorem join_at_peak : Join 72154 peak :=
  join_of_hits (y := 1) (j := 260) (k := 260) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The exact minimum height of any bounded derivation at B=72154. -/
theorem join_72154_iff (M : ℕ) : Join 72154 M ↔ 12324038948 ≤ M := by
  constructor
  · intro w
    by_contra small
    exact no_join_before_peak (join_mono (show M ≤ beforePeak by unfold beforePeak; omega) w)
  · intro enough
    exact join_mono enough join_at_peak

theorem sparse_72154 : TriplingMersenneSupport.S 72154 :=
  TriplingMersenneSupport.sparse_of_row_zero 72154 (by decide) (by decide) (by decide)

theorem square_residual_72154 : ResidualOrbitComponents 72154 := by
  refine ⟨residual4_of_unfunded sparse_72154 (by decide), ?_⟩
  exact fun h => (by decide : ¬ 12324038948 ≤ 72154 ^ 2) ((join_72154_iff _).mp h)

private theorem no_join_10_before_peak : ¬ Join 10 151 := by
  let x : Fin 151 := vertex 10 (by decide) (by decide)
  let y : Fin 151 := vertex 89 (by decide) (by decide)
  let sink : Fin 151 := vertex 1 (by decide) (by decide)
  let exit : Fin 151 := vertex 101 (by decide) (by decide)
  have lo : (ordinaryGraph 151).Reachable x sink := by
    apply ordinary_of_hit (fuel := 5)
    decide
  have hi : (ordinaryGraph 151).Reachable y exit := by
    apply ordinary_of_hit (fuel := 3)
    decide
  have distinct : ¬ (ordinaryGraph 151).Reachable sink exit :=
    separated_from_fixed (by decide) (by decide) (stopped_fixed_of_exit (by decide))
  have redundant : ∀ ⦃a b : Fin 151⦄, Special 10 a b →
      (ordinaryGraph 151).Reachable a b := by
    intro a b e
    refine redundant_special_below_wallet (sink := sink) (by decide) ?_ e
    intro c _ hit hlt _
    have eq : value c = 10 + 144 * (value c/144) := TriplingSparsePivotWallet.sparse_index hit
    omega
  apply not_join_of_separated (x := x) (y := y) (by decide) (by decide) redundant
  intro w
  exact distinct (lo.symm.trans (w.trans hi))

theorem join_10_iff (M : ℕ) : Join 10 M ↔ 152 ≤ M := by
  constructor
  · intro w
    by_contra small
    exact no_join_10_before_peak (join_mono (show M ≤ 151 by omega) w)
  · intro enough
    apply join_mono enough
    exact join_of_hits (y := 1) (j := 5) (k := 21) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms join_72154_iff
#print axioms square_residual_72154
#print axioms join_10_iff

end CollatzConjecture.TriplingOrbitHeight72154
