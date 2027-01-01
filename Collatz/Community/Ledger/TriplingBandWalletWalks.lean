import Collatz.Community.Ledger.TriplingBandForwardTrace

namespace CollatzConjecture.TriplingBandWalletWalks

open Function TriplingOrbitComponentResidual TriplingBandForwardTrace

/-- A forward orbit prefix whose vertices lie at or below the cap. -/
def Prefix (M x y : ℕ) : Prop :=
  ∃ j, shortcutStep^[j] x = y ∧ ∀ i ≤ j, shortcutStep^[i] x ≤ M

theorem Prefix.endpoint_caps {M x y : ℕ} (path : Prefix M x y) : x ≤ M ∧ y ≤ M := by
  obtain ⟨j, last, safe⟩ := path
  exact ⟨safe 0 (Nat.zero_le _), by rw [← last]; exact safe j le_rfl⟩

theorem Prefix.reachable {M : ℕ} {x y : Fin M} (path : Prefix M (value x) (value y)) :
    (ordinaryGraph M).Reachable x y := by
  obtain ⟨j, last, safe⟩ := path
  apply ordinary_of_hit (fuel := j)
  exact (hitWithin_iff ..).mpr ⟨j, le_rfl, last, safe⟩

/-- A vertex connected to 1 by the bounded original-wallet graph. -/
def WalletPath (B M x : ℕ) : Prop :=
  ∃ a one : Fin M, value a = x ∧ value one = 1 ∧ (boundedGraph B M).Reachable a one

theorem walletPath_of_paid_prefix {B M x y : ℕ} (px : 0 < x) (py : 0 < y)
    (fee : 196609 * y ≤ B) (trace : Prefix M x y ∨ Prefix M y x) :
    WalletPath B M x := by
  have caps : x ≤ M ∧ y ≤ M :=
    trace.elim (fun path => path.endpoint_caps) (fun path => path.endpoint_caps.symm)
  let a := vertex x px caps.1
  let b := vertex y py caps.2
  let one := vertex 1 (by decide) ((Nat.succ_le_of_lt py).trans caps.2)
  have ordinary : (ordinaryGraph M).Reachable a b := by
    rcases trace with forward | backward
    · exact Prefix.reachable (by simpa only [a, b, value_vertex] using forward)
    · have rev : (ordinaryGraph M).Reachable b a :=
        Prefix.reachable (by simpa only [a, b, value_vertex] using backward)
      exact rev.symm
  have payment : Special B one b := Or.inr ⟨by simp [one], by simpa [b] using fee⟩
  exact ⟨a, one, by simp [a], by simp [one],
    (bounded_of_ordinary ordinary).trans (reachable_special payment).symm⟩

theorem WalletPath.follow {B M x : ℕ} (path : WalletPath B M x)
    (pos : 0 < shortcutStep x) (cap : shortcutStep x ≤ M) : WalletPath B M (shortcutStep x) := by
  obtain ⟨a, one, ha, hone, w⟩ := path
  let b := vertex (shortcutStep x) pos cap
  have step : Ordinary a b := by simp [Ordinary, ha, b]
  have ab : (boundedGraph B M).Reachable a b := bounded_of_ordinary (reaches_edge step)
  exact ⟨b, one, by simp [b], hone, ab.symm.trans w⟩

theorem join_of_walletPaths {B M : ℕ} (left : WalletPath B M B)
    (right : WalletPath B M (upper B)) : Join B M := by
  obtain ⟨x, one, hx, h₁, wx⟩ := left
  obtain ⟨y, one', hy, h₂, wy⟩ := right
  have same : one = one' := value_injective (h₁.trans h₂.symm)
  subst one'
  exact ⟨x, y, hx, hy, wx.trans wy.symm⟩

#print axioms walletPath_of_paid_prefix
#print axioms join_of_walletPaths

end CollatzConjecture.TriplingBandWalletWalks
