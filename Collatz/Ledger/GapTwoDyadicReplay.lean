import Collatz.Ledger.GapTwoTernaryRemaining

/-! A bounded reference pair that reaches the trivial cycle yields a
smaller comparison in an entire dyadic neighborhood of that pair. -/

namespace CollatzConjecture

open Function

/-- After a reference reaches the trivial cycle, one full period multiplies
the lifted displacement by three quarters. -/
theorem shortcut_twoCycle_equal_lifts {r n d : ℕ}
    (hcycle : shortcutStep^[n] r = 1 ∨ shortcutStep^[n] r = 2)
    (hdiv : 2 ^ n ∣ d) :
    shortcutStep^[n] (r + 3 * d) = shortcutStep^[n + 2] (r + 4 * d) := by
  obtain ⟨k, rfl⟩ := hdiv
  rw [show r + 3 * (2 ^ n * k) = r + 2 ^ n * (3 * k) by ring,
    shortcutIterate_add_pow, show n + 2 = 2 + n by omega, iterate_add_apply,
    show r + 4 * (2 ^ n * k) = r + 2 ^ n * (4 * k) by ring,
    shortcutIterate_add_pow,
    show shortcutStep^[n] r + shortcutSlope n r * (4 * k) =
      shortcutStep^[n] r + 2 ^ 2 * (shortcutSlope n r * k) by ring,
    shortcutIterate_add_pow]
  rcases hcycle with h | h
  · rw [h, show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]
    ring
  · rw [h, show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    ring

/-- Two known finite reference histories give a comparison certificate
for every positive displacement with sufficient dyadic divisibility. -/
theorem gapTwo_dyadic_replay_of_cycle {r p q d : ℕ}
    (hr : r % 3 = 2) (hd : 0 < d) (hp : 2 ^ p ∣ d) (hq : 2 ^ q ∣ d)
    (hleft : shortcutStep^[p] r = 1 ∨ shortcutStep^[p] r = 2)
    (hright : shortcutStep^[q] (9 * r + 2) = 1 ∨ shortcutStep^[q] (9 * r + 2) = 2)
    (hsmall : ∀ a < r + 4 * d, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit (r + 4 * d) ↔ HasBoundedOrbit (9 * (r + 4 * d) + 2) := by
  have hq' : 2 ^ q ∣ 9 * d := by
    obtain ⟨j, hj⟩ := hq
    exact ⟨9 * j, by rw [hj]; ring⟩
  have hL := hasBoundedOrbit_iff_of_commonShortcutEndpoint (shortcut_twoCycle_equal_lifts hleft hp)
  have hR' := shortcut_twoCycle_equal_lifts hright hq'
  rw [show 9 * r + 2 + 3 * (9 * d) = 9 * (r + 3 * d) + 2 by ring,
    show 9 * r + 2 + 4 * (9 * d) = 9 * (r + 4 * d) + 2 by ring] at hR'
  have hR := hasBoundedOrbit_iff_of_commonShortcutEndpoint hR'
  exact hL.symm.trans ((hsmall (r + 3 * d) (by omega) (by omega)).trans hR)

/-- The pure ternary obstruction centered at two has a dyadic
neighborhood that is handled by a single smaller comparison. -/
theorem gapTwo_dyadic_class_two {z : ℕ} (hz : z % 128 = 2) (hpos : 2 < z)
    (hsmall : ∀ a < z, a % 3 = 2 →
      (HasBoundedOrbit a ↔ HasBoundedOrbit (9 * a + 2))) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 2) := by
  let d := 32 * (z / 128)
  have he : z = 2 + 4 * d := by dsimp only [d]; omega
  have hd : 0 < d := by omega
  rw [he] at hsmall ⊢
  exact gapTwo_dyadic_replay_of_cycle (r := 2) (p := 0) (q := 5) (by decide) hd
    (one_dvd _) (dvd_mul_right _ _) (Or.inr (by decide)) (Or.inr (by decide)) hsmall

#print axioms shortcut_twoCycle_equal_lifts
#print axioms gapTwo_dyadic_replay_of_cycle
#print axioms gapTwo_dyadic_class_two

end CollatzConjecture
