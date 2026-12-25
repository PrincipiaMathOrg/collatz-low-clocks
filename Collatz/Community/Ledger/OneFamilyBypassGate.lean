import Mathlib
import Collatz.Community.Ledger.UpperTowerBypass50
import Collatz.Community.Ledger.LowerCash150

/-!
# The 50-step bypass pays the gate `Q(B)` on a whole binary subfamily (n-9c680c7521)

For every `h ≥ 230`, odd `w` and `k` with `2^h w = 17 + 243 k` and
`3^(h+2) w ≡ 1 + 2^49 (mod 2^50)`, the gate `Q P B` of
`TriplingOneFamilySparseRequests` (`P B ↔ P (9B - 1)`) holds at `B = 10 + 144 k` for every
shortcut-invariant `P`, under the strict small-value rule at `B` itself: every `0 < y < B` has
`P y ↔ P 1`. No purchase and no live buyer is used.

Both arms descend below `B`:
* `B` reaches `T^150 B` with `0 < T^150 B ≤ B / 196609` (`LowerCash150.lower_cash`; its
  hypothesis `2^230 ∣ 17 + 243 k` follows from `h ≥ 230`);
* `9B - 1` merges with `x = 2^(h-20) w - 1`, `0 < x`, `196609 x < B`
  (`UpperTowerBypass50.upper_tower_bypass`).
-/

namespace CollatzConjecture.OneFamilyBypassGate

open CollatzConjecture

theorem iterate_inv {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (s n : ℕ), P n ↔ P (shortcutStep^[s] n)
  | 0, _ => Iff.rfl
  | s + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (iterate_inv hp s _)

/-- **Gate paid on the bypass subfamily** under strict Below at `B`. The conclusion is, by
definition, `TriplingOneFamilySparseRequests.Q P (10 + 144 * k)` (that module is not imported
here; `Q P c` is the abbreviation `P c ↔ P (9*c-1)`). The big-literal hypotheses are cleared
before the arithmetic steps: `omega` with `2^230 ∣ _` and `_ % 2^50` in context does not finish. -/
theorem gate {h w k : ℕ} (hh : 230 ≤ h) (hw : w % 2 = 1)
    (hv : 2 ^ h * w = 17 + 243 * k) (hres : (3 ^ (h + 2) * w) % 2 ^ 50 = 1 + 2 ^ 49)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  obtain ⟨hx0, hxB, hmerge⟩ := UpperTowerBypass50.upper_tower_bypass hh hw hv hres
  have hdvd : 2 ^ 230 ∣ 17 + 243 * k := by
    rw [← hv]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 hh) w
  have hcash := LowerCash150.lower_cash hdvd
  clear hdvd hres hv hw hh
  have hpos := shortcutIterate_pos (n := 10 + 144 * k) (by positivity) 150
  have hlow : P (10 + 144 * k) ↔ P 1 := by
    refine (iterate_inv hp 150 _).trans (below _ hpos ?_)
    generalize shortcutStep^[150] (10 + 144 * k) = X at hcash hpos ⊢
    omega
  have hup : P (9 * (10 + 144 * k) - 1) ↔ P 1 := by
    have e := iterate_inv hp (h + 54) (9 * (10 + 144 * k) - 1)
    rw [hmerge] at e
    refine e.trans ((iterate_inv hp (h + 30) _).symm.trans (below _ hx0 ?_))
    generalize 2 ^ (h - 20) * w - 1 = x at hxB hx0 ⊢
    omega
  exact hlow.trans hup.symm

end CollatzConjecture.OneFamilyBypassGate
