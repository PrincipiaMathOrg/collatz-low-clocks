import Collatz.Community.Ledger.LowerLaneSiblingRays

/-!
# Label form of the affine replay lemma

`LowerLaneSiblingRays.replay` turns one decidable check (slopes divisible by `2^j`, `2^l`;
equal endpoints; equal slopes) into `T^j (x0 + dx t) = T^l (y0 + dy t)` for all `t`.
Here: the consequence for every shortcut-invariant label `P` (`replay_label`), and the
composition of two replays through a shared middle ray (`replay_trans`).
-/

namespace CollatzConjecture.AffineReplayLabel
open Function

theorem label_iter {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, _ => Iff.rfl
  | k+1, x => by
    rw [iterate_succ_apply]
    exact (inv x).trans (label_iter inv k _)

/-- One replay certificate gives label agreement on the whole ray. -/
theorem replay_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (x0 dx y0 dy j l : ℕ)
    (h : decide (dx % 2 ^ j = 0 ∧ dy % 2 ^ l = 0 ∧ shortcutStep^[j] x0 = shortcutStep^[l] y0 ∧
      shortcutSlope j x0 * (dx / 2 ^ j) = shortcutSlope l y0 * (dy / 2 ^ l)) = true)
    (t : ℕ) : P (x0 + dx * t) ↔ P (y0 + dy * t) := by
  have e := LowerLaneSiblingRays.replay x0 dx y0 dy j l h t
  exact (label_iter inv j _).trans (e ▸ (label_iter inv l _).symm)

/-- Two replays through a common middle ray compose. -/
theorem replay_trans {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x0 dx y0 dy z0 dz j l j' l' : ℕ}
    (h1 : decide (dx % 2 ^ j = 0 ∧ dy % 2 ^ l = 0 ∧ shortcutStep^[j] x0 = shortcutStep^[l] y0 ∧
      shortcutSlope j x0 * (dx / 2 ^ j) = shortcutSlope l y0 * (dy / 2 ^ l)) = true)
    (h2 : decide (dy % 2 ^ j' = 0 ∧ dz % 2 ^ l' = 0 ∧ shortcutStep^[j'] y0 = shortcutStep^[l'] z0 ∧
      shortcutSlope j' y0 * (dy / 2 ^ j') = shortcutSlope l' z0 * (dz / 2 ^ l')) = true)
    (t : ℕ) : P (x0 + dx * t) ↔ P (z0 + dz * t) :=
  (replay_label inv x0 dx y0 dy j l h1 t).trans (replay_label inv y0 dy z0 dz j' l' h2 t)

#print axioms replay_label
#print axioms replay_trans
end CollatzConjecture.AffineReplayLabel
