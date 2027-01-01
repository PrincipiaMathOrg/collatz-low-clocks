import Mathlib
import Collatz.Community.Ledger.TurnFamily

/-!
# Periodic orbits with a shift-invariant tile/filler block structure do not exist

`no_cycle`: let `X` be the block-boundary states of a periodic `T`-orbit (period `m` blocks;
block `k` has length `len k`), and let `s` be a shift (for rows of `B` blocks, `s = r B`) such that
* the block structure is `s`-invariant: `len (k + s) = len k`, `tile (k + s) ↔ tile k`;
* a tile block has length 8 and five odd steps;
* a filler block is a common parity string for the two rows (`X k ≡ X (k+s) (mod 2^len k)`) with at
  least one odd step;
* the states at shift `s` are distinct: `X k ≠ X (k + s)` (primitivity).

Then `False`. Both signs of `X k - X (k+s)` occur automatically (at a maximum and at a minimum of
the orbit), so the zero-sum step of the paper argument is not even needed; `TurnFamily.no_turn`
finishes.

This is the "broader family" exclusion of the sign-change cycle test (general chat msg de6fd161):
no primitive positive cycle has columns made of five-odd eight-bit tiles with every gap either
empty or containing an odd step.
-/

namespace CollatzConjecture.TurnCycle


open CollatzConjecture.SignedPrefixGate

theorem no_cycle (m s : ℕ) (hm : 0 < m) (X len : ℕ → ℕ) (tile : ℕ → Prop)
    (hX : ∀ k, X (k + 1) = shortcutStep^[len k] (X k)) (hp : ∀ k, X (k + m) = X k)
    (hlen : ∀ k, len (k + s) = len k) (htl : ∀ k, tile (k + s) ↔ tile k)
    (htile : ∀ k, tile k → len k = 8 ∧ oddCount 8 (X k) = 5)
    (hfill : ∀ k, ¬ tile k → X k % 2 ^ len k = X (k + s) % 2 ^ len k ∧
      1 ≤ oddCount (len k) (X k))
    (hne : ∀ k, X k ≠ X (k + s)) : False := by
  have perX : ∀ k, X k = X (k % m) := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k m]
    generalize k / m = q
    induction q with
    | zero => simp
    | succ q ih => rw [show k % m + m * (q + 1) = (k % m + m * q) + m by ring, hp, ih]
  -- a maximum and a minimum over one period
  obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (Finset.range m) X ⟨0, Finset.mem_range.mpr hm⟩
  obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (Finset.range m) X ⟨0, Finset.mem_range.mpr hm⟩
  have hmax : ∀ k, X k ≤ X a := fun k => by
    rw [perX k]; exact hamax _ (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  have hmin : ∀ k, X b ≤ X k := fun k => by
    rw [perX k]; exact hbmin _ (Finset.mem_range.mpr (Nat.mod_lt _ hm))
  refine TurnFamily.no_turn m hm X (fun k => X (k + s)) len tile hX ?_ hp ?_ ?_ ?_ hne ?_ ?_
  · intro k
    show X (k + 1 + s) = _
    rw [show k + 1 + s = (k + s) + 1 by ring, hX, hlen]
  · intro k
    show X (k + m + s) = X (k + s)
    rw [show k + m + s = (k + s) + m by ring, hp]
  · intro k hk
    obtain ⟨h1, h2⟩ := htile k hk
    exact ⟨h1, h2, (htile (k + s) ((htl k).mpr hk)).2⟩
  · intro k hk
    obtain ⟨h1, h2⟩ := hfill k hk
    refine ⟨h1, h2, ?_⟩
    have := (hfill (k + s) (fun h => hk ((htl k).mp h))).2
    rwa [hlen] at this
  · exact ⟨a, lt_of_le_of_ne (hmax _) (fun h => hne a h.symm)⟩
  · exact ⟨b, lt_of_le_of_ne (hmin _) (hne b)⟩

end CollatzConjecture.TurnCycle
