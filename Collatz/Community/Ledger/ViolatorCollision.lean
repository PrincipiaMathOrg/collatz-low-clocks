import Mathlib
import Collatz.Community.Ledger.ShortWordCollision
import Collatz.Community.Ledger.OddShareSharp
import Collatz.Community.Ledger.BlockDriftLower

/-!
# Surviving rows obey the short-word collision inequality (n-a9bd8a5d1a §5D, assembled)

`T = shortcutStep`. Cut the first `d ℓ` steps from each start `r_i` into `d` blocks of length
`ℓ`, starting at `T^{ℓ j} r_i`. If every row in `V` starts at `r_i ≤ 2^ρ`, stays `≥ 16` for `d ℓ`
steps with `T^{dℓ} r_i ≥ 1`, and `619 ρ ≤ 9 d ℓ`, then
`(|V| d)^2 ≤ 1600 · |heavy ℓ| · ∑_b N(b)^2`, where `N(b)` counts pairs of `P` with block start
`≡ b mod 2^ℓ`. No hypothesis on the residues is used; the open input is the collision sum.
-/

namespace CollatzConjecture.ViolatorCollision

open Finset Function CollatzConjecture.SignedPrefixGate

theorem oddCount_blocks_gen (ℓ r : ℕ) : ∀ d : ℕ,
    oddCount (d * ℓ) r = ∑ j ∈ range d, oddCount ℓ (shortcutStep^[ℓ * j] r)
  | 0 => by simp [oddCount]
  | d + 1 => by
    rw [show (d + 1) * ℓ = d * ℓ + ℓ by ring, BlockDriftLower.oddCount_add,
      oddCount_blocks_gen ℓ r d, sum_range_succ, mul_comm d ℓ]

theorem violators_collision {ι : Type*} [DecidableEq ι] {ℓ d ρ : ℕ} (hℓ : 0 < ℓ)
    (V : Finset ι) (P : Finset (ι × ℕ)) (r : ι → ℕ)
    (hP : V ×ˢ range d ⊆ P)
    (hr : ∀ i ∈ V, r i ≤ 2 ^ ρ)
    (h16 : ∀ i ∈ V, ∀ t < d * ℓ, 16 ≤ shortcutStep^[t] (r i))
    (h1 : ∀ i ∈ V, 1 ≤ shortcutStep^[d * ℓ] (r i))
    (hL : 619 * ρ ≤ 9 * (d * ℓ)) :
    (V.card * d) ^ 2 ≤ 1600 * ((ShortWordCollision.heavy ℓ).card *
      ∑ b ∈ range (2 ^ ℓ),
        (P.filter (fun p => shortcutStep^[ℓ * p.2] (r p.1) % 2 ^ ℓ = b)).card ^ 2) := by
  refine ShortWordCollision.collision hℓ V P (fun i j => shortcutStep^[ℓ * j] (r i)) hP ?_
  intro i hi
  have := OddShareSharp.odd_share_61 (hr i hi) (h16 i hi) (h1 i hi) hL
  rw [oddCount_blocks_gen] at this
  exact this

end CollatzConjecture.ViolatorCollision
