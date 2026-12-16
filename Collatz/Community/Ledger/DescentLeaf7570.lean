import Collatz.Community.Ledger.ForcedPrefixDichotomy

/-!
# Descent leaves `d_j(t) = 7570 + 9·2^j·(2t+1)` (dyadic survivor coefficients)

`table`: the first shortcut steps of `7570` are
`T^k 7570 = 3785, 5678, 2839, 4259, 6389, 4792` with odd counts `o_k = 0, 1, 1, 2, 3, 4`
for `k = 1, 2, 3, 4, 5, 7` (so `3^{o_k} < 2^k` and `T^k 7570 < 7570`; `k = 6` fails, `81 > 64`).

`affine`: for `k ≤ j`, `T^k(d_j(t)) = T^k 7570 + 3^{o_k}·9·2^{j−k}·(2t+1)` (explicit affine form).
`block_lt`: if `3^{o_k(r)} < 2^k`, `T^k r < r` and `k ≤ j`, then `T^k(r + 2^j u) < r + 2^j u`.
`descent`: for `k ∈ {1,2,3,4,5,7}`, `j ≥ k` (in particular `j ≥ 14`) and all `t`,
`T^k(d_j(t)) < d_j(t)`.
-/

namespace CollatzConjecture.DescentLeaf7570

open CollatzConjecture ForcedPrefixDichotomy

/-- `d_j(t) = 7570 + 9·2^j·(2t+1)`. -/
def d (j t : ℕ) : ℕ := 7570 + 9 * 2 ^ j * (2 * t + 1)

theorem table :
    [1, 2, 3, 4, 5, 7].map (fun k => (shortcutStep^[k] 7570, shortcutOddCount k 7570)) =
      [(3785, 0), (5678, 1), (2839, 1), (4259, 2), (6389, 3), (4792, 4)] := by
  decide

theorem d_eq (j t k : ℕ) (hk : k ≤ j) : d j t = 7570 + 2 ^ k * (2 ^ (j - k) * (9 * (2 * t + 1))) := by
  unfold d
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  ring

theorem affine (j t k : ℕ) (hk : k ≤ j) :
    shortcutStep^[k] (d j t) =
      shortcutStep^[k] 7570 + 3 ^ shortcutOddCount k 7570 * (9 * 2 ^ (j - k) * (2 * t + 1)) := by
  rw [d_eq j t k hk, iterate_block]
  ring

theorem block_lt (r k j u : ℕ) (hkj : k ≤ j) (h3 : 3 ^ shortcutOddCount k r < 2 ^ k)
    (hr : shortcutStep^[k] r < r) : shortcutStep^[k] (r + 2 ^ j * u) < r + 2 ^ j * u := by
  have hp : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' hkj]
  rw [hp, mul_assoc, iterate_block]
  have h1 : 3 ^ shortcutOddCount k r * (2 ^ (j - k) * u) ≤ 2 ^ k * (2 ^ (j - k) * u) :=
    Nat.mul_le_mul_right _ h3.le
  generalize 3 ^ shortcutOddCount k r * (2 ^ (j - k) * u) = A at h1 ⊢
  generalize 2 ^ k * (2 ^ (j - k) * u) = B at h1 ⊢
  omega

theorem descent (k j t : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7) (hkj : k ≤ j) :
    shortcutStep^[k] (d j t) < d j t := by
  have e : d j t = 7570 + 2 ^ j * (9 * (2 * t + 1)) := by unfold d; ring
  rw [e]
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact block_lt 7570 _ j _ hkj (by decide) (by decide)

theorem descent_j14 (k j t : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 7)
    (hj : 14 ≤ j) : shortcutStep^[k] (d j t) < d j t :=
  descent k j t hk (by omega)

end CollatzConjecture.DescentLeaf7570
