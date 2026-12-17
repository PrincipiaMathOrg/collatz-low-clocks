import Collatz.Community.Ledger.WindowGuardSmallSepTail
import Collatz.Community.Ledger.LiveMinDescent

/-!
# Hit table of the moved centre at separations 1–4

`c_k = T^k 7570`, `o_k = shortcutOddCount k 7570`.  The moved centre at level `j = k + s`
is `7570 + 9 · 2^j · (2t+1)`; after `k` steps it equals `c_k + 3^{o_k} · 9 · 2^s · (2t+1)`
(`moved`), so its residue mod 288 depends only on `c_k mod 288`, `3^{o_k} mod 288`, `s` and
`t mod 16` (`moved_mod`).

* `hit_table` : for every `k` and `1 ≤ s ≤ 4`, a hit (`≡ 82 mod 288`) forces `(k, s, t)` into
  `(9,2,t≡0 mod 4)`, `(18,2,t≡2 mod 4)`, `(41,2,t≡1 mod 4)`, `(70,1,t≡6 mod 8)`,
  `(74,2,t≡0 mod 4)`, `(81,3,t odd)`.  Finite check for `k < 102`, and the period-16 tail
  `WindowGuardSmallSepTail.tail_mod_mul` (from `k ≥ 86`) for all larger `k`.
* `sep_no_hit` : levels `14 ≤ j ≤ 18`, separations `1 ≤ j - k ≤ 4`: no hit.
* `sep_zero_hit` : separation `0` is genuinely different: `j = k = 16`, `t = 3` is a hit.
-/

namespace CollatzConjecture.WindowGuardHitTable

open Function WindowGuardSmallSepTail

/-- residue mod 288 from `A = c_k mod 288`, `P = 3^{o_k} mod 288`, separation `s`, `r = t mod 16` -/
def res (A P s r : ℕ) : ℕ := (A + P * (9 * 2 ^ s * (2 * r + 1))) % 288

def inTable (k s r : ℕ) : Bool :=
  decide ((k = 9 ∧ s = 2 ∧ r % 4 = 0) ∨ (k = 18 ∧ s = 2 ∧ r % 4 = 2) ∨
    (k = 41 ∧ s = 2 ∧ r % 4 = 1) ∨ (k = 70 ∧ s = 1 ∧ r % 8 = 6) ∨
    (k = 74 ∧ s = 2 ∧ r % 4 = 0) ∨ (k = 81 ∧ s = 3 ∧ r % 2 = 1))

theorem moved (k s t : ℕ) :
    shortcutStep^[k] (7570 + 9 * 2 ^ (k + s) * (2 * t + 1)) =
      shortcutStep^[k] 7570 + 3 ^ shortcutOddCount k 7570 * (9 * 2 ^ s * (2 * t + 1)) := by
  rw [show 9 * 2 ^ (k + s) * (2 * t + 1) = 2 ^ k * (9 * 2 ^ s * (2 * t + 1)) by ring,
    shortcutIterate_add_pow, shortcutSlope_eq_three_pow]

theorem moved_mod (k s t : ℕ) :
    shortcutStep^[k] (7570 + 9 * 2 ^ (k + s) * (2 * t + 1)) % 288 =
      res (shortcutStep^[k] 7570 % 288) (3 ^ shortcutOddCount k 7570 % 288) s (t % 16) := by
  rw [moved]
  unfold res
  have hZ : 9 * 2 ^ s * (2 * t + 1) ≡ 9 * 2 ^ s * (2 * (t % 16) + 1) [MOD 288] := by
    obtain ⟨a, b, ha, rfl⟩ : ∃ a b, a < 16 ∧ t = a + 16 * b :=
      ⟨t % 16, t / 16, Nat.mod_lt _ (by norm_num), (Nat.mod_add_div t 16).symm⟩
    rw [show (a + 16 * b) % 16 = a by omega,
      show 9 * 2 ^ s * (2 * (a + 16 * b) + 1) = 9 * 2 ^ s * (2 * a + 1) + 288 * (2 ^ s * b) by ring]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  exact Nat.ModEq.add (Nat.mod_modEq (shortcutStep^[k] 7570) 288).symm
    (Nat.ModEq.mul (Nat.mod_modEq (3 ^ shortcutOddCount k 7570) 288).symm hZ)

theorem finite_table : ∀ k < 102, ∀ s < 5, 1 ≤ s → ∀ r < 16,
    res (shortcutStep^[k] 7570 % 288) (3 ^ shortcutOddCount k 7570 % 288) s r = 82 →
      inTable k s r = true := by
  decide +kernel

theorem hit_table (k s t : ℕ) (hs1 : 1 ≤ s) (hs4 : s ≤ 4)
    (h : shortcutStep^[k] (7570 + 9 * 2 ^ (k + s) * (2 * t + 1)) % 288 = 82) :
    inTable k s (t % 16) = true := by
  rw [moved_mod] at h
  rcases Nat.lt_or_ge k 102 with hk | hk
  · exact finite_table k hk s (by omega) hs1 (t % 16) (Nat.mod_lt _ (by norm_num)) h
  · exfalso
    obtain ⟨k', j, hk', hk'2, rfl⟩ : ∃ k' j, 86 ≤ k' ∧ k' < 102 ∧ k = k' + 16 * j :=
      ⟨86 + (k - 86) % 16, (k - 86) / 16, by omega, by omega, by omega⟩
    obtain ⟨h1, h2⟩ := tail_mod_mul k' j hk'
    rw [h1, h2] at h
    have := finite_table k' hk'2 s (by omega) hs1 (t % 16) (Nat.mod_lt _ (by norm_num)) h
    simp only [inTable, decide_eq_true_eq] at this
    omega

theorem sep_no_hit (j k t : ℕ) (hj1 : 14 ≤ j) (hj2 : j ≤ 18) (hk : k ≤ j)
    (hs1 : 1 ≤ j - k) (hs4 : j - k ≤ 4) :
    shortcutStep^[k] (7570 + 9 * 2 ^ j * (2 * t + 1)) % 288 ≠ 82 := by
  intro h
  obtain ⟨s, rfl⟩ : ∃ s, j = k + s := ⟨j - k, by omega⟩
  have := hit_table k s t (by omega) (by omega) h
  simp only [inTable, decide_eq_true_eq] at this
  omega

theorem sep_zero_hit : shortcutStep^[16] (7570 + 9 * 2 ^ 16 * (2 * 3 + 1)) % 288 = 82 := by
  decide +kernel

end CollatzConjecture.WindowGuardHitTable
