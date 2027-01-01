import Mathlib
import Collatz.Community.Ledger.TowerMersenneGate

/-!
# No merge certificate reaches the tower corner

`TowerMersenneGate.certOk j c n p` merges `3^j U - 1` with `U - 1` on the class
`U ≡ c (mod 2^n)`, and `gate_of_cert` applies it with `U = 3^(h+2-j) w`.
`TowerCarries.carries` shows that the agreements on any corner cell
`3^(h+2) w ≡ 1 (mod 2^N)` already carry the whole conjecture.

This file proves that, for every index `j ≥ 2`, no certificate class contains the 2-adic
point `U* = 3^(-j)`, which is `w* = 3^(-(h+2))` for every `j`:
`(3^j c) % 2^n ≠ 1` (`corner_free`). Hence a certificate of depth `n ≤ N` never meets the
corner cell of depth `N` (`miss_cell`): covering any corner cell, even partly, needs
certificates deeper than the cell, and `w*` itself is never covered.

Proof. At the corner `y = 3^j c - 1 = 2^n m` takes only even steps, so `2^p T^p(y) = y`.
For any `x` with `k` odd steps among `p`, `3^k x + 3^k ≤ 2^p T^p(x) + 2^k` (`lower`), and
one more factor `2` when `x` is even (`lower_even`). Here `x = c - 1` is even and
`k ≥ j`, which forces `3^k + 1 ≤ 2^(k+1)`, false for `k ≥ 2`.
-/

namespace CollatzConjecture.TowerCorner
open TowerMersenneGate (certOk)

/-- The basic lower bound for the shortcut map along `p` steps with `k` odd steps. -/
theorem lower : ∀ (p x : ℕ),
    3 ^ shortcutOddCount p x * x + 3 ^ shortcutOddCount p x ≤
      2 ^ p * shortcutStep^[p] x + 2 ^ shortcutOddCount p x
  | 0, x => by simp [shortcutOddCount]
  | p + 1, x => by
    have ih := lower p (shortcutStep x)
    rw [Function.iterate_succ_apply]
    rcases Nat.even_or_odd x with hx | hx
    · have hk : shortcutOddCount (p + 1) x = shortcutOddCount p (shortcutStep x) := by
        simp [shortcutOddCount, hx]
      have hs : shortcutStep x = x / 2 :=
        shortcutStep_of_mod_two_eq_zero (Nat.even_iff.mp hx)
      rw [hk]
      set k := shortcutOddCount p (shortcutStep x)
      obtain ⟨r, rfl⟩ := hx
      have hr : (r + r) / 2 = r := by omega
      rw [hs, hr] at ih ⊢
      have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have e1 : 3 ^ k * (r + r) = 2 * (3 ^ k * r) := by ring
      have e2 : 2 ^ (p + 1) * shortcutStep^[p] r = 2 * (2 ^ p * shortcutStep^[p] r) := by ring
      rw [e1, e2]
      omega
    · have hk : shortcutOddCount (p + 1) x = shortcutOddCount p (shortcutStep x) + 1 := by
        simp [shortcutOddCount, Nat.not_even_iff_odd.mpr hx]
      have hs : shortcutStep x = (3 * x + 1) / 2 :=
        shortcutStep_of_mod_two_eq_one (Nat.odd_iff.mp hx)
      rw [hk]
      set k := shortcutOddCount p (shortcutStep x)
      obtain ⟨r, rfl⟩ := hx
      have hr : (3 * (2 * r + 1) + 1) / 2 = 3 * r + 2 := by omega
      rw [hs, hr] at ih ⊢
      have e1 : 3 ^ (k + 1) * (2 * r + 1) + 3 ^ (k + 1) = 2 * (3 ^ k * (3 * r + 2) + 3 ^ k) := by
        ring
      have e2 : 2 ^ (p + 1) * shortcutStep^[p] (3 * r + 2) + 2 ^ (k + 1) =
          2 * (2 ^ p * shortcutStep^[p] (3 * r + 2) + 2 ^ k) := by ring
      rw [e1, e2]
      omega

/-- The sharper bound when the start is even: the first step is a halving. -/
theorem lower_even (p x : ℕ) (hx : x % 2 = 0) :
    3 ^ shortcutOddCount (p + 1) x * x + 2 * 3 ^ shortcutOddCount (p + 1) x ≤
      2 ^ (p + 1) * shortcutStep^[p + 1] x + 2 * 2 ^ shortcutOddCount (p + 1) x := by
  have hk : shortcutOddCount (p + 1) x = shortcutOddCount p (shortcutStep x) := by
    simp [shortcutOddCount, Nat.even_iff.mpr hx]
  have hs : shortcutStep x = x / 2 := shortcutStep_of_mod_two_eq_zero hx
  have ih := lower p (shortcutStep x)
  rw [hk, Function.iterate_succ_apply]
  set k := shortcutOddCount p (shortcutStep x)
  obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r := ⟨x / 2, by omega⟩
  have hr : 2 * r / 2 = r := by omega
  rw [hs, hr] at ih ⊢
  have e1 : 3 ^ k * (2 * r) + 2 * 3 ^ k = 2 * (3 ^ k * r + 3 ^ k) := by ring
  have e2 : 2 ^ (p + 1) * shortcutStep^[p] r + 2 * 2 ^ k =
      2 * (2 ^ p * shortcutStep^[p] r + 2 ^ k) := by ring
  rw [e1, e2]
  omega

private theorem three_pow_gt (k : ℕ) (hk : 2 ≤ k) : 2 ^ (k + 1) < 3 ^ k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    omega

/-- **No certificate class contains the corner.** For every index `j ≥ 2`, a certificate
`certOk j c n p` never has `3^j c ≡ 1 (mod 2^n)`; that is, its class `U ≡ c (mod 2^n)`
does not contain the 2-adic point `U* = 3^(-j)`. -/
theorem corner_free {j c n p : ℕ} (hj : 2 ≤ j) (hc : certOk j c n p = true) :
    (3 ^ j * c) % 2 ^ n ≠ 1 := by
  intro hcor
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hc0, hcn⟩, hpn⟩, hT⟩, hodd⟩ := hc
  -- the upper arm is `2^n m`
  obtain ⟨m, hm⟩ : ∃ m, 3 ^ j * c - 1 = 2 ^ n * m := by
    refine ⟨(3 ^ j * c) / 2 ^ n, ?_⟩
    have := Nat.mod_add_div (3 ^ j * c) (2 ^ n)
    omega
  -- `c` is odd, so `x = c - 1` is even
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hcn; omega
    · exact h
  have hcodd : c % 2 = 1 := by
    have h2 : (3 ^ j * c) % 2 = 1 := by
      have : (3 ^ j * c) % 2 ^ n % 2 = (3 ^ j * c) % 2 :=
        Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
      rw [← this, hcor]
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · exfalso
      have : (3 ^ j * c) % 2 = 0 := by
        rw [Nat.mul_mod, h]; simp
      omega
    · exact h
  have hx : (c - 1) % 2 = 0 := by omega
  -- the odd count of the lower arm is at least `j ≥ 2`, so `p ≥ 1`
  set k := shortcutOddCount p (c - 1) with hkdef
  have hkj : j ≤ k := by omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := by
    rcases p with _ | q
    · simp [shortcutOddCount] at hkdef; omega
    · exact ⟨q, rfl⟩
  -- the lower arm lands where the upper arm does: `2^p T^p (c - 1) = 3^j c - 1`
  have hy : 2 ^ (q + 1) * shortcutStep^[q + 1] (3 ^ j * c - 1) = 3 ^ j * c - 1 := by
    obtain ⟨d, rfl⟩ : ∃ d, n = q + 1 + d := ⟨n - (q + 1), by omega⟩
    have e : 2 ^ (q + 1 + d) * m = 2 ^ (q + 1) * (2 ^ d * m) := by rw [pow_add]; ring
    rw [hm, e, shortcutIterate_two_pow_mul]
  have key := lower_even q (c - 1) hx
  rw [← hkdef, ← hT, hy] at key
  -- `3^k (c-1) + 2 3^k ≤ 3^j c - 1 + 2 2^k` with `k ≥ j ≥ 2`
  have hjk : 3 ^ j ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hkj
  have hge : 3 ^ j * (c - 1) ≤ 3 ^ k * (c - 1) := Nat.mul_le_mul_right _ hjk
  have hexp : 3 ^ j * c = 3 ^ j * (c - 1) + 3 ^ j := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp; ring
  have h3 : 2 ^ (k + 1) < 3 ^ k + 1 := three_pow_gt k (le_trans hj hkj)
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- **Corner cells need deeper certificates.** If a certificate of index `j ≥ 2` has depth
`n ≤ N`, its class misses the whole corner cell `3^j U ≡ 1 (mod 2^N)`. -/
theorem miss_cell {j c n p N U : ℕ} (hj : 2 ≤ j) (hc : certOk j c n p = true) (hnN : n ≤ N)
    (hcell : (3 ^ j * U) % 2 ^ N = 1) : U % 2 ^ n ≠ c := by
  intro hU
  apply corner_free hj hc
  have hdvd : 2 ^ n ∣ 2 ^ N := Nat.pow_dvd_pow 2 hnN
  have h1 : (3 ^ j * U) % 2 ^ n = 1 % 2 ^ n := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, hcell]
  have h2 : (3 ^ j * c) % 2 ^ n = (3 ^ j * U) % 2 ^ n := by
    rw [Nat.mul_mod, ← hU, Nat.mod_mod, ← Nat.mul_mod]
  rw [h2, h1]
  -- `c < 2^n` and `0 < c` force `n ≥ 1`
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hc0, hcn⟩, -⟩, -⟩, -⟩ := hc
  have : 2 ≤ 2 ^ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hcn; omega
    · exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
  exact Nat.mod_eq_of_lt (by omega)

/-- **The tower corner.** On the tower, `gate_of_cert` uses `U = 3^(h+2-j) w`. If
`3^(h+2) w ≡ 1 (mod 2^N)` (the cell of `TowerCarries.carries`), then no certificate of any
index `2 ≤ j ≤ h+2` and depth `n ≤ N` applies to `w`. -/
theorem tower_corner {h w j c n p N : ℕ} (hj : 2 ≤ j) (hjh : j ≤ h + 2)
    (hc : certOk j c n p = true) (hnN : n ≤ N)
    (hcell : (3 ^ (h + 2) * w) % 2 ^ N = 1) :
    (3 ^ (h + 2 - j) * w) % 2 ^ n ≠ c := by
  apply miss_cell hj hc hnN
  have : 3 ^ j * (3 ^ (h + 2 - j) * w) = 3 ^ (h + 2) * w := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [this, hcell]

#print axioms lower
#print axioms corner_free
#print axioms miss_cell
#print axioms tower_corner

end CollatzConjecture.TowerCorner
