import Collatz.Community.Ledger.ThreeOriginalPrices

/-! # Row 224 at the original Three wallet from height 27: two row-303 parents at the same index

`ThreeSourceNormalForms.src224` reads the row-224 callback at `B = 244 + 288k`,
`56 + 72k = 2^j n`, `j ≥ 20`, as `X_(j-2)(n) ↔ X_(j+2)(n)` with `X_G(n) := P(1 + 2^G n)`.
The cofactor of a row-224 parent has a fixed residue mod 9 (`2^j n ≡ 2`), so helpers
`c + 2^s 3^e n` with `e = 0, 1` and a centre `c` that is not itself 1 mod 9 are row-303 parents.
The gates of `ThreeCentre1387` and `ThreeOriginalPrices` all have `e ≥ 2` and a bottom centre.

* `ladder235`: `Q(B - 9) ↔ (X_j ↔ X_(j+2))`, `j ≥ 16` (centre 11, slope `2^(j+2)`).
* `ladder307`: `Q((3B + 496)/4) ↔ (X_j ↔ X_(j-2))`, `j ≥ 27` (centre 139, slope `3·2^j`).
* `ladder451`: `Q((3B + 1072)/4) ↔ (X_(j+2) ↔ X_(j-2))`, `j ≥ 39` (centre 283, slope `3·2^j`).
* `q224_height27`: the row-224 callback from `TriplingAgreementBelowWith rank P B` for every
  height `j ≥ 27` (`ThreeCentre1387.q224_centre1387` needs `j ≥ 49`).
* `q224_iff_q303`, `q224_single`: from height 39 one row-303 purchase is equivalent to the callback.

No Low0, no scaling law, no rank change. Heights below 27 are not covered. -/

namespace CollatzConjecture.ThreeRow224Height27
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeSourceNormalForms CollatzConjecture.ThreeOriginalPrices

/-! ## Centre runs (checked by `decide`). None of the centres 11, 139, 283 is a bottom parent;
the helpers are row-303 parents because the cofactor has a fixed residue mod 9. -/

theorem run11 : shortcutStep^[10] 11 = 1 ∧ oddc 10 11 = 4 := by decide
theorem run98 : shortcutStep^[18] 98 = 1 ∧ oddc 18 98 = 7 := by decide
theorem run139a : shortcutStep^[27] 139 = 2 ∧ oddc 27 139 = 12 + 1 := by decide
theorem run139b : shortcutStep^[28] 139 = 1 ∧ oddc 28 139 = 13 := by decide
theorem run1250 : shortcutStep^[20] 1250 = 1 ∧ oddc 20 1250 = 6 := by decide
theorem run283a : shortcutStep^[39] 283 = 2 ∧ oddc 39 283 = 19 + 1 := by decide
theorem run283b : shortcutStep^[40] 283 = 1 ∧ oddc 40 283 = 20 := by decide
theorem run2546 : shortcutStep^[24] 2546 = 1 ∧ oddc 24 2546 = 8 := by decide

/-- A row-224 parent of height at least 4 has odd index. -/
theorem k_odd (k j n : ℕ) (hj : 4 ≤ j) (h : 56 + 72*k = 2^j*n) : k % 2 = 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 4 := ⟨j - 4, by omega⟩
  have e : 2^(r+4)*n = 16*(2^r*n) := by ring
  rw [e] at h
  omega

/-- From height 8 on the index is at least 3. -/
theorem k_big (k j n : ℕ) (hj : 8 ≤ j) (hn : 1 ≤ n) (h : 56 + 72*k = 2^j*n) : 3 ≤ k := by
  have h1 : 2^8 ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  have h2 : 256 ≤ 2^j*n := by
    calc 256 = 2^8*1 := by norm_num
      _ ≤ 2^j*n := Nat.mul_le_mul h1 hn
  omega

variable {P : ℕ → Prop}

/-- A row-303 parent below a row-224 parent is bought at the original rank. -/
theorem buy303 (k c : ℕ) (m144 : c % 144 = 91) (m9 : c % 9 = 1) (hlt : c < 244 + 288*k)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) : P c ↔ P (9*c - 1) := by
  apply below c (by omega) m9
  rw [rank_bottom _ (Or.inr (Or.inl m144)), rank_bottom (244 + 288*k) (Or.inl (by omega))]
  exact hlt

variable (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **The neighbour `B - 9`.** For a row-224 parent `B = 244 + 288k` with `56 + 72k = 2^j n`,
`j ≥ 16`, the number `B - 9 = 235 + 288k = 11 + 2^(j+2) n` satisfies
`Q(B - 9) ↔ (X_j(n) ↔ X_(j+2)(n))`. -/
theorem ladder235 (k j n : ℕ) (hj : 16 ≤ j) (h : 56 + 72*k = 2^j*n) :
    (P (235 + 288*k) ↔ P (9*(235 + 288*k) - 1)) ↔
      (P (1 + 2^j*n) ↔ P (1 + 2^(j+2)*n)) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 16 := ⟨j - 16, by omega⟩
  have lo : P (235 + 288*k) ↔ P (1 + 2^(r+16)*n) := by
    have e : 235 + 288*k = 11 + 2^(10+(r+8))*3^0*n := by
      have : 2^(10+(r+8))*3^0*n = 4*(2^(r+16)*n) := by ring
      rw [this, ← h]; ring
    rw [e, centre_one hp run11.1 run11.2, show r + 8 + 2*(0+4) = r + 16 by omega]
  have up : P (9*(235 + 288*k) - 1) ↔ P (1 + 2^(r+16+2)*n) := by
    have e : 9*(235 + 288*k) - 1 = 98 + 2^(18+r)*3^2*n := by
      have : 2^(18+r)*3^2*n = 36*(2^(r+16)*n) := by ring
      rw [this, ← h]; omega
    rw [e, centre_one hp run98.1 run98.2, show r + 2*(2+7) = r + 16 + 2 by omega]
  rw [lo, up]

/-- **The three-quarter parent on the centre 139.** For `j ≥ 27` the number
`307 + 216k = 139 + 3·2^j n = (3B + 496)/4` satisfies `Q ↔ (X_j(n) ↔ X_(j-2)(n))`.
At `j = 27` the lower arm stops at 2. -/
theorem ladder307 (k j n : ℕ) (hj : 27 ≤ j) (h : 56 + 72*k = 2^j*n) :
    (P (307 + 216*k) ↔ P (9*(307 + 216*k) - 1)) ↔
      (P (1 + 2^j*n) ↔ P (1 + 2^(j-2)*n)) := by
  have e1 : 307 + 216*k = 139 + 2^j*3^1*n := by
    have : 2^j*3^1*n = 3*(2^j*n) := by ring
    rw [this, ← h]; ring
  have e2 : 9*(307 + 216*k) - 1 = 1250 + 2^j*3^3*n := by
    have : 2^j*3^3*n = 27*(2^j*n) := by ring
    rw [this, ← h]; omega
  have lo : P (139 + 2^j*3^1*n) ↔ P (1 + 2^j*n) := by
    rcases Nat.lt_or_ge j 28 with h27 | h28
    · obtain rfl : j = 27 := by omega
      rw [centre_two hp run139a.1 run139a.2, show 1 + 2*(1+12) = 27 by norm_num]
    · obtain ⟨r, rfl⟩ : ∃ r, j = 28 + r := ⟨j - 28, by omega⟩
      rw [centre_one hp run139b.1 run139b.2, show r + 2*(1+13) = 28 + r by omega]
  have up : P (1250 + 2^j*3^3*n) ↔ P (1 + 2^(j-2)*n) := by
    obtain ⟨r, rfl⟩ : ∃ r, j = 20 + r := ⟨j - 20, by omega⟩
    rw [centre_one hp run1250.1 run1250.2, show r + 2*(3+6) = 20 + r - 2 by omega]
  rw [e2, e1, lo, up]

/-- **The three-quarter parent on the centre 283.** For `j ≥ 39` the number
`451 + 216k = 283 + 3·2^j n = (3B + 1072)/4` satisfies `Q ↔ (X_(j+2)(n) ↔ X_(j-2)(n))`,
the same two grades as the source. At `j = 39` the lower arm stops at 2. -/
theorem ladder451 (k j n : ℕ) (hj : 39 ≤ j) (h : 56 + 72*k = 2^j*n) :
    (P (451 + 216*k) ↔ P (9*(451 + 216*k) - 1)) ↔
      (P (1 + 2^(j+2)*n) ↔ P (1 + 2^(j-2)*n)) := by
  have e1 : 451 + 216*k = 283 + 2^j*3^1*n := by
    have : 2^j*3^1*n = 3*(2^j*n) := by ring
    rw [this, ← h]; ring
  have e2 : 9*(451 + 216*k) - 1 = 2546 + 2^j*3^3*n := by
    have : 2^j*3^3*n = 27*(2^j*n) := by ring
    rw [this, ← h]; omega
  have lo : P (283 + 2^j*3^1*n) ↔ P (1 + 2^(j+2)*n) := by
    rcases Nat.lt_or_ge j 40 with h39 | h40
    · obtain rfl : j = 39 := by omega
      rw [centre_two hp run283a.1 run283a.2, show 1 + 2*(1+19) = 39 + 2 by norm_num]
    · obtain ⟨r, rfl⟩ : ∃ r, j = 40 + r := ⟨j - 40, by omega⟩
      rw [centre_one hp run283b.1 run283b.2, show r + 2*(1+20) = 40 + r + 2 by omega]
  have up : P (2546 + 2^j*3^3*n) ↔ P (1 + 2^(j-2)*n) := by
    obtain ⟨r, rfl⟩ : ∃ r, j = 24 + r := ⟨j - 24, by omega⟩
    rw [centre_one hp run2546.1 run2546.2, show r + 2*(3+8) = 24 + r - 2 by omega]
  rw [e2, e1, lo, up]

/-- **Row 224 at the original wallet, every height `j ≥ 27`.** With `56 + 72k = 2^j n`, the
callback at `B = 244 + 288k` follows from `TriplingAgreementBelowWith rank P B`: buy the two
row-303 parents `307 + 216k = (3B + 496)/4` and `235 + 288k = B - 9`, which give
`X_(j-2) ↔ X_j ↔ X_(j+2)`. Both lie below `B` for every `k ≥ 1`. -/
theorem q224_height27 (k j n : ℕ) (hj : 27 ≤ j) (h : 56 + 72*k = 2^j*n)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hk : k % 2 = 1 := k_odd k j n (by omega) h
  rw [src224 hp k j n (by omega) h]
  have g1 : P (1 + 2^j*n) ↔ P (1 + 2^(j-2)*n) :=
    (ladder307 hp k j n hj h).mp
      (buy303 k (307 + 216*k) (by omega) (by omega) (by omega) below)
  have g2 : P (1 + 2^j*n) ↔ P (1 + 2^(j+2)*n) :=
    (ladder235 hp k j n (by omega) h).mp
      (buy303 k (235 + 288*k) (by omega) (by omega) (by omega) below)
  exact g1.symm.trans g2

/-- **One purchase from height 39.** The callbacks at the row-224 parent `B = 244 + 288k` and
at the row-303 parent `451 + 216k = (3B + 1072)/4` are equivalent for every height `j ≥ 39`. -/
theorem q224_iff_q303 (k j n : ℕ) (hj : 39 ≤ j) (h : 56 + 72*k = 2^j*n) :
    (P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1)) ↔
      (P (451 + 216*k) ↔ P (9*(451 + 216*k) - 1)) := by
  rw [src224 hp k j n (by omega) h, ladder451 hp k j n hj h]
  exact Iff.comm

/-- The single purchase is affordable at the original rank: `451 + 216k < 244 + 288k`. -/
theorem q224_single (k j n : ℕ) (hj : 39 ≤ j) (h : 56 + 72*k = 2^j*n)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  have hk : k % 2 = 1 := k_odd k j n (by omega) h
  have hk3 : 3 ≤ k := k_big k j n (by omega) hn h
  exact (q224_iff_q303 hp k j n hj h).mpr
    (buy303 k (451 + 216*k) (by omega) (by omega) (by omega) below)

end CollatzConjecture.ThreeRow224Height27
