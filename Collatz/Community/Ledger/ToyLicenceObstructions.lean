import Mathlib.Tactic

namespace CollatzConjecture.ToyLicenceObstructions

/-- Toy licence family data: centre `F' j = j`, price `P' = 1`,
level `l' j = L + 2j`.  Coverage of every height `h ≥ 0` is
immediate (take `j = h`); this is a vacuity witness only and
makes no soundness claim. -/
theorem toy_coverage (L h : ℕ) : ∃ j : ℕ, j = h ∧ L + 2 * j = L + 2 * h :=
  ⟨h, rfl, rfl⟩

/-- Finite geometric bound behind the toy density estimate:
`∑_{j<n} (1/9)^j ≤ 9/8`. -/
theorem geom_nine_eq (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 9 : ℚ) ^ j
      = (9 / 8) * (1 - (1 / 9 : ℚ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem geom_nine_bound (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 9 : ℚ) ^ j ≤ 9 / 8 := by
  rw [geom_nine_eq]
  have hpos : (0 : ℚ) ≤ (1 / 9 : ℚ) ^ n := by positivity
  linarith

/-- Toy density: `∑_{j<n} 3^{-(L+2j)} ≤ (9/8) · 3^{-L}`. -/
theorem toy_density (L n : ℕ) :
    ∑ j ∈ Finset.range n, (3 : ℚ) ^ (-(L + 2 * j : ℤ))
      ≤ (9 / 8) * (3 : ℚ) ^ (-(L : ℤ)) := by
  have hterm : ∀ j : ℕ, (3 : ℚ) ^ (-(L + 2 * j : ℤ))
      = (3 : ℚ) ^ (-(L : ℤ)) * (1 / 9 : ℚ) ^ j := by
    intro j
    have hexp : (-((L : ℤ) + 2 * (j : ℤ))) = (-(L : ℤ)) + (-((2 * j : ℕ) : ℤ)) := by
      push_cast
      ring
    rw [hexp, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
    congr 1
    rw [zpow_neg, zpow_natCast]
    rw [pow_mul]
    rw [one_div, inv_pow]
    norm_num
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (geom_nine_bound n)
    (by positivity : (0 : ℚ) ≤ (3 : ℚ) ^ (-(L : ℤ)))
  rwa [mul_comm ((3 : ℚ) ^ (-(L : ℤ))) (9 / 8)] at h

/-- Correction blocks covering: if `r = j + 3^{l-c} · u` with
`c ≤ l` and `3^c ∤ u`, then `r` is not congruent to `j` modulo
`3^l`; i.e. the corrected centre's ball does not cover the
uncorrected residue class at level `l`. -/
theorem correction_blocks_covering {r j u : ℤ} {l c : ℕ}
    (hc : c ≤ l) (hr : r = j + 3 ^ (l - c) * u)
    (hu : ¬ (3 : ℤ) ^ c ∣ u) :
    ¬ (3 : ℤ) ^ l ∣ (r - j) := by
  intro hdvd
  apply hu
  have hsplit : (3 : ℤ) ^ l = 3 ^ (l - c) * 3 ^ c := by
    rw [← pow_add]
    congr 1
    omega
  rw [hr] at hdvd
  have : (3 : ℤ) ^ (l - c) * 3 ^ c ∣ 3 ^ (l - c) * u := by
    rw [← hsplit]
    simpa using hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num : (3 : ℤ) ≠ 0))).mp this

/-- Height bound core: a nonzero integer `n` with `|n| ≤ 2·10^12`
(the numerator bound for a difference of rationals of height
`≤ 10^6`) cannot be divisible by `3^26`, since
`3^25 = 847288609443 < 2·10^12 < 2541865828329 = 3^26`.
Hence `v₃(n) ≤ 25`. -/
theorem height_bound_core {n : ℤ} {v : ℕ}
    (hn : n ≠ 0) (hbound : n.natAbs ≤ 2 * 10 ^ 12)
    (hdvd : (3 : ℤ) ^ v ∣ n) : v ≤ 25 := by
  by_contra hv
  push_neg at hv
  have h26 : (3 : ℤ) ^ 26 ∣ n :=
    dvd_trans (pow_dvd_pow 3 hv) hdvd
  have hnat : 3 ^ 26 ∣ n.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr h26
    simpa using h
  have hle : 3 ^ 26 ≤ n.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hnat
  norm_num at hle
  omega

/-- Ultrametric one-ball reduction (residue-class form): two
`3`-adic balls that intersect are nested; the smaller-level
ball contains the larger-level one.  Here `B a P = {x | x ≡ a
[ZMOD 3^P]}`. -/
theorem ultrametric_one_ball {a b x : ℤ} {d P : ℕ} (hdP : d ≤ P)
    (hxP : x ≡ a [ZMOD 3 ^ P]) (hxd : x ≡ b [ZMOD 3 ^ d]) :
    ∀ y : ℤ, y ≡ a [ZMOD 3 ^ P] → y ≡ b [ZMOD 3 ^ d] := by
  intro y hy
  have h1 : y ≡ x [ZMOD 3 ^ d] :=
    (hy.trans hxP.symm).of_dvd (pow_dvd_pow 3 hdP)
  exact h1.trans hxd

/-- Exact density ratio of nested `3`-adic balls: a ball at
level `P ≥ d + 1` has density ratio `3^{-(P-d)} ≤ 1/3`
relative to level `d`, and `≤ 1/9` when `P ≥ d + 2`.
(Note: a ratio bound of `1/8` does not hold for a single
`3`-adic ball with level gap `1`, since `1/3 > 1/8`.) -/
theorem ball_density_ratio {d P : ℕ} (h : d + 1 ≤ P) :
    (3 : ℚ) ^ (-(P : ℤ)) ≤ (1 / 3) * (3 : ℚ) ^ (-(d : ℤ)) := by
  rw [show (-(P : ℤ)) = (-(d : ℤ)) + (-((P - d : ℕ) : ℤ)) by
    push_cast [Nat.cast_sub (by omega : d ≤ P)]; ring]
  rw [zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
  have hgap : (3 : ℚ) ^ (-((P - d : ℕ) : ℤ)) ≤ 1 / 3 := by
    rw [zpow_neg, zpow_natCast]
    have hle : (3 : ℚ) ^ 1 ≤ (3 : ℚ) ^ (P - d) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < (3 : ℚ) ^ 1) hle
    norm_num at hinv ⊢
    exact hinv
  calc (3 : ℚ) ^ (-(d : ℤ)) * (3 : ℚ) ^ (-((P - d : ℕ) : ℤ))
      ≤ (3 : ℚ) ^ (-(d : ℤ)) * (1 / 3) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = (1 / 3) * (3 : ℚ) ^ (-(d : ℤ)) := by ring

end CollatzConjecture.ToyLicenceObstructions
