import Mathlib

/-! # Matched H=6 census growth: exact fractions and invalid saturation (n-d04093ee7a)

The matched-shape census at `K = 24` (`B = 10 + 104976 l₀`, `l₀ % 3 ≠ 0`) counted, among the
`2^m` residue classes, `8, 59, 491, 3372` matched classes at `m = 12, 14, 16, 18`, and
`1320, 7176, 37176` classes with an upper helper at `m = 14, 16, 18`. The counts are the
enumeration and enter only as hypotheses (`density_of_card`); everything else is exact
rational arithmetic:

* `d12 … d18` and the ratios per two bits `59/32, 491/236, 843/491`;
* the increments `27/16384, 255/65536, 11/2048` with increment ratio `352/255 > 1`;
* `saturation_invalid`: any fit `d = L − A q^k` through `d14, d16, d18` has `q = 352/255` and
  `L = −42133/6356992 < 0`; for the upper densities `q = 353/316` and `L = −6309/37888 < 0`
  (`upper_saturation_invalid`). So no saturating geometric law fits the observed range;
* `matched_per_upper`: `3372 / 37176 = 281 / 3098`.

The second part adds the `m = 20` row, the lower-helper counts, the buyer factor
`2^a 3^c = 729 ρ` and the martingale multipliers `1/2 + (1/3)(3/2) = 1`, `2 + (1/3)(2/3) = 20/9`.
No union bound below `2/3`, no price or splice and no callback is claimed.
-/

namespace CollatzConjecture.Row314MatchedH6CensusGrowth

/-- Density of a set of classes mod `2^m` from its count (the census is the hypothesis). -/
theorem density_of_card {M : Finset ℕ} {m c : ℕ} (_sub : M ⊆ Finset.range (2 ^ m))
    (card : M.card = c) : (M.card : ℚ) / 2 ^ m = c / 2 ^ m := by rw [card]

def d12 : ℚ := 8 / 4096
def d14 : ℚ := 59 / 16384
def d16 : ℚ := 491 / 65536
def d18 : ℚ := 3372 / 262144

def u14 : ℚ := 1320 / 16384
def u16 : ℚ := 7176 / 65536
def u18 : ℚ := 37176 / 262144

theorem ratios : d14 / d12 = 59 / 32 ∧ d16 / d14 = 491 / 236 ∧ d18 / d16 = 843 / 491 := by
  unfold d12 d14 d16 d18; norm_num

theorem increments :
    d14 - d12 = 27 / 16384 ∧ d16 - d14 = 255 / 65536 ∧ d18 - d16 = 11 / 2048 := by
  unfold d12 d14 d16 d18; norm_num

/-- The increments grow: ratio `352/255 > 1`. -/
theorem increment_ratio : (d18 - d16) / (d16 - d14) = 352 / 255 ∧ (1 : ℚ) < 352 / 255 := by
  unfold d14 d16 d18; norm_num

theorem upper_increment_ratio : (u18 - u16) / (u16 - u14) = 353 / 316 ∧ (1 : ℚ) < 353 / 316 := by
  unfold u14 u16 u18; norm_num

theorem matched_per_upper : d18 / u18 = 281 / 3098 := by unfold d18 u18; norm_num

/-- Three consecutive values of `L − A q^k` pin `q` and `L`. -/
theorem fit {a b c L A q : ℚ} (n : ℕ) (ha : a = L - A * q ^ n) (hb : b = L - A * q ^ (n + 1))
    (hc : c = L - A * q ^ (n + 2)) (i : b - a ≠ 0) :
    q = (c - b) / (b - a) ∧ L = a + (b - a) / (1 - q) := by
  have e1 : b - a = A * q ^ n * (1 - q) := by rw [ha, hb]; ring
  have e2 : c - b = q * (b - a) := by rw [e1, hb, hc]; ring
  have hq : q = (c - b) / (b - a) := by rw [e2]; field_simp
  refine ⟨hq, ?_⟩
  have h1 : 1 - q ≠ 0 := by
    intro h; apply i; rw [e1, h, mul_zero]
  rw [e1, mul_div_assoc, div_self h1, mul_one, ha]; ring

/-- **No saturating fit** of the matched densities: `q = 352/255 > 1` and `L < 0`. -/
theorem saturation_invalid {L A q : ℚ} (n : ℕ) (h14 : d14 = L - A * q ^ n)
    (h16 : d16 = L - A * q ^ (n + 1)) (h18 : d18 = L - A * q ^ (n + 2)) :
    q = 352 / 255 ∧ L = -42133 / 6356992 ∧ L < 0 := by
  obtain ⟨hq, hL⟩ := fit n h14 h16 h18 (by unfold d14 d16; norm_num)
  have q' : q = 352 / 255 := by rw [hq]; unfold d14 d16 d18; norm_num
  have L' : L = -42133 / 6356992 := by rw [hL, q']; unfold d14 d16; norm_num
  exact ⟨q', L', by rw [L']; norm_num⟩

/-- The same for the upper-helper densities: `q = 353/316 > 1` and `L < 0`. -/
theorem upper_saturation_invalid {L A q : ℚ} (n : ℕ) (h14 : u14 = L - A * q ^ n)
    (h16 : u16 = L - A * q ^ (n + 1)) (h18 : u18 = L - A * q ^ (n + 2)) :
    q = 353 / 316 ∧ L = -6309 / 37888 ∧ L < 0 := by
  obtain ⟨hq, hL⟩ := fit n h14 h16 h18 (by unfold u14 u16; norm_num)
  have q' : q = 353 / 316 := by rw [hq]; unfold u14 u16 u18; norm_num
  have L' : L = -6309 / 37888 := by rw [hL, q']; unfold u14 u16; norm_num
  exact ⟨q', L', by rw [L']; norm_num⟩

/-! ## The `m = 20` row, lower helpers and buyer arithmetic (n-8061be3d4c, n-93cefe9a88) -/

def d20 : ℚ := 19997 / 1048576
def u20 : ℚ := 180632 / 1048576
/-- Lower-helper class densities at `m = 18, 20`. -/
def l18 : ℚ := 34300 / 262144
def l20 : ℚ := 168278 / 1048576

theorem m20_row : d20 / d18 = 19997 / 13488 ∧ d20 - d18 = 6509 / 1048576 ∧
    (d20 - d18) / (d18 - d16) = 6509 / 5632 ∧ 1907 / 100000 < d20 ∧ d20 < 1908 / 100000 := by
  unfold d16 d18 d20; norm_num

/-- Densities strictly increase; increment ratios `85/36 > 352/255 > 6509/5632 > 1`
(convex but less so). -/
theorem growth_shape : d12 < d14 ∧ d14 < d16 ∧ d16 < d18 ∧ d18 < d20 ∧
    (d16 - d14) / (d14 - d12) = 85 / 36 ∧ (6509 / 5632 : ℚ) < 352 / 255 ∧
    (352 / 255 : ℚ) < 85 / 36 ∧ (1 : ℚ) < 6509 / 5632 := by
  unfold d12 d14 d16 d18 d20; norm_num

/-- Lifting the `3372` matched classes mod `2^18` gives `4 · 3372 = 13488` classes mod `2^20`;
`6509` of the `19997` are new. -/
theorem lifts : 4 * 3372 = 13488 ∧ 19997 - 13488 = 6509 := by norm_num

theorem m20_helpers : u20 = 22579 / 131072 ∧ l20 = 84139 / 524288 ∧
    d20 / u20 = 19997 / 180632 ∧ 1107 / 10000 < d20 / u20 ∧ d20 / u20 < 1108 / 10000 := by
  unfold d20 u20 l20; norm_num

theorem m18_helpers : l18 = 8575 / 65536 ∧ d18 / l18 = 843 / 8575 ∧ d18 < l18 ∧ d18 < u18 := by
  unfold d18 l18 u18; norm_num

/-- Buyer slope `ρ = 2^a 3^(c−6)` (`c = b + 6 ≥ 0`): the density factor `2^a 3^c` is `729 ρ`. -/
theorem buyer_factor (a c : ℕ) :
    ((2 : ℚ) ^ a * 3 ^ c) = 729 * (2 ^ a * 3 ^ c / 3 ^ 6) := by
  field_simp; ring

theorem buyer_factor_lt (a c : ℕ) (lt : (2 : ℚ) ^ a * 3 ^ c / 3 ^ 6 < 1) :
    ((2 : ℚ) ^ a * 3 ^ c) < 729 := by
  rw [buyer_factor]; linarith

/-- Martingale multipliers: `ρ⁻¹` is conserved, `ρ` grows by `20/9`. -/
theorem multipliers : (1 : ℚ) / 2 + 1 / 3 * (3 / 2) = 1 ∧ (2 : ℚ) + 1 / 3 * (2 / 3) = 20 / 9 ∧
    (1 : ℚ) < 20 / 9 := by norm_num

/-- Abstract step: weight `x` with children `x/2` and, with weight `1/3`, `3x/2` keeps
`x⁻¹`-mass; the `ρ`-mass `2x + (1/3)(2x/3) = (20/9) x` grows strictly for `x > 0`. -/
theorem rho_step (x : ℚ) (hx : 0 < x) : x < 2 * x + 1 / 3 * (2 / 3 * x) := by linarith

end CollatzConjecture.Row314MatchedH6CensusGrowth
