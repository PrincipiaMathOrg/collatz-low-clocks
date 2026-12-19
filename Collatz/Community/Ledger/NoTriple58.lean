import Mathlib

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

namespace CollatzConjecture.NoTriple58

/-- Term `b_r = 2^e / 3^r` for an exponent value `e` at index `r`. -/
def bterm (r e : ℕ) : ℚ := (2 : ℚ) ^ e / (3 : ℚ) ^ r

/-- `floor(log2 (3^r)) = floor(λ r)` for `λ = log2 3`, computed by bounded
search over `j ≤ 2r` (note `2^(2r) = 4^r ≥ 3^r`). Equals `Nat.log2 (3^r)`;
the bounded form is used so that kernel `decide` reduces it. -/
def flog2 (r : ℕ) : ℕ :=
  ((List.range (2 * r + 1)).filter (fun j => 2 ^ j ≤ 3 ^ r)).foldl max 0

/-- Sum `sum_{r<s} b_r` of a word with exponents `e`. -/
def wordSum (s : ℕ) (e : ℕ → ℕ) : ℚ := ∑ r ∈ Finset.range s, bterm r (e r)

/-- Maximal word sum `S(s) = sum_{r<s} 2^{floor(λ r)} / 3^r`. -/
def smax (s : ℕ) : ℚ := ∑ r ∈ Finset.range s, bterm r (flog2 r)

/-- Minimal word sum `m(s) = sum_{r<s} (2/3)^r`. -/
def msum (s : ℕ) : ℚ := ∑ r ∈ Finset.range s, (2 / 3 : ℚ) ^ r

/-- Excess of a word over the pointwise minimum. -/
def excess (s : ℕ) (e : ℕ → ℕ) : ℚ := wordSum s e - msum s

/-- Deficit of a word below the pointwise maximum. -/
def deficit (s : ℕ) (e : ℕ → ℕ) : ℚ := smax s - wordSum s e

/-- Slack `Delta(s) = S(s) - m(s) - 36` for a span-3 pattern triple. -/
def delta (s : ℕ) : ℚ := smax s - msum s - 36

/-- Prefix excess over `r < k`. -/
def prefixExcess (k : ℕ) (e : ℕ → ℕ) : ℚ :=
  ∑ r ∈ Finset.range k, (bterm r (e r) - (2 / 3 : ℚ) ^ r)

/-- Prefix deficit over `r < k`. -/
def prefixDeficit (k : ℕ) (e : ℕ → ℕ) : ℚ :=
  ∑ r ∈ Finset.range k, (bterm r (flog2 r) - bterm r (e r))

/-- Scaled class `S = sum_{r<k} 3^(k-1-r) 2^(e_r) mod 2^k`. -/
def classS (k : ℕ) (e : ℕ → ℕ) : ℕ :=
  (∑ r ∈ Finset.range k, 3 ^ (k - 1 - r) * 2 ^ (e r)) % 2 ^ k

/-- One `t`-step in scaled class coordinates: `4 * 3^k mod 2^k`. -/
def stepK (k : ℕ) : ℕ := (4 * 3 ^ k) % 2 ^ k

/-- Span-3 pattern `{0,2,3}` attainment at scale `k`: the middle and top
classes are `S0 + 2·step` and `S0 + 3·step`. -/
def patternAttained (k : ℕ) (e0 e1 e2 : ℕ → ℕ) : Prop :=
  classS k e1 = (classS k e0 + 2 * stepK k) % 2 ^ k ∧
  classS k e2 = (classS k e0 + 3 * stepK k) % 2 ^ k

theorem bterm_ge_pow (r : ℕ) {m : ℕ} (h : r ≤ m) : (2 / 3 : ℚ) ^ r ≤ bterm r m := by
  have hpow : (2 : ℚ) ^ r ≤ (2 : ℚ) ^ m :=
    pow_le_pow_right₀ (by norm_num) h
  have hinv : (0 : ℚ) ≤ ((3 : ℚ) ^ r)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (by norm_num) r)
  calc (2 / 3 : ℚ) ^ r = (2 : ℚ) ^ r * ((3 : ℚ) ^ r)⁻¹ := by
        rw [div_pow, div_eq_mul_inv]
    _ ≤ (2 : ℚ) ^ m * ((3 : ℚ) ^ r)⁻¹ := mul_le_mul_of_nonneg_right hpow hinv
    _ = bterm r m := by simp [bterm, div_eq_mul_inv]

theorem bterm_le_max (r : ℕ) {m : ℕ} (h : m ≤ flog2 r) :
    bterm r m ≤ bterm r (flog2 r) := by
  have hpow : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ (flog2 r) :=
    pow_le_pow_right₀ (by norm_num) h
  simp only [bterm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-- Slack identity, general difference: if the extreme words differ by `D`
in `sum b_r`, then `excess(w0) + deficit(w2) = S(s) - m(s) - D`. For a
span-3 pattern triple `D = 36`, giving `Delta(s)` (n-a342ebb817 item 1). -/
theorem slack_identity_gen {s : ℕ} {e0 e2 : ℕ → ℕ} {D : ℚ}
    (h : wordSum s e2 - wordSum s e0 = D) :
    excess s e0 + deficit s e2 = smax s - msum s - D := by
  simp only [excess, deficit]
  linarith

/-- Item (2a): prefix excess lower-bounds total excess. -/
theorem prefix_excess_le {s k : ℕ} (hks : k ≤ s) (e : ℕ → ℕ)
    (hr : ∀ r, r ≤ e r) :
    prefixExcess k e ≤ excess s e := by
  have hterm : ∀ r, (0 : ℚ) ≤ bterm r (e r) - (2 / 3 : ℚ) ^ r :=
    fun r => sub_nonneg.mpr (bterm_ge_pow r (hr r))
  simp only [prefixExcess, excess, wordSum, msum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hks))
    (fun r _ _ => hterm r)

/-- Item (2b): prefix deficit lower-bounds total deficit. -/
theorem prefix_deficit_le {s k : ℕ} (hks : k ≤ s) (e : ℕ → ℕ)
    (hr : ∀ r, e r ≤ flog2 r) :
    prefixDeficit k e ≤ deficit s e := by
  have hterm : ∀ r, (0 : ℚ) ≤ bterm r (flog2 r) - bterm r (e r) :=
    fun r => sub_nonneg.mpr (bterm_le_max r (hr r))
  simp only [prefixDeficit, deficit, smax, wordSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hks))
    (fun r _ _ => hterm r)

theorem excess_nonneg_of_lower {s : ℕ} (e : ℕ → ℕ) (hr : ∀ r, r ≤ e r) :
    0 ≤ excess s e := by
  have h := prefix_excess_le (s := s) (k := 0) (Nat.zero_le s) e hr
  simpa [prefixExcess] using h

theorem deficit_nonneg_of_upper {s : ℕ} (e : ℕ → ℕ)
    (hr : ∀ r, e r ≤ flog2 r) :
    0 ≤ deficit s e := by
  have h := prefix_deficit_le (s := s) (k := 0) (Nat.zero_le s) e hr
  simpa [prefixDeficit] using h

/-- Item (3a): the scaled class is a residue mod `2^k`. -/
theorem classS_lt (k : ℕ) (e : ℕ → ℕ) : classS k e < 2 ^ k :=
  Nat.mod_lt _ (by positivity)

/-- Item (3b): the scaled class depends only on the prefix `r < k`. -/
theorem classS_congr {k : ℕ} {e e' : ℕ → ℕ} (h : ∀ r < k, e r = e' r) :
    classS k e = classS k e' := by
  unfold classS
  congr 1
  exact Finset.sum_congr rfl (fun r hr => by rw [h r (Finset.mem_range.mp hr)])

/-- Bridge from `Finset.sum` over `range s` to a list sum, so that kernel
`decide` can evaluate the concrete integer certificates below. -/
theorem listSum_range_eq {α : Type*} [AddCommMonoid α] (s : ℕ) (f : ℕ → α) :
    ((List.range s).map f).sum = ∑ r ∈ Finset.range s, f r := by
  induction s with
  | zero => simp
  | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ih, Finset.sum_range_succ]

/-- Numerator of `Delta(58)` over the common denominator `3^57`:
`P = sum_{r<58} 2^{flog2 r} 3^{57-r} - sum_{r<58} 2^r 3^{57-r} - 36 * 3^57`.
Exactly, `P = 5295866191539594211637407928`. -/
def delta58Num : ℤ :=
  (∑ r ∈ Finset.range 58, (2 : ℤ) ^ (flog2 r) * 3 ^ (57 - r)) -
  (∑ r ∈ Finset.range 58, (2 : ℤ) ^ r * 3 ^ (57 - r)) - 36 * 3 ^ 57

/-- `Delta(58) = P / 3^57` over `ℚ`, termwise over the common denominator. -/
theorem delta58_eq : delta 58 = (delta58Num : ℚ) / (3 : ℚ) ^ 57 := by
  have hterm1 : ∀ r ∈ Finset.range 58,
      bterm r (flog2 r) =
        (((2 : ℤ) ^ (flog2 r) * 3 ^ (57 - r) : ℤ) : ℚ) / (3 : ℚ) ^ 57 := by
    intro r hr
    have hr58 : r < 58 := Finset.mem_range.mp hr
    have h3 : (3 : ℚ) ^ 57 = (3 : ℚ) ^ (57 - r) * (3 : ℚ) ^ r := by
      rw [← pow_add, show 57 - r + r = 57 by omega]
    simp only [bterm]
    rw [div_eq_div_iff (pow_ne_zero r (by norm_num : (3 : ℚ) ≠ 0))
          (pow_ne_zero 57 (by norm_num : (3 : ℚ) ≠ 0)), h3]
    push_cast
    ring
  have hterm2 : ∀ r ∈ Finset.range 58,
      (2 / 3 : ℚ) ^ r =
        (((2 : ℤ) ^ r * 3 ^ (57 - r) : ℤ) : ℚ) / (3 : ℚ) ^ 57 := by
    intro r hr
    have hr58 : r < 58 := Finset.mem_range.mp hr
    have h3 : (3 : ℚ) ^ 57 = (3 : ℚ) ^ (57 - r) * (3 : ℚ) ^ r := by
      rw [← pow_add, show 57 - r + r = 57 by omega]
    rw [div_pow, div_eq_div_iff (pow_ne_zero r (by norm_num : (3 : ℚ) ≠ 0))
          (pow_ne_zero 57 (by norm_num : (3 : ℚ) ≠ 0)), h3]
    push_cast
    ring
  have hD : (3 : ℚ) ^ 57 ≠ 0 := pow_ne_zero 57 (by norm_num)
  simp only [delta, smax, msum, delta58Num]
  rw [Finset.sum_congr rfl hterm1, Finset.sum_congr rfl hterm2,
    ← Finset.sum_div, ← Finset.sum_div]
  push_cast
  field_simp
  ring

/-- Exact certificate: `Delta(58) = 3.373071012668... < B_29 =
26172225776248/7625597484987 = 3.432154113533...` (n-23554e7c81),
by the integer inequality `P * 7625597484987 < 26172225776248 * 3^57`. -/
theorem delta58_lt_cert :
    delta 58 < (26172225776248 : ℚ) / 7625597484987 := by
  have hint : delta58Num * 7625597484987 < 26172225776248 * (3 : ℤ) ^ 57 := by
    simp only [delta58Num, ← listSum_range_eq]
    decide
  rw [delta58_eq, div_lt_iff₀ (by positivity : (0 : ℚ) < (3 : ℚ) ^ 57),
    div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℚ) < 7625597484987)]
  exact_mod_cast hint

/-- Width bound at `s = 58`: `S(58) - m(58) = 39.373071012668... < 48`, so a
`t`-span of `4` or more (F-difference at least `48` in `sum b_r`) is
impossible for a triple at `s = 58` (n-23554e7c81). -/
theorem width58 : smax 58 - msum 58 < 48 := by
  have hint : delta58Num < 12 * (3 : ℤ) ^ 57 := by
    simp only [delta58Num, ← listSum_range_eq]
    decide
  have hlt : (delta58Num : ℚ) / (3 : ℚ) ^ 57 < 12 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℚ) < (3 : ℚ) ^ 57)]
    exact_mod_cast hint
  have hd : smax 58 - msum 58 = delta 58 + 36 := by
    simp only [delta]
    ring
  rw [hd, delta58_eq]
  linarith [hlt]

/-- Conditional exclusion at `s = 58` (n-23554e7c81): a triple of admissible
words with `t`-span `τ ≥ 3` and extreme difference `12τ` cannot exist,
given the `k = 29` prefix certificate `hcert` — the exact DP bound
`B_29 = 26172225776248/7625597484987 ≤ prefixExcess 29 a + prefixDeficit 29 b`
over pattern classes with middle attainment (taken as a statement, per the
part goal) — and the span-3 pattern attainment `hpat` at scale `29`.
Span `τ = 3` contradicts `B_29 > Delta(58)` via the prefix bounds; span
`τ ≥ 4` contradicts `width58` via nonnegativity of excess and deficit. -/
theorem no_triple_58 (e0 e1 e2 : ℕ → ℕ)
    (h0 : ∀ r, r ≤ e0 r) (h0u : ∀ r, e0 r ≤ flog2 r)
    (h2 : ∀ r, r ≤ e2 r) (h2u : ∀ r, e2 r ≤ flog2 r)
    {τ : ℕ} (hτ : 3 ≤ τ)
    (hdiff : wordSum 58 e2 - wordSum 58 e0 = 12 * τ)
    (hpat : τ = 3 → patternAttained 29 e0 e1 e2)
    (hcert : ∀ a b : ℕ → ℕ,
      (∀ r, r ≤ a r) → (∀ r, a r ≤ flog2 r) →
      (∀ r, r ≤ b r) → (∀ r, b r ≤ flog2 r) →
      patternAttained 29 a e1 b →
      (26172225776248 : ℚ) / 7625597484987 ≤
        prefixExcess 29 a + prefixDeficit 29 b) :
    False := by
  have hex := slack_identity_gen hdiff
  have hnn : (0 : ℚ) ≤ excess 58 e0 + deficit 58 e2 :=
    add_nonneg (excess_nonneg_of_lower e0 h0) (deficit_nonneg_of_upper e2 h2u)
  by_cases hτ3 : τ = 3
  · have hτ3q : (τ : ℚ) = 3 := by rw [hτ3]; norm_num
    have h1 := prefix_excess_le (s := 58) (k := 29) (by norm_num) e0 h0
    have h2' := prefix_deficit_le (s := 58) (k := 29) (by norm_num) e2 h2u
    have h3 := hcert e0 e2 h0 h0u h2 h2u (hpat hτ3)
    have h4 := delta58_lt_cert
    simp only [delta] at h4
    linarith [hex, h1, h2', h3, h4, hτ3q]
  · have hτ4 : (4 : ℚ) ≤ τ := by
      exact_mod_cast (by omega : 4 ≤ τ)
    have hw := width58
    linarith [hex, hnn, hw, hτ4]

end CollatzConjecture.NoTriple58
