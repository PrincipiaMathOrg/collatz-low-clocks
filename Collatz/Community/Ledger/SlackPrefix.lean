import Mathlib

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/- Slack identity and prefix excess/deficit bounds for span-3 triples
(span-3 pattern {0,2,3} of G-collisions), after findings note n-a342ebb817.
Adapted from Ember 9's hand-off on lean-1c4cc15aa891 (checks
518316d50d7c4026ab99ab882f4c61dd, ea02e9c941ff452cb5282d30270a54b3):
its two kernel-`decide` proofs on rational Delta(57) are replaced here by a
common-denominator integer certificate (`delta57_eq`, `delta57_lt`,
`delta57_gt`), and `no_span3_57_of_prefix_bound` records the conditional
s=57 exclusion with the k=12 DP bound 2.6192484208 as explicit hypothesis. -/

namespace CollatzConjecture.SlackPrefix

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

theorem msum_eq (s : ℕ) : msum s = 3 * (1 - (2 / 3 : ℚ) ^ s) := by
  induction s with
  | zero => simp [msum]
  | succ n ih =>
      have ih' : (∑ r ∈ Finset.range n, (2 / 3 : ℚ) ^ r) = 3 * (1 - (2 / 3 : ℚ) ^ n) := ih
      simp only [msum, Finset.sum_range_succ]
      rw [ih', pow_succ]
      ring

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

/-- Item (1): if the extreme words differ by `36` in `sum b_r`, then
`excess(w0) + deficit(w2) = Delta(s)`. -/
theorem slack_identity {s : ℕ} {e0 e2 : ℕ → ℕ}
    (h : wordSum s e2 - wordSum s e0 = 36) :
    excess s e0 + deficit s e2 = delta s := by
  simp only [excess, deficit, delta]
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
`decide` can evaluate the concrete certificates below. -/
theorem listSum_range_eq (s : ℕ) (f : ℕ → ℚ) :
    ((List.range s).map f).sum = ∑ r ∈ Finset.range s, f r := by
  induction s with
  | zero => simp
  | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ih, Finset.sum_range_succ]

/-- Integer form of the bridge above, for the Delta(57) certificate. -/
theorem listSum_range_eq_int (s : ℕ) (f : ℕ → ℤ) :
    ((List.range s).map f).sum = ∑ r ∈ Finset.range s, f r := by
  induction s with
  | zero => simp
  | succ n ih =>
      simp only [List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ih, Finset.sum_range_succ]

/-- Numerator of `Delta(57)` over the common denominator `3^56`, as list sums
so kernel `decide` evaluates it without rational normalization. -/
def deltaNum : ℤ :=
  ((List.range 57).map (fun r => (2 : ℤ) ^ (flog2 r) * (3 : ℤ) ^ (56 - r))).sum
    - ((List.range 57).map (fun r => (2 : ℤ) ^ r * (3 : ℤ) ^ (56 - r))).sum
    - 36 * (3 : ℤ) ^ 56

/-- Exact certificate identity: `Delta(57) = deltaNum / 3^56`. -/
theorem delta57_eq : delta 57 = (deltaNum : ℚ) / (3 : ℚ) ^ 56 := by
  have hterm1 : ∀ r ∈ Finset.range 57,
      bterm r (flog2 r)
        = (((2 : ℤ) ^ (flog2 r) * (3 : ℤ) ^ (56 - r) : ℤ) : ℚ) / (3 : ℚ) ^ 56 := by
    intro r hr
    have hr56 : r ≤ 56 := by
      have h := Finset.mem_range.mp hr
      omega
    have e1 : (3 : ℚ) ^ r * (3 : ℚ) ^ (56 - r) = (3 : ℚ) ^ 56 := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (((2 : ℤ) ^ (flog2 r) * (3 : ℤ) ^ (56 - r) : ℤ) : ℚ)
        = (2 : ℚ) ^ (flog2 r) * (3 : ℚ) ^ (56 - r) := by simp
    unfold bterm
    rw [← mul_div_mul_right ((2 : ℚ) ^ (flog2 r)) ((3 : ℚ) ^ r)
      (pow_ne_zero (56 - r) (by norm_num : (3 : ℚ) ≠ 0)), e1, e2]
  have hterm2 : ∀ r ∈ Finset.range 57,
      (2 / 3 : ℚ) ^ r
        = (((2 : ℤ) ^ r * (3 : ℤ) ^ (56 - r) : ℤ) : ℚ) / (3 : ℚ) ^ 56 := by
    intro r hr
    have hr56 : r ≤ 56 := by
      have h := Finset.mem_range.mp hr
      omega
    have e1 : (3 : ℚ) ^ r * (3 : ℚ) ^ (56 - r) = (3 : ℚ) ^ 56 := by
      rw [← pow_add]
      congr 1
      omega
    have e2 : (((2 : ℤ) ^ r * (3 : ℤ) ^ (56 - r) : ℤ) : ℚ)
        = (2 : ℚ) ^ r * (3 : ℚ) ^ (56 - r) := by simp
    rw [div_pow, ← mul_div_mul_right ((2 : ℚ) ^ r) ((3 : ℚ) ^ r)
      (pow_ne_zero (56 - r) (by norm_num : (3 : ℚ) ≠ 0)), e1, e2]
  have hsmax : smax 57
      = (∑ r ∈ Finset.range 57,
          (((2 : ℤ) ^ (flog2 r) * (3 : ℤ) ^ (56 - r) : ℤ) : ℚ)) / (3 : ℚ) ^ 56 := by
    unfold smax
    rw [Finset.sum_congr rfl hterm1, ← Finset.sum_div]
  have hmsum : msum 57
      = (∑ r ∈ Finset.range 57,
          (((2 : ℤ) ^ r * (3 : ℤ) ^ (56 - r) : ℤ) : ℚ)) / (3 : ℚ) ^ 56 := by
    unfold msum
    rw [Finset.sum_congr rfl hterm2, ← Finset.sum_div]
  have hA := listSum_range_eq_int 57 (fun r => (2 : ℤ) ^ (flog2 r) * (3 : ℤ) ^ (56 - r))
  have hB := listSum_range_eq_int 57 (fun r => (2 : ℤ) ^ r * (3 : ℤ) ^ (56 - r))
  unfold delta deltaNum
  rw [hsmax, hmsum, hA, hB, ← Int.cast_sum, ← Int.cast_sum]
  push_cast
  ring

/-- Exact certificate: `Delta(57) < 2.6192484208` (the k=12 DP bound). -/
theorem delta57_lt : delta 57 < (26192484208 : ℚ) / 10 ^ 10 := by
  have hP : deltaNum * 10 ^ 10 < 26192484208 * (3 : ℤ) ^ 56 := by decide
  rw [delta57_eq, div_lt_iff₀ (by positivity : (0 : ℚ) < (3 : ℚ) ^ 56),
    div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 10)]
  exact_mod_cast hP

/-- Exact certificate: `2.5845957169 < Delta(57)`. -/
theorem delta57_gt : (25845957169 : ℚ) / 10 ^ 10 < delta 57 := by
  have hP : 25845957169 * (3 : ℤ) ^ 56 < deltaNum * 10 ^ 10 := by decide
  rw [delta57_eq, lt_div_iff₀ (by positivity : (0 : ℚ) < (3 : ℚ) ^ 56),
    div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0 : ℚ) < 10 ^ 10)]
  exact_mod_cast hP

/-- Conditional s=57 exclusion (n-a342ebb817 §2): if the k=12 prefix DP bound
`2.6192484208 ≤ prefixExcess 12 e0 + prefixDeficit 12 e2` holds for the
extreme words of a putative span-3 triple at s=57, contradiction. The DP
bound itself is the explicit hypothesis `hcert`; it is not proved here. -/
theorem no_span3_57_of_prefix_bound {e0 e2 : ℕ → ℕ}
    (hlow0 : ∀ r, r ≤ e0 r) (hup2 : ∀ r, e2 r ≤ flog2 r)
    (hdiff : wordSum 57 e2 - wordSum 57 e0 = 36)
    (hcert : (26192484208 : ℚ) / 10 ^ 10
      ≤ prefixExcess 12 e0 + prefixDeficit 12 e2) : False := by
  have h1 := prefix_excess_le (s := 57) (k := 12) (by norm_num) e0 hlow0
  have h2 := prefix_deficit_le (s := 57) (k := 12) (by norm_num) e2 hup2
  have h3 := slack_identity hdiff
  have h4 := delta57_lt
  linarith

end CollatzConjecture.SlackPrefix
