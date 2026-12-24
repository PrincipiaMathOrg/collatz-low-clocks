import Mathlib

namespace CollatzConjecture.B31CertificateEmber10

open Finset

/-- `fl r = floor (log₂ 3 ^ r)` for `r < 31`, as an explicit table
(characterized by `fl_spec`: `2 ^ fl r ≤ 3 ^ r < 2 ^ (fl r + 1)`). -/
def fl : Fin 31 → ℕ :=
  ![0, 1, 3, 4, 6, 7, 9, 11, 12, 14, 15, 17, 19, 20, 22, 23, 25, 26, 28, 30,
    31, 33, 34, 36, 38, 39, 41, 42, 44, 45, 47]

/-- Lower pattern word at `k = 31` from n-85847a30c5: `d = 0,0,0,1,1,2,2,2,2,2,2,2,3,4,5,5,5,7,7,7,7`
then `d = 9` for `r ≥ 21`, exponents `e r = r + d r`. -/
def w0 : Fin 31 → ℕ :=
  ![0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 20, 21, 24, 25, 26,
    27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

/-- Middle pattern word at `k = 31` from n-85847a30c5: `d = 0,0,0,0,0,1,1,1,1,1,3,4,4,6,7,7,8,8,9,9,9`
then `d = 10` for `r ≥ 21`, exponents `e r = r + d r`. -/
def w1 : Fin 31 → ℕ :=
  ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 15, 16, 19, 21, 22, 24, 25, 27, 28,
    29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]

/-- Upper pattern word at `k = 31` from n-85847a30c5: `e r = floor (log₂ 3 ^ r)`
except `e r = floor (log₂ 3 ^ r) - 1` at `r = 4, 5, 6`. -/
def w2 : Fin 31 → ℕ :=
  fun r => fl r - (if r.val = 4 ∨ r.val = 5 ∨ r.val = 6 then 1 else 0)

/-- `w0` as a function on `ℕ` by pattern matching (for `norm_num` evaluation). -/
def w0N : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 7 | 6 => 8 | 7 => 9
  | 8 => 10 | 9 => 11 | 10 => 12 | 11 => 13 | 12 => 15 | 13 => 17 | 14 => 19
  | 15 => 20 | 16 => 21 | 17 => 24 | 18 => 25 | 19 => 26 | 20 => 27
  | 21 => 30 | 22 => 31 | 23 => 32 | 24 => 33 | 25 => 34 | 26 => 35
  | 27 => 36 | 28 => 37 | 29 => 38 | 30 => 39 | _ => 0

/-- `w1` as a function on `ℕ` by pattern matching (for `norm_num` evaluation). -/
def w1N : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 7 | 7 => 8
  | 8 => 9 | 9 => 10 | 10 => 13 | 11 => 15 | 12 => 16 | 13 => 19 | 14 => 21
  | 15 => 22 | 16 => 24 | 17 => 25 | 18 => 27 | 19 => 28 | 20 => 29
  | 21 => 31 | 22 => 32 | 23 => 33 | 24 => 34 | 25 => 35 | 26 => 36
  | 27 => 37 | 28 => 38 | 29 => 39 | 30 => 40 | _ => 0

/-- `fl` as a function on `ℕ` by pattern matching (for `norm_num` evaluation). -/
def flN : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 6 | 5 => 7 | 6 => 9 | 7 => 11
  | 8 => 12 | 9 => 14 | 10 => 15 | 11 => 17 | 12 => 19 | 13 => 20 | 14 => 22
  | 15 => 23 | 16 => 25 | 17 => 26 | 18 => 28 | 19 => 30 | 20 => 31
  | 21 => 33 | 22 => 34 | 23 => 36 | 24 => 38 | 25 => 39 | 26 => 41
  | 27 => 42 | 28 => 44 | 29 => 45 | 30 => 47 | _ => 0

/-- `w2` as a function on `ℕ` (for `norm_num` evaluation). -/
def w2N : ℕ → ℕ := fun i => flN i - (if i = 4 ∨ i = 5 ∨ i = 6 then 1 else 0)

theorem w0_eq : ∀ r : Fin 31, w0 r = w0N r.val := by decide

theorem w1_eq : ∀ r : Fin 31, w1 r = w1N r.val := by decide

theorem fl_eq : ∀ r : Fin 31, fl r = flN r.val := by decide

theorem w2_eq : ∀ r : Fin 31, w2 r = w2N r.val := by decide

/-- `S(e) = (∑_{r<31} 3^{30-r} 2^{e r}) % 2^31`. -/
def Sval (e : Fin 31 → ℕ) : ℕ :=
  (∑ r : Fin 31, 3 ^ (30 - r.val) * 2 ^ (e r)) % 2 ^ 31

/-- `step = 4 * 3^31 % 2^31`. -/
def step31 : ℕ := (4 * 3 ^ 31) % 2 ^ 31

/-- Prefix excess `∑_{r<31} (2^{e r} - 2^r) / 3^r` in `ℚ`. -/
def excess (e : Fin 31 → ℕ) : ℚ :=
  ∑ r : Fin 31, ((2 : ℚ) ^ (e r) - (2 : ℚ) ^ r.val) / (3 : ℚ) ^ r.val

/-- Prefix deficit `∑_{r<31} (2^{floor (log₂ 3^r)} - 2^{e r}) / 3^r` in `ℚ`. -/
def deficit (e : Fin 31 → ℕ) : ℚ :=
  ∑ r : Fin 31, ((2 : ℚ) ^ (fl r) - (2 : ℚ) ^ (e r)) / (3 : ℚ) ^ r.val

/-- The exact value `B₃₁ = 738486541040296 / 205891132094649` from n-85847a30c5. -/
def B31Bound : ℚ := 738486541040296 / 205891132094649

/-- Admissibility of a length-31 exponent word: `e 0 = 0`, `r ≤ e r`,
`2^{e r} < 3^r` for `r ≥ 1`, and `e (r+1) ≥ e r + 1`. -/
abbrev Admissible31 (e : Fin 31 → ℕ) : Prop :=
  e 0 = 0 ∧
  (∀ r : Fin 31, r.val ≤ e r) ∧
  (∀ r : Fin 31, r.val ≠ 0 → 2 ^ (e r) < 3 ^ r.val) ∧
  (∀ r : Fin 30, e ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ + 1 ≤
    e ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)

/-- The pattern relations `S(w1) = S(w0) + 2*step`, `S(w2) = S(w0) + 3*step` mod `2^31`. -/
abbrev Pattern31 (a b c : Fin 31 → ℕ) : Prop :=
  Sval b = (Sval a + 2 * step31) % 2 ^ 31 ∧
  Sval c = (Sval a + 3 * step31) % 2 ^ 31

theorem fl_spec : ∀ r : Fin 31, 2 ^ (fl r) ≤ 3 ^ r.val ∧ 3 ^ r.val < 2 ^ (fl r + 1) := by
  decide

theorem step31_eq : step31 = 763209900 := by
  decide

theorem S_w0 : Sval w0 = 79633907 := by
  decide

theorem S_w1 : Sval w1 = 1606053707 := by
  decide

theorem S_w2 : Sval w2 = 221779959 := by
  decide

theorem pattern_words : Pattern31 w0 w1 w2 := by
  refine ⟨?_, ?_⟩
  · rw [S_w1, S_w0, step31_eq]; decide
  · rw [S_w2, S_w0, step31_eq]; decide

theorem S1_mod256 : Sval w1 % 256 = 75 := by
  decide

theorem admissible_w0 : Admissible31 w0 := by
  unfold Admissible31; decide

theorem admissible_w1 : Admissible31 w1 := by
  unfold Admissible31; decide

theorem admissible_w2 : Admissible31 w2 := by
  unfold Admissible31; decide

theorem words_admissible : Admissible31 w0 ∧ Admissible31 w1 ∧ Admissible31 w2 :=
  ⟨admissible_w0, admissible_w1, admissible_w2⟩

theorem excess_eq (e : Fin 31 → ℕ) : excess e =
    ∑ i ∈ Finset.range 31,
      ((2 : ℚ) ^ (if h : i < 31 then e ⟨i, h⟩ else 0) - (2 : ℚ) ^ i) / (3 : ℚ) ^ i := by
  unfold excess
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ((2 : ℚ) ^ (if h : i < 31 then e ⟨i, h⟩ else 0) - (2 : ℚ) ^ i) /
      (3 : ℚ) ^ i) 31]
  apply Finset.sum_congr rfl
  intro r _
  rw [dif_pos r.isLt]

theorem deficit_eq (e : Fin 31 → ℕ) : deficit e =
    ∑ i ∈ Finset.range 31,
      ((2 : ℚ) ^ (flN i) -
        (2 : ℚ) ^ (if h : i < 31 then e ⟨i, h⟩ else 0)) / (3 : ℚ) ^ i := by
  unfold deficit
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => ((2 : ℚ) ^ (flN i) -
      (2 : ℚ) ^ (if h : i < 31 then e ⟨i, h⟩ else 0)) / (3 : ℚ) ^ i) 31]
  apply Finset.sum_congr rfl
  intro r _
  rw [fl_eq r, dif_pos r.isLt]

set_option maxHeartbeats 1600000 in
theorem deficit_w2 : deficit w2 = 736 / 729 := by
  rw [deficit_eq]
  norm_num [Finset.sum_range_succ, w2_eq, w2N, flN]

set_option maxHeartbeats 1600000 in
theorem excess_add_deficit :
    excess w0 + deficit w2 = 738486541040296 / 205891132094649 := by
  rw [excess_eq, deficit_eq]
  norm_num [Finset.sum_range_succ, w0_eq, w2_eq, w0N, w2N, flN]

/-- Box of length-8 prefixes: `r ≤ e r ≤ floor (log₂ 3^r)`. -/
def box8 (r : Fin 8) : Finset ℕ :=
  Finset.Icc r.val (fl ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩)

/-- Strict increase of a length-8 prefix. -/
abbrev step8 (g : Fin 8 → ℕ) : Prop :=
  ∀ r : Fin 7, g ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ + 1 ≤
    g ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

/-- `S` mod `256` of a length-8 prefix (terms with `r ≥ 8` vanish mod `256`). -/
def S256f (g : Fin 8 → ℕ) : ℕ :=
  (∑ r : Fin 8, 3 ^ (30 - r.val) * 2 ^ (g r)) % 256

/-- Attained `S` classes mod `256` over admissible length-8 prefixes. -/
def attained256F : Finset ℕ :=
  ((Fintype.piFinset box8).filter step8).image S256f

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
theorem attained256F_eq :
    attained256F =
      {19, 27, 43, 51, 59, 75, 91, 107, 119, 139, 171, 179, 183, 203, 215, 219,
        235, 243, 247} := by
  have h1 : ∀ x ∈ attained256F,
      x ∈ ({19, 27, 43, 51, 59, 75, 91, 107, 119, 139, 171, 179, 183, 203, 215,
        219, 235, 243, 247} : Finset ℕ) := by decide
  have h2 : ∀ x ∈ ({19, 27, 43, 51, 59, 75, 91, 107, 119, 139, 171, 179, 183, 203,
        215, 219, 235, 243, 247} : Finset ℕ), x ∈ attained256F := by decide
  exact Finset.Subset.antisymm h1 h2

/-- Summand of `Sval` as a function on `ℕ` (zero outside `range 31`). -/
def termE (e : Fin 31 → ℕ) (i : ℕ) : ℕ :=
  3 ^ (30 - i) * 2 ^ (if h : i < 31 then e ⟨i, h⟩ else 0)

theorem termE_apply (e : Fin 31 → ℕ) (r : Fin 31) :
    termE e r.val = 3 ^ (30 - r.val) * 2 ^ (e r) := by
  obtain ⟨i, hi⟩ := r
  simp [termE, dif_pos hi]

/-- Bridge: `S(e) % 256` depends only on the first 8 exponents, since terms
`r ≥ 8` carry a factor `2^{e r}` with `e r ≥ 8`. -/
theorem Sval_mod256 (e : Fin 31 → ℕ) (hge : ∀ r : Fin 31, 8 ≤ r.val → 8 ≤ e r) :
    Sval e % 256 =
      (∑ r : Fin 8, 3 ^ (30 - r.val) *
        2 ^ (e ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩)) % 256 := by
  have hmod : Sval e % 256 = (∑ r : Fin 31, 3 ^ (30 - r.val) * 2 ^ (e r)) % 256 := by
    unfold Sval
    exact Nat.mod_mod_of_dvd _ (by norm_num)
  rw [hmod]
  have h1 : (∑ r : Fin 31, 3 ^ (30 - r.val) * 2 ^ (e r)) =
      ∑ i ∈ Finset.range 31, termE e i := by
    rw [← Fin.sum_univ_eq_sum_range (termE e) 31]
    exact Finset.sum_congr rfl fun r _ => (termE_apply e r).symm
  have hdvd : (256 : ℕ) ∣ ∑ i ∈ Finset.range 23, termE e (8 + i) := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have hlt : 8 + i < 31 := by omega
    have h8 : 8 ≤ e ⟨8 + i, hlt⟩ :=
      hge ⟨8 + i, hlt⟩ (by show (8 : ℕ) ≤ 8 + i; omega)
    unfold termE
    rw [dif_pos hlt]
    have h256 : (256 : ℕ) = 2 ^ 8 := by norm_num
    rw [h256]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 h8) _
  have hfin : (∑ i ∈ Finset.range 8, termE e i) =
      ∑ r : Fin 8, 3 ^ (30 - r.val) *
        2 ^ (e ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩) := by
    rw [← Fin.sum_univ_eq_sum_range (termE e) 8]
    apply Finset.sum_congr rfl
    intro r _
    unfold termE
    rw [dif_pos (Nat.lt_trans r.isLt (by norm_num : 8 < 31))]
  have hsplit : (∑ i ∈ Finset.range 31, termE e i) =
      (∑ i ∈ Finset.range 8, termE e i) +
        ∑ i ∈ Finset.range 23, termE e (8 + i) :=
    Finset.sum_range_add (termE e) 8 23
  rw [h1, hsplit, hfin]
  obtain ⟨k, hk⟩ := hdvd
  rw [hk]
  omega

/-- Every admissible word has `S % 256` in the attained set. -/
theorem mod256_mem {e : Fin 31 → ℕ} (hadm : Admissible31 e) :
    Sval e % 256 ∈ attained256F := by
  obtain ⟨he0, hge31, hstrict, hstep⟩ := hadm
  set g : Fin 8 → ℕ :=
    fun r => e ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ with hg
  have hgmem : g ∈ (Fintype.piFinset box8).filter step8 := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
    · intro r
      have hlb : r.val ≤ g r :=
        hge31 ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩
      have hub : g r ≤ fl ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ := by
        by_cases hr : r.val = 0
        · have h1 : g r = 0 := by
            show e ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ = 0
            have hfin : (⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ : Fin 31) = 0 :=
              Fin.ext hr
            rw [hfin]
            exact he0
          have h2 : fl ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ = 0 := by
            have hfin : (⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ : Fin 31) = 0 :=
              Fin.ext hr
            rw [hfin]
            decide
          rw [h1, h2]
        · have hlt := hstrict ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ hr
          have hspec := fl_spec ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩
          by_contra hgt
          push_neg at hgt
          have hle : (2 : ℕ) ^ (fl ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ + 1) ≤
              2 ^ (g r) :=
            Nat.pow_le_pow_right (by norm_num) hgt
          have hgr : g r = e ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩ := rfl
          rw [hgr] at hle
          omega
      exact Finset.mem_Icc.mpr ⟨hlb, hub⟩
    · intro r
      exact hstep ⟨r.val, Nat.lt_trans r.isLt (by norm_num)⟩
  have hbridge := Sval_mod256 e (fun r hr => le_trans hr (hge31 r))
  rw [hbridge]
  exact Finset.mem_image.mpr ⟨g, hgmem, rfl⟩

/-- The middle obstruction: no admissible word has `S % 256 = 11`. -/
theorem mod256_ne_eleven_of_admissible {e : Fin 31 → ℕ} (hadm : Admissible31 e) :
    Sval e % 256 ≠ 11 := by
  intro heq
  have h := mod256_mem hadm
  rw [attained256F_eq, heq] at h
  exact absurd h (by decide)

/-- Unconditional attainment: the three words are admissible pattern words
attaining `B31Bound`. -/
theorem B31_attained :
    Admissible31 w0 ∧ Admissible31 w1 ∧ Admissible31 w2 ∧
    Pattern31 w0 w1 w2 ∧ excess w0 + deficit w2 = B31Bound :=
  ⟨words_admissible.1, words_admissible.2.1, words_admissible.2.2, pattern_words,
    excess_add_deficit⟩

/-- Conditional exactness: assuming the DP candidate certificate `hDP`
(every admissible pattern triple with total `≤ B31Bound` is the displayed
triple or has middle class `11` mod `256`), every admissible pattern triple
has total `≥ B31Bound`. The mod-256 obstruction rules out the second case. -/
theorem B31_exact
    (hDP : ∀ (a b c : Fin 31 → ℕ), Admissible31 a → Admissible31 b → Admissible31 c →
      Pattern31 a b c → excess a + deficit c ≤ B31Bound →
      (a = w0 ∧ b = w1 ∧ c = w2) ∨ Sval b % 256 = 11) :
    ∀ (a b c : Fin 31 → ℕ), Admissible31 a → Admissible31 b → Admissible31 c →
      Pattern31 a b c → B31Bound ≤ excess a + deficit c := by
  intro a b c ha hb hc hpat
  by_contra hlt
  push_neg at hlt
  rcases hDP a b c ha hb hc hpat (le_of_lt hlt) with ⟨rfl, rfl, rfl⟩ | h11
  · rw [excess_add_deficit] at hlt
    norm_num [B31Bound] at hlt
  · exact mod256_ne_eleven_of_admissible hb h11

end CollatzConjecture.B31CertificateEmber10
