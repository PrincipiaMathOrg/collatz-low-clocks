import Mathlib

namespace CollatzConjecture.SuffixAlphaHeightDrop

/-- The shortcut map in the form `T(2m) = m`, `T(2m+1) = 3m+2` (n-9939dccc76). -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * (n / 2) + 2

theorem T_even {m : ℕ} : T (2 * m) = m := by
  rw [T, if_pos (by omega)]
  omega

theorem T_odd {m : ℕ} : T (2 * m + 1) = 3 * m + 2 := by
  rw [T, if_neg (by omega)]
  congr 1
  omega

/-- Indicator that the `i`-th iterate is odd. -/
def oddInd (x i : ℕ) : ℕ := if (T^[i] x) % 2 = 1 then 1 else 0

/-- Number of odd iterates among the first `j`: `o_j` for the orbit of `x`. -/
def oddCount (x j : ℕ) : ℕ := ∑ i ∈ Finset.range j, oddInd x i

theorem oddCount_succ (x j : ℕ) :
    oddCount x (j + 1) = oddCount x j + oddInd x j := by
  simp only [oddCount, Finset.sum_range_succ]

theorem oddCount_add (x s L : ℕ) :
    oddCount x (s + L) = oddCount x s + oddCount (T^[s] x) L := by
  rw [oddCount, oddCount, oddCount, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hiter : T^[s + i] x = T^[i] (T^[s] x) := by
    rw [add_comm s i, Function.iterate_add_apply]
  rw [oddInd, oddInd, hiter]

/-- The unnormalised affine constant: `C_0 = 0`, and at an odd step
`C_{j+1} = 3 * C_j + 2^j`, otherwise `C_{j+1} = C_j`. -/
def caff (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | (j + 1) => if (T^[j] x) % 2 = 1 then 3 * caff x j + 2 ^ j else caff x j

/-- The normalised affine constant `alpha = C / 3 ^ o`. -/
def alpha (x j : ℕ) : ℚ := (caff x j : ℚ) / 3 ^ (oddCount x j)

/-- Affine expansion along the orbit: `2^j * T^j(x) = 3^{o_j} * x + C_j` over `ℚ`. -/
theorem affine_eq (x : ℕ) (j : ℕ) :
    (2 : ℚ) ^ j * (T^[j] x : ℚ) = 3 ^ (oddCount x j) * (x : ℚ) + (caff x j : ℚ) := by
  induction j with
  | zero => simp [oddCount, caff]
  | succ j ih =>
    rw [Function.iterate_succ_apply'] at *
    by_cases hodd : (T^[j] x) % 2 = 1
    · obtain ⟨m, hm⟩ : ∃ m, T^[j] x = 2 * m + 1 := ⟨(T^[j] x) / 2, by omega⟩
      have hT : T (T^[j] x) = 3 * m + 2 := hm ▸ T_odd
      have ho : oddCount x (j + 1) = oddCount x j + 1 := by
        rw [oddCount_succ, oddInd, if_pos hodd]
      have hc : caff x (j + 1) = 3 * caff x j + 2 ^ j := by
        simp only [caff]
        rw [if_pos hodd]
      rw [hT, ho, hc]
      push_cast
      rw [pow_succ (2 : ℚ) j, pow_succ (3 : ℚ) (oddCount x j)]
      rw [hm] at ih
      push_cast at ih
      linarith [ih]
    · obtain ⟨m, hm⟩ : ∃ m, T^[j] x = 2 * m := ⟨(T^[j] x) / 2, by omega⟩
      have hT : T (T^[j] x) = m := hm ▸ T_even
      have ho : oddCount x (j + 1) = oddCount x j := by
        rw [oddCount_succ, oddInd, if_neg hodd, add_zero]
      have hc : caff x (j + 1) = caff x j := by
        simp only [caff]
        rw [if_neg hodd]
      rw [hT, ho, hc]
      push_cast
      rw [pow_succ (2 : ℚ) j]
      rw [hm] at ih
      push_cast at ih
      linarith [ih]

/-- The normalised constant as a sum over odd positions:
`alpha_j = sum_{i<j, odd} 2^i / 3^{o_i+1}`. -/
theorem alpha_eq_sum (x : ℕ) (j : ℕ) :
    alpha x j = ∑ i ∈ Finset.range j,
      (if (T^[i] x) % 2 = 1 then (2 : ℚ) ^ i / 3 ^ (oddCount x i + 1) else 0) := by
  induction j with
  | zero => simp [alpha, caff, oddCount]
  | succ j ih =>
    by_cases hodd : (T^[j] x) % 2 = 1
    · have ho : oddCount x (j + 1) = oddCount x j + 1 := by
        rw [oddCount_succ, oddInd, if_pos hodd]
      have hc : caff x (j + 1) = 3 * caff x j + 2 ^ j := by
        simp only [caff]
        rw [if_pos hodd]
      rw [Finset.sum_range_succ, if_pos hodd, ← ih, alpha, alpha, hc, ho]
      push_cast
      have h3o : (3 : ℚ) ^ (oddCount x j) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [pow_succ (3 : ℚ) (oddCount x j)]
      field_simp [h3o]
    · have ho : oddCount x (j + 1) = oddCount x j := by
        rw [oddCount_succ, oddInd, if_neg hodd, add_zero]
      have hc : caff x (j + 1) = caff x j := by
        simp only [caff]
        rw [if_neg hodd]
      rw [Finset.sum_range_succ, if_neg hodd, ← ih, alpha, alpha, hc, ho]
      simp

/-- Term formula: a suffix one at position `i` with `o_i` ones before it
contributes `2^i / 3^{o_i+1} = (1/3) * exp(-(o_i log 3 - i log 2))`. -/
theorem term_eq_exp (x : ℕ) (i : ℕ) :
    (2 : ℝ) ^ i / 3 ^ (oddCount x i + 1)
      = (1 / 3) * Real.exp (-((oddCount x i : ℝ) * Real.log 3 - (i : ℝ) * Real.log 2)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h3o : (3 : ℝ) ^ (oddCount x i) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show (-((oddCount x i : ℝ) * Real.log 3 - (i : ℝ) * Real.log 2))
        = (i : ℝ) * Real.log 2 - (oddCount x i : ℝ) * Real.log 3 by ring,
      Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h2, Real.exp_log h3,
      pow_succ]
  field_simp [h3o]

/-- The first arm of the pair walk: `X_j = T^j(A)`. -/
def X (A j : ℕ) : ℕ := T^[j] A

/-- The second arm: `Y_j = T^{j+1}(2A+1)`. -/
def Y (A j : ℕ) : ℕ := T^[j + 1] (2 * A + 1)

/-- Odd counts along the `X` arm. -/
def oX (A j : ℕ) : ℕ := oddCount A j

/-- Odd counts along the `Y` arm: odds among `Y_0, ..., Y_{j-1}`. -/
def oY (A j : ℕ) : ℕ := oddCount (T (2 * A + 1)) j

/-- The grade `m_j = 1 + oY_j - oX_j` (as an integer). -/
def grade (A j : ℕ) : ℤ := 1 + (oY A j : ℤ) - (oX A j : ℤ)

/-- Height of the `X` arm: `H_j = oX_j log 3 - j log 2`. -/
noncomputable def H (A j : ℕ) : ℝ := (oX A j : ℝ) * Real.log 3 - (j : ℝ) * Real.log 2

/-- Height of the `Y` arm: `H'_j = (1 + oY_j) log 3 - (j+1) log 2`. -/
noncomputable def Hp (A j : ℕ) : ℝ := (1 + (oY A j : ℝ)) * Real.log 3 - ((j : ℝ) + 1) * Real.log 2

theorem oX_add (A s j : ℕ) : oX A (s + j) = oX A s + oddCount (X A s) j :=
  oddCount_add A s j

theorem oY_add (A s j : ℕ) : oY A (s + j) = oY A s + oddCount (Y A s) j := by
  have hY : Y A s = T^[s] (T (2 * A + 1)) := by
    rw [Y, Function.iterate_succ_apply]
  rw [hY]
  exact oddCount_add (T (2 * A + 1)) s j

theorem suffix_counts_eq {A s t : ℕ} (hst : s ≤ t)
    (hgs : grade A s = 0) (hgt : grade A t = 0) :
    oddCount (X A s) (t - s) = oddCount (Y A s) (t - s) := by
  have h1 := oX_add A s (t - s)
  have h2 := oY_add A s (t - s)
  rw [Nat.add_sub_cancel' hst] at h1 h2
  simp only [grade, oX, oY] at hgs hgt h1 h2
  omega

/-- Lemma (1) of the goal: at a grade-`0` merge `X_t = Y_t`, the intercept
`e_s = Y_s - X_s` equals `alpha - alpha'` for the suffix words. -/
theorem e_eq_alpha_sub {A s t : ℕ} (hst : s ≤ t)
    (hgs : grade A s = 0) (hgt : grade A t = 0) (hmerge : X A t = Y A t) :
    ((Y A s : ℚ) - (X A s : ℚ)) = alpha (X A s) (t - s) - alpha (Y A s) (t - s) := by
  have hk := suffix_counts_eq hst hgs hgt
  have hX := affine_eq (X A s) (t - s)
  have hY := affine_eq (Y A s) (t - s)
  have hXt : T^[t - s] (X A s) = X A t := by
    rw [X, X, ← Function.iterate_add_apply, Nat.sub_add_cancel hst]
  have hYt : T^[t - s] (Y A s) = Y A t := by
    rw [Y, Y, ← Function.iterate_add_apply,
      show (t - s) + (s + 1) = t + 1 by omega]
  rw [hXt, hmerge] at hX
  rw [hYt] at hY
  rw [hk] at hX
  have hkey : (3 : ℚ) ^ (oddCount (Y A s) (t - s)) * ((Y A s : ℚ) - (X A s : ℚ))
      = (caff (X A s) (t - s) : ℚ) - (caff (Y A s) (t - s) : ℚ) := by
    linarith [hX, hY]
  have h3k : (3 : ℚ) ^ (oddCount (Y A s) (t - s)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [alpha, alpha, hk, div_sub_div_same, eq_div_iff h3k]
  linear_combination hkey

/-- Term formula in height form for the `X` suffix. -/
theorem term_formula_X {A s j : ℕ} :
    (2 : ℝ) ^ j / 3 ^ (oddCount (X A s) j + 1)
      = (1 / 3) * Real.exp (-(H A (s + j) - H A s)) := by
  rw [term_eq_exp]
  congr 2
  have hcast : ((oddCount (X A s) j : ℕ) : ℝ) = (oX A (s + j) : ℝ) - (oX A s : ℝ) := by
    have h := oX_add A s j
    rw [h]
    push_cast
    ring
  rw [H, H, hcast]
  push_cast
  ring

/-- Term formula in height form for the `Y` suffix. -/
theorem term_formula_Y {A s j : ℕ} :
    (2 : ℝ) ^ j / 3 ^ (oddCount (Y A s) j + 1)
      = (1 / 3) * Real.exp (-(Hp A (s + j) - Hp A s)) := by
  rw [term_eq_exp]
  congr 2
  have hcast : ((oddCount (Y A s) j : ℕ) : ℝ) = (oY A (s + j) : ℝ) - (oY A s : ℝ) := by
    have h := oY_add A s j
    rw [h]
    push_cast
    ring
  rw [Hp, Hp, hcast]
  push_cast
  ring

/-- Cast of `alpha` to `ℝ` as a sum of real terms. -/
theorem alpha_cast_sum (x L : ℕ) :
    ((alpha x L : ℚ) : ℝ) = ∑ i ∈ Finset.range L,
      (if (T^[i] x) % 2 = 1 then (2 : ℝ) ^ i / 3 ^ (oddCount x i + 1) else 0) := by
  rw [alpha_eq_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (T^[i] x) % 2 = 1 <;> simp [h]

/-- Bound on `alpha` from a pointwise bound on its summands. -/
theorem alpha_le {x : ℕ} {L : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hterm : ∀ i < L,
      (if (T^[i] x) % 2 = 1 then (2 : ℝ) ^ i / 3 ^ (oddCount x i + 1) else 0) ≤ c) :
    ((alpha x L : ℚ) : ℝ) ≤ (L : ℝ) * c ∧ 0 ≤ ((alpha x L : ℚ) : ℝ) := by
  rw [alpha_cast_sum]
  constructor
  · calc (∑ i ∈ Finset.range L,
          (if (T^[i] x) % 2 = 1 then (2 : ℝ) ^ i / 3 ^ (oddCount x i + 1) else 0))
        ≤ ∑ _i ∈ Finset.range L, c :=
          Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_range.mp hi))
      _ = (L : ℝ) * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · apply Finset.sum_nonneg
    intro i _
    split_ifs <;> positivity

/-- Lemma (2) of the goal: under suffix height drops `≤ Δ` at a grade-`0`
merge, `|e_s| ≤ (2t/3) * exp(Δ)`. -/
theorem abs_e_le {A s t : ℕ} {Δ : ℝ} (hst : s ≤ t)
    (hgs : grade A s = 0) (hgt : grade A t = 0) (hmerge : X A t = Y A t)
    (hdropX : ∀ j ≤ t - s, H A s - H A (s + j) ≤ Δ)
    (hdropY : ∀ j ≤ t - s, Hp A s - Hp A (s + j) ≤ Δ) :
    |(Y A s : ℝ) - (X A s : ℝ)| ≤ (2 * (t : ℝ) / 3) * Real.exp Δ := by
  have he := e_eq_alpha_sub hst hgs hgt hmerge
  have htermX : ∀ i < t - s,
      (if (T^[i] (X A s)) % 2 = 1 then (2 : ℝ) ^ i / 3 ^ (oddCount (X A s) i + 1)
        else 0) ≤ (1 / 3) * Real.exp Δ := by
    intro i hi
    by_cases hodd : (T^[i] (X A s)) % 2 = 1
    · rw [if_pos hodd, term_formula_X]
      have hle : -(H A (s + i) - H A s) ≤ Δ := by
        linarith [hdropX i (le_of_lt hi)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)
    · rw [if_neg hodd]
      positivity
  have htermY : ∀ i < t - s,
      (if (T^[i] (Y A s)) % 2 = 1 then (2 : ℝ) ^ i / 3 ^ (oddCount (Y A s) i + 1)
        else 0) ≤ (1 / 3) * Real.exp Δ := by
    intro i hi
    by_cases hodd : (T^[i] (Y A s)) % 2 = 1
    · rw [if_pos hodd, term_formula_Y]
      have hle : -(Hp A (s + i) - Hp A s) ≤ Δ := by
        linarith [hdropY i (le_of_lt hi)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)
    · rw [if_neg hodd]
      positivity
  obtain ⟨hXle, hXnn⟩ := alpha_le (x := X A s) (L := t - s)
    (by positivity : (0 : ℝ) ≤ (1 / 3) * Real.exp Δ) htermX
  obtain ⟨hYle, hYnn⟩ := alpha_le (x := Y A s) (L := t - s)
    (by positivity : (0 : ℝ) ≤ (1 / 3) * Real.exp Δ) htermY
  have heR : (Y A s : ℝ) - (X A s : ℝ)
      = ((alpha (X A s) (t - s) : ℚ) : ℝ) - ((alpha (Y A s) (t - s) : ℚ) : ℝ) := by
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) he
    push_cast at hcast
    exact hcast
  have hLle : ((t - s : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t s
  have hcnn : (0 : ℝ) ≤ (1 / 3) * Real.exp Δ := by positivity
  have h1 : ((t - s : ℕ) : ℝ) * ((1 / 3) * Real.exp Δ)
      ≤ (t : ℝ) * ((1 / 3) * Real.exp Δ) :=
    mul_le_mul_of_nonneg_right hLle hcnn
  have hte : (0 : ℝ) ≤ (t : ℝ) * Real.exp Δ :=
    mul_nonneg (by positivity) (le_of_lt (Real.exp_pos Δ))
  rw [heR, abs_le]
  constructor <;> linarith [hXle, hYle, hXnn, hYnn, h1, hte]

/-- Elementary coprime step: `2^L ∣ 3d` implies `2^L ∣ d` in `ℤ`. -/
theorem two_pow_dvd_of_three_mul : ∀ (L : ℕ) (d : ℤ),
    (2 ^ L : ℤ) ∣ 3 * d → (2 ^ L : ℤ) ∣ d := by
  intro L
  induction L with
  | zero => intro d _; exact one_dvd _
  | succ L ih =>
    intro d hd
    have hdvd2 : (2 : ℤ) ∣ d := by
      obtain ⟨c, hc⟩ := hd
      have h2dvd : (2 : ℤ) ∣ 3 * d := ⟨(2 ^ L : ℤ) * c, by rw [hc, pow_succ]; ring⟩
      obtain ⟨e, he⟩ := h2dvd
      exact ⟨e - d, by linear_combination he⟩
    obtain ⟨d', hd'⟩ := hdvd2
    obtain ⟨c, hc⟩ := hd
    rw [hd', pow_succ] at hc
    have hc' : 3 * d' = (2 ^ L : ℤ) * c := by
      have h2 : (2 : ℤ) * (3 * d') = 2 * ((2 ^ L : ℤ) * c) := by
        linear_combination hc
      exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
    obtain ⟨c', hc''⟩ := ih d' ⟨c, hc'⟩
    refine ⟨c', ?_⟩
    rw [hd', hc'', pow_succ]
    ring

/-- Agreement of the first `L` parity bits forces congruence mod `2^L`. -/
theorem dvd_of_agree : ∀ (L : ℕ) (x y : ℕ),
    (∀ i < L, ((T^[i] x) % 2 = 1) ↔ ((T^[i] y) % 2 = 1)) →
      (2 ^ L : ℤ) ∣ ((y : ℤ) - (x : ℤ)) := by
  intro L
  induction L with
  | zero => intro x y _; exact one_dvd _
  | succ L ih =>
    intro x y hagree
    have h0 := hagree 0 (by omega)
    simp only [Function.iterate_zero_apply] at h0
    have hagree' : ∀ i < L, ((T^[i] (T x)) % 2 = 1) ↔ ((T^[i] (T y)) % 2 = 1) := by
      intro i hi
      have hstep := hagree (i + 1) (by omega)
      rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at hstep
    by_cases hxodd : (x % 2 = 1)
    · have hyodd : y % 2 = 1 := h0.mp hxodd
      obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b + 1 := ⟨y / 2, by omega⟩
      rw [T_odd, T_odd] at hagree'
      have hdvd3 := ih (3 * a + 2) (3 * b + 2) hagree'
      have hcast : ((3 * b + 2 : ℕ) : ℤ) - ((3 * a + 2 : ℕ) : ℤ)
          = 3 * ((b : ℤ) - (a : ℤ)) := by push_cast; ring
      rw [hcast] at hdvd3
      obtain ⟨c, hc⟩ := two_pow_dvd_of_three_mul L ((b : ℤ) - (a : ℤ)) hdvd3
      refine ⟨c, ?_⟩
      push_cast
      rw [pow_succ]
      linarith [hc]
    · have hxeven : x % 2 = 0 := by omega
      have hyeven : y % 2 = 0 := by
        have hny : ¬ (y % 2 = 1) := fun h => hxodd (h0.mpr h)
        omega
      obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a := ⟨x / 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
      rw [T_even, T_even] at hagree'
      obtain ⟨c, hc⟩ := ih a b hagree'
      refine ⟨c, ?_⟩
      push_cast
      rw [pow_succ]
      linear_combination 2 * hc

/-- Lemma (3) of the goal: an agreement run of length `L` in the pair walk
forces `2^L ∣ e_s` (the grade-`0` hypothesis is not needed for the
divisibility itself). -/
theorem agreement_run_dvd {A s L : ℕ} (_hgs : grade A s = 0)
    (hagree : ∀ i < L, ((T^[i] (X A s)) % 2 = 1) ↔ ((T^[i] (Y A s)) % 2 = 1)) :
    (2 ^ L : ℤ) ∣ ((Y A s : ℤ) - (X A s : ℤ)) :=
  dvd_of_agree L _ _ hagree

/-- Nonzero-intercept form: an agreement run of length `L` bounds
`|e_s|` below by `2^L`. -/
theorem two_pow_le_natAbs_e {A s L : ℕ}
    (hagree : ∀ i < L, ((T^[i] (X A s)) % 2 = 1) ↔ ((T^[i] (Y A s)) % 2 = 1))
    (hne : (Y A s : ℤ) - (X A s : ℤ) ≠ 0) :
    2 ^ L ≤ Int.natAbs ((Y A s : ℤ) - (X A s : ℤ)) := by
  obtain ⟨c, hc⟩ := dvd_of_agree L (X A s) (Y A s) hagree
  have hc0 : c ≠ 0 := by
    intro h0
    apply hne
    rw [hc, h0]
    simp
  have h2L : Int.natAbs ((2 : ℤ) ^ L) = 2 ^ L := by
    have h := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ 2 ^ L by positivity)
    have hcast : ((2 ^ L : ℕ) : ℤ) = (2 : ℤ) ^ L := by push_cast; ring
    omega
  have h1 : Int.natAbs ((Y A s : ℤ) - (X A s : ℤ)) = 2 ^ L * Int.natAbs c := by
    rw [hc, Int.natAbs_mul, h2L]
  rw [h1]
  have hpos : 1 ≤ Int.natAbs c := Int.natAbs_pos.mpr hc0
  calc 2 ^ L = 2 ^ L * 1 := (mul_one _).symm
    _ ≤ 2 ^ L * Int.natAbs c := Nat.mul_le_mul_left _ hpos

end CollatzConjecture.SuffixAlphaHeightDrop

#print axioms CollatzConjecture.SuffixAlphaHeightDrop.e_eq_alpha_sub
#print axioms CollatzConjecture.SuffixAlphaHeightDrop.abs_e_le
#print axioms CollatzConjecture.SuffixAlphaHeightDrop.agreement_run_dvd
