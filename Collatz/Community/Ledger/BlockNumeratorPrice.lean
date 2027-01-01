import Mathlib

/-!
# Block numerator of a shortcut-map block (task lean-dd4af6c0c907)

`T x = x/2` (x even), `(3x+1)/2` (x odd). For a start `x` and length `l`,
`h x l` counts odd sites `j < l` and the numerator `A x l` is built by
`A x 0 = 0`, `A x (j+1) = 3 * A x j + 2^j` if `T^[j] x` is odd, else `A x j`.

* `affine`        : `2^l * T^[l] x = 3^(h x l) * x + A x l`;
* `not_three_dvd` : `1 ≤ h x l → ¬ 3 ∣ A x l`;
* `two_pow_dvd`, `not_two_pow_succ_dvd` : `v₂(A x l) = p0` for the first odd site `p0`;
* `price`         : `m ≤` every odd site `→ 3 * A x l * m ≤ h x l * 2^l * T^[l] x`;
* `mersenne`      : `t ≤ n → T^[t] (2^n - 1) = 3^t * 2^(n-t) - 1`.
-/

namespace CollatzConjecture.Community.BlockNumeratorPrice

/-- The shortcut map. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Number of odd sites `j < l` of the orbit of `x`. -/
def h (x l : ℕ) : ℕ := ((Finset.range l).filter (fun j => T^[j] x % 2 = 1)).card

/-- The block numerator. -/
def A (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if T^[j] x % 2 = 1 then 3 * A x j + 2 ^ j else A x j

lemma A_zero (x : ℕ) : A x 0 = 0 := rfl

lemma A_succ (x j : ℕ) :
    A x (j + 1) = if T^[j] x % 2 = 1 then 3 * A x j + 2 ^ j else A x j := rfl

lemma h_zero (x : ℕ) : h x 0 = 0 := by simp [h]

lemma h_succ (x l : ℕ) :
    h x (l + 1) = h x l + if T^[l] x % 2 = 1 then 1 else 0 := by
  unfold h
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hl
  · rw [Finset.card_insert_of_notMem]
    simp
  · rfl

lemma T_even {y : ℕ} (hy : y % 2 = 0) : 2 * T y = y := by
  unfold T; rw [if_pos hy]; omega

lemma T_odd {y : ℕ} (hy : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [if_neg (by omega)]; omega

lemma iter_succ (x j : ℕ) : T^[j + 1] x = T (T^[j] x) :=
  Function.iterate_succ_apply' T j x

/-- (i) The affine identity. -/
theorem affine (x l : ℕ) : 2 ^ l * T^[l] x = 3 ^ (h x l) * x + A x l := by
  induction l with
  | zero => simp [h_zero, A_zero]
  | succ l ih =>
    rw [h_succ, A_succ, iter_succ]
    by_cases hl : T^[l] x % 2 = 1
    · simp only [hl, if_true]
      have := T_odd hl
      rw [pow_succ, pow_succ]
      calc 2 ^ l * 2 * T (T^[l] x) = 2 ^ l * (3 * T^[l] x + 1) := by rw [← this]; ring
        _ = 3 * (2 ^ l * T^[l] x) + 2 ^ l := by ring
        _ = _ := by rw [ih]; ring
    · have h0 : T^[l] x % 2 = 0 := by omega
      simp only [hl, if_false, add_zero]
      have := T_even h0
      rw [pow_succ, ← ih]
      calc 2 ^ l * 2 * T (T^[l] x) = 2 ^ l * (2 * T (T^[l] x)) := by ring
        _ = _ := by rw [this]

/-- No odd sites means a zero numerator. -/
lemma A_eq_zero_of_h (x l : ℕ) (hh : h x l = 0) : A x l = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [h_succ] at hh
    rw [A_succ]
    split_ifs at hh ⊢ with hl
    omega

/-- (ii a) With at least one odd site, `3 ∤ A`. -/
theorem not_three_dvd (x l : ℕ) (hh : 1 ≤ h x l) : ¬ 3 ∣ A x l := by
  induction l with
  | zero => simp [h_zero] at hh
  | succ l ih =>
    rw [h_succ] at hh
    rw [A_succ]
    split_ifs at hh ⊢ with hl
    · intro hd
      have h3 : 3 ∣ 2 ^ l := (Nat.dvd_add_right (dvd_mul_right 3 _)).mp hd
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3)
      omega
    · exact ih (by omega)

lemma A_eq_zero_before (x p0 : ℕ) (hfirst : ∀ j < p0, ¬ T^[j] x % 2 = 1) :
    ∀ l ≤ p0, A x l = 0 := by
  intro l hl
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [A_succ, if_neg (hfirst l (by omega))]
    exact ih (by omega)

/-- `A x l = 2^p0 * odd` past the first odd site `p0`. -/
lemma A_shape (x p0 : ℕ) (hp : T^[p0] x % 2 = 1) (hfirst : ∀ j < p0, ¬ T^[j] x % 2 = 1) :
    ∀ l, p0 < l → ∃ c, A x l = 2 ^ p0 * (2 * c + 1) := by
  intro l hl
  induction l with
  | zero => omega
  | succ l ih =>
    rcases Nat.lt_or_ge p0 l with hlt | hge
    · obtain ⟨c, hc⟩ := ih hlt
      rw [A_succ]
      split_ifs
      · obtain ⟨d, hd⟩ : ∃ d, l = p0 + 1 + d := ⟨l - (p0 + 1), by omega⟩
        refine ⟨3 * c + 1 + 2 ^ d, ?_⟩
        rw [hc, hd, pow_add, pow_add]
        ring
      · exact ⟨c, hc⟩
    · have hl0 : l = p0 := by omega
      subst hl0
      rw [A_succ, if_pos hp, A_eq_zero_before x l hfirst l le_rfl]
      exact ⟨0, by ring⟩

/-- (ii b) `2^p0 ∣ A x l`, `p0` the least odd site, `p0 < l`. -/
theorem two_pow_dvd (x l p0 : ℕ) (hpl : p0 < l) (hp : T^[p0] x % 2 = 1)
    (hfirst : ∀ j < p0, ¬ T^[j] x % 2 = 1) : 2 ^ p0 ∣ A x l := by
  obtain ⟨c, hc⟩ := A_shape x p0 hp hfirst l hpl
  exact ⟨_, hc⟩

/-- (ii c) `¬ 2^(p0+1) ∣ A x l`, `p0` the least odd site, `p0 < l`. -/
theorem not_two_pow_succ_dvd (x l p0 : ℕ) (hpl : p0 < l) (hp : T^[p0] x % 2 = 1)
    (hfirst : ∀ j < p0, ¬ T^[j] x % 2 = 1) : ¬ 2 ^ (p0 + 1) ∣ A x l := by
  obtain ⟨c, hc⟩ := A_shape x p0 hp hfirst l hpl
  rintro ⟨e, he⟩
  rw [hc, pow_succ, mul_assoc] at he
  have := Nat.eq_of_mul_eq_mul_left (by positivity) he
  omega

/-- The least odd site exists as soon as `1 ≤ h x l`. -/
theorem exists_first_odd (x l : ℕ) (hh : 1 ≤ h x l) :
    ∃ p0 < l, T^[p0] x % 2 = 1 ∧ ∀ j < p0, ¬ T^[j] x % 2 = 1 := by
  have hex : ∃ j, j < l ∧ T^[j] x % 2 = 1 := by
    by_contra hne
    push_neg at hne
    have : (Finset.range l).filter (fun j => T^[j] x % 2 = 1) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and]
      intro hj; have := hne j hj; omega
    unfold h at hh; rw [this] at hh; simp at hh
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj hodd
  exact Nat.find_min hex hj ⟨by have := (Nat.find_spec hex).1; omega, hodd⟩

/-- (ii) packaged: `3 ∤ A` and `v₂(A) = p0`. -/
theorem block_numerator (x l : ℕ) (hh : 1 ≤ h x l) :
    ¬ 3 ∣ A x l ∧ ∃ p0 < l, T^[p0] x % 2 = 1 ∧ (∀ j < p0, ¬ T^[j] x % 2 = 1) ∧
      2 ^ p0 ∣ A x l ∧ ¬ 2 ^ (p0 + 1) ∣ A x l := by
  obtain ⟨p0, hpl, hp, hfirst⟩ := exists_first_odd x l hh
  exact ⟨not_three_dvd x l hh, p0, hpl, hp, hfirst, two_pow_dvd x l p0 hpl hp hfirst,
    not_two_pow_succ_dvd x l p0 hpl hp hfirst⟩

/-- (iii) The block price bound. -/
theorem price (x l m : ℕ) (hm : ∀ j < l, T^[j] x % 2 = 1 → m ≤ T^[j] x) :
    3 * A x l * m ≤ h x l * 2 ^ l * T^[l] x := by
  induction l with
  | zero => simp [A_zero]
  | succ l ih =>
    have ih := ih (fun j hj => hm j (by omega))
    rw [h_succ, A_succ, iter_succ]
    by_cases hl : T^[l] x % 2 = 1
    · simp only [hl, if_true]
      have hT := T_odd hl
      have hml : m ≤ T^[l] x := hm l (by omega) hl
      have key : (h x l + 1) * 2 ^ (l + 1) * T (T^[l] x)
          = (h x l + 1) * 2 ^ l * (3 * T^[l] x + 1) := by
        rw [← hT]; ring
      rw [key]
      have h2 : 3 * 2 ^ l * m ≤ 3 * 2 ^ l * T^[l] x := Nat.mul_le_mul_left _ hml
      nlinarith [Nat.zero_le (h x l * 2 ^ l), Nat.zero_le (2 ^ l)]
    · have h0 : T^[l] x % 2 = 0 := by omega
      simp only [hl, if_false, add_zero]
      have hT := T_even h0
      calc 3 * A x l * m ≤ h x l * 2 ^ l * T^[l] x := ih
        _ = h x l * 2 ^ (l + 1) * T (T^[l] x) := by
          have e : h x l * 2 ^ (l + 1) * T (T^[l] x) = h x l * 2 ^ l * (2 * T (T^[l] x)) := by
            ring
          rw [e, hT]

/-- (iii) in logarithmic form (claim C1 of n-7ac120f975): with `c(A) = log₂ A - p0`,
`c(A) ≤ (l - p0) + log₂ (x_l / m) + log₂ (h / 3)` whenever `A > 0` and `m > 0`
is at most every odd site. The `- p0` cancels, so this holds for any `p0`; it is the
price `c(A)` when `p0 = v₂(A)`, the first odd site (`block_numerator`). -/
theorem price_log (x l m p0 : ℕ) (hA : 0 < A x l) (hm0 : 0 < m)
    (hm : ∀ j < l, T^[j] x % 2 = 1 → m ≤ T^[j] x) :
    Real.logb 2 (A x l) - p0 ≤
      ((l : ℝ) - p0) + Real.logb 2 ((T^[l] x : ℝ) / m) + Real.logb 2 ((h x l : ℝ) / 3) := by
  have hP := price x l m hm
  have hh : 0 < h x l := by
    rcases Nat.eq_zero_or_pos (h x l) with h0 | h0
    · rw [A_eq_zero_of_h x l h0] at hA; omega
    · exact h0
  have hx : 0 < T^[l] x := by
    rcases Nat.eq_zero_or_pos (T^[l] x) with h0 | h0
    · have := affine x l; rw [h0] at this; simp at this; omega
    · exact h0
  have hR : (3 : ℝ) * A x l * m ≤ h x l * 2 ^ l * T^[l] x := by exact_mod_cast hP
  have hApos : (0 : ℝ) < A x l := by exact_mod_cast hA
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hhpos : (0 : ℝ) < h x l := by exact_mod_cast hh
  have hxpos : (0 : ℝ) < T^[l] x := by exact_mod_cast hx
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hR
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_div (by positivity) (by positivity)]
  linarith

/-- (iv) The Mersenne family: `T^[t] (2^n - 1) = 3^t * 2^(n-t) - 1` for `t ≤ n`. -/
theorem mersenne (n t : ℕ) (ht : t ≤ n) : T^[t] (2 ^ n - 1) = 3 ^ t * 2 ^ (n - t) - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iter_succ, ih (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, n - t = k + 1 := ⟨n - t - 1, by omega⟩
    have hk' : n - (t + 1) = k := by omega
    rw [hk, hk']
    have hP : 1 ≤ 3 ^ t * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : 3 ^ t * 2 ^ (k + 1) - 1 = 2 * (3 ^ t * 2 ^ k) - 1 := by rw [pow_succ]; ring_nf
    have e2 : 3 ^ (t + 1) * 2 ^ k - 1 = 3 * (3 ^ t * 2 ^ k) - 1 := by rw [pow_succ]; ring_nf
    rw [e1, e2]
    generalize 3 ^ t * 2 ^ k = P at hP ⊢
    have hodd : (2 * P - 1) % 2 = 1 := by omega
    have := T_odd hodd
    omega

end CollatzConjecture.Community.BlockNumeratorPrice
