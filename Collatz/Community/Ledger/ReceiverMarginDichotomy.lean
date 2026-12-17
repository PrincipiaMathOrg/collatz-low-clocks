import Mathlib.Tactic

/-!
# Receiver C-margin dichotomy and A^3 tower pinning

For a receiver template `(a, n, w)` with `o` odd letters and bridge
equation `3^o * v - 2^(n+2a) * k = C`, the C-margin is
`v3(2^(n+2a) + C) - 11`.  For `o ≥ 11`, margin `≥ 0` iff the class
meets `C(1,11)`, i.e. `k ≡ 1 (mod 3^11)`: this is the dichotomy.

The `A^3` tower word `W_q = OE O^q E OOOEE` (`n = q+8`, `o = q+4`)
satisfies `3^(q+4) * v - 2^(q+14) * k = C_q` with
`C_q = (13551 * 2^(q-2) - 17 * 3^q) / 3`.  For every `q ≥ 14` its
class is pinned to `k ≡ 132079 (mod 177147)` with margin exactly
`-10` (`v3(2^(q+14) + C_q) = 1`), although `alpha < 1` and the
safety ratios `3^(o_i)/2^i` all exceed `4/9`.  Hence safety and
slope do not pin the C residue.
-/

namespace CollatzConjecture.ReceiverMarginDichotomy

/-- C-margin dichotomy: for `o ≥ 11`, `k ≡ 1 (mod 3^11)` iff
`3^11 ∣ 2^(n+2a) + C`, i.e. iff the C-margin is nonnegative. -/
theorem dichotomy {o n a : ℕ} {v k C : ℤ} (ho : 11 ≤ o)
    (h : 3 ^ o * v - 2 ^ (n + 2 * a) * k = C) :
    k % 177147 = 1 ↔ (3 : ℤ) ^ 11 ∣ 2 ^ (n + 2 * a) + C := by
  have h3 : (3 : ℤ) ^ 11 ∣ 3 ^ o * v := by
    refine Dvd.dvd.mul_right ?_ v
    exact pow_dvd_pow 3 ho
  constructor
  · intro hk
    have hk1 : (177147 : ℤ) ∣ k - 1 := by
      have hmod : k ≡ 1 [ZMOD 177147] := hk
      have hd := Int.modEq_iff_dvd.mp hmod
      have : (177147 : ℤ) ∣ -(k - 1) := by convert hd using 1; ring
      exact dvd_neg.mp this
    have : (3 : ℤ) ^ 11 ∣ 2 ^ (n + 2 * a) * (k - 1) :=
      Dvd.dvd.mul_left hk1 _
    have heq : 2 ^ (n + 2 * a) + C
        = 3 ^ o * v - 2 ^ (n + 2 * a) * (k - 1) := by
      linear_combination -h
    rw [heq]
    exact dvd_sub h3 this
  · intro hd
    have hmul : (3 : ℤ) ^ 11 ∣ 2 ^ (n + 2 * a) * (k - 1) := by
      have heq : 2 ^ (n + 2 * a) * (k - 1)
          = 3 ^ o * v - (2 ^ (n + 2 * a) + C) := by
        linear_combination -h
      rw [heq]
      exact dvd_sub h3 hd
    have hcop : IsCoprime ((3 : ℤ) ^ 11) (2 ^ (n + 2 * a)) := by
      apply IsCoprime.pow
      decide
    have hk1 : (3 : ℤ) ^ 11 ∣ k - 1 := hcop.dvd_of_dvd_mul_left hmul
    have hmod : k ≡ 1 [ZMOD 177147] := by
      rw [Int.modEq_iff_dvd]
      have : (177147 : ℤ) ∣ -(k - 1) := dvd_neg.mpr hk1
      convert this using 1; ring
    exact hmod

/-- Tower constant `C_q`. -/
def Cq (q : ℕ) : ℤ := (13551 * 2 ^ (q - 2) - 17 * 3 ^ q) / 3

theorem three_Cq {q : ℕ} (hq : 2 ≤ q) :
    3 * Cq q = 13551 * 2 ^ (q - 2) - 17 * 3 ^ q := by
  unfold Cq
  apply Int.mul_ediv_cancel'
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : (3 : ℤ) ∣ 13551 * 2 ^ r := by
    refine Dvd.dvd.mul_right ?_ _
    decide
  have h2 : (3 : ℤ) ∣ 17 * 3 ^ (r + 2) := by
    refine Dvd.dvd.mul_left ?_ _
    exact dvd_pow_self 3 (by omega)
  exact dvd_sub h1 h2

/-- A^3 tower pinning: every `q ≥ 14` class is `132079 mod 3^11`. -/
theorem tower_pin {q : ℕ} {v k : ℤ} (hq : 14 ≤ q)
    (h : 3 ^ (q + 4) * v - 2 ^ (q + 14) * k = Cq q) :
    k % 177147 = 132079 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 14 := ⟨q - 14, by omega⟩
  have h3 := three_Cq (q := r + 14) (by omega)
  -- Multiply the bridge equation by 3 and rearrange.
  have key : (2 : ℤ) ^ (r + 12) * (-65536 * k - 4517)
      = -17 * 3 ^ (r + 13) - 3 ^ (r + 18) * v := by
    have e1 : (2 : ℤ) ^ (r + 14 + 14) = 65536 * 2 ^ (r + 12) := by
      rw [show r + 14 + 14 = (r + 12) + 16 by omega, pow_add]
      ring
    have e2 : (3 : ℤ) ^ (r + 14 + 4) = 3 ^ (r + 18) := by ring_nf
    have e3 : (13551 : ℤ) * 2 ^ (r + 14 - 2) = 13551 * 2 ^ (r + 12) := by
      rw [show r + 14 - 2 = r + 12 by omega]
    have e4 : (17 : ℤ) * 3 ^ (r + 14) = 51 * 3 ^ (r + 13) := by
      rw [show r + 14 = (r + 13) + 1 by omega, pow_succ]
      ring
    have hmul : 3 * (3 ^ (r + 14 + 4) * v - 2 ^ (r + 14 + 14) * k)
        = 13551 * 2 ^ (r + 14 - 2) - 17 * 3 ^ (r + 14) := by
      rw [← h3]
      linear_combination 3 * h
    rw [e1, e2, e3, e4] at hmul
    have hdiv : (2 : ℤ) ^ (r + 12) * (-65536 * k - 4517)
        = -17 * 3 ^ (r + 13) - 3 ^ (r + 18) * v := by
      have : 3 * ((2 : ℤ) ^ (r + 12) * (-65536 * k - 4517))
          = 3 * (-17 * 3 ^ (r + 13) - 3 ^ (r + 18) * v) := by
        linear_combination hmul
      exact mul_left_cancel₀ (by norm_num) this
    exact hdiv
  have hdvd : (3 : ℤ) ^ 11 ∣ (2 : ℤ) ^ (r + 12) * (-65536 * k - 4517) := by
    rw [key]
    apply dvd_sub
    · refine Dvd.dvd.mul_left ?_ _
      exact pow_dvd_pow 3 (by omega)
    · refine Dvd.dvd.mul_right ?_ v
      exact pow_dvd_pow 3 (by omega)
  have hcop : IsCoprime ((3 : ℤ) ^ 11) ((2 : ℤ) ^ (r + 12)) := by
    apply IsCoprime.pow
    decide
  have hdvd2 : (3 : ℤ) ^ 11 ∣ -65536 * k - 4517 :=
    hcop.dvd_of_dvd_mul_left hdvd
  have hconst : -65536 * (132079 : ℤ) - 4517 = 177147 * (-48863) := by
    norm_num
  have hdvd3 : (177147 : ℤ) ∣ 65536 * (k - 132079) := by
    have heq : 65536 * (k - 132079)
        = -(-65536 * k - 4517) + (-65536 * 132079 - 4517) := by ring
    rw [heq, hconst]
    apply dvd_add
    · exact dvd_neg.mpr hdvd2
    · exact Dvd.intro _ rfl
  have hcop2 : IsCoprime (177147 : ℤ) 65536 := by decide
  have hdvd4 : (177147 : ℤ) ∣ k - 132079 :=
    hcop2.dvd_of_dvd_mul_left hdvd3
  have hmod : k ≡ 132079 [ZMOD 177147] := by
    rw [Int.modEq_iff_dvd]
    have : (177147 : ℤ) ∣ -(k - 132079) := dvd_neg.mpr hdvd4
    convert this using 1; ring
  have : k % 177147 = 132079 % 177147 := hmod
  norm_num at this
  exact this

/-- Tower margin is exactly `-10`: `v3(2^(q+14) + C_q) = 1`. -/
theorem tower_margin {q : ℕ} (hq : 14 ≤ q) :
    (3 : ℤ) ∣ 2 ^ (q + 14) + Cq q ∧ ¬ (9 : ℤ) ∣ 2 ^ (q + 14) + Cq q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 14 := ⟨q - 14, by omega⟩
  have h3 := three_Cq (q := r + 14) (by omega)
  have hS : 3 * (2 ^ (r + 14 + 14) + Cq (r + 14))
      = 9 * (23351 * 2 ^ (r + 12) - 17 * 3 ^ (r + 12)) := by
    have e1 : (2 : ℤ) ^ (r + 14 + 14) = 65536 * 2 ^ (r + 12) := by
      rw [show r + 14 + 14 = (r + 12) + 16 by omega, pow_add]
      ring
    have e2 : (13551 : ℤ) * 2 ^ (r + 14 - 2) = 13551 * 2 ^ (r + 12) := by
      rw [show r + 14 - 2 = r + 12 by omega]
    have e3 : (17 : ℤ) * 3 ^ (r + 14) = 153 * 3 ^ (r + 12) := by
      rw [show r + 14 = (r + 12) + 2 by omega, pow_add]
      ring
    rw [e2, e3] at h3
    rw [e1]
    linear_combination h3
  constructor
  · refine ⟨23351 * 2 ^ (r + 12) - 17 * 3 ^ (r + 12), ?_⟩
    have := hS
    have hcan : 3 * (2 ^ (r + 14 + 14) + Cq (r + 14))
        = 3 * (3 * (23351 * 2 ^ (r + 12) - 17 * 3 ^ (r + 12))) := by
      rw [this]; ring
    have := mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hcan
    exact this
  · intro hd
    obtain ⟨t, ht⟩ := hd
    rw [ht] at hS
    have h27 : (27 : ℤ) ∣ 9 * (23351 * 2 ^ (r + 12) - 17 * 3 ^ (r + 12)) := by
      rw [← hS]
      exact ⟨t, by ring⟩
    have h3d : (3 : ℤ) ∣ 23351 * 2 ^ (r + 12) - 17 * 3 ^ (r + 12) := by
      obtain ⟨u, hu⟩ := h27
      refine ⟨u, ?_⟩
      have : 9 * (23351 * 2 ^ (r + 12) - 17 * 3 ^ (r + 12)) = 9 * (3 * u) := by
        rw [hu]; ring
      have := mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) this
      exact this
    have h3e : (3 : ℤ) ∣ 23351 * 2 ^ (r + 12) := by
      have hsub : (3 : ℤ) ∣ 17 * 3 ^ (r + 12) := by
        refine Dvd.dvd.mul_left ?_ _
        exact dvd_pow_self 3 (by omega)
      have := dvd_add h3d hsub
      convert this using 1
      ring
    have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ (r + 12)) := by
      apply IsCoprime.pow_right
      decide
    have : (3 : ℤ) ∣ 23351 := hcop.dvd_of_dvd_mul_right h3e
    norm_num at this

/-- Slope: `alpha_q = 2^(q+14)/3^(q+4) < 1` for `q ≥ 14`. -/
theorem tower_alpha {q : ℕ} (hq : 14 ≤ q) : 2 ^ (q + 14) < 3 ^ (q + 4) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 14 := ⟨q - 14, by omega⟩
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have e1 : 2 ^ (r + 1 + 14 + 14) = 2 * 2 ^ (r + 14 + 14) := by
      rw [show r + 1 + 14 + 14 = (r + 14 + 14) + 1 by omega, pow_succ]
      ring
    have e2 : 3 ^ (r + 1 + 14 + 4) = 3 * 3 ^ (r + 14 + 4) := by
      rw [show r + 1 + 14 + 4 = (r + 14 + 4) + 1 by omega, pow_succ]
      ring
    rw [e1, e2]
    omega

/-- Prefix odd-count of the tower word `W_q = OE O^q E OOOEE`. -/
def prefOdd (q i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i = 1 then 1
  else if i ≤ q + 2 then i - 1
  else if i = q + 3 then q + 1
  else if i = q + 4 then q + 2
  else if i = q + 5 then q + 3
  else q + 4

theorem pow23 {i : ℕ} (hi : 3 ≤ i) : 4 * 2 ^ i < 9 * 3 ^ (i - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, i = r + 3 := ⟨i - 3, by omega⟩
  induction r with
  | zero => decide
  | succ r ih =>
    have e1 : 2 ^ (r + 1 + 3) = 2 * 2 ^ (r + 3) := by
      rw [show r + 1 + 3 = (r + 3) + 1 by omega, pow_succ]; ring
    have e2 : 3 ^ (r + 1 + 3 - 1) = 3 * 3 ^ (r + 3 - 1) := by
      rw [show r + 1 + 3 - 1 = (r + 3 - 1) + 1 by omega, pow_succ]; ring
    rw [e1, e2]
    omega

theorem pow23' {q : ℕ} (hq : 14 ≤ q) : 32 * 2 ^ q < 27 * 3 ^ q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 14 := ⟨q - 14, by omega⟩
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have e1 : 2 ^ (r + 1 + 14) = 2 * 2 ^ (r + 14) := by
      rw [show r + 1 + 14 = (r + 14) + 1 by omega, pow_succ]; ring
    have e2 : 3 ^ (r + 1 + 14) = 3 * 3 ^ (r + 14) := by
      rw [show r + 1 + 14 = (r + 14) + 1 by omega, pow_succ]; ring
    rw [e1, e2]
    omega

theorem pow23'' {q : ℕ} (hq : 14 ≤ q) : 1024 * 2 ^ q < 729 * 3 ^ q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 14 := ⟨q - 14, by omega⟩
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    have e1 : 2 ^ (r + 1 + 14) = 2 * 2 ^ (r + 14) := by
      rw [show r + 1 + 14 = (r + 14) + 1 by omega, pow_succ]; ring
    have e2 : 3 ^ (r + 1 + 14) = 3 * 3 ^ (r + 14) := by
      rw [show r + 1 + 14 = (r + 14) + 1 by omega, pow_succ]; ring
    rw [e1, e2]
    omega

/-- Safety: every prefix ratio `3^(o_i)/2^i` exceeds `4/9`. -/
theorem tower_safety {q i : ℕ} (hq : 14 ≤ q) (hi : i ≤ q + 8) :
    4 * 2 ^ i < 9 * 3 ^ prefOdd q i := by
  by_cases hle : i ≤ q + 2
  · by_cases hi3 : 3 ≤ i
    · have hp : prefOdd q i = i - 1 := by
        unfold prefOdd
        rw [if_neg (by omega), if_neg (by omega), if_pos hle]
      rw [hp]
      exact pow23 hi3
    · interval_cases i <;> simp [prefOdd]
  · obtain ⟨r, rfl⟩ : ∃ r, i = q + 3 + r := ⟨i - (q + 3), by omega⟩
    have hr : r ≤ 5 := by omega
    interval_cases r
    · have hp : prefOdd q (q + 3 + 0) = q + 1 := by
        unfold prefOdd
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
      rw [hp]
      have h := pow23' hq
      have e1 : 4 * 2 ^ (q + 3 + 0) = 32 * 2 ^ q := by
        rw [show q + 3 + 0 = q + 3 by omega, pow_add]; ring
      have e2 : 9 * 3 ^ (q + 1) = 27 * 3 ^ q := by
        rw [pow_add]; ring
      rw [e1, e2]; exact h
    · have hp : prefOdd q (q + 3 + 1) = q + 2 := by
        unfold prefOdd
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_pos (by omega)]
      rw [hp]
      have h := pow23' hq
      have e1 : 4 * 2 ^ (q + 3 + 1) = 64 * 2 ^ q := by
        rw [show q + 3 + 1 = q + 4 by omega, pow_add]; ring
      have e2 : 9 * 3 ^ (q + 2) = 81 * 3 ^ q := by
        rw [pow_add]; ring
      rw [e1, e2]; omega
    · have hp : prefOdd q (q + 3 + 2) = q + 3 := by
        unfold prefOdd
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hp]
      have h := pow23' hq
      have e1 : 4 * 2 ^ (q + 3 + 2) = 128 * 2 ^ q := by
        rw [show q + 3 + 2 = q + 5 by omega, pow_add]; ring
      have e2 : 9 * 3 ^ (q + 3) = 243 * 3 ^ q := by
        rw [pow_add]; ring
      rw [e1, e2]; omega
    · have hp : prefOdd q (q + 3 + 3) = q + 4 := by
        unfold prefOdd
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hp]
      have h := pow23' hq
      have e1 : 4 * 2 ^ (q + 3 + 3) = 256 * 2 ^ q := by
        rw [show q + 3 + 3 = q + 6 by omega, pow_add]; ring
      have e2 : 9 * 3 ^ (q + 4) = 729 * 3 ^ q := by
        rw [pow_add]; ring
      rw [e1, e2]; omega
    · have hp : prefOdd q (q + 3 + 4) = q + 4 := by
        unfold prefOdd
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hp]
      have h := pow23' hq
      have e1 : 4 * 2 ^ (q + 3 + 4) = 512 * 2 ^ q := by
        rw [show q + 3 + 4 = q + 7 by omega, pow_add]; ring
      have e2 : 9 * 3 ^ (q + 4) = 729 * 3 ^ q := by
        rw [pow_add]; ring
      rw [e1, e2]; omega
    · have hp : prefOdd q (q + 3 + 5) = q + 4 := by
        unfold prefOdd
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hp]
      have h := pow23'' hq
      have e1 : 4 * 2 ^ (q + 3 + 5) = 1024 * 2 ^ q := by
        rw [show q + 3 + 5 = q + 8 by omega, pow_add]; ring
      have e2 : 9 * 3 ^ (q + 4) = 729 * 3 ^ q := by
        rw [pow_add]; ring
      rw [e1, e2]; exact h

#print axioms dichotomy
#print axioms tower_pin
#print axioms tower_margin
#print axioms tower_safety

end CollatzConjecture.ReceiverMarginDichotomy
