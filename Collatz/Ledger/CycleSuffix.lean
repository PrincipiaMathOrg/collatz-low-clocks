import Collatz.Ledger.CycleComparison

/-!
# Comparing cycle words with a common prefix

For a fixed length and sum, successive dyadic valuations recover the
entries of a positive exponent word from its numerator. A coprime
modulus dividing two full numerators therefore bounds how short their
differing suffixes can be.
-/

namespace CollatzConjecture

private theorem length_le_sum_of_positive_word (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    w.length ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    have hsum := ih (fun b hb => hw b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The total excess of the divisions above one bounds the word numerator. -/
theorem wordNumerator_add_pow_le (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    wordNumerator w + 2 ^ w.sum ≤ 2 ^ (w.sum - w.length) * 3 ^ w.length := by
  induction w with
  | nil => simp [wordNumerator]
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht : ∀ b ∈ w, 0 < b := fun b hb => hw b (by simp [hb])
    have hs := length_le_sum_of_positive_word w ht
    let E := a + w.sum - (w.length + 1)
    have he : E + 1 = a + (w.sum - w.length) := by dsimp [E]; omega
    have hpot : (2 : ℕ) ^ a * 2 ^ (w.sum - w.length) = 2 * 2 ^ E := by
      rw [← pow_add, ← pow_succ', he]
    have hone : 1 ≤ (2 : ℕ) ^ E := Nat.succ_le_of_lt (by positivity)
    change wordNumerator (a :: w) + 2 ^ (a + w.sum) ≤ 2 ^ E * 3 ^ (w.length + 1)
    calc
      _ = 3 ^ w.length + 2 ^ a * (wordNumerator w + 2 ^ w.sum) := by
        rw [wordNumerator, pow_add]
        ring
      _ ≤ 2 ^ E * 3 ^ w.length + 2 ^ a * (2 ^ (w.sum - w.length) * 3 ^ w.length) := by
        exact Nat.add_le_add (by simpa using Nat.mul_le_mul_right (3 ^ w.length) hone)
          (Nat.mul_le_mul_left _ (ih ht))
      _ = 2 ^ E * 3 ^ (w.length + 1) := by
        rw [← mul_assoc (2 ^ a), hpot, pow_succ]
        ring

theorem wordNumerator_lt_pow_excess (w : List ℕ) (hw : ∀ a ∈ w, 0 < a) :
    wordNumerator w < 2 ^ (w.sum - w.length) * 3 ^ w.length := by
  have h := wordNumerator_add_pow_le w hw
  have hp : 0 < (2 : ℕ) ^ w.sum := by positivity
  omega

private theorem two_not_dvd_wordNumerator {w : List ℕ} (hw : w ≠ [])
    (hpos : ∀ a ∈ w, 0 < a) : ¬ 2 ∣ wordNumerator w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
    have ha : a ≠ 0 := (hpos a (by simp)).ne'
    have ht : 2 ∣ 2 ^ a * wordNumerator w :=
      (dvd_pow_self 2 ha).trans (dvd_mul_right _ _)
    intro hd
    change 2 ∣ (3 : ℕ) ^ w.length + 2 ^ a * wordNumerator w at hd
    have hthree := Nat.prime_two.dvd_of_dvd_pow ((Nat.dvd_add_iff_left ht).mpr hd)
    norm_num at hthree

private theorem right_exponent_le_of_scaled_eq {a b x y : ℕ}
    (hx : ¬ 2 ∣ x) (h : (2 : ℕ) ^ a * x = 2 ^ b * y) : b ≤ a := by
  by_contra! hab
  have hd : (2 : ℕ) ^ (a + 1) ∣ 2 ^ b * y :=
    (Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hab)).trans (dvd_mul_right _ _)
  rw [← h, pow_succ (2 : ℕ) a] at hd
  exact hx (Nat.dvd_of_mul_dvd_mul_left (by positivity) hd)

/-- Positive words of equal length and sum cannot have equal numerators unless they agree. -/
theorem eq_of_wordNumerator_eq {u v : List ℕ} (hl : u.length = v.length)
    (hs : u.sum = v.sum) (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a)
    (h : wordNumerator u = wordNumerator v) : u = v := by
  induction u generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using hl.symm)).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      have hlen : u.length = v.length := by simpa using hl
      have hsum : a + u.sum = b + v.sum := hs
      have hu' : ∀ c ∈ u, 0 < c := fun c hc => hu c (by simp [hc])
      have hv' : ∀ c ∈ v, 0 < c := fun c hc => hv c (by simp [hc])
      by_cases he : u = []
      · have he' : v = [] := List.length_eq_zero_iff.mp (by simpa [he] using hlen.symm)
        simpa [he, he'] using hsum
      · have he' : v ≠ [] := by
          intro he'
          apply he
          exact List.length_eq_zero_iff.mp (by simpa [he'] using hlen)
        have hp : (2 : ℕ) ^ a * wordNumerator u = 2 ^ b * wordNumerator v := by
          simp only [wordNumerator, hlen] at h
          exact Nat.add_left_cancel h
        have hab : a = b := le_antisymm
          (right_exponent_le_of_scaled_eq (two_not_dvd_wordNumerator he' hv') hp.symm)
          (right_exponent_le_of_scaled_eq (two_not_dvd_wordNumerator he hu') hp)
        subst b
        have htail := ih hlen (Nat.add_left_cancel hsum) hu' hv'
          (Nat.eq_of_mul_eq_mul_left (by positivity) hp)
        rw [htail]

/-- The common prefix cancels modulo every odd common divisor of the full numerators. -/
theorem wordNumerator_suffix_modEq {d : ℕ} {p u v : List ℕ} (hl : u.length = v.length)
    (hc : Nat.Coprime d 2) (hu : d ∣ wordNumerator (p ++ u)) (hv : d ∣ wordNumerator (p ++ v)) :
    wordNumerator u ≡ wordNumerator v [MOD d] := by
  have hm := (Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm
  rw [wordNumerator_append, wordNumerator_append, hl] at hm
  exact (Nat.ModEq.add_left_cancel' _ hm).cancel_left_of_coprime (hc.pow_right _)

/-- If the common modulus exceeds the range for either suffix, only one suffix is possible. -/
theorem suffix_eq_of_large_common_dvd {d : ℕ} {p u v : List ℕ}
    (hl : u.length = v.length) (hs : u.sum = v.sum)
    (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a) (hc : Nat.Coprime d 2)
    (hdu : d ∣ wordNumerator (p ++ u)) (hdv : d ∣ wordNumerator (p ++ v))
    (hbig : 2 ^ (u.sum - u.length) * 3 ^ u.length ≤ d) : u = v := by
  have h₁ := (wordNumerator_lt_pow_excess u hu).trans_le hbig
  have h₂ := (wordNumerator_lt_pow_excess v hv).trans_le (by simpa only [hl, hs] using hbig)
  exact eq_of_wordNumerator_eq hl hs hu hv
    ((wordNumerator_suffix_modEq hl hc hdu hdv).eq_of_lt_of_lt h₁ h₂)

/-- Two distinct suffix completions to integral roots bound the positive cycle denominator. -/
theorem cycleDenominatorNat_lt_of_distinct_integral_suffixes {p u v : List ℕ}
    (hl : u.length = v.length) (hs : u.sum = v.sum)
    (hu : ∀ a ∈ u, 0 < a) (hv : ∀ a ∈ v, 0 < a) (hne : u ≠ v)
    (hd : 0 < cycleDenominator (p ++ u))
    (hi : (cycleRoot (p ++ u)).den = 1) (hj : (cycleRoot (p ++ v)).den = 1) :
    cycleDenominatorNat (p ++ u) < 2 ^ (u.sum - u.length) * 3 ^ u.length := by
  have hp : 0 < cycleDenominator (p ++ v) := by
    simpa only [cycleDenominator, List.length_append, List.sum_append, hl, hs] using hd
  have hd₁ := (cycleRoot_den_eq_one_iff_dvd (p ++ u) hd).mp hi
  have hd₂ : cycleDenominatorNat (p ++ u) ∣ wordNumerator (p ++ v) := by
    simpa only [cycleDenominatorNat, List.length_append, List.sum_append, hl, hs]
      using (cycleRoot_den_eq_one_iff_dvd (p ++ v) hp).mp hj
  by_contra! h
  exact hne (suffix_eq_of_large_common_dvd hl hs hu hv
    (cycleDenominatorNat_coprime_two _ hd).symm hd₁ hd₂ h)

/-- An integral cycle word with two different suffixes after a shared prefix
in two rotations has the same strict bound in terms of the total excess. -/
theorem cycleDenominatorNat_lt_of_distinct_rotated_suffixes {w p u v : List ℕ} {i j : ℕ}
    (hw : ∀ a ∈ w, 0 < a) (huv : u ≠ v)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hleft : w.rotate i = p ++ u) (hright : w.rotate j = p ++ v) :
    cycleDenominatorNat w < 2 ^ (w.sum - w.length) * 3 ^ u.length := by
  have hsu : p.sum + u.sum = w.sum := by
    rw [← List.sum_append, ← hleft]
    exact (List.rotate_perm w i).sum_eq
  have hsv : p.sum + v.sum = w.sum := by
    rw [← List.sum_append, ← hright]
    exact (List.rotate_perm w j).sum_eq
  have hlu : p.length + u.length = w.length := by
    rw [← List.length_append, ← hleft, List.length_rotate]
  have hlv : p.length + v.length = w.length := by
    rw [← List.length_append, ← hright, List.length_rotate]
  have hposu : ∀ a ∈ p ++ u, 0 < a := by
    rw [← hleft]
    exact fun a ha => hw a (List.mem_rotate.mp ha)
  have hposv : ∀ a ∈ p ++ v, 0 < a := by
    rw [← hright]
    exact fun a ha => hw a (List.mem_rotate.mp ha)
  have hup : ∀ a ∈ u, 0 < a := fun a ha => hposu a (List.mem_append.mpr (Or.inr ha))
  have hvp : ∀ a ∈ v, 0 < a := fun a ha => hposv a (List.mem_append.mpr (Or.inr ha))
  have hpp : ∀ a ∈ p, 0 < a := fun a ha => hposu a (List.mem_append.mpr (Or.inl ha))
  have hdu : 0 < cycleDenominator (p ++ u) := by
    simpa only [cycleDenominator, List.length_append, List.sum_append, hsu, hlu] using hd
  have h₁ : (cycleRoot (p ++ u)).den = 1 := hleft ▸ (cycleRoot_den_list_rotate w i hd).trans hi
  have h₂ : (cycleRoot (p ++ v)).den = 1 := hright ▸ (cycleRoot_den_list_rotate w j hd).trans hi
  have h := cycleDenominatorNat_lt_of_distinct_integral_suffixes
    (by omega) (by omega) hup hvp huv hdu h₁ h₂
  have he := length_le_sum_of_positive_word p hpp
  have hle : u.sum - u.length ≤ w.sum - w.length := by omega
  have hb : (2 : ℕ) ^ (u.sum - u.length) ≤ 2 ^ (w.sum - w.length) :=
    Nat.pow_le_pow_right (by decide) hle
  exact (by simpa only [cycleDenominatorNat, List.length_append, List.sum_append, hsu, hlu]
    using h : cycleDenominatorNat w < _).trans_le (Nat.mul_le_mul_right _ hb)

/-- The rotated suffix bound in a form that compares two natural products. -/
theorem cycleDenominatorNat_mul_pow_lt_of_distinct_rotated_suffixes {w p u v : List ℕ}
    {i j : ℕ} (hw : ∀ a ∈ w, 0 < a) (huv : u ≠ v)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hleft : w.rotate i = p ++ u) (hright : w.rotate j = p ++ v) :
    cycleDenominatorNat w * 2 ^ w.length < 2 ^ w.sum * 3 ^ u.length := by
  have hs := length_le_sum_of_positive_word w hw
  have he : (2 : ℕ) ^ w.length * 2 ^ (w.sum - w.length) = 2 ^ w.sum := by
    rw [← pow_add, show w.length + (w.sum - w.length) = w.sum by omega]
  have ht := cycleDenominatorNat_lt_of_distinct_rotated_suffixes hw huv hd hi hleft hright
  calc
    _ = 2 ^ w.length * cycleDenominatorNat w := Nat.mul_comm _ _
    _ < 2 ^ w.length * (2 ^ (w.sum - w.length) * 3 ^ u.length) :=
      Nat.mul_lt_mul_of_pos_left ht (by positivity)
    _ = _ := by rw [← Nat.mul_assoc, he]

/-- A separate denominator lower bound forces the differing arc to be long. -/
theorem pow_length_lt_mul_pow_suffix_of_denominator_bound {w p u v : List ℕ} {i j B : ℕ}
    (hw : ∀ a ∈ w, 0 < a) (huv : u ≠ v)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hleft : w.rotate i = p ++ u) (hright : w.rotate j = p ++ v)
    (hbound : (2 : ℕ) ^ w.sum ≤ B * cycleDenominatorNat w) :
    (2 : ℕ) ^ w.length < B * 3 ^ u.length := by
  have hb : 0 < B := by
    have hp : 0 < (2 : ℕ) ^ w.sum := by positivity
    by_contra! hz
    rw [show B = 0 by omega, zero_mul] at hbound
    omega
  have h := cycleDenominatorNat_mul_pow_lt_of_distinct_rotated_suffixes hw huv hd hi hleft hright
  have hc : (2 : ℕ) ^ w.length * 2 ^ w.sum < (B * 3 ^ u.length) * 2 ^ w.sum := by
    calc
      _ ≤ 2 ^ w.length * (B * cycleDenominatorNat w) := Nat.mul_le_mul_left _ hbound
      _ = B * (cycleDenominatorNat w * 2 ^ w.length) := by ring
      _ < B * (2 ^ w.sum * 3 ^ u.length) := Nat.mul_lt_mul_of_pos_left h hb
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right hc

#print axioms wordNumerator_add_pow_le
#print axioms wordNumerator_lt_pow_excess
#print axioms eq_of_wordNumerator_eq
#print axioms wordNumerator_suffix_modEq
#print axioms suffix_eq_of_large_common_dvd
#print axioms cycleDenominatorNat_lt_of_distinct_integral_suffixes
#print axioms cycleDenominatorNat_lt_of_distinct_rotated_suffixes
#print axioms cycleDenominatorNat_mul_pow_lt_of_distinct_rotated_suffixes
#print axioms pow_length_lt_mul_pow_suffix_of_denominator_bound

end CollatzConjecture
