import Mathlib
import Collatz.Community.Ledger.CycleWordPower

/-!
# Periodic words: the factor `P` of `2^{gs} − 3^{gk}` divides the numerator

Notation (notes/swarm/gcd-shapes.md, confirmed by critic-39): `S = g·s`, `K = g·k`,
`D = 2^S − 3^K`, `D₁ = 2^s − 3^k` and
`P = Σ_{l<g} 2^{s·l}·3^{k(g−1−l)}` (`periodicFactor s k g`).

* `two_pow_sub_three_pow_eq` : `2^{gs} − 3^{gk} = (2^s − 3^k)·P` (geometric sum);
  `cycleDenominator_rep` : the same for `cycleDenominator (rep u g)`.
* `periodicFactor_odd`, `three_not_dvd_periodicFactor` : `P` is odd if `s ≥ 1` and prime
  to `3` if `k ≥ 1`.
* `wordNumerator_rep` : `N₀(u^g) = N₀(u)·P`, hence `periodicFactor_dvd_wordNumerator_rep`.
  Here `N₀ = wordNumerator` (`N₀(a₀…a_{K−1}) = Σ_i 3^{K−1−i}·2^{t_i}`, `t_i` the prefix sums),
  and `u^g = CycleWordPower.rep u g`.
* `gcd_dvd_of_defect` / `gcd_dvd_of_rep_defect` (one defect): if `w` arises from a periodic
  word `u^g` by moving `e` units between two adjacent exponents (one prefix sum `t_l` moves by
  `±e`, `S` and `K` unchanged), then `gcd(D, N₀(w)) ∣ D₁·gcd(P, 2^e − 1)`.
  For `e ≤ 2` the right side is `D₁` or `3·D₁` with `gcd(P,3)=1`, i.e. `gcd(D,N₀(w)) ∣ D₁`.
-/

namespace CollatzConjecture.PeriodicWordFactor

open Finset CollatzConjecture.CycleWordPower

/-- `P = Σ_{l<g} 2^{s l} 3^{k (g-1-l)}`. -/
def periodicFactor (s k g : ℕ) : ℕ := ∑ l ∈ range g, 2 ^ (s * l) * 3 ^ (k * (g - 1 - l))

theorem periodicFactor_succ (s k g : ℕ) :
    periodicFactor s k (g + 1) = 3 ^ (k * g) + 2 ^ s * periodicFactor s k g := by
  unfold periodicFactor
  rw [sum_range_succ', mul_sum]
  simp only [mul_zero, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  rw [show g - (l + 1) = g - 1 - l by omega, mul_add, mul_one, pow_add]
  ring

/-- Factorisation `2^{gs} − 3^{gk} = (2^s − 3^k)·P`. -/
theorem two_pow_sub_three_pow_eq (s k g : ℕ) :
    (2 : ℤ) ^ (g * s) - 3 ^ (g * k) = ((2 : ℤ) ^ s - 3 ^ k) * periodicFactor s k g := by
  have h := geom_sum₂_mul ((2 : ℤ) ^ s) ((3 : ℤ) ^ k) g
  rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm k g] at h
  rw [← h, mul_comm]
  unfold periodicFactor
  push_cast
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [pow_mul, pow_mul]

theorem periodicFactor_odd {s : ℕ} (hs : 0 < s) (k : ℕ) {g : ℕ} (hg : 0 < g) :
    Odd (periodicFactor s k g) := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  induction g with
  | zero => simp [periodicFactor]
  | succ g ih =>
    rw [periodicFactor_succ]
    have h1 : Odd (3 ^ (k * (g + 1))) := Odd.pow (by decide)
    have h2 : Even (2 ^ s * periodicFactor s k (g + 1)) :=
      (Nat.even_pow.mpr ⟨even_two, hs.ne'⟩).mul_right _
    exact h1.add_even h2

theorem three_not_dvd_periodicFactor (s : ℕ) {k : ℕ} (hk : 0 < k) (g : ℕ) (hg : 0 < g) :
    ¬ 3 ∣ periodicFactor s k g := by
  obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  induction g with
  | zero => simp [periodicFactor]
  | succ g ih =>
    rw [periodicFactor_succ]
    intro h
    have h3 : 3 ∣ 3 ^ (k * (g + 1)) := dvd_pow_self 3 (by positivity)
    have h4 : 3 ∣ 2 ^ s * periodicFactor s k (g + 1) := (Nat.dvd_add_right h3).mp h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h4 with h5 | h5
    · exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h5) (by decide)
    · exact ih (by omega) h5

theorem isCoprime_periodicFactor_six {s k g : ℕ} (hs : 0 < s) (hk : 0 < k) (hg : 0 < g) :
    IsCoprime (periodicFactor s k g : ℤ) 6 := by
  rw [Int.isCoprime_iff_gcd_eq_one, show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, Int.gcd_natCast_natCast]
  have ho := periodicFactor_odd hs k hg
  have h3 := three_not_dvd_periodicFactor s hk g hg
  have h2 : Nat.Coprime (periodicFactor s k g) 2 :=
    Nat.Coprime.symm ((Nat.coprime_two_left).mpr ho)
  have h3' : Nat.Coprime (periodicFactor s k g) 3 :=
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3))
  exact Nat.Coprime.mul_right h2 h3'

/-- The denominator of a periodic word factors as `D = D₁·P`. -/
theorem cycleDenominator_rep (u : List ℕ) (g : ℕ) :
    cycleDenominator (rep u g) = cycleDenominator u * periodicFactor u.sum u.length g := by
  simp only [cycleDenominator, rep_sum, rep_length]
  exact two_pow_sub_three_pow_eq _ _ _

/-- `N₀(u^g) = N₀(u)·P`. -/
theorem wordNumerator_rep (u : List ℕ) (g : ℕ) :
    wordNumerator (rep u g) = wordNumerator u * periodicFactor u.sum u.length g := by
  induction g with
  | zero => simp [rep, wordNumerator, periodicFactor]
  | succ g ih =>
    rw [rep, wordNumerator_append, ih, periodicFactor_succ, rep_length, mul_comm g]
    ring

theorem periodicFactor_dvd_wordNumerator_rep (u : List ℕ) (g : ℕ) :
    periodicFactor u.sum u.length g ∣ wordNumerator (rep u g) :=
  ⟨wordNumerator u, by rw [wordNumerator_rep, mul_comm]⟩

/-- Arithmetic core of the one-defect statement. -/
theorem gcd_dvd_of_defect {D D₁ P Nc Nw : ℤ} {a b e : ℕ} (hD : D = D₁ * P)
    (hP : IsCoprime P 6) (hc : P ∣ Nc)
    (hw : Nw = Nc + 3 ^ a * 2 ^ b * (2 ^ e - 1) ∨ Nc = Nw + 3 ^ a * 2 ^ b * (2 ^ e - 1)) :
    Int.gcd D Nw ∣ D₁.natAbs * Int.gcd P (2 ^ e - 1) := by
  set G : ℤ := (Int.gcd D Nw : ℤ)
  have hGD : G ∣ D := Int.gcd_dvd_left _ _
  have hGN : G ∣ Nw := Int.gcd_dvd_right _ _
  -- d := gcd(P, G) divides 2^e - 1
  have hP23 : IsCoprime P (3 ^ a * 2 ^ b) := by
    have h6 : (6 : ℤ) = 3 * 2 := by norm_num
    rw [h6] at hP
    exact (hP.of_mul_right_left.pow_right).mul_right hP.of_mul_right_right.pow_right
  have hd : (Int.gcd P G : ℤ) ∣ 2 ^ e - 1 := by
    have hdP : (Int.gcd P G : ℤ) ∣ P := Int.gcd_dvd_left _ _
    have hdG : (Int.gcd P G : ℤ) ∣ G := Int.gcd_dvd_right _ _
    have hdx : (Int.gcd P G : ℤ) ∣ 3 ^ a * 2 ^ b * (2 ^ e - 1) := by
      rcases hw with hw | hw
      · have := dvd_sub (hdG.trans hGN) (hdP.trans hc)
        rwa [hw, add_sub_cancel_left] at this
      · have := dvd_sub (hdP.trans hc) (hdG.trans hGN)
        rwa [hw, add_sub_cancel_left] at this
    have hcop : IsCoprime (Int.gcd P G : ℤ) (3 ^ a * 2 ^ b) := hP23.of_isCoprime_of_dvd_left hdP
    exact hcop.dvd_of_dvd_mul_left hdx
  have hdd : Int.gcd P G ∣ Int.gcd P (2 ^ e - 1) := by
    have := Int.dvd_coe_gcd (Int.gcd_dvd_left P G) hd
    exact_mod_cast this
  -- G ∣ D₁ * gcd(P, G)
  have hG1 : G ∣ (D₁.natAbs : ℤ) * Int.gcd P G := by
    have h1 : G ∣ D₁ * P := hD ▸ hGD
    have h2 : G ∣ D₁ * G := dvd_mul_left _ _
    have := Int.dvd_coe_gcd h1 h2
    rwa [Int.gcd_mul_left] at this
    -- `Int.gcd_mul_left : gcd (i*j) (i*k) = natAbs i * gcd j k`
  have hG2 : G ∣ (D₁.natAbs : ℤ) * Int.gcd P (2 ^ e - 1) :=
    hG1.trans (mul_dvd_mul_left _ (by exact_mod_cast hdd))
  have : ((Int.gcd D Nw : ℕ) : ℤ) ∣ ((D₁.natAbs * Int.gcd P (2 ^ e - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact hG2
  exact Int.natCast_dvd_natCast.mp this

/-- Moving `e` units between adjacent exponents changes `N₀` by `3^{|y|}·2^{Σx+p}·(2^e − 1)`. -/
theorem wordNumerator_transfer (x y : List ℕ) (p q e : ℕ) :
    (wordNumerator (x ++ (p + e) :: q :: y) : ℤ) =
      wordNumerator (x ++ p :: (q + e) :: y) + 3 ^ y.length * 2 ^ (x.sum + p) * (2 ^ e - 1) := by
  have h1 := wordNumerator_append x ((p + e) :: q :: y)
  have h2 := wordNumerator_append x (p :: (q + e) :: y)
  rw [h1, h2]
  push_cast
  simp only [wordNumerator, List.length_cons]
  push_cast
  ring

theorem cycleDenominator_transfer (x y : List ℕ) (p q e : ℕ) :
    cycleDenominator (x ++ (p + e) :: q :: y) = cycleDenominator (x ++ p :: (q + e) :: y) := by
  simp only [cycleDenominator, List.sum_append, List.sum_cons, List.length_append,
    List.length_cons]
  congr 2
  ring

/-- **One defect.** Let `w` arise from the periodic word `u^g` by moving `e` units between two
adjacent exponents (in either direction), i.e. one prefix sum `t_l` changes by `±e`. Then
`gcd(D, N₀(w)) ∣ D₁·gcd(P, 2^e − 1)` with `D = cycleDenominator w`, `D₁ = cycleDenominator u`. -/
theorem gcd_dvd_of_rep_defect (u x y : List ℕ) (p q e g : ℕ) (hs : 0 < u.sum)
    (hk : 0 < u.length) (hg : 0 < g) {w : List ℕ}
    (h : (rep u g = x ++ (p + e) :: q :: y ∧ w = x ++ p :: (q + e) :: y) ∨
      (rep u g = x ++ p :: (q + e) :: y ∧ w = x ++ (p + e) :: q :: y)) :
    Int.gcd (cycleDenominator w) (wordNumerator w) ∣
      (cycleDenominator u).natAbs * Int.gcd (periodicFactor u.sum u.length g) (2 ^ e - 1) := by
  have hP := isCoprime_periodicFactor_six hs hk hg
  have hc : (periodicFactor u.sum u.length g : ℤ) ∣ wordNumerator (rep u g) := by
    exact_mod_cast periodicFactor_dvd_wordNumerator_rep u g
  have hDc := cycleDenominator_rep u g
  have ht := wordNumerator_transfer x y p q e
  have hd := cycleDenominator_transfer x y p q e
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · rw [h1] at hc hDc
    rw [hd] at hDc
    exact gcd_dvd_of_defect hDc hP hc (Or.inr ht)
  · rw [h1] at hc hDc
    rw [← hd] at hDc
    exact gcd_dvd_of_defect hDc hP hc (Or.inl ht)

/-- For `e ≤ 2` (the case `|ε| ≤ 2`): `gcd(D, N₀(w)) ∣ D₁`. -/
theorem gcd_dvd_of_rep_defect_le_two (u x y : List ℕ) (p q e g : ℕ) (hs : 0 < u.sum)
    (hk : 0 < u.length) (hg : 0 < g) (he0 : 0 < e) (he : e ≤ 2) {w : List ℕ}
    (h : (rep u g = x ++ (p + e) :: q :: y ∧ w = x ++ p :: (q + e) :: y) ∨
      (rep u g = x ++ p :: (q + e) :: y ∧ w = x ++ (p + e) :: q :: y)) :
    Int.gcd (cycleDenominator w) (wordNumerator w) ∣ (cycleDenominator u).natAbs := by
  have H := gcd_dvd_of_rep_defect u x y p q e g hs hk hg h
  have h1 : Int.gcd (periodicFactor u.sum u.length g) (2 ^ e - 1) = 1 := by
    have h3 := three_not_dvd_periodicFactor u.sum hk g hg
    interval_cases e
    · simp
    · rw [show ((2 : ℤ) ^ 2 - 1) = ((3 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
      exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3))
  rwa [h1, mul_one] at H

end CollatzConjecture.PeriodicWordFactor
