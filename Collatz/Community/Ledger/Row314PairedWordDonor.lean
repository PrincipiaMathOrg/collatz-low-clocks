import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

/-!
Paired-word donor constant lemma (findings n-a2495782a1, building on
n-2482ee921c; kolpakovalexander/Anton Jacobi ray0 donors, kelvinleung
Source-density context).

Plain significance: verification/formalization of a necessary receipt
for every slope<=1 ray0 SupportCover cylinder. Not a new mechanism,
no callback discharged. If a donor `d` on an affine cylinder satisfies
`T^K d = B` and `T^K' (9d-1) = 9B-1` with word affine forms
`2^K B = 3^s d + C`, `2^K' (9B-1) = 3^s' (9d-1) + C'`, then the two
arms force the same clock and odd count `K = K'`, `s = s'`, and the
paired constant `C' = 9C + 3^s - 2^K`. Also, a ray0 donor word
determines the buyer parameter `q` modulo `3^(s+5)` for
`B = 82 + 576q`, given the donor residue modulo `3^7`.
-/

namespace CollatzConjecture.Row314PairedWordDonor

/-- Unique factorization for the two primes in a shortcut word slope:
`2^K * 3^s = 2^K' * 3^s'` forces `K = K'` and `s = s'`. -/
theorem pow23_inj {K K' s s' : ℕ}
    (h : 2 ^ K * 3 ^ s = 2 ^ K' * 3 ^ s') : K = K' ∧ s = s' := by
  have hK : K = K' := by
    rcases lt_trichotomy K K' with hlt | heq | hgt
    · exfalso
      obtain ⟨r, hr⟩ : ∃ r, K' = K + (r + 1) := ⟨K' - K - 1, by omega⟩
      rw [hr, pow_add] at h
      have hcancel : 3 ^ s = 2 ^ (r + 1) * 3 ^ s' := by
        apply Nat.mul_left_cancel (n := 2 ^ K) (by positivity)
        linear_combination h
      have hodd : Odd (3 ^ s) := Odd.pow (by decide)
      rw [hcancel] at hodd
      obtain ⟨a, ha⟩ := hodd
      have : 2 ^ (r + 1) * 3 ^ s' = 2 * (2 ^ r * 3 ^ s') := by
        rw [pow_succ]; ring
      omega
    · exact heq
    · exfalso
      obtain ⟨r, hr⟩ : ∃ r, K = K' + (r + 1) := ⟨K - K' - 1, by omega⟩
      rw [hr, pow_add] at h
      have hcancel : 2 ^ (r + 1) * 3 ^ s = 3 ^ s' := by
        apply Nat.mul_left_cancel (n := 2 ^ K') (by positivity)
        linear_combination h
      have hodd : Odd (3 ^ s') := Odd.pow (by decide)
      rw [← hcancel] at hodd
      obtain ⟨a, ha⟩ := hodd
      have : 2 ^ (r + 1) * 3 ^ s = 2 * (2 ^ r * 3 ^ s) := by
        rw [pow_succ]; ring
      omega
  subst hK
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy s s' with hlt | heq | hgt
  · exfalso
    obtain ⟨r, hr⟩ : ∃ r, s' = s + (r + 1) := ⟨s' - s - 1, by omega⟩
    rw [hr, pow_add] at h
    have hcancel : 2 ^ K = 2 ^ K * 3 ^ (r + 1) := by
      apply Nat.mul_left_cancel (n := 3 ^ s) (by positivity)
      linear_combination h
    have hdvd : 3 ∣ 2 ^ K := by
      refine ⟨2 ^ K * 3 ^ r, ?_⟩
      calc 2 ^ K = 2 ^ K * 3 ^ (r + 1) := hcancel
        _ = 3 * (2 ^ K * 3 ^ r) := by rw [pow_succ]; ring
    have hcop : Nat.Coprime (2 ^ K) 3 :=
      Nat.Coprime.pow_left K (by decide)
    have : 3 ∣ 1 := hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd)
    omega
  · exact heq
  · exfalso
    obtain ⟨r, hr⟩ : ∃ r, s = s' + (r + 1) := ⟨s - s' - 1, by omega⟩
    rw [hr, pow_add] at h
    have hcancel : 2 ^ K * 3 ^ (r + 1) = 2 ^ K := by
      apply Nat.mul_left_cancel (n := 3 ^ s') (by positivity)
      linear_combination h
    have hdvd : 3 ∣ 2 ^ K := by
      refine ⟨2 ^ K * 3 ^ r, ?_⟩
      calc 2 ^ K = 2 ^ K * 3 ^ (r + 1) := hcancel.symm
        _ = 3 * (2 ^ K * 3 ^ r) := by rw [pow_succ]; ring
    have hcop : Nat.Coprime (2 ^ K) 3 :=
      Nat.Coprime.pow_left K (by decide)
    have : 3 ∣ 1 := hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd)
    omega

/-- Paired-word donor constant lemma. On an affine cylinder
`d = d0 + M * t` (`M > 0`) with buyer `B t`, if both arms have word
affine forms for every `t`, then the clocks and odd counts agree and
the paired constant is forced. -/
theorem paired_word_constant {K K' s s' d0 M : ℕ} {C C' : ℤ}
    {B : ℕ → ℤ} (hM : 0 < M)
    (h1 : ∀ t : ℕ, (2 : ℤ) ^ K * B t
      = 3 ^ s * ((d0 + M * t : ℕ) : ℤ) + C)
    (h2 : ∀ t : ℕ, (2 : ℤ) ^ K' * (9 * B t - 1)
      = 3 ^ s' * (9 * ((d0 + M * t : ℕ) : ℤ) - 1) + C') :
    K = K' ∧ s = s' ∧ C' = 9 * C + 3 ^ s - 2 ^ K := by
  have hd1 : (2 : ℤ) ^ K * (B 1 - B 0) = 3 ^ s * M := by
    have a := h1 1
    have b := h1 0
    push_cast at a b
    linear_combination a - b
  have hd2 : (2 : ℤ) ^ K' * (B 1 - B 0) = 3 ^ s' * M := by
    have a := h2 1
    have b := h2 0
    push_cast at a b
    have hd2' : 9 * ((2 : ℤ) ^ K' * (B 1 - B 0)) = 9 * (3 ^ s' * M) := by
      linear_combination a - b
    exact mul_left_cancel₀ (by norm_num) hd2'
  have hslope : ((2 : ℤ) ^ K' * 3 ^ s) * M = ((2 : ℤ) ^ K * 3 ^ s') * M := by
    linear_combination -(2 : ℤ) ^ K' * hd1 + (2 : ℤ) ^ K * hd2
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hM)
  have hslope' : (2 : ℤ) ^ K' * 3 ^ s = (2 : ℤ) ^ K * 3 ^ s' :=
    mul_right_cancel₀ hM' hslope
  have hnat : 2 ^ K' * 3 ^ s = 2 ^ K * 3 ^ s' := by
    exact_mod_cast hslope'
  obtain ⟨hK, hs⟩ := pow23_inj hnat
  subst hK
  subst hs
  refine ⟨rfl, rfl, ?_⟩
  have a := h1 0
  have b := h2 0
  push_cast at a b
  linear_combination 9 * a - b

/-- A ray0 donor word determines `q` modulo `3^(s+5)` for
`B = 82 + 576q`, given the donor residue modulo `3^7`: two solutions
with the same word data and congruent donors have congruent `q`. -/
theorem q_modEq_of_donor {K s : ℕ} {C q q' d d' : ℤ}
    (h : (2 : ℤ) ^ K * (82 + 576 * q) = 3 ^ s * d + C)
    (h' : (2 : ℤ) ^ K * (82 + 576 * q') = 3 ^ s * d' + C)
    (hd : d ≡ d' [ZMOD 3 ^ 7]) :
    q ≡ q' [ZMOD 3 ^ (s + 5)] := by
  rw [Int.modEq_iff_dvd] at hd ⊢
  obtain ⟨r, hr⟩ := hd
  obtain ⟨r, hr⟩ : ∃ r : ℤ, d - d' = 3 ^ 7 * r := ⟨-r, by linear_combination -hr⟩
  have hsub : (2 : ℤ) ^ (K + 6) * (3 ^ 2 * (q - q'))
      = 3 ^ 2 * (3 ^ (s + 5) * r) := by
    have : (2 : ℤ) ^ K * (576 * (q - q')) = 3 ^ s * (d - d') := by
      linear_combination h - h'
    rw [hr] at this
    linear_combination this
  have hcancel : (2 : ℤ) ^ (K + 6) * (q - q') = 3 ^ (s + 5) * r := by
    apply mul_left_cancel₀ (a := (3 : ℤ) ^ 2) (by norm_num)
    linear_combination hsub
  have hdvd : (3 : ℤ) ^ (s + 5) ∣ (2 : ℤ) ^ (K + 6) * (q - q') :=
    ⟨r, hcancel⟩
  have hcop : IsCoprime ((3 : ℤ) ^ (s + 5)) ((2 : ℤ) ^ (K + 6)) :=
    IsCoprime.pow (⟨1, -1, by norm_num⟩ : IsCoprime (3 : ℤ) 2)
  have hfin : (3 : ℤ) ^ (s + 5) ∣ q - q' :=
    IsCoprime.dvd_of_dvd_mul_left hcop hdvd
  rwa [← dvd_neg, neg_sub] at hfin

#print axioms pow23_inj
#print axioms paired_word_constant
#print axioms q_modEq_of_donor

end CollatzConjecture.Row314PairedWordDonor
