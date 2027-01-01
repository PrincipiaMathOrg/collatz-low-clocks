import Mathlib

/-!
3-adic unit tower for the peel sequence.

Source part `lean-7a6d618d6052` (run52 paper lemma).
Hypotheses explicit: integers `b i`, naturals `g i ≥ 1`, and
`b i = 2^(g i) * b (i-1) - 3^(i-1)` for `1 ≤ i ≤ K`, with
`3 ∤ b 1`.  (Oddness of the `b i` is not needed for these
congruences and is not assumed.)

Proved: the general tower
`b k ≡ 2^(∑ i in Icc (m+1) k, g i) * b m [ZMOD 3^m]`
for `m ≤ k ≤ K`, specializing to

1. `3 ∤ b k` for `1 ≤ k ≤ K`, and
   `b k ≡ (-1)^(∑ i in Icc 2 k, g i) * b 1 [ZMOD 3]` (`k ≥ 2`);
2. `b k ≡ 2^(∑ i in Icc 3 k, g i) * b 2 [ZMOD 9]` (`k ≥ 3`);
3. `b k ≡ 2^(∑ i in Icc 4 k, g i) * b 3 [ZMOD 27]` (`k ≥ 4`);
4. `b k ≡ 2^(g k) * b (k-1) [ZMOD 3^(k-1)]` (`1 ≤ k ≤ K`).

Exclusion content: no peel term `b k` (`k ≥ 1`) is divisible
by 3, so any classification step requiring `3 ∣ b k` is
impossible; the 3-adic unit class is propagated exactly.
Finite `b 0` support, episode determinism, depth rigidity,
`b 0 = 2 mod 3 → g 1 = 2`, and census absences are NOT
claimed (finite/open only, per the part).  The u1
classification / predecessor bridge and both open Collatz
steps remain unproved.
-/

namespace CollatzConjecture.PeelThreeAdicTower

variable {b : ℕ → ℤ} {g : ℕ → ℕ} {K : ℕ}

/-- One peel step modulo `3^m` for `m < i`. -/
theorem step_mod (hrec : ∀ i, 1 ≤ i → i ≤ K →
      b i = 2 ^ (g i) * b (i - 1) - 3 ^ (i - 1))
    {m i : ℕ} (hmi : m < i) (hiK : i ≤ K) :
    b i ≡ 2 ^ (g i) * b (i - 1) [ZMOD 3 ^ m] := by
  have hi1 : 1 ≤ i := by omega
  rw [Int.modEq_iff_dvd]
  have hdiff : 2 ^ (g i) * b (i - 1) - b i = 3 ^ (i - 1) := by
    rw [hrec i hi1 hiK]; ring
  rw [hdiff]
  exact pow_dvd_pow 3 (by omega : m ≤ i - 1)

/-- General tower: `b k ≡ 2^(sum of g over (m, k]) * b m`
modulo `3^m`. -/
theorem tower (hrec : ∀ i, 1 ≤ i → i ≤ K →
      b i = 2 ^ (g i) * b (i - 1) - 3 ^ (i - 1))
    {m : ℕ} : ∀ k, m ≤ k → k ≤ K →
      b k ≡ 2 ^ (∑ i ∈ Finset.Icc (m + 1) k, g i) * b m [ZMOD 3 ^ m] := by
  intro k hmk
  induction k, hmk using Nat.le_induction with
  | base =>
      intro _
      simp
  | succ k hmk ih =>
      intro hkK
      have hkK' : k ≤ K := by omega
      have ih' := ih hkK'
      have hstep := step_mod hrec (m := m) (i := k + 1) (by omega) hkK
      have hsum : (∑ i ∈ Finset.Icc (m + 1) (k + 1), g i) =
          (∑ i ∈ Finset.Icc (m + 1) k, g i) + g (k + 1) :=
        Finset.sum_Icc_succ_top (by omega) _
      rw [hsum, pow_add]
      have hmul := ih'.mul_left (2 ^ g (k + 1))
      -- hstep : b (k+1) ≡ 2^(g (k+1)) * b k ; b k index: (k+1)-1 = k
      simp only [Nat.add_sub_cancel] at hstep
      refine hstep.trans ?_
      calc 2 ^ g (k + 1) * b k
          ≡ 2 ^ g (k + 1) *
              (2 ^ (∑ i ∈ Finset.Icc (m + 1) k, g i) * b m) [ZMOD 3 ^ m] := hmul
        _ = 2 ^ (∑ i ∈ Finset.Icc (m + 1) k, g i) * 2 ^ g (k + 1) * b m := by
            ring

/-- (4) Single-step form modulo `3^(k-1)`. -/
theorem step_mod_pred (hrec : ∀ i, 1 ≤ i → i ≤ K →
      b i = 2 ^ (g i) * b (i - 1) - 3 ^ (i - 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    b k ≡ 2 ^ (g k) * b (k - 1) [ZMOD 3 ^ (k - 1)] :=
  step_mod hrec (by omega) hkK

/-- (1a) `3 ∤ b k` for `1 ≤ k ≤ K`. -/
theorem three_not_dvd (hrec : ∀ i, 1 ≤ i → i ≤ K →
      b i = 2 ^ (g i) * b (i - 1) - 3 ^ (i - 1))
    (hb1 : ¬ (3 : ℤ) ∣ b 1) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    ¬ (3 : ℤ) ∣ b k := by
  have htow := tower hrec (m := 1) k hk1 hkK
  intro hdvd
  -- b k ≡ 2^S * b 1 (mod 3), and 3 ∣ b k, so 3 ∣ 2^S * b 1
  have hmod : (2 : ℤ) ^ (∑ i ∈ Finset.Icc 2 k, g i) * b 1 ≡ 0 [ZMOD 3] := by
    have h0 : b k ≡ 0 [ZMOD 3] := by
      rw [Int.modEq_zero_iff_dvd]; exact hdvd
    have htow' : b k ≡ 2 ^ (∑ i ∈ Finset.Icc 2 k, g i) * b 1 [ZMOD 3] := by
      simpa using htow
    exact htow'.symm.trans h0
  rw [Int.modEq_zero_iff_dvd] at hmod
  have hprime : Prime (3 : ℤ) := by norm_num
  rcases (hprime.dvd_mul.mp hmod) with h | h
  · exact absurd (hprime.dvd_of_dvd_pow h) (by norm_num)
  · exact hb1 h

/-- (1b) Sign form modulo 3 for `k ≥ 2`. -/
theorem mod_three_sign (hrec : ∀ i, 1 ≤ i → i ≤ K →
      b i = 2 ^ (g i) * b (i - 1) - 3 ^ (i - 1))
    {k : ℕ} (hk2 : 2 ≤ k) (hkK : k ≤ K) :
    b k ≡ (-1) ^ (∑ i ∈ Finset.Icc 2 k, g i) * b 1 [ZMOD 3] := by
  have htow := tower hrec (m := 1) k (by omega) hkK
  have htow' : b k ≡ 2 ^ (∑ i ∈ Finset.Icc 2 k, g i) * b 1 [ZMOD 3] := by
    simpa using htow
  refine htow'.trans ?_
  have h2 : (2 : ℤ) ≡ -1 [ZMOD 3] := by decide
  exact (h2.pow _).mul_right _

/-- (2) Mod 9 tower for `k ≥ 3`. -/
theorem mod_nine (hrec : ∀ i, 1 ≤ i → i ≤ K →
      b i = 2 ^ (g i) * b (i - 1) - 3 ^ (i - 1))
    {k : ℕ} (hk3 : 3 ≤ k) (hkK : k ≤ K) :
    b k ≡ 2 ^ (∑ i ∈ Finset.Icc 3 k, g i) * b 2 [ZMOD 9] := by
  have htow := tower hrec (m := 2) k (by omega) hkK
  norm_num at htow ⊢
  exact htow

/-- (3) Mod 27 tower for `k ≥ 4`. -/
theorem mod_twentyseven (hrec : ∀ i, 1 ≤ i → i ≤ K →
      b i = 2 ^ (g i) * b (i - 1) - 3 ^ (i - 1))
    {k : ℕ} (hk4 : 4 ≤ k) (hkK : k ≤ K) :
    b k ≡ 2 ^ (∑ i ∈ Finset.Icc 4 k, g i) * b 3 [ZMOD 27] := by
  have htow := tower hrec (m := 3) k (by omega) hkK
  norm_num at htow ⊢
  exact htow

end CollatzConjecture.PeelThreeAdicTower
