-- Centre3785.lean
-- Formalization of n-2add65e10a for lean-58d431e137ba: the centre-3785
-- dyadic family F_j(t) = 3785 + 9*2^(j-1)*(2t+1) (j >= 14) under the
-- accelerated Collatz map T(x) = x/2 (x even), (3x+1)/2 (x odd):
-- congruences mod 9/288/576, no uniform return to 82 mod 288 (parity
-- locking perturbation + finite centre-orbit check), and the affine gate
-- A(x) = (x + 11355)/2 onto the 7570-centre level (j-1) family with
-- descent alpha = 1/2.
import Mathlib

namespace CollatzConjecture.Centre3785

/-- The accelerated Collatz map of n-2add65e10a. -/
def Taux (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The centre-3785 dyadic family `F_j(t) = 3785 + 9 * 2^(j-1) * (2t+1)`. -/
def Ffam (j t : ℕ) : ℕ := 3785 + 9 * 2 ^ (j - 1) * (2 * t + 1)

/-- The 7570-centre family at level `j - 1`:
`G(s) = 7570 + 9 * 2^(j-2) * (2s+1)` (n-2add65e10a sec. 4). -/
def Gfam (j s : ℕ) : ℕ := 7570 + 9 * 2 ^ (j - 2) * (2 * s + 1)

/-- The centre orbit `c'_k = T^k(3785)`. -/
def centre (k : ℕ) : ℕ := Taux^[k] 3785

/-- Number of odd terms among the first `k` iterates of `c`. -/
def oddCountFrom (c k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (if (Taux^[i] c) % 2 = 1 then 1 else 0)

theorem fam_mod_nine (j t : ℕ) : Ffam j t % 9 = 5 := by
  have h : Ffam j t = 3785 + 9 * (2 ^ (j - 1) * (2 * t + 1)) := by
    unfold Ffam; ring
  rw [h]
  omega

theorem fam_mod_288 (j t : ℕ) (hj : 14 ≤ j) : Ffam j t % 288 = 41 := by
  have hdvd : (2 : ℕ) ^ 5 ∣ 2 ^ (j - 1) := pow_dvd_pow 2 (by omega)
  obtain ⟨u, hu⟩ := hdvd
  have hF : Ffam j t = 3785 + 288 * (u * (2 * t + 1)) := by
    unfold Ffam; rw [hu]; ring
  rw [hF]
  omega

theorem fam_mod_576 (j t : ℕ) (hj : 14 ≤ j) : Ffam j t % 576 = 329 := by
  have hdvd : (2 : ℕ) ^ 6 ∣ 2 ^ (j - 1) := pow_dvd_pow 2 (by omega)
  obtain ⟨u, hu⟩ := hdvd
  have hF : Ffam j t = 3785 + 576 * (u * (2 * t + 1)) := by
    unfold Ffam; rw [hu]; ring
  rw [hF]
  omega

theorem Taux_add_even_mul (a D : ℕ) :
    Taux (a + 2 * D) = Taux a + (if a % 2 = 0 then D else 3 * D) := by
  by_cases ha : a % 2 = 0
  · have h1 : (a + 2 * D) % 2 = 0 := by omega
    unfold Taux
    rw [if_pos h1, if_pos ha, if_pos ha]
    omega
  · have h1 : ¬ (a + 2 * D) % 2 = 0 := by omega
    unfold Taux
    rw [if_neg h1, if_neg ha, if_neg ha]
    omega

theorem oddCountFrom_succ (c k : ℕ) :
    oddCountFrom c (k + 1)
      = oddCountFrom c k + (if (Taux^[k] c) % 2 = 1 then 1 else 0) := by
  unfold oddCountFrom
  rw [Finset.sum_range_succ]

/-- Parity locking (perturbation formula of n-2add65e10a sec. 2, generalized
to an arbitrary starting point `c` and perturbation `2^m * s`): for
`i ≤ m`, the iterate of `c + 2^m * s` differs from the iterate of `c` by
`3^(odd count) * 2^(m-i) * s`. -/
theorem locking (m c s : ℕ) : ∀ i : ℕ, i ≤ m →
    Taux^[i] (c + 2 ^ m * s)
      = Taux^[i] c + 3 ^ (oddCountFrom c i) * (2 ^ (m - i) * s) := by
  intro i
  induction i with
  | zero =>
      intro _
      simp [oddCountFrom]
  | succ i ih =>
      intro hi
      have hi' : i ≤ m := by omega
      have ih' := ih hi'
      have hpow : 2 ^ (m - i) = 2 * 2 ^ (m - i - 1) := by
        conv_lhs => rw [show m - i = (m - i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have hsub : m - (i + 1) = m - i - 1 := by omega
      have h2eq : 3 ^ oddCountFrom c i * (2 * 2 ^ (m - i - 1) * s)
          = 2 * (3 ^ oddCountFrom c i * (2 ^ (m - i - 1) * s)) := by ring
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih',
        oddCountFrom_succ, hsub, hpow, h2eq, Taux_add_even_mul]
      by_cases ha : (Taux^[i] c) % 2 = 0
      · have h1 : ¬ (Taux^[i] c) % 2 = 1 := by omega
        rw [if_pos ha, if_neg h1, add_zero]
      · have h1 : (Taux^[i] c) % 2 = 1 := by omega
        rw [if_neg ha, if_pos h1]
        have h3eq : 3 ^ oddCountFrom c i * 3 * (2 ^ (m - i - 1) * s)
            = 3 * (3 ^ oddCountFrom c i * (2 ^ (m - i - 1) * s)) := by ring
        rw [pow_succ, h3eq]

set_option maxRecDepth 16384 in
theorem centre85 : centre 85 = 1 := by decide

set_option maxRecDepth 16384 in
theorem centre_absent_small :
    ∀ k < 86, centre k % 288 ≠ 82 ∧ centre k % 288 ≠ 226 := by decide

theorem centre_cycle (m : ℕ) : centre (85 + m) = 1 ∨ centre (85 + m) = 2 := by
  induction m with
  | zero => exact Or.inl centre85
  | succ m ih =>
      have e : centre (85 + (m + 1)) = Taux (centre (85 + m)) := by
        unfold centre
        rw [show 85 + (m + 1) = (85 + m) + 1 by omega,
          Function.iterate_succ_apply']
      rw [e]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)

theorem centre_absent (k : ℕ) :
    centre k % 288 ≠ 82 ∧ centre k % 288 ≠ 226 := by
  by_cases hk : k < 86
  · exact centre_absent_small k hk
  · obtain ⟨m, rfl⟩ : ∃ m, k = 85 + m := ⟨k - 85, by omega⟩
    rcases centre_cycle m with h | h <;> rw [h] <;> decide

/-- Perturbation corollary at the centre `3785` (n-2add65e10a sec. 2):
for `k ≤ j - 1`, `T^k(F_j(t)) = centre_k + 3^(odd count of centre at k)
* 2^(j-1-k) * 9 * (2t+1)`. -/
theorem perturbation (j t k : ℕ) (hk : k ≤ j - 1) :
    Taux^[k] (Ffam j t)
      = centre k
        + 3 ^ (oddCountFrom 3785 k) * (2 ^ (j - 1 - k) * (9 * (2 * t + 1))) := by
  have hF : Ffam j t = 3785 + 2 ^ (j - 1) * (9 * (2 * t + 1)) := by
    unfold Ffam; ring
  rw [hF]
  exact locking (j - 1) 3785 (9 * (2 * t + 1)) k hk

/-- The affine gate `A(x) = (x + 11355) / 2` maps `F_j(t)` onto the
7570-centre family at level `j - 1` with the same parameter `t`
(n-2add65e10a sec. 4). -/
theorem gate_map (j t : ℕ) (hj : 2 ≤ j) :
    (Ffam j t + 11355) / 2 = Gfam j t := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  unfold Ffam Gfam
  have e1 : j' + 2 - 1 = j' + 1 := by omega
  have e2 : j' + 2 - 2 = j' := by omega
  rw [e1, e2, pow_succ]
  have hnum : 3785 + 9 * (2 ^ j' * 2) * (2 * t + 1) + 11355
      = 2 * (7570 + 9 * 2 ^ j' * (2 * t + 1)) := by ring
  rw [hnum]
  omega

/-- Gate descent `alpha = 1/2` on the family: `A(F_j(t)) < F_j(t)` for
`j ≥ 14` (indeed `F_j(t) ≥ 77513` at `j = 14`, `t = 0`). -/
theorem gate_descent (j t : ℕ) (hj : 14 ≤ j) :
    (Ffam j t + 11355) / 2 < Ffam j t := by
  rw [gate_map j t (by omega)]
  unfold Ffam Gfam
  have hpow : (2 : ℕ) ^ (j - 1) = 2 * 2 ^ (j - 2) := by
    have e : j - 1 = (j - 2) + 1 := by omega
    rw [e, pow_succ, mul_comm]
  have e2 : 9 * (2 * 2 ^ (j - 2)) * (2 * t + 1)
      = 2 * (9 * 2 ^ (j - 2) * (2 * t + 1)) := by ring
  have hge : (4096 : ℕ) ≤ 2 ^ (j - 2) := by
    calc (4096 : ℕ) = 2 ^ 12 := by norm_num
    _ ≤ 2 ^ (j - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hA : 36864 ≤ 9 * 2 ^ (j - 2) * (2 * t + 1) := by
    calc (36864 : ℕ) = (9 * 4096) * 1 := by norm_num
    _ ≤ (9 * 2 ^ (j - 2)) * (2 * t + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 9 hge) (by omega)
  rw [hpow, e2]
  omega

/-- Main result (n-2add65e10a sec. 5): for `j ≥ 14` there is no `k` with
`T^k(F_j(t)) ≡ 82 (mod 288)` uniformly in `t`. Three regimes: uniform
`k ≤ j - 6` (perturbation `≡ 0`), boundary `k = j - 5` (perturbation
`≡ 144`, centre residue would be `226`), and non-uniform `k ≥ j - 4`
(parity locking comparisons `t = 0` vs `t = 1` resp. `t = 2^(k-j)`). -/
theorem no_uniform_return (j : ℕ) (hj : 14 ≤ j) (k : ℕ) :
    ¬ ∀ t : ℕ, (Taux^[k] (Ffam j t)) % 288 = 82 := by
  intro hUnif
  by_cases hk1 : k ≤ j - 6
  · have h0 := hUnif 0
    rw [perturbation j 0 k (by omega)] at h0
    have hdvd : (2 : ℕ) ^ 5 ∣ 2 ^ (j - 1 - k) := pow_dvd_pow 2 (by omega)
    obtain ⟨u, hu⟩ := hdvd
    have hdiff : 3 ^ oddCountFrom 3785 k * (2 ^ (j - 1 - k) * (9 * (2 * 0 + 1)))
        = 288 * (3 ^ oddCountFrom 3785 k * u) := by
      rw [hu]; ring
    rw [hdiff] at h0
    have hc := (centre_absent k).1
    omega
  · by_cases hk2 : k = j - 5
    · have h0 := hUnif 0
      rw [perturbation j 0 k (by omega)] at h0
      have hodd : (3 : ℕ) ^ (oddCountFrom 3785 k) % 2 = 1 := by
        rw [Nat.pow_mod]; simp
      obtain ⟨s, hs⟩ : ∃ s, 3 ^ (oddCountFrom 3785 k) = 2 * s + 1 :=
        ⟨3 ^ (oddCountFrom 3785 k) / 2, by omega⟩
      have hdiff : 3 ^ oddCountFrom 3785 k * (2 ^ (j - 1 - k) * (9 * (2 * 0 + 1)))
          = 288 * s + 144 := by
        have e4 : j - 1 - k = 4 := by omega
        rw [e4, hs]; ring
      rw [hdiff] at h0
      have hc := (centre_absent k).2
      omega
    · have hk3 : j - 4 ≤ k := by omega
      by_cases hk4 : k < j
      · obtain ⟨d, rfl⟩ : ∃ d, j = k + d := ⟨j - k, by omega⟩
        have h01 := hUnif 0
        have h11 := hUnif 1
        have hFeq : Ffam (k + d) 1 = Ffam (k + d) 0 + 2 ^ (k + d) * 9 := by
          have epow : (2 : ℕ) ^ (k + d - 1) * 2 = 2 ^ (k + d) := by
            conv_rhs => rw [show k + d = (k + d - 1) + 1 by omega]
            rw [pow_succ]
          calc Ffam (k + d) 1
              = 3785 + 9 * 2 ^ (k + d - 1) * (2 * 1) + 9 * 2 ^ (k + d - 1) := by
                unfold Ffam; ring
          _ = 3785 + 2 ^ (k + d) * 9 + 9 * 2 ^ (k + d - 1) := by
                rw [show 9 * 2 ^ (k + d - 1) * (2 * 1) = 2 ^ (k + d) * 9 from by
                  rw [← epow]; ring]
          _ = Ffam (k + d) 0 + 2 ^ (k + d) * 9 := by
                unfold Ffam; ring
        have hlock := locking (k + d) (Ffam (k + d) 0) 9 k (by omega)
        rw [← hFeq] at hlock
        simp only [Nat.add_sub_cancel_left] at hlock
        rw [hlock] at h11
        have hodd2 : (3 : ℕ) ^ (oddCountFrom (Ffam (k + d) 0) k) % 2 = 1 := by
          rw [Nat.pow_mod]; simp
        obtain ⟨s, hs⟩ : ∃ s, 3 ^ (oddCountFrom (Ffam (k + d) 0) k) = 2 * s + 1 :=
          ⟨3 ^ (oddCountFrom (Ffam (k + d) 0) k) / 2, by omega⟩
        rw [hs] at h11
        have hd1 : 1 ≤ d := by omega
        have hd4 : d ≤ 4 := by omega
        interval_cases d
        · have hdeq : (2 * s + 1) * (2 ^ 1 * 9) = 36 * s + 18 := by ring
          rw [hdeq] at h11; omega
        · have hdeq : (2 * s + 1) * (2 ^ 2 * 9) = 72 * s + 36 := by ring
          rw [hdeq] at h11; omega
        · have hdeq : (2 * s + 1) * (2 ^ 3 * 9) = 144 * s + 72 := by ring
          rw [hdeq] at h11; omega
        · have hdeq : (2 * s + 1) * (2 ^ 4 * 9) = 288 * s + 144 := by ring
          rw [hdeq] at h11; omega
      · have h01 := hUnif 0
        have h11 := hUnif (2 ^ (k - j))
        have hFeq2 : Ffam j (2 ^ (k - j)) = Ffam j 0 + 2 ^ k * 9 := by
          have epow : (2 : ℕ) ^ (j - 1) * (2 * 2 ^ (k - j)) = 2 ^ k := by
            have e1 : (2 : ℕ) * 2 ^ (k - j) = 2 ^ (k - j + 1) := by
              rw [pow_succ]; ring
            rw [e1, ← pow_add]
            congr 1
            omega
          calc Ffam j (2 ^ (k - j))
              = 3785 + 9 * 2 ^ (j - 1) * (2 * 2 ^ (k - j)) + 9 * 2 ^ (j - 1) := by
                unfold Ffam; ring
          _ = 3785 + 2 ^ k * 9 + 9 * 2 ^ (j - 1) := by
                rw [show 9 * 2 ^ (j - 1) * (2 * 2 ^ (k - j)) = 2 ^ k * 9 from by
                  rw [← epow]; ring]
          _ = Ffam j 0 + 2 ^ k * 9 := by
                unfold Ffam; ring
        have hlock := locking k (Ffam j 0) 9 k (le_refl k)
        rw [← hFeq2] at hlock
        simp only [Nat.sub_self, pow_zero, one_mul] at hlock
        rw [hlock] at h11
        have hodd2 : (3 : ℕ) ^ (oddCountFrom (Ffam j 0) k) % 2 = 1 := by
          rw [Nat.pow_mod]; simp
        obtain ⟨s, hs⟩ : ∃ s, 3 ^ (oddCountFrom (Ffam j 0) k) = 2 * s + 1 :=
          ⟨3 ^ (oddCountFrom (Ffam j 0) k) / 2, by omega⟩
        rw [hs] at h11
        omega

end CollatzConjecture.Centre3785
