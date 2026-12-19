import Mathlib

/-! Centre perturbation bound (delegate lean-2045c9b84988,
thinking-g a178, auditor GAP n-badbcc1442). Abstract finite-state
algebra. TV convention: TV(mu,nu) = (1/2) * sum_i |mu i - nu i|.
Oscillation hypothesis: |f i - f j| <= O for all i j (equivalent to
max f - min f <= O on a nonempty state space). The m-step mean is
mu P^m f := sum_i mu i * ((act P)^[m] f) i where
(act P g) i = sum_j P i j * g j. Persistence is NOT established. -/

namespace CollatzConjecture.CentrePerturbation

open Finset

/-- One-step kernel action on functions. -/
noncomputable def act {n : Nat} (P : Fin n -> Fin n -> Real)
    (g : Fin n -> Real) : Fin n -> Real :=
  fun i => ∑ j, P i j * g j

/-- Initial-law bound: probability vectors at half-L1 distance
at most d0 differ on an O-oscillation function by at most d0 * O. -/
theorem prob_diff_le {n : Nat} {mu nu g : Fin n -> Real} {d0 O : Real}
    (hmu : ∀ i, 0 ≤ mu i) (hnu : ∀ i, 0 ≤ nu i)
    (hmu1 : ∑ i, mu i = 1) (hnu1 : ∑ i, nu i = 1)
    (hTV : (∑ i, |mu i - nu i|) / 2 ≤ d0)
    (hosc : ∀ i j, |g i - g j| ≤ O) (hO : 0 ≤ O) :
    |(∑ i, mu i * g i) - ∑ i, nu i * g i| ≤ d0 * O := by
  have hd0 : 0 ≤ d0 :=
    (div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (by norm_num)).trans hTV
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
    obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    set c : Real := (g a + g b) / 2 with hc
    have hab : g a - g b ≤ O := by
      have h := hosc a b
      rw [abs_le] at h
      linarith [hb a (Finset.mem_univ a)]
    have hgc : ∀ k, |g k - c| ≤ O / 2 := by
      intro k
      have h1 : g k ≤ g a := ha k (Finset.mem_univ k)
      have h2 : g b ≤ g k := hb k (Finset.mem_univ k)
      rw [abs_le]
      constructor <;> linarith
    have hdiff : (∑ i, mu i * g i) - ∑ i, nu i * g i
        = ∑ i, (mu i - nu i) * (g i - c) := by
      have hterm : ∀ i : Fin n, (mu i - nu i) * (g i - c)
          = mu i * g i - nu i * g i - c * (mu i - nu i) := fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i),
        Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hmu1, hnu1]
      simp
    rw [hdiff]
    calc |∑ i, (mu i - nu i) * (g i - c)|
        ≤ ∑ i, |(mu i - nu i) * (g i - c)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |mu i - nu i| * (O / 2) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hgc i) (abs_nonneg _)
      _ = (∑ i, |mu i - nu i|) * (O / 2) := by
          rw [Finset.sum_mul]
      _ ≤ d0 * O := by
          have hsum : (∑ i, |mu i - nu i|) ≤ 2 * d0 := by linarith [hTV]
          have hprod := mul_le_mul_of_nonneg_right hsum
            (show (0 : Real) ≤ O / 2 by linarith [hO])
          linarith [hprod]
  · have hempty : (Finset.univ : Finset (Fin n)) = ∅ :=
      Finset.eq_empty_of_forall_notMem (fun i _ => hn ⟨i⟩)
    rw [hempty]
    simp [mul_nonneg hd0 hO]

/-- Row-stochastic action preserves oscillation. -/
theorem osc_act {n : Nat} {P : Fin n -> Fin n -> Real} {g : Fin n -> Real}
    {O : Real}
    (hP : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (hosc : ∀ i j, |g i - g j| ≤ O) (hO : 0 ≤ O) :
    ∀ i j, |act P g i - act P g j| ≤ O := by
  intro i j
  have hTV : (∑ k, |P i k - P j k|) / 2 ≤ 1 := by
    have h1 : ∑ k, |P i k - P j k| ≤ ∑ k, (P i k + P j k) := by
      apply Finset.sum_le_sum
      intro k _
      calc |P i k - P j k| ≤ |P i k| + |P j k| := abs_sub _ _
        _ = P i k + P j k := by
            rw [abs_of_nonneg (hP i k), abs_of_nonneg (hP j k)]
    rw [Finset.sum_add_distrib, hP1 i, hP1 j] at h1
    linarith
  have h := prob_diff_le (mu := P i) (nu := P j) (g := g) (d0 := 1) (O := O)
    (fun k => hP i k) (fun k => hP j k) (hP1 i) (hP1 j) hTV hosc hO
  simpa [act] using h

/-- Sup-norm contraction of one kernel step. -/
theorem act_sub_le {n : Nat} {P : Fin n -> Fin n -> Real}
    {F G : Fin n -> Real} {B : Real}
    (hP : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, ∑ j, P i j = 1)
    (hB : ∀ k, |F k - G k| ≤ B) (i : Fin n) :
    |act P F i - act P G i| ≤ B := by
  have hdiff : act P F i - act P G i = ∑ j, P i j * (F j - G j) := by
    rw [act, act, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hdiff]
  calc |∑ j, P i j * (F j - G j)|
      ≤ ∑ j, |P i j * (F j - G j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, P i j * B := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hP i j)]
        exact mul_le_mul_of_nonneg_left (hB j) (hP i j)
    _ = B := by rw [← Finset.sum_mul, hP1 i, one_mul]

/-- Centre perturbation bound: initial-law TV plus m times per-step
row TV, times oscillation. -/
theorem centre_perturbation {n : Nat}
    {mu nu f : Fin n -> Real} {P Q : Fin n -> Fin n -> Real}
    {d0 eps O : Real} (m : Nat)
    (hmu : ∀ i, 0 ≤ mu i) (hnu : ∀ i, 0 ≤ nu i)
    (hmu1 : ∑ i, mu i = 1) (hnu1 : ∑ i, nu i = 1)
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hP1 : ∀ i, ∑ j, P i j = 1) (hQ1 : ∀ i, ∑ j, Q i j = 1)
    (hTV : (∑ i, |mu i - nu i|) / 2 ≤ d0)
    (hrow : ∀ i, (∑ j, |P i j - Q i j|) / 2 ≤ eps)
    (hosc : ∀ i j, |f i - f j| ≤ O) (hO : 0 ≤ O) (heps : 0 ≤ eps) :
    |(∑ i, mu i * ((act P)^[m] f) i) - ∑ i, nu i * ((act Q)^[m] f) i|
      ≤ (d0 + m * eps) * O := by
  have key : ∀ m : Nat,
      (∀ i j, |((act P)^[m] f) i - ((act P)^[m] f) j| ≤ O)
      ∧ (∀ i j, |((act Q)^[m] f) i - ((act Q)^[m] f) j| ≤ O)
      ∧ ∀ i, |((act P)^[m] f) i - ((act Q)^[m] f) i| ≤ m * eps * O := by
    intro m
    induction m with
    | zero =>
        refine ⟨hosc, hosc, fun i => ?_⟩
        simp [mul_nonneg heps hO]
    | succ m ih =>
        obtain ⟨ihP, ihQ, ihd⟩ := ih
        have hstepP : (act P)^[m + 1] f = act P ((act P)^[m] f) :=
          Function.iterate_succ_apply' _ _ _
        have hstepQ : (act Q)^[m + 1] f = act Q ((act Q)^[m] f) :=
          Function.iterate_succ_apply' _ _ _
        refine ⟨?_, ?_, fun i => ?_⟩
        · rw [hstepP]; exact osc_act hP hP1 ihP hO
        · rw [hstepQ]; exact osc_act hQ hQ1 ihQ hO
        · rw [hstepP, hstepQ]
          have h1 : |act P ((act P)^[m] f) i - act P ((act Q)^[m] f) i|
              ≤ m * eps * O := act_sub_le hP hP1 ihd i
          have h2 : |act P ((act Q)^[m] f) i - act Q ((act Q)^[m] f) i|
              ≤ eps * O := by
            have h := prob_diff_le (mu := P i) (nu := Q i)
              (g := (act Q)^[m] f) (d0 := eps) (O := O)
              (fun k => hP i k) (fun k => hQ i k) (hP1 i) (hQ1 i)
              (hrow i) ihQ hO
            simpa [act] using h
          have htri : |act P ((act P)^[m] f) i - act Q ((act Q)^[m] f) i|
              ≤ |act P ((act P)^[m] f) i - act P ((act Q)^[m] f) i|
                + |act P ((act Q)^[m] f) i - act Q ((act Q)^[m] f) i| := by
            have h := abs_add_le (act P ((act P)^[m] f) i - act P ((act Q)^[m] f) i)
              (act P ((act Q)^[m] f) i - act Q ((act Q)^[m] f) i)
            have heq : (act P ((act P)^[m] f) i - act P ((act Q)^[m] f) i)
                + (act P ((act Q)^[m] f) i - act Q ((act Q)^[m] f) i)
                = act P ((act P)^[m] f) i - act Q ((act Q)^[m] f) i := by ring
            rwa [heq] at h
          push_cast
          linarith [htri, h1, h2]
  obtain ⟨hoscP, -, hd⟩ := key m
  have hinit : |(∑ i, mu i * ((act P)^[m] f) i)
      - ∑ i, nu i * ((act P)^[m] f) i| ≤ d0 * O :=
    prob_diff_le hmu hnu hmu1 hnu1 hTV hoscP hO
  have htail : |(∑ i, nu i * ((act P)^[m] f) i)
      - ∑ i, nu i * ((act Q)^[m] f) i| ≤ m * eps * O := by
    have hdiff : (∑ i, nu i * ((act P)^[m] f) i)
        - ∑ i, nu i * ((act Q)^[m] f) i
        = ∑ i, nu i * (((act P)^[m] f) i - ((act Q)^[m] f) i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hdiff]
    calc |∑ i, nu i * (((act P)^[m] f) i - ((act Q)^[m] f) i)|
        ≤ ∑ i, |nu i * (((act P)^[m] f) i - ((act Q)^[m] f) i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, nu i * (m * eps * O) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (hnu i)]
          exact mul_le_mul_of_nonneg_left (hd i) (hnu i)
      _ = m * eps * O := by rw [← Finset.sum_mul, hnu1, one_mul]
  have htri : |(∑ i, mu i * ((act P)^[m] f) i)
        - ∑ i, nu i * ((act Q)^[m] f) i|
      ≤ |(∑ i, mu i * ((act P)^[m] f) i)
          - ∑ i, nu i * ((act P)^[m] f) i|
        + |(∑ i, nu i * ((act P)^[m] f) i)
          - ∑ i, nu i * ((act Q)^[m] f) i| := by
    have h := abs_add_le ((∑ i, mu i * ((act P)^[m] f) i)
        - ∑ i, nu i * ((act P)^[m] f) i)
      ((∑ i, nu i * ((act P)^[m] f) i)
        - ∑ i, nu i * ((act Q)^[m] f) i)
    have heq : ((∑ i, mu i * ((act P)^[m] f) i)
          - ∑ i, nu i * ((act P)^[m] f) i)
        + ((∑ i, nu i * ((act P)^[m] f) i)
          - ∑ i, nu i * ((act Q)^[m] f) i)
        = (∑ i, mu i * ((act P)^[m] f) i)
          - ∑ i, nu i * ((act Q)^[m] f) i := by ring
    rwa [heq] at h
  have hexpand : (d0 + m * eps) * O = d0 * O + m * eps * O := by ring
  rw [hexpand]
  linarith [htri, hinit, htail]

#print axioms prob_diff_le
#print axioms centre_perturbation

end CollatzConjecture.CentrePerturbation
