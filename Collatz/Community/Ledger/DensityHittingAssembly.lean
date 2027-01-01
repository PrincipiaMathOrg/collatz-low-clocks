import Mathlib.Tactic

/-! Density hitting assembly (lean-a92eb3a41634).

Plain significance: exact counting assembly only. From a bad-set density
bound `card Bad * (9*196609-1) ≤ 81 * M` it produces a good element in
every residue class modulo `d ≤ 21845` at sufficiently large scale, in
particular `d ≤ 10000` once `M > 20000`. The constant is sharp: for
`d ≥ 21846` a whole residue class itself satisfies the density bound at
scale `M = d*t`, so density alone cannot hit that class. This does not
bridge density to any Row314 callback (critic steer, n-21f5b68a25): it
hits a residue class, not a specified surviving parent
`B = 82 + 288h`, and discharges no callback. -/
namespace DensityHittingAssembly

/-- Core assembly: the scale hypothesis is exactly what the counting
argument needs. Candidates are `a, a+d, …, a+d·card Bad`. -/
theorem exists_good_core {Bad : Finset ℕ} {M d a : ℕ}
    (hd : 0 < d) (ha : a < d)
    (hbad : Bad.card * (9 * 196609 - 1) ≤ 81 * M)
    (hscale : 1769480 * a + 81 * d * M < 1769480 * M) :
    ∃ j, j < M ∧ j % d = a ∧ j ∉ Bad := by
  have hinj : Function.Injective (fun i : ℕ => a + d * i) := by
    intro x y h
    simp only at h
    exact Nat.mul_left_cancel hd (Nat.add_left_cancel h)
  have hcard : (Finset.image (fun i : ℕ => a + d * i)
      (Finset.range (Bad.card + 1))).card = Bad.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hnotsub : ¬ Finset.image (fun i : ℕ => a + d * i)
      (Finset.range (Bad.card + 1)) ⊆ Bad := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [Finset.subset_iff] at hnotsub
  push_neg at hnotsub
  obtain ⟨j, hj, hjBad⟩ := hnotsub
  simp only [Finset.mem_image, Finset.mem_range] at hj
  obtain ⟨i, hi, rfl⟩ := hj
  refine ⟨a + d * i, ?_, ?_, hjBad⟩
  · -- a + d*i < M, via multiplying by 1769480 = 9*196609-1
    have hi' : i ≤ Bad.card := by omega
    have hdi : d * i ≤ d * Bad.card := Nat.mul_le_mul_left d hi'
    have hprod : 1769480 * (a + d * Bad.card)
        ≤ 1769480 * a + 81 * d * M := by
      have h1 : d * (Bad.card * 1769480) ≤ d * (81 * M) :=
        Nat.mul_le_mul_left d hbad
      nlinarith [h1]
    have hlt : 1769480 * (a + d * Bad.card) < 1769480 * M :=
      lt_of_le_of_lt hprod hscale
    have : a + d * Bad.card < M := by nlinarith [hlt]
    omega
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt ha

/-- Requested form: every residue class modulo `d ≤ 10000` is hit at
every scale `M = 3^N > 20000` (in particular `N ≥ 10`). -/
theorem exists_good_d_le_10000 {Bad : Finset ℕ} {N d a : ℕ}
    (hd : 0 < d) (hdle : d ≤ 10000) (ha : a < d)
    (hM : 20000 < 3 ^ N)
    (hbad : Bad.card * (9 * 196609 - 1) ≤ 81 * 3 ^ N) :
    ∃ j, j < 3 ^ N ∧ j % d = a ∧ j ∉ Bad := by
  apply exists_good_core hd ha hbad
  have h1 : 81 * d * 3 ^ N ≤ 810000 * 3 ^ N := by
    have : 81 * d ≤ 810000 := by omega
    exact Nat.mul_le_mul_right _ this
  have h2 : 1769480 * a ≤ 1769480 * 9999 := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Sharp constant form: `d ≤ 21845` works once the scale dominates
`1769480 * a / 35`, since `1769480 - 81*21845 = 35`. -/
theorem exists_good_d_le_21845 {Bad : Finset ℕ} {M d a : ℕ}
    (hd : 0 < d) (hdle : d ≤ 21845) (ha : a < d)
    (hscale : 1769480 * a < 35 * M)
    (hbad : Bad.card * (9 * 196609 - 1) ≤ 81 * M) :
    ∃ j, j < M ∧ j % d = a ∧ j ∉ Bad := by
  apply exists_good_core hd ha hbad
  have h1 : 81 * d * M ≤ 1769445 * M := by
    have : 81 * d ≤ 1769445 := by omega
    exact Nat.mul_le_mul_right _ this
  omega

/-- Sharpness: for `d ≥ 21846` density alone cannot hit. At scale
`M = d * t` the full residue class `a mod d` is a bad set satisfying
the density bound (`81 * 21846 = 1769526 > 1769480`) and containing
every element of the class below `M`. -/
theorem sharpness_countermodel {d a t : ℕ}
    (hd : 21846 ≤ d) (ha : a < d) :
    ∃ Bad : Finset ℕ,
      Bad ⊆ Finset.range (d * t) ∧
      Bad.card * (9 * 196609 - 1) ≤ 81 * (d * t) ∧
      ∀ j, j < d * t → j % d = a → j ∈ Bad := by
  refine ⟨Finset.image (fun i : ℕ => a + d * i) (Finset.range t), ?_, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_image, Finset.mem_range] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    simp only [Finset.mem_range]
    have h1 : d * i < d * t := by nlinarith [hi, hd]
    -- a + d*i < d + d*i = d*(i+1) ≤ d*t, using a < d and i+1 ≤ t
    have h2 : a + d * i < d * (i + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h3 : d * (i + 1) ≤ d * t := Nat.mul_le_mul_left d (by omega)
    omega
  · have hinj : Function.Injective (fun i : ℕ => a + d * i) := by
      intro x y h
      simp only at h
      exact Nat.mul_left_cancel (by omega : 0 < d) (Nat.add_left_cancel h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    -- t * 1769480 ≤ 81 * (d * t) since 1769480 ≤ 81 * 21846 ≤ 81 * d
    have h1 : 1769480 ≤ 81 * d := by nlinarith [hd]
    calc t * (9 * 196609 - 1) = t * 1769480 := by norm_num
      _ ≤ t * (81 * d) := Nat.mul_le_mul_left t h1
      _ = 81 * (d * t) := by ring
  · intro j hj hjmod
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨j / d, ?_, ?_⟩
    · by_contra h
      push_neg at h
      have h1 : d * t ≤ d * (j / d) := Nat.mul_le_mul_left d h
      have h2 : d * (j / d) ≤ j := Nat.mul_div_le j d
      omega
    · have h := Nat.div_add_mod j d
      rw [hjmod] at h
      omega

#print axioms exists_good_core
#print axioms exists_good_d_le_10000
#print axioms exists_good_d_le_21845
#print axioms sharpness_countermodel

end DensityHittingAssembly
