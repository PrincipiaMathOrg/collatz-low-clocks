import Collatz.Community.Ledger.RunArcDescent

/-!
# Effective `{2,3}`-unit sums (Evertse-type), from `SchmidtSubspaceEffective`

lean-150. CONDITIONAL only on the hypothesis `hS : SchmidtSubspaceEffective` (ledger
`RatPlacesHeights`, verbatim lsernau statement; never an axiom). **No valuation-separation
hypothesis** (no Lemma T / `ValuationGapKernel`).

* `Sm U w`: `w ≠ 0` and every divisor of `w` prime to 6 is `≤ U` (prime-to-6 part `≤ U`).
  `sm_of_eq`: `2^a 3^b u` with `0 < |u| ≤ U`; `abs_mul_padicNorm_le`: `|w||w|₂|w|₃ ≤ U`.
* `ell N`: the forms `e_0, …, e_{N−1}, −(1,…,1)` on `ℚ^N`; `ell_indep`: any `N` of them are
  independent; `ell_dot`: `ℓ_j ⬝ (x_0..x_{N−1}) = x_j` when `∑ x = 0`.
* `subspace_step` (one application of `lemmaS`, `t = 1`, `η = 0`): for `∑_{j ≤ N} x_j = 0`,
  `Sm U x_j`, some `x_j` odd, some prime to 3: `max |x_j| ≤ Bsub N U` or a relation
  `∑_{j<N} c_j x_j = 0`, `c ≠ 0`, `|c_j| ≤ Ycoef N = ⌊exp(4^N (N+1)²)⌋`.
* Evertse induction: `minimal_piece` (minimal vanishing sub-sum of the relation),
  `ratio_of_bound` (induction on the piece gives `p x_i = q x_k`, `|p|,|q| ≤ M`),
  `merge_bound` (merge `x_i, x_k` into `(p+q) x_i`; non-degeneracy forces `p + q ≠ 0` and
  passes to the shorter sum; the gcd grows by at most `q²(p+q)`).
* **`unitSum_bound`**: `∑_{l∈s} w_l = 0`, `#s ≤ N`, no vanishing non-empty proper subsum,
  `Sm U w_l` ⇒ `|w_l| ≤ Fb N U · gcd(w)`, `Fb` explicit (`Fb 0 = 0`,
  `Fb (N+1) U = stepB N U (Fb N)`, `M = Y_N Fb_N(Y_N U)`,
  `stepB = max(Fb_N U, Bsub_N U + 2M⁴ Fb_N(2MU) + 2M³ Fb_N(2MU))`).
* **`effective_unit_equation`** (`x_i = 2^{a_i}3^{b_i}u_i`, `0<|u_i| ≤ U`, `∑ x_i = 0`,
  non-degenerate, `gcd = 1` ⇒ `|x_i| ≤ Fb (n+1) U`) and `effective_unit_equation_proj`.
-/

namespace CollatzConjecture.Ledger.EffectiveUnitSums

open Finset

/-- `w` is a non-zero integer whose prime-to-6 part is `≤ U`. -/
def Sm (U : ℕ) (w : ℤ) : Prop :=
  w ≠ 0 ∧ ∀ m : ℕ, Nat.Coprime m 6 → (m : ℤ) ∣ w → m ≤ U

theorem Sm.mono {U U' : ℕ} {w : ℤ} (h : Sm U w) (hU : U ≤ U') : Sm U' w :=
  ⟨h.1, fun m hm hd => (h.2 m hm hd).trans hU⟩

theorem Sm.of_dvd {U : ℕ} {w w' : ℤ} (h : Sm U w) (h0 : w' ≠ 0) (hd : w' ∣ w) : Sm U w' :=
  ⟨h0, fun m hm hm' => h.2 m hm (hm'.trans hd)⟩

theorem Sm.mul {U : ℕ} {w c : ℤ} (h : Sm U w) (hc : c ≠ 0) : Sm (c.natAbs * U) (c * w) := by
  refine ⟨mul_ne_zero hc h.1, fun m hm hd => ?_⟩
  have hd' : m ∣ c.natAbs * w.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natCast_dvd.mp hd
  obtain ⟨k₁, k₂, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd'
  have hk1 : k₁ ≤ c.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1
  have hk2 : k₂ ≤ U := h.2 k₂ (Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hm)
    (Int.natCast_dvd.mpr h2)
  exact Nat.mul_le_mul hk1 hk2

theorem coprime_two_three {m : ℕ} (hm : Nat.Coprime m 6) : Nat.Coprime m 2 ∧ Nat.Coprime m 3 :=
  ⟨Nat.Coprime.coprime_dvd_right (by norm_num) hm, Nat.Coprime.coprime_dvd_right (by norm_num) hm⟩

/-- `w = 2^a 3^b u` with `u ≠ 0`, `|u| ≤ U` gives `Sm U w`. -/
theorem sm_of_eq {U a b : ℕ} {u : ℤ} (hu : u ≠ 0) (hU : u.natAbs ≤ U) :
    Sm U (2 ^ a * 3 ^ b * u) := by
  refine ⟨by positivity, fun m hm hd => ?_⟩
  have hd' : m ∣ (2 ^ a * 3 ^ b) * u.natAbs := by
    have := Int.natCast_dvd.mp hd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  obtain ⟨h2, h3⟩ := coprime_two_three hm
  have hc : Nat.Coprime m (2 ^ a * 3 ^ b) :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2) (Nat.Coprime.pow_right _ h3)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hu) (hc.dvd_of_dvd_mul_left hd')).trans hU

theorem pn_pow (p : ℕ) [Fact p.Prime] (x : ℚ) (k : ℕ) : padicNorm p (x ^ k) = padicNorm p x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

/-- `|w| · |w|₂ · |w|₃ ≤ U` for `Sm U w`. -/
theorem abs_mul_padicNorm_le {U : ℕ} {w : ℤ} (h : Sm U w) :
    |(w : ℝ)| * ((padicNorm 2 (w : ℚ) : ℚ) : ℝ) * ((padicNorm 3 (w : ℚ) : ℚ) : ℝ) ≤ U := by
  have hk : w.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h.1
  obtain ⟨a, k', h2k', hk'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk 2 (by norm_num)
  have hk'0 : k' ≠ 0 := by rintro rfl; simp at hk'; exact h.1 hk'
  obtain ⟨b, m, h3m, hm'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk'0 3 (by norm_num)
  have h2m : ¬ 2 ∣ m := fun hd => h2k' (hm' ▸ dvd_mul_of_dvd_right hd _)
  have hcop : Nat.Coprime m 6 := by
    have e2 : Nat.Coprime m 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2m |>.symm
    have e3 : Nat.Coprime m 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3m |>.symm
    simpa using Nat.Coprime.mul_right e2 e3
  have hwm : w.natAbs = 2 ^ a * 3 ^ b * m := by rw [hk', hm']; ring
  have hmU : m ≤ U := h.2 m hcop (by
    rw [← Int.dvd_natAbs, hwm]; exact_mod_cast dvd_mul_left m _)
  have hn : ∀ p : ℕ, padicNorm p (w : ℚ) = padicNorm p (w.natAbs : ℚ) := by
    intro p
    have e : ((w.natAbs : ℕ) : ℚ) = |(w : ℚ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
    rw [e]
    rcases abs_choice (w : ℚ) with h | h
    · rw [h]
    · rw [h, padicNorm.neg]
  have habs : |(w : ℝ)| = ((w.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have p2m : padicNorm 2 (m : ℚ) = 1 := by
    have := (padicNorm.nat_eq_one_iff (p := 2) m).mpr h2m; exact this
  have p3m : padicNorm 3 (m : ℚ) = 1 := (padicNorm.nat_eq_one_iff (p := 3) m).mpr h3m
  have p23 : padicNorm 2 (3 : ℚ) = 1 := by
    have := (padicNorm.nat_eq_one_iff (p := 2) 3).mpr (by norm_num); exact_mod_cast this
  have p32 : padicNorm 3 (2 : ℚ) = 1 := by
    have := (padicNorm.nat_eq_one_iff (p := 3) 2).mpr (by norm_num); exact_mod_cast this
  have p22 : padicNorm 2 (2 : ℚ) = 2⁻¹ := by
    have := padicNorm.padicNorm_p_of_prime (p := 2); exact_mod_cast this
  have p33 : padicNorm 3 (3 : ℚ) = 3⁻¹ := by
    have := padicNorm.padicNorm_p_of_prime (p := 3); exact_mod_cast this
  rw [hn 2, hn 3, habs, hwm]
  push_cast
  simp only [padicNorm.mul, pn_pow, p2m, p3m, p23, p32, p22, p33, one_pow, mul_one, one_mul]
  push_cast
  have : ((2 : ℝ) ^ a * 3 ^ b * m) * ((2 : ℝ)⁻¹ ^ a) * ((3 : ℝ)⁻¹ ^ b) = m := by
    rw [inv_pow, inv_pow]; field_simp
  calc _ = ((2 : ℝ) ^ a * 3 ^ b * m) * ((2 : ℝ)⁻¹ ^ a) * ((3 : ℝ)⁻¹ ^ b) := by ring
    _ = m := this
    _ ≤ U := by exact_mod_cast hmU


/-! ## The forms `e_0, …, e_{N−1}, −(1, …, 1)` on `ℚ^N` -/

open RatPlacesHeights RunArcLemmaS RunArcDescent Height

attribute [local irreducible] Cst

/-- `ℓ_j = e_j` (`j < N`), `ℓ_N = −(1, …, 1)`: the `N + 1` coordinates of a vanishing sum. -/
noncomputable def ell (N : ℕ) (j : Fin (N + 1)) : Fin N → ℚ :=
  Fin.lastCases (motive := fun _ => Fin N → ℚ) (fun _ => -1) (fun i => Pi.single i 1) j

theorem ell_castSucc (N : ℕ) (i : Fin N) : ell N i.castSucc = Pi.single i 1 := by simp [ell]

theorem ell_last (N : ℕ) : ell N (Fin.last N) = fun _ => -1 := by simp [ell]

theorem ell_dot {N : ℕ} (x : Fin (N + 1) → ℤ) (hsum : ∑ j, x j = 0) (j : Fin (N + 1)) :
    ell N j ⬝ᵥ (((↑) : ℤ → ℚ) ∘ (x ∘ Fin.castSucc)) = x j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [ell_last]
    rw [Fin.sum_univ_castSucc] at hsum
    have e : x (Fin.last N) = -∑ i : Fin N, x i.castSucc := by linarith
    rw [e]; simp [dotProduct]
  · rw [ell_castSucc, single_dotProduct]; simp

theorem ell_mem_span {N : ℕ} (i j : Fin (N + 1)) (hij : j ≠ i) :
    ell N j ∈ Submodule.span ℚ (Set.range (ell N ∘ i.succAbove)) := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  exact Submodule.subset_span ⟨k, by simp [hk]⟩

/-- Any `N` of the `N + 1` forms are linearly independent. -/
theorem ell_indep (N : ℕ) (i : Fin (N + 1)) : LinearIndependent ℚ (ell N ∘ i.succAbove) := by
  classical
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [← (Pi.basisFun ℚ (Fin N)).span_eq]
    apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    rw [Pi.basisFun_apply]
    by_cases hj : j.castSucc = i
    · have h1 := Finset.add_sum_erase univ (fun j' => (Pi.single j' (1 : ℚ) : Fin N → ℚ))
        (mem_univ j)
      rw [Finset.univ_sum_single (fun _ => (1 : ℚ))] at h1
      have e : (Pi.single j (1 : ℚ) : Fin N → ℚ) =
          -ell N (Fin.last N) - ∑ j' ∈ univ.erase j, Pi.single j' (1 : ℚ) := by
        rw [ell_last, show -(fun _ : Fin N => (-1 : ℚ)) = fun _ => 1 by funext; simp]
        exact eq_sub_of_add_eq h1
      rw [SetLike.mem_coe, e]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ (ell_mem_span i _ ?_))
        (Submodule.sum_mem _ fun j' hj' => ?_)
      · rw [← hj]; exact (Fin.castSucc_lt_last j).ne'
      · rw [← ell_castSucc]
        refine ell_mem_span i _ ?_
        rw [← hj]; intro h; exact (mem_erase.mp hj').1 (Fin.castSucc_inj.mp h)
    · rw [SetLike.mem_coe, ← ell_castSucc]; exact ell_mem_span i _ hj
  · simp

/-! ## The Subspace step -/

/-- `K_N = C(N, N+1, 1)·(1 + log 6)`. -/
noncomputable def Kst (N : ℕ) : ℝ := Cst N (N + 1) 1 * (1 + Real.log 6)

/-- Bound on a primitive non-degenerate-free solution when the Subspace alternative (b) holds. -/
noncomputable def Bsub (N U : ℕ) : ℕ :=
  ⌊(((U : ℝ) ^ (N + 1) * Real.exp (Kst N * ((N : ℝ) + 1 / 2))) ^ 2)⌋₊

/-- Bound on the integer coefficients of the hyperplane: `⌊exp(4^N (N+1)²)⌋`. -/
noncomputable def Ycoef (N : ℕ) : ℕ := ⌊Real.exp (4 ^ N * ((N : ℝ) + 1) ^ 2)⌋₊

theorem sqrt_bound {A P V K e : ℝ} (hA : 1 ≤ A)
    (h1 : Real.exp K ^ (-e) * A ^ (-(1 / 2 : ℝ)) ≤ P) (h2 : P * A ≤ V) :
    A ≤ (V * Real.exp (K * e)) ^ 2 := by
  have hA0 : 0 ≤ A := by linarith
  have hs : A ^ (-(1 / 2 : ℝ)) = (Real.sqrt A)⁻¹ := by
    rw [Real.rpow_neg hA0, Real.sqrt_eq_rpow]
  have hsq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA0
  have hsp : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by linarith)
  rw [hs, ← Real.exp_mul] at h1
  have h3 : Real.exp (K * -e) * Real.sqrt A ≤ V := by
    calc Real.exp (K * -e) * Real.sqrt A = Real.exp (K * -e) * (Real.sqrt A)⁻¹ * A := by
          rw [mul_assoc, inv_mul_eq_div, Real.div_sqrt]
      _ ≤ P * A := mul_le_mul_of_nonneg_right h1 hA0
      _ ≤ V := h2
  have h4 : Real.sqrt A ≤ V * Real.exp (K * e) := by
    have : Real.exp (K * e) * Real.exp (K * -e) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.sqrt A = Real.exp (K * e) * (Real.exp (K * -e) * Real.sqrt A) := by
          rw [← mul_assoc, this, one_mul]
      _ ≤ Real.exp (K * e) * V := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = V * Real.exp (K * e) := mul_comm _ _
  calc A = Real.sqrt A ^ 2 := by rw [sq, hsq]
    _ ≤ _ := pow_le_pow_left₀ hsp.le h4 2


theorem ratBd_ell (N : ℕ) (j : Fin (N + 1)) : RatBd (ell N j) 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [ell_last]
    exact ⟨1, one_ne_zero, fun _ => -1, fun _ => by simp, by simp, fun _ => by simp⟩
  · rw [ell_castSucc]; exact ratBd_single i

/-- `P(z) · |x_{i₀}| = ∏_j |x_j||x_j|₂|x_j|₃ ≤ U^{N+1}` for the forms dropping `i₀` (at `∞`),
`i₂` (at 2, `x_{i₂}` odd) and `i₃` (at 3, `3 ∤ x_{i₃}`). -/
theorem Pprod_mul_le {N U : ℕ} (x : Fin (N + 1) → ℤ) (hsum : ∑ j, x j = 0)
    (hsm : ∀ j, Sm U (x j)) (i0 i2 i3 : Fin (N + 1)) (hi2 : ¬ (2 : ℤ) ∣ x i2)
    (hi3 : ¬ (3 : ℤ) ∣ x i3) :
    Pprod (ell N ∘ i0.succAbove) (ell N ∘ i2.succAbove) (ell N ∘ i3.succAbove)
        (x ∘ Fin.castSucc) * |(x i0 : ℝ)| ≤ (U : ℝ) ^ (N + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold Pprod
  simp only [Function.comp_apply, ell_dot x hsum]
  set f : Fin (N + 1) → ℝ := fun j => |((x j : ℤ) : ℝ)|
  set g2 : Fin (N + 1) → ℝ := fun j => ((padicNorm 2 (x j : ℚ) : ℚ) : ℝ)
  set g3 : Fin (N + 1) → ℝ := fun j => ((padicNorm 3 (x j : ℚ) : ℚ) : ℝ)
  have e1 : ∀ k, |(((x (i0.succAbove k) : ℚ)) : ℝ)| = f (i0.succAbove k) := fun k => by
    simp [f]
  simp only [e1]
  have hg2 : g2 i2 = 1 := by
    simp only [g2]; rw [(padicNorm.int_eq_one_iff (p := 2) _).mpr (by exact_mod_cast hi2)]; simp
  have hg3 : g3 i3 = 1 := by
    simp only [g3]; rw [(padicNorm.int_eq_one_iff (p := 3) _).mpr (by exact_mod_cast hi3)]; simp
  have pf := Fin.prod_univ_succAbove f i0
  have p2 := Fin.prod_univ_succAbove g2 i2
  have p3 := Fin.prod_univ_succAbove g3 i3
  rw [hg2, one_mul] at p2
  rw [hg3, one_mul] at p3
  have hall : ∏ j, (f j * g2 j * g3 j) ≤ ∏ _j : Fin (N + 1), (U : ℝ) :=
    Finset.prod_le_prod₀ (fun j _ => by
      simp only [f, g2, g3]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (by exact_mod_cast padicNorm.nonneg _))
        (by exact_mod_cast padicNorm.nonneg _))
      (fun j _ => abs_mul_padicNorm_le (hsm j))
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, pf, p2, p3] at hall
  simp only [prod_const, card_univ, Fintype.card_fin] at hall
  simp only [f, g2, g3] at hall
  linarith [hall]

/-- **The Subspace step.** For `x_0 + ⋯ + x_{N} = 0` (`N = n + 1`) with every `x_j` non-zero of
prime-to-6 part `≤ U`, some `x_j` odd and some `x_j` prime to 3: either `max |x_j| ≤ Bsub N U`,
or `(x_0, …, x_{N−1})` satisfies a non-trivial relation with integer coefficients
`|c_j| ≤ Ycoef N = ⌊exp(4^N (N+1)²)⌋`. -/
theorem subspace_step (hS : SchmidtSubspaceEffective) (n U : ℕ) (x : Fin (n + 2) → ℤ)
    (hsum : ∑ j, x j = 0) (hsm : ∀ j, Sm U (x j)) (h2 : ∃ j, ¬ (2 : ℤ) ∣ x j)
    (h3 : ∃ j, ¬ (3 : ℤ) ∣ x j) :
    (∀ j, (x j).natAbs ≤ Bsub (n + 1) U) ∨
      ∃ c : Fin (n + 1) → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ Ycoef (n + 1)) ∧
        ∑ j, c j * x j.castSucc = 0 := by
  classical
  obtain ⟨i2, hi2⟩ := h2
  obtain ⟨i3, hi3⟩ := h3
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ (fun j => |x j|) univ_nonempty
  have hz0 : x ∘ Fin.castSucc ≠ 0 := fun h => (hsm 0).1 (by
    have := congrFun h 0; simpa using this)
  have hR : (univ.image (ell (n + 1))).card ≤ n + 1 + 1 := card_image_le.trans (by simp)
  have height_le : ∀ l ∈ univ.image (ell (n + 1)),
      logHeight (Fin.cons 1 l : Fin (n + 1 + 1) → ℚ) ≤ 0 := by
    intro l hl
    obtain ⟨j, -, rfl⟩ := mem_image.mp hl
    simpa using (ratBd_ell (n + 1) j).logHeight_le
  have hmem : ∀ i : Fin (n + 2), ∀ k, (ell (n + 1) ∘ i.succAbove) k ∈ univ.image (ell (n + 1)) :=
    fun i k => mem_image_of_mem _ (mem_univ _)
  rcases lemmaS hS (univ.image (ell (n + 1))) rfl height_le (ell (n + 1) ∘ i0.succAbove)
      (ell (n + 1) ∘ i2.succAbove) (ell (n + 1) ∘ i3.succAbove) (hmem i0) (hmem i2) (hmem i3)
      (ell_indep _ _) (ell_indep _ _) (ell_indep _ _) 1 hz0 with ⟨y, hy0, hyx, hyh⟩ | hb
  · right
    obtain ⟨c, hc0, ⟨r, hr, hcr⟩, hcb⟩ := exists_int_of_logHeight hy0 hyh
    refine ⟨c, hc0, fun j => ?_, ?_⟩
    · apply Nat.le_floor
      have := hcb j
      rw [Nat.cast_natAbs]; push_cast at this ⊢; simpa using this
    · have h0 : (((↑) : ℤ → ℚ) ∘ c) ⬝ᵥ (((↑) : ℤ → ℚ) ∘ (x ∘ Fin.castSucc)) = 0 := by
        rw [hcr, smul_dotProduct, hyx, smul_zero]
      have : ((∑ j, c j * x j.castSucc : ℤ) : ℚ) = 0 := by
        rw [← h0]; simp [dotProduct]
      exact_mod_cast this
  · left
    have hPA := Pprod_mul_le x hsum hsm i0 i2 i3 hi2 hi3
    have hnrm1 : 1 ≤ nrm (x ∘ Fin.castSucc) := one_le_nrm hz0
    have hnA : nrm (x ∘ Fin.castSucc) ≤ |(x i0 : ℝ)| := by
      unfold nrm
      have : (⨆ j, |(x ∘ Fin.castSucc) j|) ≤ |x i0| :=
        ciSup_le fun j => hi0 _ (mem_univ _)
      have := (Int.cast_le (R := ℝ)).mpr this
      simpa using this
    have hA1 : 1 ≤ |(x i0 : ℝ)| := hnrm1.trans hnA
    have hrp : |(x i0 : ℝ)| ^ (-(1 / ((((1 : ℕ) : ℝ)) + 1))) ≤
        nrm (x ∘ Fin.castSucc) ^ (-(1 / ((((1 : ℕ) : ℝ)) + 1))) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hnA (by norm_num)
    have hb' := le_trans (mul_le_mul_of_nonneg_left hrp (by positivity)) hb
    have h12 : (1 / ((((1 : ℕ) : ℝ)) + 1)) = 1 / 2 := by norm_num
    rw [h12] at hb'
    have key := sqrt_bound hA1 hb' hPA
    -- compare the constant with `Kst (n + 1)`
    have hK : Cst (n + 1) (univ.image (ell (n + 1))).card 1 * (1 + 0 + Real.log 6) ≤
        Kst (n + 1) := by
      unfold Kst
      have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (Cst_mono 1 le_rfl hR) (by linarith)
    have he : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 / ((((1 : ℕ) : ℝ)) + 1) := by positivity
    have key2 : |(x i0 : ℝ)| ≤ (((U : ℝ) ^ (n + 1 + 1) *
        Real.exp (Kst (n + 1) * (((n + 1 : ℕ) : ℝ) + 1 / 2)))) ^ 2 := by
      refine key.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [h12] at he
      exact mul_le_mul_of_nonneg_right hK he
    intro j
    apply Nat.le_floor
    have hj : |(x j : ℝ)| ≤ |(x i0 : ℝ)| := by exact_mod_cast hi0 j (mem_univ _)
    rw [Nat.cast_natAbs]
    push_cast at key2 ⊢
    linarith


/-! ## The Evertse induction -/

section Induction

variable {ι : Type*} [DecidableEq ι]

/-- No non-empty proper subsum of `w` over `s` vanishes. -/
def NonDeg (s : Finset ι) (w : ι → ℤ) : Prop :=
  ∀ Q ⊆ s, Q.Nonempty → Q ≠ s → ∑ i ∈ Q, w i ≠ 0

/-- One step of the bound: `M = Y_N · f(Y_N U)`,
`max(f U, Bsub_N(U) + 2M⁴ f(2MU) + 2M³ f(2MU))`. -/
noncomputable def stepB (N U : ℕ) (f : ℕ → ℕ) : ℕ :=
  max (f U) (Bsub N U + 2 * (Ycoef N * f (Ycoef N * U)) ^ 4 * f (2 * (Ycoef N * f (Ycoef N * U)) * U)
    + 2 * (Ycoef N * f (Ycoef N * U)) ^ 3 * f (2 * (Ycoef N * f (Ycoef N * U)) * U))

/-- **The explicit bound** `Fb (k) U` for a non-degenerate vanishing sum of `≤ k` terms. -/
noncomputable def Fb : ℕ → ℕ → ℕ
  | 0, _ => 0
  | N + 1, U => stepB N U (Fb N)

theorem Fb_succ (N U : ℕ) : Fb (N + 1) U = stepB N U (Fb N) := rfl

omit [DecidableEq ι] in
theorem minimal_piece (T : Finset ι) (v : ι → ℤ) (hT : T.Nonempty) (hsum : ∑ l ∈ T, v l = 0) :
    ∃ P ⊆ T, P.Nonempty ∧ ∑ l ∈ P, v l = 0 ∧ NonDeg P v := by
  classical
  set 𝒬 := T.powerset.filter (fun Q => Q.Nonempty ∧ ∑ l ∈ Q, v l = 0)
  have hT𝒬 : T ∈ 𝒬 := mem_filter.mpr ⟨mem_powerset_self T, hT, hsum⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image 𝒬 Finset.card ⟨T, hT𝒬⟩
  obtain ⟨hPT, hPne, hPsum⟩ := by simpa [𝒬] using hP
  refine ⟨P, hPT, hPne, hPsum, fun Q hQ hQne hQP hQs => ?_⟩
  have hQ𝒬 : Q ∈ 𝒬 := mem_filter.mpr ⟨mem_powerset.mpr (hQ.trans hPT), hQne, hQs⟩
  have h1 := hmin Q hQ𝒬
  have h2 : Q.card < P.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hQ, hQP⟩)
  omega

theorem exists_pair (P : Finset ι) (v : ι → ℤ) (hne : P.Nonempty) (hsum : ∑ l ∈ P, v l = 0)
    (hv : ∀ l ∈ P, v l ≠ 0) : ∃ i ∈ P, ∃ k ∈ P, i ≠ k := by
  obtain ⟨i, hi⟩ := hne
  by_contra h
  push Not at h
  have : P = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi, fun k hk => (h i hi k hk).symm⟩
  rw [this, sum_singleton] at hsum
  exact hv i hi hsum

theorem natAbs_le_natAbs_mul {c w : ℤ} (hc : c ≠ 0) : w.natAbs ≤ (c * w).natAbs := by
  rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hc)

omit [DecidableEq ι] in
/-- From the projective bound on the piece `(c_l w_l)_{l ∈ P}`: `p w_i = q w_k` with
`0 < |p|, |q| ≤ Y F₁`. -/
theorem ratio_of_bound {Y F1 : ℕ} (P : Finset ι) (c w : ι → ℤ) {i k : ι} (hi : i ∈ P)
    (hk : k ∈ P) (hc : ∀ l ∈ P, c l ≠ 0) (hcY : ∀ l ∈ P, (c l).natAbs ≤ Y)
    (hw : ∀ l ∈ P, w l ≠ 0)
    (hb : ∀ l ∈ P, (c l * w l).natAbs ≤ F1 * (P.gcd (fun l => c l * w l)).natAbs) :
    ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ p.natAbs ≤ Y * F1 ∧ q.natAbs ≤ Y * F1 ∧ p * w i = q * w k := by
  obtain ⟨a, ha, -⟩ := Finset.extract_gcd (fun l => c l * w l) ⟨i, hi⟩
  set g := P.gcd (fun l => c l * w l)
  have hv0 : ∀ l ∈ P, c l * w l ≠ 0 := fun l hl => mul_ne_zero (hc l hl) (hw l hl)
  have hg : g ≠ 0 := fun h0 => hv0 i hi (by rw [ha i hi, h0, zero_mul])
  have ha0 : ∀ l ∈ P, a l ≠ 0 := fun l hl h0 => hv0 l hl (by rw [ha l hl, h0, mul_zero])
  have haF : ∀ l ∈ P, (a l).natAbs ≤ F1 := by
    intro l hl
    have h1 := hb l hl
    rw [ha l hl, Int.natAbs_mul, mul_comm] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Int.natAbs_pos.mpr hg)
  refine ⟨c i * a k, c k * a i, mul_ne_zero (hc i hi) (ha0 k hk),
    mul_ne_zero (hc k hk) (ha0 i hi), ?_, ?_, ?_⟩
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hcY i hi) (haF k hk)
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hcY k hk) (haF i hi)
  · have hvi := ha i hi
    have hvk := ha k hk
    apply mul_left_cancel₀ hg
    calc g * (c i * a k * w i) = (c i * w i) * (g * a k) := by ring
      _ = (g * a i) * (c k * w k) := by rw [hvi, ← hvk]
      _ = g * (c k * a i * w k) := by ring

/-- **The merge step.** If `p w_i = q w_k` (`i ≠ k`, `0 < |p|, |q| ≤ M`) in a non-degenerate
vanishing sum of `N + 1 ≥ 3` terms, then `w_i, w_k` merge to `(p+q) w_i` and the induction
hypothesis (for `≤ N` terms, prime-to-6 bound `2MU`) bounds the whole sum. -/
theorem merge_bound {N U M F2 : ℕ} (s : Finset ι) (w : ι → ℤ) (hcard : s.card = N + 1)
    (hN : 2 ≤ N) (hsum : ∑ l ∈ s, w l = 0) (hnd : NonDeg s w) (hsm : ∀ l ∈ s, Sm U (w l))
    {i k : ι} (hi : i ∈ s) (hk : k ∈ s) (hik : i ≠ k) {p q : ℤ} (_hp : p ≠ 0) (hq : q ≠ 0)
    (hpM : p.natAbs ≤ M) (hqM : q.natAbs ≤ M) (hpq : p * w i = q * w k)
    (ih : ∀ (s' : Finset ι) (w' : ι → ℤ), s'.card ≤ N → ∑ l ∈ s', w' l = 0 → NonDeg s' w' →
      (∀ l ∈ s', Sm (2 * M * U) (w' l)) → ∀ l ∈ s', (w' l).natAbs ≤ F2 * (s'.gcd w').natAbs) :
    ∀ l ∈ s, (w l).natAbs ≤ (2 * M ^ 4 * F2 + 2 * M ^ 3 * F2) * (s.gcd w).natAbs := by
  have hpq0 : p + q ≠ 0 := by
    intro h0
    have hp' : p = -q := by linarith
    have hwk : w k = -w i := by
      apply mul_left_cancel₀ hq
      rw [← hpq, hp']; ring
    apply hnd {i, k} (insert_subset hi (singleton_subset_iff.mpr hk)) (insert_nonempty _ _)
    · intro h
      have := congrArg Finset.card h
      rw [card_pair hik, hcard] at this
      omega
    · rw [sum_pair hik, hwk]; ring
  set s' := s.erase k with hs'
  set w' : ι → ℤ := fun l => if l = i then (p + q) * w l else q * w l with hw'
  have hi' : i ∈ s' := mem_erase.mpr ⟨hik, hi⟩
  have hsplit : ∀ Q : Finset ι, ∑ l ∈ Q, w' l =
      q * ∑ l ∈ Q, w l + if i ∈ Q then p * w i else 0 := by
    intro Q
    rw [mul_sum, ← sum_ite_eq' Q i (fun l => p * w l), ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [hw']
    split_ifs <;> ring
  have hsum' : ∑ l ∈ s', w' l = 0 := by
    rw [hsplit, ite_eq_left hi', sum_erase_eq_sub hk, hsum, hpq]; ring
  have hnd' : NonDeg s' w' := by
    intro Q hQ hQne hQs hQsum
    have hQs0 : Q ⊆ s := hQ.trans (erase_subset _ _)
    have hkQ : k ∉ Q := fun h => (mem_erase.mp (hQ h)).1 rfl
    rw [hsplit] at hQsum
    by_cases hiQ : i ∈ Q
    · rw [ite_eq_left hiQ, hpq] at hQsum
      obtain ⟨l, hl, hlQ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hQ, hQs⟩)
      apply hnd (insert k Q) (insert_subset hk hQs0) (insert_nonempty _ _)
      · intro h
        have hl' := mem_erase.mp hl
        have : l ∈ insert k Q := h ▸ hl'.2
        rcases mem_insert.mp this with h1 | h1
        · exact hl'.1 h1
        · exact hlQ h1
      · rw [sum_insert hkQ]
        have : q * (w k + ∑ l ∈ Q, w l) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hq
    · rw [ite_eq_right hiQ, add_zero] at hQsum
      apply hnd Q hQs0 hQne (fun h => hkQ (h ▸ hk))
      exact (mul_eq_zero.mp hQsum).resolve_left hq
  have hM2 : (p + q).natAbs ≤ 2 * M := (Int.natAbs_add_le _ _).trans (by omega)
  have hsm' : ∀ l ∈ s', Sm (2 * M * U) (w' l) := by
    intro l hl
    have hls := (mem_erase.mp hl).2
    simp only [hw']
    split_ifs
    · exact ((hsm l hls).mul hpq0).mono (Nat.mul_le_mul_right _ hM2)
    · exact ((hsm l hls).mul hq).mono (Nat.mul_le_mul_right _ (by omega))
  have hcard' : s'.card ≤ N := by rw [card_erase_of_mem hk, hcard]; omega
  have hIH := ih s' w' hcard' hsum' hnd' hsm'
  -- the gcd of the merged sum divides `q²(p+q)·gcd(w)`
  set G := s.gcd w
  set G' := s'.gcd w'
  have hGd : ∀ l ∈ s, G' ∣ q ^ 2 * (p + q) * w l := by
    intro l hl
    have hdi : G' ∣ (p + q) * w i := by
      have := Finset.gcd_dvd (f := w') hi'
      simpa [hw'] using this
    by_cases hlk : l = k
    · subst hlk
      have := Dvd.dvd.mul_left hdi (q * p)
      rwa [show q * p * ((p + q) * w i) = q ^ 2 * (p + q) * w l by
        rw [show q ^ 2 * (p + q) * w l = q * (p + q) * (q * w l) by ring, ← hpq]; ring] at this
    · by_cases hli : l = i
      · subst hli
        have := Dvd.dvd.mul_left hdi (q ^ 2)
        rwa [← mul_assoc] at this
      · have hl' : l ∈ s' := mem_erase.mpr ⟨hlk, hl⟩
        have hdl : G' ∣ q * w l := by
          have := Finset.gcd_dvd (f := w') hl'
          simpa [hw', hli] using this
        have := Dvd.dvd.mul_left hdl (q * (p + q))
        rwa [show q * (p + q) * (q * w l) = q ^ 2 * (p + q) * w l by ring] at this
  have hG0 : G ≠ 0 := fun h0 => (hsm i hi).1 (Finset.gcd_eq_zero_iff.mp h0 i hi)
  have hGdvd : G' ∣ q ^ 2 * (p + q) * G := by
    have h1 : G' ∣ s.gcd (fun l => q ^ 2 * (p + q) * w l) := Finset.dvd_gcd hGd
    rw [Finset.gcd_mul_left] at h1
    exact h1.trans (mul_dvd_mul_right (normalize_associated _).dvd _)
  have hG'le : G'.natAbs ≤ 2 * M ^ 3 * G.natAbs := by
    have h1 := Int.natAbs_le_of_dvd_ne_zero hGdvd
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) hpq0) hG0)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h1
    refine h1.trans (Nat.mul_le_mul_right _ ?_)
    calc q.natAbs ^ 2 * (p + q).natAbs ≤ M ^ 2 * (2 * M) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hqM 2) hM2
      _ = 2 * M ^ 3 := by ring
  have hbase : ∀ l ∈ s', (w l).natAbs ≤ F2 * (2 * M ^ 3 * G.natAbs) := by
    intro l hl
    have h1 : (w l).natAbs ≤ (w' l).natAbs := by
      simp only [hw']
      split_ifs
      · exact natAbs_le_natAbs_mul hpq0
      · exact natAbs_le_natAbs_mul hq
    exact h1.trans ((hIH l hl).trans (Nat.mul_le_mul_left _ hG'le))
  intro l hl
  by_cases hlk : l = k
  · subst hlk
    have h1 : (w l).natAbs ≤ M * (w i).natAbs := by
      calc (w l).natAbs ≤ (q * w l).natAbs := natAbs_le_natAbs_mul hq
        _ = (p * w i).natAbs := by rw [hpq]
        _ = p.natAbs * (w i).natAbs := Int.natAbs_mul _ _
        _ ≤ M * (w i).natAbs := Nat.mul_le_mul_right _ hpM
    have h2 := hbase i hi'
    calc (w l).natAbs ≤ M * (F2 * (2 * M ^ 3 * G.natAbs)) :=
          h1.trans (Nat.mul_le_mul_left _ h2)
      _ = 2 * M ^ 4 * F2 * G.natAbs := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have h2 := hbase l (mem_erase.mpr ⟨hlk, hl⟩)
    calc (w l).natAbs ≤ F2 * (2 * M ^ 3 * G.natAbs) := h2
      _ = 2 * M ^ 3 * F2 * G.natAbs := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)


theorem le_stepB_left (N U : ℕ) (f : ℕ → ℕ) : f U ≤ stepB N U f := le_max_left _ _

theorem le_stepB_bsub (N U : ℕ) (f : ℕ → ℕ) : Bsub N U ≤ stepB N U f :=
  le_trans (by omega) (le_max_right _ _)

theorem le_stepB_merge (N U : ℕ) (f : ℕ → ℕ) :
    2 * (Ycoef N * f (Ycoef N * U)) ^ 4 * f (2 * (Ycoef N * f (Ycoef N * U)) * U) +
      2 * (Ycoef N * f (Ycoef N * U)) ^ 3 * f (2 * (Ycoef N * f (Ycoef N * U)) * U) ≤
        stepB N U f :=
  le_trans (by omega) (le_max_right _ _)

/-- **Effective S-unit theorem for `S = {2, 3}` (projective form), given
`SchmidtSubspaceEffective`.** For a vanishing sum `∑_{l∈s} w_l = 0` of at most `N` terms with no
vanishing non-empty proper subsum, each `w_l ≠ 0` with prime-to-6 part `≤ U`:
`|w_l| ≤ Fb N U · gcd(w)` for every `l`. -/
theorem unitSum_bound (hS : SchmidtSubspaceEffective) :
    ∀ (N U : ℕ) (s : Finset ι) (w : ι → ℤ), s.card ≤ N → ∑ l ∈ s, w l = 0 → NonDeg s w →
      (∀ l ∈ s, Sm U (w l)) → ∀ l ∈ s, (w l).natAbs ≤ Fb N U * (s.gcd w).natAbs := by
  intro N
  induction N with
  | zero =>
    intro U s w hc _ _ _ l hl
    rw [Nat.le_zero, card_eq_zero] at hc
    subst hc; simp at hl
  | succ N ih =>
    intro U s w hcard hsum hnd hsm
    rw [Fb_succ]
    rcases Nat.lt_or_ge s.card (N + 1) with hlt | hge
    · intro l hl
      exact (ih U s w (by omega) hsum hnd hsm l hl).trans
        (Nat.mul_le_mul_right _ (le_stepB_left _ _ _))
    have hcard' : s.card = N + 1 := by omega
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
      cases N with
      | zero =>
        exfalso
        obtain ⟨a, rfl⟩ := card_eq_one.mp hcard'
        rw [sum_singleton] at hsum
        exact (hsm a (mem_singleton_self a)).1 hsum
      | succ n => exact ⟨n, rfl⟩
    have hne : s.Nonempty := card_pos.mp (by omega)
    obtain ⟨g, hg, hg1⟩ := Finset.extract_gcd w hne
    set G := s.gcd w with hGdef
    have hG : G ≠ 0 := fun h => by
      obtain ⟨a, ha⟩ := hne
      exact (hsm a ha).1 (by rw [hg a ha, h, zero_mul])
    -- enumerate `s`
    have hcs : Fintype.card s = n + 2 := by simp [hcard']
    set eqv := Fintype.equivFinOfCardEq hcs
    set e : Fin (n + 2) → ι := fun j => ((eqv.symm j : s) : ι) with he
    have he_mem : ∀ j, e j ∈ s := fun j => (eqv.symm j).2
    have he_inj : Function.Injective e := fun a b h => eqv.symm.injective (Subtype.ext h)
    have he_surj : ∀ l ∈ s, ∃ j, e j = l := fun l hl => ⟨eqv ⟨l, hl⟩, by simp [he]⟩
    have hsum_e : ∀ f : ι → ℤ, ∑ l ∈ s, f l = ∑ j, f (e j) := by
      intro f
      rw [← Finset.sum_coe_sort s f]
      exact (Equiv.sum_comp eqv.symm (fun l : s => f l)).symm
    set x : Fin (n + 2) → ℤ := fun j => g (e j) with hx
    have hwx : ∀ j, w (e j) = G * x j := fun j => hg _ (he_mem j)
    have hx_sum : ∑ j, x j = 0 := by
      have h1 : G * ∑ l ∈ s, g l = 0 := by
        rw [mul_sum, ← hsum]; exact sum_congr rfl fun l hl => (hg l hl).symm
      have h2 := (mul_eq_zero.mp h1).resolve_left hG
      rw [hsum_e] at h2; exact h2
    have hx_sm : ∀ j, Sm U (x j) := fun j =>
      (hsm _ (he_mem j)).of_dvd (fun h0 => (hsm _ (he_mem j)).1 (by rw [hwx, h0, mul_zero]))
        ⟨G, by rw [hwx, mul_comm]⟩
    have hx_p : ∀ p : ℤ, ¬ IsUnit p → ∃ j, ¬ p ∣ x j := by
      intro p hp
      by_contra h
      push Not at h
      apply hp
      have : p ∣ s.gcd g := Finset.dvd_gcd fun l hl => by
        obtain ⟨j, rfl⟩ := he_surj l hl; exact h j
      rw [hg1] at this
      exact isUnit_of_dvd_one this
    have hu2 : ¬ IsUnit (2 : ℤ) := by rw [Int.isUnit_iff]; omega
    have hu3 : ¬ IsUnit (3 : ℤ) := by rw [Int.isUnit_iff]; omega
    rcases subspace_step hS n U x hx_sum hx_sm (hx_p 2 hu2) (hx_p 3 hu3) with
      hb | ⟨c, hc0, hcY, hcrel⟩
    · intro l hl
      obtain ⟨j, rfl⟩ := he_surj l hl
      rw [hwx, Int.natAbs_mul, mul_comm]
      exact Nat.mul_le_mul_right _ ((hb j).trans (le_stepB_bsub _ _ _))
    · -- the relation `∑ c'_l w_l = 0` on `s`, with `c' = 0` at `e (last)`
      classical
      set c' : ι → ℤ := fun l =>
        if h : ∃ j : Fin (n + 1), e j.castSucc = l then c h.choose else 0 with hc'
      have hc'e : ∀ j, c' (e j.castSucc) = c j := by
        intro j
        have h : ∃ j' : Fin (n + 1), e j'.castSucc = e j.castSucc := ⟨j, rfl⟩
        simp only [hc']
        rw [dite_eq_left_of_eq_true (eq_true h)]
        congr 1
        exact Fin.castSucc_injective _ (he_inj h.choose_spec)
      have hc'last : c' (e (Fin.last (n + 1))) = 0 := by
        simp only [hc']
        refine dite_eq_right_of_eq_false (eq_false ?_)
        rintro ⟨j, hj⟩
        exact (Fin.castSucc_lt_last j).ne (he_inj hj)
      have hc'Y : ∀ l, (c' l).natAbs ≤ Ycoef (n + 1) := by
        intro l
        simp only [hc']
        split_ifs
        · exact hcY _
        · simp
      have hrel : ∑ l ∈ s, c' l * w l = 0 := by
        rw [hsum_e, Fin.sum_univ_castSucc, hc'last, zero_mul, add_zero]
        simp only [hc'e, hwx]
        rw [show ∑ j : Fin (n + 1), c j * (G * x j.castSucc) =
            G * ∑ j : Fin (n + 1), c j * x j.castSucc by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, hcrel, mul_zero]
      set T := s.filter (fun l => c' l ≠ 0) with hT
      have hT_ne : T.Nonempty := by
        obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
          by_contra h; push Not at h; exact hc0 (funext h)
        exact ⟨e j.castSucc, mem_filter.mpr ⟨he_mem _, by rw [hc'e]; exact hj⟩⟩
      have hTsum : ∑ l ∈ T, c' l * w l = 0 := by
        rw [hT, Finset.sum_filter_of_ne]
        · exact hrel
        · intro l _ h; exact left_ne_zero_of_mul h
      obtain ⟨P, hPT, hPne, hPsum, hPnd⟩ := minimal_piece T (fun l => c' l * w l) hT_ne hTsum
      have hPs : ∀ l ∈ P, l ∈ s ∧ c' l ≠ 0 := fun l hl => mem_filter.mp (hPT hl)
      have hPcard : P.card ≤ n + 1 := by
        have : P ⊆ s.erase (e (Fin.last (n + 1))) := fun l hl =>
          mem_erase.mpr ⟨fun h => (hPs l hl).2 (h ▸ hc'last), (hPs l hl).1⟩
        exact (card_le_card this).trans (by rw [card_erase_of_mem (he_mem _)]; omega)
      have hPsm : ∀ l ∈ P, Sm (Ycoef (n + 1) * U) (c' l * w l) := fun l hl =>
        ((hsm l (hPs l hl).1).mul (hPs l hl).2).mono (Nat.mul_le_mul_right _ (hc'Y l))
      have hIH1 := ih (Ycoef (n + 1) * U) P (fun l => c' l * w l) hPcard hPsum hPnd hPsm
      obtain ⟨i, hiP, k, hkP, hik⟩ :=
        exists_pair P (fun l => c' l * w l) hPne hPsum (fun l hl => (hPsm l hl).1)
      obtain ⟨p, q, hp, hq, hpM, hqM, hpq⟩ := ratio_of_bound P c' w hiP hkP
        (fun l hl => (hPs l hl).2) (fun l _ => hc'Y l) (fun l hl => (hsm l (hPs l hl).1).1) hIH1
      have h2P : 1 < P.card := Finset.one_lt_card.mpr ⟨i, hiP, k, hkP, hik⟩
      have hmerge := merge_bound s w hcard' (by omega) hsum hnd hsm (hPs i hiP).1 (hPs k hkP).1
        hik hp hq hpM hqM hpq
        (fun s' w' h1 h2 h3 h4 => ih _ s' w' h1 h2 h3 h4)
      intro l hl
      exact (hmerge l hl).trans (Nat.mul_le_mul_right _ (le_stepB_merge _ _ _))


/-- Primitive form: `gcd = 1` gives `|w_l| ≤ Fb (#s) U`. -/
theorem unitSum_bound_primitive (hS : SchmidtSubspaceEffective) {U : ℕ} (s : Finset ι)
    (w : ι → ℤ) (hsum : ∑ l ∈ s, w l = 0) (hnd : NonDeg s w) (hsm : ∀ l ∈ s, Sm U (w l))
    (hprim : s.gcd w = 1) : ∀ l ∈ s, (w l).natAbs ≤ Fb s.card U := by
  intro l hl
  simpa [hprim] using unitSum_bound hS s.card U s w le_rfl hsum hnd hsm l hl

end Induction

/-- **Effective `{2,3}`-unit equation (Evertse-type), conditional on
`SchmidtSubspaceEffective`, with no valuation-separation hypothesis.**
Let `x_i = 2^{a_i} 3^{b_i} u_i` (`i = 0, …, n`) with `u_i ≠ 0`, `|u_i| ≤ U`,
`x_0 + ⋯ + x_n = 0`, no vanishing non-empty proper subsum, and `gcd(x_0, …, x_n) = 1`.
Then `|x_i| ≤ Fb (n + 1) U` for every `i`, with `Fb` the explicit recursive bound above. -/
theorem effective_unit_equation (hS : SchmidtSubspaceEffective) {n U : ℕ}
    (x : Fin (n + 1) → ℤ) (a b : Fin (n + 1) → ℕ) (u : Fin (n + 1) → ℤ)
    (hx : ∀ i, x i = 2 ^ a i * 3 ^ b i * u i) (hu : ∀ i, u i ≠ 0) (hU : ∀ i, |u i| ≤ U)
    (hsum : ∑ i, x i = 0)
    (hnd : ∀ Q : Finset (Fin (n + 1)), Q.Nonempty → Q ≠ univ → ∑ i ∈ Q, x i ≠ 0)
    (hprim : univ.gcd x = 1) : ∀ i, |x i| ≤ Fb (n + 1) U := by
  intro i
  have hsm : ∀ j ∈ (univ : Finset (Fin (n + 1))), Sm U (x j) := fun j _ => by
    rw [hx j]
    refine sm_of_eq (hu j) ?_
    have := hU j
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have h := unitSum_bound_primitive hS univ x hsum (fun Q hQ => hnd Q) hsm hprim i (mem_univ i)
  rw [card_univ, Fintype.card_fin] at h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

/-- Projective form of `effective_unit_equation` (no `gcd` normalisation):
`|x_i| ≤ Fb (n + 1) U · gcd(x)`. -/
theorem effective_unit_equation_proj (hS : SchmidtSubspaceEffective) {n U : ℕ}
    (x : Fin (n + 1) → ℤ) (a b : Fin (n + 1) → ℕ) (u : Fin (n + 1) → ℤ)
    (hx : ∀ i, x i = 2 ^ a i * 3 ^ b i * u i) (hu : ∀ i, u i ≠ 0) (hU : ∀ i, |u i| ≤ U)
    (hsum : ∑ i, x i = 0)
    (hnd : ∀ Q : Finset (Fin (n + 1)), Q.Nonempty → Q ≠ univ → ∑ i ∈ Q, x i ≠ 0) :
    ∀ i, |x i| ≤ Fb (n + 1) U * |univ.gcd x| := by
  intro i
  have hsm : ∀ j ∈ (univ : Finset (Fin (n + 1))), Sm U (x j) := fun j _ => by
    rw [hx j]
    refine sm_of_eq (hu j) ?_
    have := hU j
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have h := unitSum_bound hS (n + 1) U univ x (by simp) hsum (fun Q hQ => hnd Q) hsm i
    (mem_univ i)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h

end CollatzConjecture.Ledger.EffectiveUnitSums
