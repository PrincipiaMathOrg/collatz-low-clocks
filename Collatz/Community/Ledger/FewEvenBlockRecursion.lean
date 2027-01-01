import Collatz.Community.Ledger.CoalescenceRecursion

/-!
# Few-even-steps one-block recursion: Lemmas Q and C of t3-cN (confirmed by critic-361)

Words are `List Bool` (`true` = odd letter), `c_w` is the landed `cw`, `V`/`N` are the landed
`V_{ℓ,k}` / `N_{ℓ,k}` of `CoalescenceRecursion`, `cat` is the block product of
`BlockTwoCollisions`, and `T = Td 1`, `pw 1 x L` (parity word) are from `OffCoherentDecay`.

* **Lemma Q** (every real `q ≥ 1`): `Sq_cat_le`, `nrm_cat_le` (one profile,
  `‖Gf(P×S)‖_q ≤ ‖Gf(P)‖_q‖Gf(S)‖_q`), `lemmaQ`
  (`‖N_{a+b,J}‖_q ≤ Σ_{k₁+k₂=J} ‖N_{a,k₁}‖_q‖N_{b,k₂}‖_q`), `lemmaQ_chernoff_sum`,
  `lemmaQ_chernoff` (`‖N_{Bℓ,J}‖_q x^J ≤ (Σ_k ‖N_{ℓ,k}‖_q x^k)^B`, `x > 0`).
* **Lemma C**: `lemmaC_cnt` (window form, any next-scale bound `G`), `lemmaC`
  (`F(K,L,e) ≤ Σ_J min{C(K,J), ‖N_{K,J}‖_q (2F(m_J, L−K, e−K+J))^{1−1/q}}`, any `m_J` with
  `3^J ≤ 2^{m_J}`), `lemmaC_maxfib` (`q = ∞`).
* Dynamics used: `pw_add`, `epar_add` (`e_{K+L} = (K−J) + e_L∘T^K`), `window`
  (`x ∈ [b2^K, c2^K) ⇒ T^K x ∈ [3^J b, 3^J c)`), `pw_injOn` (Terras injectivity), `pw_cong`
  (`c_w ≡ 2^K y mod 3^J`), `card_V` (`|V_{ℓ,k}| = C(ℓ,k)`).
-/

namespace CollatzConjecture.Ledger.FewEvenBlockRecursion

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (cw cw_append Td pw pw_length iterate_identity)
open CollatzConjecture.Ledger.BlockTwoCollisions (cat card_filter_cat_le cw_concat
  isCoprime_three_two)
open CollatzConjecture.Ledger.CoalescenceRecursion (V mem_V N Nfib)

/-! ## Part 0. Generic finite sums -/

/-- An affine change of variable `t ↦ α + β t` (`β` a unit mod `n`) permutes residues mod `n`. -/
theorem sum_range_affine (n : ℕ) (hn : 0 < n) (f : ℤ → ℝ)
    (hf : ∀ x y : ℤ, x ≡ y [ZMOD n] → f x = f y) (α β : ℤ) (hβ : IsCoprime β n) :
    ∑ t ∈ range n, f (α + β * t) = ∑ t ∈ range n, f t := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  set i : ℕ → ℕ := fun t => ((α + β * t) % n).toNat with hi
  have hmem : ∀ t ∈ range n, i t ∈ range n := by
    intro t _
    rw [mem_range, hi]
    have h1 := Int.emod_lt_of_pos (α + β * t) hn'
    have h2 := Int.emod_nonneg (α + β * t) hn'.ne'
    simp only
    omega
  have hinj : ∀ t₁ ∈ range n, ∀ t₂ ∈ range n, i t₁ = i t₂ → t₁ = t₂ := by
    intro t₁ h₁ t₂ h₂ he
    rw [mem_range] at h₁ h₂
    have e1 := Int.emod_nonneg (α + β * t₁) hn'.ne'
    have e2 := Int.emod_nonneg (α + β * t₂) hn'.ne'
    have he' : (α + β * t₁) % n = (α + β * t₂) % n := by
      simp only [hi] at he; omega
    have hd : (n : ℤ) ∣ β * ((t₁ : ℤ) - t₂) := by
      have := Int.ModEq.dvd he'.symm
      convert this using 1; ring
    have hd' : (n : ℤ) ∣ (t₁ : ℤ) - t₂ := hβ.symm.dvd_of_dvd_mul_left hd
    have : (t₁ : ℤ) - t₂ = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hd'
      rw [abs_lt]; constructor <;> omega
    omega
  refine Finset.sum_nbij i hmem (fun a ha b hb h => hinj a ha b hb h) ?_ ?_
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := surj_on_of_inj_on_of_card_le (fun t _ => i t) (fun t ht => hmem t ht)
      (fun a b ha hb h => hinj a ha b hb h) le_rfl y hy
    exact ⟨a, ha, rfl⟩
  · intro t _
    apply hf
    simp only [hi]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')]
    exact (Int.mod_modEq _ _).symm

/-- Splitting `ρ < n·m` as `ρ = σ + n t`, `σ < n`, `t < m`. -/
theorem sum_range_mul (n m : ℕ) (h : ℕ → ℝ) :
    ∑ ρ ∈ range (n * m), h ρ = ∑ σ ∈ range n, ∑ t ∈ range m, h (σ + n * t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    refine sum_congr rfl (fun σ _ => ?_)
    rw [add_comm]

/-- Finite Minkowski: `‖Σ_i f_i‖_q ≤ Σ_i ‖f_i‖_q` for nonnegative `f`, `q ≥ 1`. -/
theorem Lp_sum_le {ι κ : Type*} [DecidableEq ι] (s : Finset ι) (T : Finset κ) (f : ι → κ → ℝ)
    (hf : ∀ i t, 0 ≤ f i t) {q : ℝ} (hq : 1 ≤ q) :
    (∑ t ∈ T, (∑ i ∈ s, f i t) ^ q) ^ (1 / q) ≤ ∑ i ∈ s, (∑ t ∈ T, f i t ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    rw [Real.zero_rpow hq0.ne', sum_const_zero, Real.zero_rpow (by positivity)]
  | insert i s hi ih =>
    rw [sum_insert hi]
    have := Real.Lp_add_le_of_nonneg (s := T) (f := fun t => f i t)
      (g := fun t => ∑ j ∈ s, f j t) hq (fun t _ => hf i t)
      (fun t _ => sum_nonneg (fun j _ => hf j t))
    simp only [sum_insert hi]
    linarith

/-- Hölder against the constant function: `Σ_{y∈Y} f ≤ |Y|^{1−1/q}·(Σ_{y∈Y} f^q)^{1/q}`. -/
theorem sum_le_card_rpow_mul {ι : Type*} (Y : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ Y, f i ≤ (Y.card : ℝ) ^ (1 - 1 / q) * (∑ i ∈ Y, f i ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Y) (f := f) hq
    (fun i _ => hf i)
  have hS : 0 ≤ ∑ i ∈ Y, f i := sum_nonneg (fun i _ => hf i)
  have hc : (0 : ℝ) ≤ Y.card := by positivity
  have hT : 0 ≤ ∑ i ∈ Y, f i ^ q := sum_nonneg (fun i _ => Real.rpow_nonneg (hf i) _)
  calc ∑ i ∈ Y, f i = ((∑ i ∈ Y, f i) ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul hS, mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ ((Y.card : ℝ) ^ (q - 1) * ∑ i ∈ Y, f i ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hS _) h (by positivity)
    _ = (Y.card : ℝ) ^ (1 - 1 / q) * (∑ i ∈ Y, f i ^ q) ^ (1 / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) hT, ← Real.rpow_mul hc]
        congr 2
        field_simp

/-! ## Part 1. Lemma Q: every `ℓ^q` norm of the fibre counts is sub-multiplicative -/

/-- Fibre count `#{w ∈ P : c_w ≡ ρ (mod 3^k)}`. -/
def Gf (k : ℕ) (P : Finset (List Bool)) (ρ : ℤ) : ℕ :=
  (P.filter (fun w => cw w ≡ ρ [ZMOD 3 ^ k])).card

/-- `Σ_{ρ mod 3^k} Gf(ρ)^q`, the `q`-th power of the `ℓ^q` norm of the fibre counts. -/
noncomputable def Sq (k : ℕ) (P : Finset (List Bool)) (q : ℝ) : ℝ :=
  ∑ ρ ∈ range (3 ^ k), ((Gf k P ρ : ℕ) : ℝ) ^ q

/-- The `ℓ^q` norm `(Σ_ρ Gf(ρ)^q)^{1/q}`. -/
noncomputable def nrm (k : ℕ) (P : Finset (List Bool)) (q : ℝ) : ℝ := Sq k P q ^ (1 / q)

lemma Gf_congr (k : ℕ) (P : Finset (List Bool)) {ρ ρ' : ℤ} (h : ρ ≡ ρ' [ZMOD 3 ^ k]) :
    Gf k P ρ = Gf k P ρ' := by
  unfold Gf
  congr 1
  exact filter_congr (fun w _ => ⟨fun h1 => h1.trans h, fun h1 => h1.trans h.symm⟩)

lemma Sq_nonneg (k : ℕ) (P : Finset (List Bool)) (q : ℝ) : 0 ≤ Sq k P q :=
  sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Translation invariance of `Sq`. -/
lemma Sq_shift (k : ℕ) (P : Finset (List Bool)) (q : ℝ) (τ : ℤ) :
    ∑ t ∈ range (3 ^ k), ((Gf k P (τ + t) : ℕ) : ℝ) ^ q = Sq k P q := by
  have := sum_range_affine (3 ^ k) (by positivity) (fun ρ => ((Gf k P ρ : ℕ) : ℝ) ^ q)
    (fun x y h => by
      rw [Gf_congr k P (by exact_mod_cast h)]) τ 1 (isCoprime_one_left)
  simpa [Sq] using this

/-- Unit-multiplication invariance of `Sq`. -/
lemma Sq_mul_unit (k : ℕ) (P : Finset (List Bool)) (q : ℝ) (u : ℤ)
    (hu : IsCoprime u ((3 : ℤ) ^ k)) :
    ∑ t ∈ range (3 ^ k), ((Gf k P (u * t) : ℕ) : ℝ) ^ q = Sq k P q := by
  have := sum_range_affine (3 ^ k) (by positivity) (fun ρ => ((Gf k P ρ : ℕ) : ℝ) ^ q)
    (fun x y h => by
      rw [Gf_congr k P (by exact_mod_cast h)]) 0 u (by exact_mod_cast hu)
  simpa [Sq] using this

/-- The divisibility split behind Lemma Q. -/
lemma key_iff (n₁ n₂ X Y σ t : ℤ) (hn₂ : n₂ ≠ 0) :
    n₂ * n₁ ∣ σ + n₂ * t - (n₂ * X + Y) ↔ n₂ ∣ σ - Y ∧ n₁ ∣ (σ - Y) / n₂ + t - X := by
  constructor
  · intro h
    have h2 : n₂ ∣ σ - Y := by
      have := (dvd_mul_right n₂ n₁).trans h
      have h3 : n₂ ∣ n₂ * (t - X) := ⟨t - X, rfl⟩
      have := dvd_sub this h3
      convert this using 1; ring
    refine ⟨h2, ?_⟩
    obtain ⟨τ, hτ⟩ := h2
    have hq : (σ - Y) / n₂ = τ := by rw [hτ]; exact Int.mul_ediv_cancel_left τ hn₂
    rw [hq]
    have : n₂ * n₁ ∣ n₂ * (τ + t - X) := by
      convert h using 1; linear_combination (-1 : ℤ) * hτ
    exact (mul_dvd_mul_iff_left hn₂).mp this
  · rintro ⟨⟨τ, hτ⟩, h⟩
    have hq : (σ - Y) / n₂ = τ := by rw [hτ]; exact Int.mul_ediv_cancel_left τ hn₂
    rw [hq] at h
    have := mul_dvd_mul_left n₂ h
    convert this using 1; linear_combination hτ

/-- **Lemma Q, one profile.**  For `P` of one length `a` and `S` with `k₂` odd letters per word,
`Σ_ρ Gf_{k₁+k₂}(P×S)(ρ)^q ≤ (Σ Gf_{k₁}(P)^q)·(Σ Gf_{k₂}(S)^q)` for every real `q ≥ 1`. -/
theorem Sq_cat_le {P S : Finset (List Bool)} {a k₁ k₂ : ℕ} (hP : ∀ p ∈ P, p.length = a)
    (hS : ∀ s ∈ S, s.count true = k₂) {q : ℝ} (hq : 1 ≤ q) :
    Sq (k₁ + k₂) (cat P S) q ≤ Sq k₁ P q * Sq k₂ S q := by
  classical
  have hq0 : 0 < q := by linarith
  have h3 : (0 : ℤ) < 3 ^ k₂ := by positivity
  set n₂ : ℤ := 3 ^ k₂ with hn₂
  set n₁ : ℤ := 3 ^ k₁ with hn₁
  -- the pair count
  set M : ℤ → ℕ := fun ρ =>
    ((P ×ˢ S).filter (fun x => cw (x.1 ++ x.2) ≡ ρ [ZMOD 3 ^ (k₁ + k₂)])).card with hM
  have hGM : ∀ ρ, Gf (k₁ + k₂) (cat P S) ρ ≤ M ρ := fun ρ => card_filter_cat_le _ _ _
  -- the classes `S_σ` and the shifts `τ`
  set Sσ : ℤ → Finset (List Bool) := fun σ => S.filter (fun s => n₂ ∣ σ - 2 ^ a * cw s)
  set τ : ℤ → List Bool → ℤ := fun σ s => (σ - 2 ^ a * cw s) / n₂
  have hMσ : ∀ (σ t : ℤ), (M (σ + n₂ * t) : ℝ) =
      ∑ s ∈ Sσ σ, ((Gf k₁ P (τ σ s + t) : ℕ) : ℝ) := by
    intro σ t
    have e1 : M (σ + n₂ * t) = ∑ s ∈ Sσ σ, Gf k₁ P (τ σ s + t) := by
      simp only [hM, Gf, Sσ, τ]
      rw [card_filter, sum_product_right, sum_filter]
      refine sum_congr rfl (fun s hs => ?_)
      rw [card_filter]
      have hiff : ∀ p ∈ P, (cw (p ++ s) ≡ σ + n₂ * t [ZMOD 3 ^ (k₁ + k₂)]) ↔
          (n₂ ∣ σ - 2 ^ a * cw s ∧ cw p ≡ (σ - 2 ^ a * cw s) / n₂ + t [ZMOD 3 ^ k₁]) := by
        intro p hp
        rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, cw_concat (hP p hp) (hS s hs), pow_add,
          mul_comm ((3 : ℤ) ^ k₁)]
        exact key_iff n₁ n₂ _ _ _ _ h3.ne'
      split_ifs with hsσ
      · refine sum_congr rfl (fun p hp => ?_)
        simp only [hiff p hp, hsσ, true_and]
      · refine sum_eq_zero (fun p hp => ?_)
        simp only [hiff p hp, hsσ, false_and, ite_false]
    rw [e1]; push_cast; rfl
  -- `|S_σ|` is a fibre of `S`
  obtain ⟨u, v, huv⟩ := (isCoprime_three_two k₂ a).symm
  have hcard : ∀ σ : ℤ, (Sσ σ).card = Gf k₂ S (u * σ) := by
    intro σ
    simp only [Sσ, Gf]
    congr 1
    refine filter_congr (fun s _ => ?_)
    show n₂ ∣ σ - 2 ^ a * cw s ↔ cw s ≡ u * σ [ZMOD 3 ^ k₂]
    rw [Int.modEq_iff_dvd]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨u * c - v * cw s, ?_⟩
      linear_combination u * hc + cw s * huv
    · rintro ⟨c, hc⟩
      refine ⟨2 ^ a * c + σ * v, ?_⟩
      linear_combination (2 : ℤ) ^ a * hc - σ * huv
  have hu : IsCoprime u ((3 : ℤ) ^ k₂) := ⟨2 ^ a, v, by linear_combination huv⟩
  -- the main estimate for fixed `σ`
  have hfix : ∀ σ : ℤ, ∑ t ∈ range (3 ^ k₁), (M (σ + n₂ * t) : ℝ) ^ q
      ≤ ((Sσ σ).card : ℝ) ^ q * Sq k₁ P q := by
    intro σ
    have hc : (0 : ℝ) ≤ (Sσ σ).card := by positivity
    calc ∑ t ∈ range (3 ^ k₁), (M (σ + n₂ * t) : ℝ) ^ q
        ≤ ∑ t ∈ range (3 ^ k₁), ((Sσ σ).card : ℝ) ^ (q - 1) *
            ∑ s ∈ Sσ σ, ((Gf k₁ P (τ σ s + t) : ℕ) : ℝ) ^ q := by
          refine sum_le_sum (fun t _ => ?_)
          rw [hMσ]
          exact Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg _ hq (fun _ _ => by positivity)
      _ = ((Sσ σ).card : ℝ) ^ (q - 1) * ∑ s ∈ Sσ σ, Sq k₁ P q := by
          rw [← mul_sum, sum_comm]
          congr 1
          refine sum_congr rfl (fun s _ => ?_)
          exact_mod_cast Sq_shift k₁ P q (τ σ s)
      _ = ((Sσ σ).card : ℝ) ^ q * Sq k₁ P q := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          congr 1
          conv_rhs => rw [show q = (q - 1) + 1 by ring]
          rw [Real.rpow_add' hc (by linarith), Real.rpow_one]
  calc Sq (k₁ + k₂) (cat P S) q
      ≤ ∑ ρ ∈ range (3 ^ (k₁ + k₂)), (M ρ : ℝ) ^ q := by
        refine sum_le_sum (fun ρ _ => ?_)
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hGM ρ) hq0.le
    _ = ∑ σ ∈ range (3 ^ k₂), ∑ t ∈ range (3 ^ k₁), (M ((σ : ℤ) + n₂ * (t : ℤ)) : ℝ) ^ q := by
        rw [pow_add, mul_comm, sum_range_mul]
        push_cast; rfl
    _ ≤ ∑ σ ∈ range (3 ^ k₂), ((Sσ σ).card : ℝ) ^ q * Sq k₁ P q :=
        sum_le_sum (fun σ _ => hfix σ)
    _ = Sq k₁ P q * Sq k₂ S q := by
        rw [← sum_mul, mul_comm]
        congr 1
        simp_rw [hcard]
        exact Sq_mul_unit k₂ S q u hu

/-- **Lemma Q, one profile, norm form.** `‖Gf(P×S)‖_q ≤ ‖Gf(P)‖_q·‖Gf(S)‖_q`. -/
theorem nrm_cat_le {P S : Finset (List Bool)} {a k₁ k₂ : ℕ} (hP : ∀ p ∈ P, p.length = a)
    (hS : ∀ s ∈ S, s.count true = k₂) {q : ℝ} (hq : 1 ≤ q) :
    nrm (k₁ + k₂) (cat P S) q ≤ nrm k₁ P q * nrm k₂ S q := by
  unfold nrm
  rw [← Real.mul_rpow (Sq_nonneg _ _ _) (Sq_nonneg _ _ _)]
  exact Real.rpow_le_rpow (Sq_nonneg _ _ _) (Sq_cat_le hP hS hq) (by
    have : 0 < q := by linarith
    positivity)

/-! ### Lemma Q for the type classes `V_{ℓ,k}` and the landed `N_{ℓ,k}` -/

/-- A word of length `a + b` with `J` odd letters splits as a profile `(k₁, J − k₁)`. -/
lemma V_subset_biUnion (a b J : ℕ) :
    V (a + b) J ⊆ (range (J + 1)).biUnion (fun k₁ => cat (V a k₁) (V b (J - k₁))) := by
  intro w hw
  rw [mem_V] at hw
  have hsplit := List.take_append_drop a w
  have hc : (w.take a).count true + (w.drop a).count true = J := by
    rw [← List.count_append, hsplit, hw.2]
  rw [mem_biUnion]
  refine ⟨(w.take a).count true, mem_range.mpr (by omega), ?_⟩
  unfold cat
  rw [mem_image]
  refine ⟨(w.take a, w.drop a), mem_product.mpr ⟨?_, ?_⟩, hsplit⟩
  · rw [mem_V]; refine ⟨?_, rfl⟩; rw [List.length_take, hw.1]; omega
  · rw [mem_V]; refine ⟨?_, ?_⟩
    · rw [List.length_drop, hw.1]; omega
    · show (w.drop a).count true = J - (w.take a).count true
      omega

lemma Gf_V_le (a b J : ℕ) (ρ : ℤ) :
    Gf J (V (a + b) J) ρ ≤ ∑ k₁ ∈ range (J + 1), Gf J (cat (V a k₁) (V b (J - k₁))) ρ := by
  classical
  unfold Gf
  calc ((V (a + b) J).filter (fun w => cw w ≡ ρ [ZMOD 3 ^ J])).card
      ≤ ((range (J + 1)).biUnion (fun k₁ => (cat (V a k₁) (V b (J - k₁))).filter
          (fun w => cw w ≡ ρ [ZMOD 3 ^ J]))).card := by
        apply card_le_card
        intro w hw
        rw [mem_filter] at hw
        have := V_subset_biUnion a b J hw.1
        rw [mem_biUnion] at this ⊢
        obtain ⟨k, hk, hw'⟩ := this
        exact ⟨k, hk, mem_filter.mpr ⟨hw', hw.2⟩⟩
    _ ≤ _ := card_biUnion_le

/-- **Lemma Q (two blocks, all profiles).** `‖Gf_J(V_{a+b,J})‖_q ≤ Σ_{k₁} ‖Gf(V_{a,k₁})‖_q·‖Gf(V_{b,J−k₁})‖_q`. -/
theorem nrm_V_le (a b J : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    nrm J (V (a + b) J) q ≤
      ∑ k₁ ∈ range (J + 1), nrm k₁ (V a k₁) q * nrm (J - k₁) (V b (J - k₁)) q := by
  have hq0 : 0 < q := by linarith
  calc nrm J (V (a + b) J) q
      ≤ (∑ ρ ∈ range (3 ^ J), (∑ k₁ ∈ range (J + 1),
          ((Gf J (cat (V a k₁) (V b (J - k₁))) ρ : ℕ) : ℝ)) ^ q) ^ (1 / q) := by
        unfold nrm Sq
        refine Real.rpow_le_rpow (sum_nonneg (fun _ _ => by positivity))
          (sum_le_sum (fun ρ _ => ?_)) (by positivity)
        refine Real.rpow_le_rpow (by positivity) ?_ hq0.le
        exact_mod_cast Gf_V_le a b J ρ
    _ ≤ ∑ k₁ ∈ range (J + 1), nrm J (cat (V a k₁) (V b (J - k₁))) q := by
        unfold nrm Sq
        exact Lp_sum_le _ _ (fun k₁ (ρ : ℕ) => ((Gf J (cat (V a k₁) (V b (J - k₁))) ρ : ℕ) : ℝ))
          (fun _ _ => by positivity) hq
    _ ≤ _ := by
        refine sum_le_sum (fun k₁ hk => ?_)
        have hk' : k₁ ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have := nrm_cat_le (P := V a k₁) (S := V b (J - k₁)) (a := a) (k₁ := k₁) (k₂ := J - k₁)
          (fun p hp => (mem_V.mp hp).1) (fun s hs => (mem_V.mp hs).2) hq
        rwa [Nat.add_sub_cancel' hk'] at this

/-- `‖N_{ℓ,k}‖_q = (Σ_{y < 3^k} N_{ℓ,k}(y)^q)^{1/q}` for the landed `N` (sf2's `N_{ℓ,k}`; up to the
bijection `y ↦ T^ℓ`-value this is t3-cN's fibre count of `T^ℓ` on `V_{ℓ,k}`). -/
noncomputable def nN (ℓ k : ℕ) (q : ℝ) : ℝ :=
  (∑ y ∈ range (3 ^ k), ((N ℓ k y : ℕ) : ℝ) ^ q) ^ (1 / q)

lemma N_eq_Gf (ℓ k : ℕ) (y : ℤ) : N ℓ k y = Gf k (V ℓ k) (2 ^ ℓ * y) := rfl

theorem nN_eq_nrm (ℓ k : ℕ) (q : ℝ) : nN ℓ k q = nrm k (V ℓ k) q := by
  unfold nN nrm
  congr 1
  simp_rw [N_eq_Gf]
  exact Sq_mul_unit k (V ℓ k) q (2 ^ ℓ) (isCoprime_three_two k ℓ).symm

/-- **Lemma Q (t3-cN), real `q ≥ 1`.** For `K = a + b`:
`‖N_{a+b,J}‖_q ≤ Σ_{k₁+k₂=J} ‖N_{a,k₁}‖_q·‖N_{b,k₂}‖_q`. -/
theorem lemmaQ (a b J : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    nN (a + b) J q ≤ ∑ k₁ ∈ range (J + 1), nN a k₁ q * nN b (J - k₁) q := by
  simp_rw [nN_eq_nrm]
  exact nrm_V_le a b J hq

lemma nN_nonneg (ℓ k : ℕ) (q : ℝ) : 0 ≤ nN ℓ k q :=
  Real.rpow_nonneg (sum_nonneg (fun _ _ => by positivity)) _

lemma nN_eq_zero {ℓ k : ℕ} (h : ℓ < k) {q : ℝ} (hq : 0 < q) : nN ℓ k q = 0 := by
  have hV : V ℓ k = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_V] at hw
    have := List.count_le_length (a := true) (l := w)
    omega
  unfold nN
  simp only [N, Nfib, hV, filter_empty, card_empty, Nat.cast_zero]
  rw [Real.zero_rpow hq.ne', sum_const_zero, Real.zero_rpow (by positivity)]

lemma nN_zero_zero (q : ℝ) : nN 0 0 q = 1 := by
  unfold nN
  simp [CollatzConjecture.Ledger.CoalescenceRecursion.N_zero_zero]

/-- Cauchy product of nonnegative sequences, truncated: `Σ_{m<n} Σ_{k≤m} f_k g_{m−k} ≤ (Σ f)(Σ g)`. -/
lemma diag_le (n : ℕ) (f g : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) :
    ∑ m ∈ range n, ∑ k ∈ range (m + 1), f k * g (m - k) ≤
      (∑ k ∈ range n, f k) * ∑ k ∈ range n, g k := by
  rw [sum_range_diag_flip n (fun k j => f k * g j), sum_mul_sum]
  refine sum_le_sum (fun m _ => sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro k hk; rw [mem_range] at hk ⊢; omega
  · intro _ _ _; exact mul_nonneg (hf _) (hg _)

lemma sum_range_eq_of_zero (n n' : ℕ) (h : n ≤ n') (f : ℕ → ℝ) (hf : ∀ k, n ≤ k → f k = 0) :
    ∑ k ∈ range n', f k = ∑ k ∈ range n, f k := by
  symm
  apply sum_subset
  · intro k hk; rw [mem_range] at hk ⊢; omega
  · intro k _ hk; rw [mem_range] at hk; exact hf k (by omega)

/-- **Lemma Q, Chernoff form (t3-cN §1).**  For blocks of one length `ℓ`, every `x > 0`
(t3-cN's `x = 2^s`) and every `B`:
`Σ_J ‖N_{Bℓ,J}‖_q x^J ≤ (Σ_k ‖N_{ℓ,k}‖_q x^k)^B`. -/
theorem lemmaQ_chernoff_sum (ℓ : ℕ) {q : ℝ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 ≤ x) (B : ℕ) :
    ∑ J ∈ range (B * ℓ + 1), nN (B * ℓ) J q * x ^ J ≤
      (∑ k ∈ range (ℓ + 1), nN ℓ k q * x ^ k) ^ B := by
  have hq0 : 0 < q := by linarith
  induction B with
  | zero => simp [nN_zero_zero]
  | succ B ih =>
    set f : ℕ → ℝ := fun k => nN (B * ℓ) k q * x ^ k with hfdef
    set g : ℕ → ℝ := fun k => nN ℓ k q * x ^ k with hgdef
    have hf0 : ∀ k, 0 ≤ f k := fun k => mul_nonneg (nN_nonneg _ _ _) (pow_nonneg hx _)
    have hg0 : ∀ k, 0 ≤ g k := fun k => mul_nonneg (nN_nonneg _ _ _) (pow_nonneg hx _)
    have hn : (B + 1) * ℓ = B * ℓ + ℓ := by ring
    rw [hn]
    calc ∑ J ∈ range (B * ℓ + ℓ + 1), nN (B * ℓ + ℓ) J q * x ^ J
        ≤ ∑ J ∈ range (B * ℓ + ℓ + 1), ∑ k ∈ range (J + 1), f k * g (J - k) := by
          refine sum_le_sum (fun J _ => ?_)
          calc nN (B * ℓ + ℓ) J q * x ^ J
              ≤ (∑ k ∈ range (J + 1), nN (B * ℓ) k q * nN ℓ (J - k) q) * x ^ J :=
                mul_le_mul_of_nonneg_right (lemmaQ _ _ _ hq) (pow_nonneg hx _)
            _ = ∑ k ∈ range (J + 1), f k * g (J - k) := by
                rw [sum_mul]
                refine sum_congr rfl (fun k hk => ?_)
                have : k ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hk)
                simp only [hfdef, hgdef]
                have hx' : x ^ J = x ^ k * x ^ (J - k) := by
                  rw [← pow_add, Nat.add_sub_cancel' this]
                rw [hx']; ring
      _ ≤ (∑ k ∈ range (B * ℓ + ℓ + 1), f k) * ∑ k ∈ range (B * ℓ + ℓ + 1), g k :=
          diag_le _ f g hf0 hg0
      _ = (∑ k ∈ range (B * ℓ + 1), f k) * ∑ k ∈ range (ℓ + 1), g k := by
          rw [sum_range_eq_of_zero (B * ℓ + 1) _ (by omega) f
                (fun k hk => by simp [hfdef, nN_eq_zero (show B * ℓ < k by omega) hq0]),
              sum_range_eq_of_zero (ℓ + 1) _ (by omega) g
                (fun k hk => by simp [hgdef, nN_eq_zero (show ℓ < k by omega) hq0])]
      _ ≤ (∑ k ∈ range (ℓ + 1), g k) ^ B * ∑ k ∈ range (ℓ + 1), g k :=
          mul_le_mul_of_nonneg_right ih (sum_nonneg (fun k _ => hg0 k))
      _ = _ := by rw [pow_succ]

/-- **Lemma Q, Chernoff form, one `J`:** `‖N_{Bℓ,J}‖_q ≤ x^{−J}·(Σ_k ‖N_{ℓ,k}‖_q x^k)^B`, `x > 0`. -/
theorem lemmaQ_chernoff (ℓ : ℕ) {q : ℝ} (hq : 1 ≤ q) {x : ℝ} (hx : 0 < x) (B J : ℕ) :
    nN (B * ℓ) J q * x ^ J ≤ (∑ k ∈ range (ℓ + 1), nN ℓ k q * x ^ k) ^ B := by
  have hq0 : 0 < q := by linarith
  refine le_trans ?_ (lemmaQ_chernoff_sum ℓ hq hx.le B)
  by_cases hJ : J < B * ℓ + 1
  · exact single_le_sum (f := fun J => nN (B * ℓ) J q * x ^ J)
      (fun i _ => mul_nonneg (nN_nonneg _ _ _) (pow_nonneg hx.le _)) (mem_range.mpr hJ)
  · rw [nN_eq_zero (by omega) hq0, zero_mul]
    exact sum_nonneg (fun i _ => mul_nonneg (nN_nonneg _ _ _) (pow_nonneg hx.le _))

/-! ## Part 2. Lemma C: the one-block recursion for the few-even-steps count -/

/-- `e_L(x)`: the number of even steps among the first `L` steps of `T = T_1` from `x`. -/
def epar (L : ℕ) (x : ℤ) : ℕ := (pw 1 x L).count false

/-- `#{x ∈ [b·2^K, (b+1)·2^K) : e_L(x) ≤ e}`. -/
def cnt (K L e b : ℕ) : ℕ :=
  ((Ico ((b : ℤ) * 2 ^ K) (((b : ℤ) + 1) * 2 ^ K)).filter (fun x => epar L x ≤ e)).card

/-- t3-cN's `F(K, L, e) = max_{b ≥ 0} #{x ∈ [b2^K, (b+1)2^K) : e_L(x) ≤ e}`. -/
noncomputable def F (K L e : ℕ) : ℕ := ⨆ b : ℕ, cnt K L e b

lemma cnt_le (K L e b : ℕ) : cnt K L e b ≤ 2 ^ K := by
  unfold cnt
  refine (card_filter_le _ _).trans ?_
  rw [Int.card_Ico]
  have : ((b : ℤ) + 1) * 2 ^ K - b * 2 ^ K = ((2 ^ K : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

lemma bdd_cnt (K L e : ℕ) : BddAbove (Set.range (cnt K L e)) :=
  ⟨2 ^ K, by rintro _ ⟨b, rfl⟩; exact cnt_le K L e b⟩

lemma cnt_le_F (K L e b : ℕ) : cnt K L e b ≤ F K L e := le_ciSup (bdd_cnt K L e) b

lemma F_attained (K L e : ℕ) : ∃ b, cnt K L e b = F K L e := by
  have := Nat.sSup_mem (Set.range_nonempty (cnt K L e)) (bdd_cnt K L e)
  obtain ⟨b, hb⟩ := this
  exact ⟨b, hb⟩

/-- `pw` of a concatenated time interval. -/
lemma pw_add (d x : ℤ) (K L : ℕ) : pw d x (K + L) = pw d x K ++ pw d ((Td d)^[K] x) L := by
  induction K generalizing x with
  | zero => simp [pw]
  | succ K ih =>
    rw [show K + 1 + L = (K + L) + 1 by ring]
    simp only [pw, ih, Function.iterate_succ_apply, List.cons_append]

lemma count_false_pw (x : ℤ) (K : ℕ) : (pw 1 x K).count false = K - (pw 1 x K).count true := by
  have := List.count_true_add_count_false (pw 1 x K)
  rw [pw_length] at this
  omega

/-- `e_{K+L}(x) = (K − J) + e_L(T^K x)`, `J` the number of odd letters among the first `K`. -/
lemma epar_add (x : ℤ) (K L : ℕ) :
    epar (K + L) x = (K - (pw 1 x K).count true) + epar L ((Td 1)^[K] x) := by
  unfold epar
  rw [pw_add, List.count_append, count_false_pw]

lemma count_true_pw_le (x : ℤ) (K : ℕ) : (pw 1 x K).count true ≤ K := by
  have := List.count_le_length (a := true) (l := pw 1 x K)
  rwa [pw_length] at this

/-- The window: `x ∈ [b·2^K, c·2^K)` ⇒ `T^K x ∈ [3^J b, 3^J c)`. -/
theorem window (K : ℕ) : ∀ x b c : ℤ, b * 2 ^ K ≤ x → x < c * 2 ^ K →
    3 ^ (pw 1 x K).count true * b ≤ (Td 1)^[K] x ∧
      (Td 1)^[K] x < 3 ^ (pw 1 x K).count true * c := by
  induction K with
  | zero => intro x b c h1 h2; simp [pw] at h1 h2 ⊢; exact ⟨h1, h2⟩
  | succ K ih =>
    intro x b c h1 h2
    have hP : (2 : ℤ) ^ (K + 1) = 2 * 2 ^ K := by ring
    rw [hP] at h1 h2
    have e1 : b * (2 * 2 ^ K) = 2 * (b * 2 ^ K) := by ring
    have e2 : c * (2 * 2 ^ K) = 2 * (c * 2 ^ K) := by ring
    rw [e1] at h1; rw [e2] at h2
    simp only [pw, Function.iterate_succ_apply, List.count_cons]
    unfold Td at *
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have := ih (x / 2) b c (by omega) (by omega)
      simpa [hx] using this
    · have := ih ((3 * x + 1) / 2) (3 * b) (3 * c)
        (by rw [show 3 * b * 2 ^ K = 3 * (b * 2 ^ K) by ring]; omega)
        (by rw [show 3 * c * 2 ^ K = 3 * (c * 2 ^ K) by ring]; omega)
      simp only [hx, one_ne_zero, ↓reduceIte, decide_true, beq_self_eq_true]
      rw [pow_succ]
      constructor
      · linarith [this.1]
      · linarith [this.2]

/-- The Terras injectivity: on a window of length `2^K`, `x ↦` (first `K` parities) is injective. -/
theorem pw_injOn {K : ℕ} {b x x' : ℤ} (hx : x ∈ Ico (b * 2 ^ K) ((b + 1) * 2 ^ K))
    (hx' : x' ∈ Ico (b * 2 ^ K) ((b + 1) * 2 ^ K)) (h : pw 1 x K = pw 1 x' K) : x = x' := by
  rw [mem_Ico] at hx hx'
  have i1 := iterate_identity (d := 1) (by norm_num) K x
  have i2 := iterate_identity (d := 1) (by norm_num) K x'
  rw [h] at i1
  have hd : (2 : ℤ) ^ K ∣ (x - x') * 3 ^ (pw 1 x' K).count true :=
    ⟨(Td 1)^[K] x - (Td 1)^[K] x', by linear_combination i2 - i1⟩
  have hd' := (isCoprime_three_two _ K).symm.dvd_of_dvd_mul_right hd
  have e : (b + 1) * 2 ^ K = b * 2 ^ K + 2 ^ K := by ring
  rw [e] at hx hx'
  have : x - x' = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd'
    rw [abs_lt]; constructor <;> omega
  omega

/-- The class of `T^K x`: if `T^K x = 3^J b + y` then `c_w ≡ 2^K y (mod 3^J)`, `w` the parities. -/
lemma pw_cong {K : ℕ} {b x y : ℤ} (h : (Td 1)^[K] x = 3 ^ (pw 1 x K).count true * b + y) :
    cw (pw 1 x K) ≡ 2 ^ K * y [ZMOD 3 ^ (pw 1 x K).count true] := by
  have i1 := iterate_identity (d := 1) (by norm_num) K x
  rw [h] at i1
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  exact ⟨2 ^ K * b - x, by linear_combination (-1 : ℤ) * i1⟩

lemma snoc_ne (u v : List Bool) : u ++ [false] ≠ v ++ [true] := by
  intro h
  have := congrArg List.reverse h
  simp at this

/-- `|V_{ℓ,k}| = C(ℓ,k)`. -/
theorem card_V : ∀ ℓ k : ℕ, (V ℓ k).card = ℓ.choose k
  | 0, 0 => rfl
  | 0, k + 1 => rfl
  | ℓ + 1, 0 => by
      simp only [V]
      rw [card_image_of_injective _ (CollatzConjecture.Ledger.CoalescenceRecursion.snoc_injective
        false), card_V ℓ 0]
      simp
  | ℓ + 1, k + 1 => by
      simp only [V]
      rw [card_union_of_disjoint, card_image_of_injective _
        (CollatzConjecture.Ledger.CoalescenceRecursion.snoc_injective false),
        card_image_of_injective _ (CollatzConjecture.Ledger.CoalescenceRecursion.snoc_injective
        true), card_V ℓ (k + 1), card_V ℓ k, Nat.choose_succ_succ, add_comm]
      rw [disjoint_left]
      intro w h1 h2
      rw [mem_image] at h1 h2
      obtain ⟨u, -, rfl⟩ := h1
      obtain ⟨v, -, hv⟩ := h2
      exact snoc_ne u v hv.symm

section OneClass

variable (K L' e b J : ℕ)

/-- The points of the window in type class `J` (first `K` parities have `J` odd letters). -/
def SJ : Finset ℤ :=
  ((Ico ((b : ℤ) * 2 ^ K) (((b : ℤ) + 1) * 2 ^ K)).filter (fun x => epar (K + L') x ≤ e)).filter
    (fun x => (pw 1 x K).count true = J)

/-- t3-cN's `S` (shifted by `3^J b`): `{y < 3^J : e_{L'}(3^J b + y) ≤ e − (K − J)}`. -/
def YJ : Finset ℕ :=
  (range (3 ^ J)).filter (fun y => epar L' (3 ^ J * (b : ℤ) + y) ≤ e - (K - J))

/-- Type class count `≤ C(K,J)`. -/
lemma card_SJ_le_choose : (SJ K L' e b J).card ≤ K.choose J := by
  rw [← card_V]
  refine card_le_card_of_injOn (fun x => pw 1 x K) ?_ ?_
  · intro x hx
    rw [mem_coe, SJ, mem_filter] at hx
    rw [mem_coe, mem_V]
    exact ⟨pw_length _ _ _, hx.2⟩
  · intro x hx x' hx' h
    rw [mem_coe, SJ, mem_filter, mem_filter] at hx hx'
    exact pw_injOn hx.1.1 hx'.1.1 h

/-- Type class count `≤ Σ_{y ∈ S} N_{K,J}(y)` (the fibre count of `T^K` on the class). -/
lemma card_SJ_le_sum : (SJ K L' e b J).card ≤ ∑ y ∈ YJ K L' e b J, N K J y := by
  classical
  set f : ℤ → ℕ := fun x => ((Td 1)^[K] x - 3 ^ J * b).toNat with hf
  have hwin : ∀ x ∈ SJ K L' e b J, (Td 1)^[K] x = 3 ^ J * (b : ℤ) + (f x : ℤ) ∧
      (f x : ℤ) < 3 ^ J := by
    intro x hx
    rw [SJ, mem_filter, mem_filter, mem_Ico] at hx
    have hw := window K x b (b + 1) hx.1.1.1 hx.1.1.2
    rw [hx.2] at hw
    simp only [hf]
    have h0 : 0 ≤ (Td 1)^[K] x - 3 ^ J * b := by linarith [hw.1]
    rw [Int.toNat_of_nonneg h0]
    constructor
    · ring
    · linarith [hw.2]
  have hmaps : ∀ x ∈ SJ K L' e b J, f x ∈ YJ K L' e b J := by
    intro x hx
    obtain ⟨h1, h2⟩ := hwin x hx
    have hx' := hx
    rw [SJ, mem_filter, mem_filter] at hx'
    rw [YJ, mem_filter, mem_range]
    refine ⟨by exact_mod_cast h2, ?_⟩
    have := hx'.1.2
    rw [epar_add, hx'.2, h1] at this
    omega
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_le_sum (fun y _ => ?_)
  unfold N Nfib
  refine card_le_card_of_injOn (fun x => pw 1 x K) ?_ ?_
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    obtain ⟨h1, -⟩ := hwin x hx.1
    have hx' := hx.1
    rw [SJ, mem_filter, mem_filter] at hx'
    rw [mem_coe, mem_filter, mem_V]
    refine ⟨⟨pw_length _ _ _, hx'.2⟩, ?_⟩
    rw [hx.2] at h1
    have := pw_cong (b := b) (y := y) (by rw [hx'.2]; exact h1)
    rwa [hx'.2] at this
  · intro x hx x' hx' h
    rw [mem_coe, mem_filter, SJ, mem_filter, mem_filter] at hx hx'
    exact pw_injOn hx.1.1.1 hx'.1.1.1 h

/-- The cover: `[3^J b, 3^J(b+1))` lies in two aligned windows of length `2^m` when `3^J ≤ 2^m`,
so `|S| ≤ cnt(β) + cnt(β+1)`. -/
lemma card_YJ_le (m : ℕ) (hm : 3 ^ J ≤ 2 ^ m) :
    (YJ K L' e b J).card ≤ cnt m L' (e - (K - J)) (3 ^ J * b / 2 ^ m)
      + cnt m L' (e - (K - J)) (3 ^ J * b / 2 ^ m + 1) := by
  classical
  set β := 3 ^ J * b / 2 ^ m with hβ
  have hpos : 0 < 2 ^ m := by positivity
  have n1 : β * 2 ^ m ≤ 3 ^ J * b := Nat.div_mul_le_self _ _
  have n2 : 3 ^ J * b < β * 2 ^ m + 2 ^ m := Nat.lt_div_mul_add hpos
  have z1 : ((β : ℤ) * 2 ^ m) ≤ 3 ^ J * (b : ℤ) := by exact_mod_cast n1
  have z2 : 3 ^ J * (b : ℤ) < (β : ℤ) * 2 ^ m + 2 ^ m := by exact_mod_cast n2
  have z3 : (3 : ℤ) ^ J ≤ 2 ^ m := by exact_mod_cast hm
  unfold cnt
  refine le_trans ?_ (card_union_le _ _)
  refine card_le_card_of_injOn (fun y => 3 ^ J * (b : ℤ) + y) ?_ ?_
  · intro y hy
    rw [mem_coe, YJ, mem_filter, mem_range] at hy
    have hy' : (y : ℤ) < 3 ^ J := by exact_mod_cast hy.1
    rw [mem_coe, mem_union, mem_filter, mem_filter, mem_Ico, mem_Ico]
    push_cast
    have e1 : ((β : ℤ) + 1) * 2 ^ m = β * 2 ^ m + 2 ^ m := by ring
    have e2 : ((β : ℤ) + 1 + 1) * 2 ^ m = β * 2 ^ m + 2 ^ m + 2 ^ m := by ring
    rw [e1, e2]
    by_cases hc : 3 ^ J * (b : ℤ) + y < β * 2 ^ m + 2 ^ m
    · left; exact ⟨⟨by omega, hc⟩, hy.2⟩
    · right; exact ⟨⟨by omega, by omega⟩, hy.2⟩
  · intro y _ y' _ h
    simp only at h
    exact_mod_cast (add_left_cancel h)

end OneClass

/-- **Lemma C (t3-cN), window form.** Let `K ≤ L`, `q ≥ 1` real, `m J` any exponent with
`3^J ≤ 2^{m J}` (t3-cN: `m J = ⌊θJ⌋ + 1`), and `G J` any bound for the next-scale counts:
`cnt (m J) (L−K) (e−(K−J)) b' ≤ G J` for all `b'`.  Then for every window `b`,
`#{x ∈ [b2^K,(b+1)2^K) : e_L(x) ≤ e} ≤ Σ_{J ≤ K, K−J ≤ e} min{C(K,J), ‖N_{K,J}‖_q·(2 G J)^{1−1/q}}`. -/
theorem lemmaC_cnt {K L e : ℕ} (hKL : K ≤ L) {q : ℝ} (hq : 1 ≤ q) (m : ℕ → ℕ)
    (hm : ∀ J, 3 ^ J ≤ 2 ^ m J) (G : ℕ → ℝ)
    (hG : ∀ J b', (cnt (m J) (L - K) (e - (K - J)) b' : ℝ) ≤ G J) (b : ℕ) :
    (cnt K L e b : ℝ) ≤ ∑ J ∈ (range (K + 1)).filter (fun J => K - J ≤ e),
      min ((K.choose J : ℕ) : ℝ) (nN K J q * (2 * G J) ^ (1 - 1 / q)) := by
  classical
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le hKL
  have hLK : K + L' - K = L' := by omega
  rw [hLK] at hG
  have hq0 : 0 < q := by linarith
  have hexp : 0 ≤ 1 - 1 / q := by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
    linarith
  -- split by type class
  have hmaps : ∀ x ∈ (Ico ((b : ℤ) * 2 ^ K) (((b : ℤ) + 1) * 2 ^ K)).filter
      (fun x => epar (K + L') x ≤ e), (pw 1 x K).count true ∈
        (range (K + 1)).filter (fun J => K - J ≤ e) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_filter, mem_range]
    have := hx.2
    rw [epar_add] at this
    exact ⟨Nat.lt_succ_of_le (count_true_pw_le x K), by omega⟩
  unfold cnt
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  refine sum_le_sum (fun J _ => ?_)
  change ((SJ K L' e b J).card : ℝ) ≤ _
  refine le_min (by exact_mod_cast card_SJ_le_choose K L' e b J) ?_
  have hY : ((YJ K L' e b J).card : ℝ) ≤ 2 * G J := by
    have := card_YJ_le K L' e b J (m J) (hm J)
    have h1 := hG J (3 ^ J * b / 2 ^ m J)
    have h2 := hG J (3 ^ J * b / 2 ^ m J + 1)
    have : ((YJ K L' e b J).card : ℝ) ≤ (cnt (m J) L' (e - (K - J)) (3 ^ J * b / 2 ^ m J) : ℝ)
        + (cnt (m J) L' (e - (K - J)) (3 ^ J * b / 2 ^ m J + 1) : ℝ) := by exact_mod_cast this
    linarith
  calc ((SJ K L' e b J).card : ℝ)
      ≤ ∑ y ∈ YJ K L' e b J, ((N K J y : ℕ) : ℝ) := by
        exact_mod_cast card_SJ_le_sum K L' e b J
    _ ≤ ((YJ K L' e b J).card : ℝ) ^ (1 - 1 / q) *
          (∑ y ∈ YJ K L' e b J, ((N K J y : ℕ) : ℝ) ^ q) ^ (1 / q) :=
        sum_le_card_rpow_mul _ _ (fun _ => by positivity) hq
    _ ≤ (2 * G J) ^ (1 - 1 / q) * nN K J q := by
        refine mul_le_mul (Real.rpow_le_rpow (by positivity) hY hexp) ?_
          (Real.rpow_nonneg (sum_nonneg (fun _ _ => by positivity)) _)
          (Real.rpow_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ (YJ K L' e b J).card)]) _)
        unfold nN
        refine Real.rpow_le_rpow (sum_nonneg (fun _ _ => by positivity)) ?_ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = nN K J q * (2 * G J) ^ (1 - 1 / q) := mul_comm _ _

/-- **Lemma C (t3-cN), `F` form.**
`F(K, L, e) ≤ Σ_{J ≤ K, K−J ≤ e} min{C(K,J), ‖N_{K,J}‖_q·(2F(m_J, L−K, e−K+J))^{1−1/q}}`
for every real `q ≥ 1` and any `m_J` with `3^J ≤ 2^{m_J}` (e.g. `⌊θJ⌋ + 1`). -/
theorem lemmaC {K L e : ℕ} (hKL : K ≤ L) {q : ℝ} (hq : 1 ≤ q) (m : ℕ → ℕ)
    (hm : ∀ J, 3 ^ J ≤ 2 ^ m J) :
    (F K L e : ℝ) ≤ ∑ J ∈ (range (K + 1)).filter (fun J => K - J ≤ e),
      min ((K.choose J : ℕ) : ℝ)
        (nN K J q * (2 * (F (m J) (L - K) (e - (K - J)) : ℝ)) ^ (1 - 1 / q)) := by
  obtain ⟨b, hb⟩ := F_attained K L e
  rw [← hb]
  exact lemmaC_cnt hKL hq m hm (fun J => (F (m J) (L - K) (e - (K - J)) : ℝ))
    (fun J b' => by exact_mod_cast cnt_le_F _ _ _ b') b

/-- **Lemma C, `q = ∞`** (max fibre): with `N_{K,J}(y) ≤ M_J` for all `y`,
`F(K, L, e) ≤ Σ_J min{C(K,J), M_J·2F(m_J, L−K, e−K+J)}`. -/
theorem lemmaC_maxfib {K L e : ℕ} (hKL : K ≤ L) (m : ℕ → ℕ) (hm : ∀ J, 3 ^ J ≤ 2 ^ m J)
    (Mx : ℕ → ℝ) (hMx : ∀ J (y : ℤ), (N K J y : ℝ) ≤ Mx J) :
    (F K L e : ℝ) ≤ ∑ J ∈ (range (K + 1)).filter (fun J => K - J ≤ e),
      min ((K.choose J : ℕ) : ℝ) (Mx J * (2 * (F (m J) (L - K) (e - (K - J)) : ℝ))) := by
  classical
  obtain ⟨b, hb⟩ := F_attained K L e
  rw [← hb]
  obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le hKL
  have hLK : K + L' - K = L' := by omega
  rw [hLK]
  have hmaps : ∀ x ∈ (Ico ((b : ℤ) * 2 ^ K) (((b : ℤ) + 1) * 2 ^ K)).filter
      (fun x => epar (K + L') x ≤ e), (pw 1 x K).count true ∈
        (range (K + 1)).filter (fun J => K - J ≤ e) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_filter, mem_range]
    have := hx.2
    rw [epar_add] at this
    exact ⟨Nat.lt_succ_of_le (count_true_pw_le x K), by omega⟩
  unfold cnt
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  refine sum_le_sum (fun J _ => ?_)
  change ((SJ K L' e b J).card : ℝ) ≤ _
  refine le_min (by exact_mod_cast card_SJ_le_choose K L' e b J) ?_
  have hM0 : 0 ≤ Mx J := le_trans (by positivity) (hMx J 0)
  have hY : ((YJ K L' e b J).card : ℝ) ≤ 2 * (F (m J) L' (e - (K - J)) : ℝ) := by
    have := card_YJ_le K L' e b J (m J) (hm J)
    have h1 := cnt_le_F (m J) L' (e - (K - J)) (3 ^ J * b / 2 ^ m J)
    have h2 := cnt_le_F (m J) L' (e - (K - J)) (3 ^ J * b / 2 ^ m J + 1)
    have : (YJ K L' e b J).card ≤ 2 * F (m J) L' (e - (K - J)) := by omega
    exact_mod_cast this
  calc ((SJ K L' e b J).card : ℝ)
      ≤ ∑ y ∈ YJ K L' e b J, ((N K J y : ℕ) : ℝ) := by
        exact_mod_cast card_SJ_le_sum K L' e b J
    _ ≤ ∑ y ∈ YJ K L' e b J, Mx J := sum_le_sum (fun y _ => hMx J y)
    _ = (YJ K L' e b J).card * Mx J := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hY hM0

end CollatzConjecture.Ledger.FewEvenBlockRecursion
