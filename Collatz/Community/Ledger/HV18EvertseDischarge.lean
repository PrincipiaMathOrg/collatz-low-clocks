/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Original Evertse theorem proof: Ralf Stephan, Apache 2.0.
Pinned source: rwst/Subspace-Theorems,
2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
The full Apache license is retained in the imported RationalSubspaceLibrary01.
The exact HV18 application, list and p-adic translations, and specialization
of the existing run theorems were proved for Principia by GPT-6.1-Sol.
The HV18 run argument/consumer is due to Robertboy18 and its separate ledger
author, imported unchanged. No Evertse or Subspace Theorem hypothesis remains.
-/
import Mathlib
import Collatz.Community.Ledger.EvertseSUnitBounds
import Collatz.Community.Ledger.HV18BoundedRunSurvival

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan

Proof port from rwst/Subspace-Theorems at commit
2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d.
The complete Apache 2.0 license is retained at port/upstream/LICENSE.
The accepted RationalSubspaceCore12 chain supplies its original declarations;
this file adds only the proof portions needed for Evertse's rational corollary.
-/

section
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

/- Upstream proof source: Evertse1984.Normalization. -/
section EvertsePortEvertse1984Normalization

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- The house is at most any bound on the infinite places. -/
theorem house_le_of_forall_infinitePlace_le {α : K} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace K, w α ≤ B) : house α ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

/-- **Normalization by an `S`-unit** (Schmidt's normalization, as Evertse uses it in §3). There is
`C > 0` such that every nonzero tuple `x` of `S`-integers has an `S`-unit multiple `u • x` that is
a tuple of algebraic integers with `‖u x_i‖ ≤ C · (∏_{v ∈ S∞ ∪ S} max_i ‖x_i‖_v) ^ (1 / [K : ℚ])`.
-/
theorem exists_pos_forall_exists_unit_house_le (ι : Type*) [Finite ι] :
    ∃ C > 0, ∀ x : ι → K, x ≠ 0 → (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
      ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        (∀ i, IsIntegral ℤ ((u : K) * x i)) ∧
        ∀ i, house ((u : K) * x i) ≤
          C * placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨R, hR0, hR⟩ := SUnit.exists_forall_abs_log_sub_le S
  set D : ℝ := ((finrank ℚ K : ℕ) : ℝ) with hD
  have hDpos : 0 < D := Nat.cast_pos.mpr finrank_pos
  set A : ℝ := S.card * R with hA
  refine ⟨Real.exp (A / D + R), Real.exp_pos _, fun x hx hxS ↦ ?_⟩
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨆ i, v (x i) with hMdef
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hle : ∀ (v : AbsoluteValue K ℝ) i, v (x i) ≤ M v :=
    fun v i ↦ le_ciSup (f := fun i ↦ v (x i)) (Finite.bddAbove_range _) i
  have hMpos : ∀ v, 0 < M v := fun v ↦ (v.pos hi₀).trans_le (hle v i₀)
  set Linf : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M w.1) with hLinf
  set Lfin : ℝ := ∑ P ∈ S, Real.log (M (FinitePlace.mk P).1) with hLfin
  set L : ℝ := Real.log (placeProd S Set.univ M) with hLdef
  have hL : L = Linf + Lfin := by
    have hP : placeProd S Set.univ M =
        (∏ w : InfinitePlace K, M w.1 ^ w.mult) * ∏ P ∈ S, M (FinitePlace.mk P).1 := by
      simp only [placeProd, Set.mulIndicator_univ]
    rw [hLdef, hP, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (pow_pos (hMpos _) _).ne')
      (Finset.prod_ne_zero_iff.mpr fun P _ ↦ (hMpos _).ne'),
      Real.log_prod (fun w _ ↦ (pow_pos (hMpos _) _).ne'),
      Real.log_prod (fun P _ ↦ (hMpos _).ne')]
    simp only [Real.log_pow, hLinf, hLfin]
  set ℓ : ℝ := (L + A) / D with hℓ
  -- the target: `ℓ - log M_w` at the infinite places, `-R - log M_P` at the places of `S`
  obtain ⟨y, hyinf, hyfin⟩ := hR (fun w ↦ (w.mult : ℝ) * (ℓ - Real.log (M w.1)))
    (fun P ↦ -R - Real.log (M (FinitePlace.mk P.1).1)) (by
      have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) * (ℓ - Real.log (M w.1)) =
          D * ℓ - Linf := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hLinf, hD]
        rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      rw [hmult, Finset.sum_coe_sort S (fun P ↦ -R - Real.log (M (FinitePlace.mk P).1)),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hLfin, hℓ, hA]
      field_simp
      linarith)
  have hy0 : ((y : Kˣ) : K) ≠ 0 := Units.ne_zero _
  -- At a place of `S`, `|u|_P · M_P ≤ 1`.
  have hfin : ∀ P ∈ S, FinitePlace.mk P ((y : Kˣ) : K) * M (FinitePlace.mk P).1 ≤ 1 := by
    intro P hP
    have h := (abs_le.mp (hyfin ⟨P, hP⟩)).2
    have hpos : 0 < FinitePlace.mk P ((y : Kˣ) : K) := FinitePlace.pos_iff.mpr hy0
    rw [← Real.log_le_log_iff (mul_pos hpos (hMpos _)) one_pos, Real.log_mul hpos.ne'
      (hMpos _).ne', Real.log_one]
    linarith
  -- At an infinite place, `log (|u|_w · M_w) ≤ ℓ + R`.
  have hinf : ∀ w : InfinitePlace K,
      Real.log (w ((y : Kˣ) : K)) + Real.log (M w.1) ≤ ℓ + R := by
    intro w
    have hmult1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h := (abs_le.mp (hyinf w)).2
    have hbound : Real.log (w ((y : Kˣ) : K)) + Real.log (M w.1) - ℓ ≤ R := by
      by_contra hcon
      push Not at hcon
      have : R < w.mult * (Real.log (w ((y : Kˣ) : K)) + Real.log (M w.1) - ℓ) :=
        lt_of_lt_of_le hcon (le_mul_of_one_le_left (hR0.trans hcon.le) hmult1)
      linarith
    linarith
  refine ⟨(y : Kˣ), y.2, fun i ↦ ?_, fun i ↦ ?_⟩
  · -- integrality: every finite place is at most `1`
    have hmem : ((y : Kˣ) : K) * x i ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K := by
      rw [Set.mem_integer_iff_finitePlace]
      intro P _
      rw [map_mul]
      by_cases hP : P ∈ S
      · exact (mul_le_mul_of_nonneg_left (hle _ i) (apply_nonneg _ _)).trans (hfin P hP)
      · rw [(Set.mem_unit_iff_finitePlace _ _).mp y.2 P (by simpa using hP), one_mul]
        exact (Set.mem_integer_iff_finitePlace _ _).mp (hxS i) P (by simpa using hP)
    obtain ⟨a, ha⟩ := Set.mem_integer_empty_iff.mp hmem
    rw [← ha]
    exact a.isIntegral_coe
  · have hB : 0 ≤ Real.exp (A / D + R) * placeProd S Set.univ M ^ D⁻¹ :=
      mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (placeProd_nonneg S _ fun v _ ↦ (hMpos v).le) _)
    refine house_le_of_forall_infinitePlace_le hB fun w ↦ ?_
    have hw0 : 0 < w ((y : Kˣ) : K) := InfinitePlace.pos_iff.mpr hy0
    have hPpos : 0 < placeProd S Set.univ M := placeProd_pos S _ fun v _ ↦ hMpos v
    calc w (((y : Kˣ) : K) * x i) ≤ w ((y : Kˣ) : K) * M w.1 := by
          rw [map_mul]; exact mul_le_mul_of_nonneg_left (hle _ i) hw0.le
      _ = Real.exp (Real.log (w ((y : Kˣ) : K)) + Real.log (M w.1)) := by
          rw [Real.exp_add, Real.exp_log hw0, Real.exp_log (hMpos _)]
      _ ≤ Real.exp (ℓ + R) := Real.exp_le_exp.mpr (hinf w)
      _ = Real.exp (A / D + R) * placeProd S Set.univ M ^ D⁻¹ := by
          rw [Real.rpow_def_of_pos hPpos, ← Real.exp_add, ← hLdef, hℓ]
          congr 1
          field_simp
          ring

end NumberField

end EvertsePortEvertse1984Normalization

/- Upstream proof source: Evertse1984.AdmissiblePoints. -/
section EvertsePortEvertse1984AdmissiblePoints

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- From `C' · H ^ ((1 + d) / 2) ≤ c · H ^ d` with `d < 1`, a bound for `H`. -/
private theorem le_rpow_of_mul_rpow_le_EvertsePort {H C' c d : ℝ} (hH : 0 < H) (hC' : 0 < C') (hd1 : d < 1)
    (h : C' * H ^ ((1 + d) / 2) ≤ c * H ^ d) : H ≤ (c / C') ^ (2 / (1 - d)) := by
  have hsplit : H ^ ((1 + d) / 2) = H ^ d * H ^ ((1 - d) / 2) := by
    rw [← Real.rpow_add hH]; ring_nf
  rw [hsplit, mul_comm (H ^ d), ← mul_assoc] at h
  have h' : C' * H ^ ((1 - d) / 2) ≤ c :=
    le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hH d)
  have h'' : H ^ ((1 - d) / 2) ≤ c / C' := by rw [le_div_iff₀ hC']; linarith
  calc H = (H ^ ((1 - d) / 2)) ^ (2 / (1 - d)) := by
        rw [← Real.rpow_mul hH.le, show (1 - d) / 2 * (2 / (1 - d)) = 1 by
          field_simp [(sub_pos.mpr hd1).ne'], Real.rpow_one]
    _ ≤ (c / C') ^ (2 / (1 - d)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) h'' (div_nonneg zero_le_two
          (sub_pos.mpr hd1).le)

/-- **The admissible solutions have bounded height.** For `0 ≤ d < 1` there is `B`
such that every nonzero tuple `x` of `S`-integers with
`∏_k ∏_{v ∈ S∞ ∪ S} ‖x_k‖_v ≤ c · H(x) ^ d`, `∑ x_k = 0` and no vanishing nonempty proper subsum
has `H(x) ≤ B`. -/
theorem exists_forall_admissible_mulHeight_le (ι : Type*) [Fintype ι] {c d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) :
    ∃ B, ∀ x : ι → K, x ≠ 0 → (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
      ∏ i, placeProd S Set.univ (fun v ↦ v (x i)) ≤ c * mulHeight x ^ d →
      ∑ i, x i = 0 → (∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) →
      mulHeight x ≤ B := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
  set ι' := {i // i ≠ i₀}
  set D : ℝ := ((finrank ℚ K : ℕ) : ℝ) with hD
  have hDpos : 0 < D := Nat.cast_pos.mpr finrank_pos
  set ε : ℝ := D * ((1 - d) / 2) with hεdef
  have hε : 0 < ε := mul_pos hDpos (div_pos (sub_pos.mpr hd1) two_pos)
  obtain ⟨C₂, hC₂, h2⟩ := exists_pos_forall_placeProd_le S ι' hε
  obtain ⟨Cn, hCn, hn⟩ := exists_pos_forall_exists_unit_house_le S ι
  set μ : ℝ := (Fintype.card ι' : ℝ) + 1 with hμ
  have hμ1 : 1 ≤ μ := by rw [hμ]; linarith [(Nat.cast_nonneg (Fintype.card ι') : (0 : ℝ) ≤ _)]
  set κ : ℝ := placeProd S Set.univ (fun _ ↦ μ) with hκdef
  have hκ : 0 < κ := placeProd_pos S _ fun _ _ ↦ zero_lt_one.trans_le hμ1
  set C' : ℝ := C₂ / κ * Cn ^ (-ε) with hC'def
  have hC' : 0 < C' := mul_pos (div_pos hC₂ hκ) (Real.rpow_pos_of_pos hCn _)
  refine ⟨(c / C') ^ (2 / (1 - d)), fun x hx hxS hadm hsum hnv ↦ ?_⟩
  obtain ⟨u, huS, hint, hhouse⟩ := hn x hx hxS
  have hu0 : (u : K) ≠ 0 := Units.ne_zero u
  set y : ι → K := fun i ↦ (u : K) * x i with hy
  set h : ℝ := placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) with hh
  have hPu := placeProd_univ_eq_one_of_mem_unit S huS
  have hHh : mulHeight x ≤ h := mulHeight_le_placeProd_univ S hx hxS
  have hHpos : 0 < mulHeight x := mulHeight_pos x
  have hhpos : 0 < h := hHpos.trans_le hHh
  -- the admissibility product does not change
  have hPy : ∏ i, placeProd S Set.univ (fun v ↦ v (y i)) =
      ∏ i, placeProd S Set.univ (fun v ↦ v (x i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [hy, map_mul]
    rw [placeProd_mul, hPu, one_mul]
  -- `H_S` does not change
  have hhy : placeProd S Set.univ (fun v ↦ ⨆ i, v (y i)) = h := by
    have : ∀ v : AbsoluteValue K ℝ, ⨆ i, v (y i) = v (u : K) * ⨆ i, v (x i) := fun v ↦ by
      simp only [hy, map_mul]
      exact (Real.mul_iSup_of_nonneg (apply_nonneg _ _) _).symm
    simp only [this]
    rw [placeProd_mul, hPu, one_mul]
  -- the sum of the other coordinates
  have hysum : ∑ i, y i = 0 := by simp only [hy, ← Finset.mul_sum, hsum, mul_zero]
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne y i₀
  rw [hysum] at hsplit
  set z : ι' → K := fun j ↦ y j with hz
  have hzsum : ∑ j, z j = -y i₀ := by rw [hz]; linear_combination -hsplit
  obtain ⟨j₀, hj₀⟩ : ∃ j : ι', z j ≠ 0 := by
    by_contra! hall
    have hy0 : y i₀ = 0 := by rw [← neg_neg (y i₀), ← hzsum, Finset.sum_eq_zero fun j _ ↦ hall j,
      neg_zero]
    refine hx (funext fun i ↦ ?_)
    by_cases hi : i = i₀
    · subst hi; exact (mul_eq_zero.mp hy0).resolve_left hu0
    · exact (mul_eq_zero.mp (hall ⟨i, hi⟩)).resolve_left hu0
  have : Nonempty ι' := ⟨j₀⟩
  have : Nonempty ι := ⟨i₀⟩
  have hzint : ∀ j, IsIntegral ℤ (z j) := fun j ↦ hint j
  have hznv : ∀ I : Finset ι', I.Nonempty → ∑ j ∈ I, z j ≠ 0 := by
    intro I hI
    have hmap : ∑ j ∈ I, z j = (u : K) * ∑ i ∈ I.map (Function.Embedding.subtype _), x i := by
      rw [Finset.sum_map, Finset.mul_sum]; rfl
    rw [hmap]
    refine mul_ne_zero hu0 (hnv _ (hI.map) fun hU ↦ ?_)
    have : i₀ ∈ I.map (Function.Embedding.subtype _) := hU ▸ Finset.mem_univ i₀
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp this
    exact j.2 hj
  have key := h2 Set.univ z hzint hznv
  -- the right side is the admissibility product
  have hRHS : (∏ j, placeProd S Set.univ (fun v ↦ v (z j))) *
      placeProd S Set.univ (fun v ↦ v (∑ j, z j)) =
      ∏ i, placeProd S Set.univ (fun v ↦ v (y i)) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ placeProd S Set.univ (fun v ↦ v (y i))) i₀,
      hzsum, mul_comm]
    simp only [AbsoluteValue.map_neg]
    rfl
  rw [hRHS, hPy] at key
  -- the house of `z` is at most `Cn · h ^ (1 / D)`
  have hhz : ⨆ j, house (z j) ≤ Cn * h ^ D⁻¹ :=
    ciSup_le fun j ↦ hhouse j
  have hhz1 : 1 ≤ ⨆ j, house (z j) := one_le_iSup_house (hzint j₀) hj₀
  have hA2 : Cn ^ (-ε) * h ^ (-((1 - d) / 2)) ≤ (⨆ j, house (z j)) ^ (-ε) := by
    refine (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hhz1) hhz
      (neg_nonpos.mpr hε.le)).trans_eq' ?_
    rw [Real.mul_rpow hCn.le (Real.rpow_nonneg hhpos.le _), ← Real.rpow_mul hhpos.le]
    congr 2
    rw [hεdef]; field_simp
  -- `H_S(y) ≤ κ · ∏_v max_j ‖z_j‖_v`
  have hA1 : h / κ ≤ placeProd S Set.univ (fun v ↦ ⨆ j, v (z j)) := by
    rw [div_le_iff₀' hκ, ← hhy, hκdef, ← placeProd_mul]
    refine placeProd_le_placeProd S _ (fun v _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _)
      fun v _ ↦ ?_
    have hM0 : 0 ≤ ⨆ j, v (z j) := Real.iSup_nonneg fun j ↦ apply_nonneg _ _
    have hMle : ∀ j, v (z j) ≤ ⨆ j, v (z j) :=
      fun j ↦ le_ciSup (f := fun j ↦ v (z j)) (Finite.bddAbove_range _) j
    refine ciSup_le fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      rw [show y i = -∑ j, z j by rw [hzsum, neg_neg], AbsoluteValue.map_neg]
      refine (v.sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ hMle j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hμ]
      nlinarith
    · exact (hMle ⟨i, hi⟩).trans (le_mul_of_one_le_left hM0 hμ1)
  have hlow : C' * h ^ ((1 + d) / 2) ≤ c * mulHeight x ^ d := by
    refine le_trans ?_ (key.trans hadm)
    have hexp : h ^ ((1 + d) / 2) = h * h ^ (-((1 - d) / 2)) := by
      rw [show (1 + d) / 2 = 1 + -((1 - d) / 2) by ring, Real.rpow_add hhpos, Real.rpow_one]
    calc C' * h ^ ((1 + d) / 2) = C₂ * (h / κ) * (Cn ^ (-ε) * h ^ (-((1 - d) / 2))) := by
          rw [hexp, hC'def]; ring
      _ ≤ C₂ * placeProd S Set.univ (fun v ↦ ⨆ j, v (z j)) * (⨆ j, house (z j)) ^ (-ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA1 hC₂.le) hA2
            (mul_nonneg (Real.rpow_nonneg hCn.le _) (Real.rpow_nonneg hhpos.le _))
            (mul_nonneg hC₂.le (placeProd_nonneg S _ fun v _ ↦
              Real.iSup_nonneg fun j ↦ apply_nonneg _ _))
  refine le_rpow_of_mul_rpow_le_EvertsePort hHpos hC' hd1 (le_trans ?_ hlow)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hHpos.le hHh ?_) hC'.le
  linarith

/-- **Evertse's Theorem 1.** For `0 ≤ d < 1` only finitely many points `X ∈ ℙⁿ(K)`
have homogeneous coordinates that are `S`-integers with
`∏_k ∏_{v ∈ S∞ ∪ S} ‖x_k‖_v ≤ c · H(X) ^ d`, `x₀ + ⋯ + xₙ = 0` and no vanishing nonempty proper
subsum. -/
theorem finite_setOf_admissible_sum_eq_zero (ι : Type*) [Fintype ι] {c d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) :
    {X : Projectivization K (ι → K) | ∃ (x : ι → K) (hx : x ≠ 0), Projectivization.mk K x hx = X ∧
      (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
      ∏ i, placeProd S Set.univ (fun v ↦ v (x i)) ≤ c * mulHeight x ^ d ∧
      ∑ i, x i = 0 ∧ ∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0}.Finite := by
  obtain ⟨B, hB⟩ := exists_forall_admissible_mulHeight_le S ι hd0 hd1
  refine (Projectivization.finite_setOfPred_mulHeight_le B).subset ?_
  rintro _ ⟨x, hx, rfl, hxS, hadm, hsum, hnv⟩
  rw [Set.mem_ofPred_eq, Projectivization.mulHeight_mk]
  exact hB x hx hxS hadm hsum hnv

end NumberField

/-- **Evertse's Theorem 1 holds.** -/
theorem evertseTheorem1 : EvertseTheorem1 :=
  fun _ _ _ ι _ S _ _ _ hd0 hd1 ↦ NumberField.finite_setOf_admissible_sum_eq_zero S ι hd0 hd1

end EvertsePortEvertse1984AdmissiblePoints

open IsDedekindDomain Height Module
namespace Rat

open NumberField

/-- The height-one primes of `𝓞 ℚ` at a finite set of primes. -/
noncomputable def heightOneSpectrumOfPrimes (S₀ : Finset Nat.Primes) :
    Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  open scoped Classical in S₀.image fun p ↦ (finitePlace p).maximalIdeal

/-- **The product over `S∞ ∪ S₀` over `ℚ`**: `|q| · ∏_{p ∈ S₀} |q|_p`. -/
theorem placeProd_primes_apply (S₀ : Finset Nat.Primes) (q : ℚ) :
    placeProd (heightOneSpectrumOfPrimes S₀) Set.univ (fun v ↦ v q) =
      |(q : ℝ)| * ∏ p ∈ S₀, (padicNorm (p : ℕ) q : ℝ) := by
  classical
  have hinj : Set.InjOn (fun p : Nat.Primes ↦ (finitePlace p).maximalIdeal) S₀ := by
    intro p _ p' _ h
    apply finitePlace_injective
    rw [← FinitePlace.mk_maximalIdeal (finitePlace p), ← FinitePlace.mk_maximalIdeal
      (finitePlace p')]
    exact congrArg FinitePlace.mk h
  have hmult : (InfinitePlace.mult (default : InfinitePlace ℚ)) = 1 := by
    have h := InfinitePlace.sum_mult_eq (K := ℚ)
    rwa [Fintype.sum_unique, Module.finrank_self] at h
  simp only [placeProd, Set.mulIndicator_univ]
  unfold heightOneSpectrumOfPrimes
  rw [Fintype.prod_unique, hmult, pow_one, Finset.prod_image hinj]
  congr 1
  · rw [← Rat.cast_abs]; exact Rat.infinitePlace_apply _ q
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    change FinitePlace.mk (finitePlace p).maximalIdeal q = _
    rw [FinitePlace.mk_maximalIdeal, finitePlace_apply]

/-- **Evertse's Corollary 1**: Theorem 1 over `ℚ`. For `0 ≤ d < 1` and a finite set `S₀` of
primes, only finitely many integer tuples `x` with `x₀ + ⋯ + xₙ = 0`, no vanishing nonempty
proper subsum and `gcd(x₀, …, xₙ) = 1` satisfy `∏_k (|x_k| ∏_{p ∈ S₀} |x_k|_p) ≤ c · ‖x‖ ^ d`,
where `‖x‖ = max_k |x_k|`. The hypothesis `c > 0` of the paper is not needed. -/
theorem finite_setOf_sum_eq_zero_of_gcd_eq_one (ι : Type*) [Fintype ι] (S₀ : Finset Nat.Primes)
    {c d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    {x : ι → ℤ | ∑ i, x i = 0 ∧
      (∀ I : Finset ι, I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) ∧
      Finset.univ.gcd x = 1 ∧
      ∏ k, ((|x k| : ℝ) * ∏ p ∈ S₀, (padicNorm (p : ℕ) (x k) : ℝ)) ≤
        c * ((⨆ k, |x k| : ℤ) : ℝ) ^ d}.Finite := by
  obtain ⟨B, hB⟩ := exists_forall_admissible_mulHeight_le (heightOneSpectrumOfPrimes S₀) ι
    (c := c) hd0 hd1
  refine (Set.Finite.pi (t := fun _ : ι ↦ Set.Icc (-⌈B⌉) ⌈B⌉)
    fun _ ↦ Set.finite_Icc _ _).subset ?_
  rintro x ⟨hsum, hnv, hgcd, hadm⟩
  have hι : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.gcd_empty] at hgcd
    exact zero_ne_one hgcd
  set y : ι → ℚ := ((↑) : ℤ → ℚ) ∘ x with hy
  have hy0 : y ≠ 0 := by
    intro h
    have hx : x = 0 := funext fun i ↦ by
      have := congrFun h i
      simpa [hy] using this
    rw [hx, Finset.gcd_eq_zero_iff.mpr (by simp)] at hgcd
    exact zero_ne_one hgcd
  have hH := mulHeight_eq_max_abs_of_gcd_eq_one hgcd
  have hyH := hB y hy0 (fun i ↦ mem_integer_of_isIntegral (isIntegral_algebraMap (x := x i)))
    (by
      rw [hH]
      refine (le_of_eq (Finset.prod_congr rfl fun k _ ↦ ?_)).trans hadm
      rw [placeProd_primes_apply]
      simp [hy])
    (by simp [hy, ← Int.cast_sum, hsum])
    (fun I hI hIu ↦ by
      simpa [hy, ← Int.cast_sum] using hnv I hI hIu)
  rw [hH] at hyH
  intro k _
  have hk : (|x k| : ℝ) ≤ B := by
    refine le_trans ?_ hyH
    exact_mod_cast le_ciSup (f := fun k ↦ |x k|) (Finite.bddAbove_range _) k
  have hk' : |x k| ≤ ⌈B⌉ := by exact_mod_cast hk.trans (Int.le_ceil B)
  exact abs_le.mp hk'

end Rat



end
end

section

/-! Exact p-adic description of the complementary prime part. The final
six-free specialization uses the accepted HV18 arithmetic definitions. -/

namespace CollatzConjecture.HV18RunCarry

theorem padicNorm_natCast_eq_inv_factorization (p n : ℕ) (hp : p.Prime)
    (hn : n ≠ 0) :
    padicNorm p (n : ℚ) = ((p : ℚ) ^ n.factorization p)⁻¹ := by
  rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hn), padicValRat.of_nat,
    Nat.multiplicity_eq_factorization hp, zpow_neg, zpow_natCast]

/-- Removing one prime part is multiplication by its p-adic norm, also at
zero under Mathlib's conventions. -/
theorem ordCompl_cast_eq_mul_padicNorm (p n : ℕ) (hp : p.Prime) :
    ((ordCompl[p] n : ℕ) : ℚ) = (n : ℚ) * padicNorm p (n : ℚ) := by
  by_cases hn : n = 0
  · subst n
    simp
  have he : (p : ℚ) ^ n.factorization p * ((ordCompl[p] n : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n p
  rw [padicNorm_natCast_eq_inv_factorization p n hp hn, ← div_eq_mul_inv]
  apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))).mpr
  simpa only [mul_comm] using he

/-- Removing a different prime does not change this p-adic norm. -/
theorem padicNorm_natCast_ordCompl_of_ne (p q n : ℕ) (hp : p.Prime)
    (hpq : p ≠ q) :
    padicNorm p ((ordCompl[q] n : ℕ) : ℚ) = padicNorm p (n : ℚ) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hc : ordCompl[q] n ≠ 0 := (Nat.ordCompl_pos q hn).ne'
  rw [padicNorm_natCast_eq_inv_factorization p _ hp hc,
    padicNorm_natCast_eq_inv_factorization p n hp hn, Nat.factorization_ordCompl]
  simp [hpq]

theorem two_three_ordCompl_cast (n : ℕ) :
    ((ordCompl[2] (ordCompl[3] n) : ℕ) : ℚ) =
      (n : ℚ) * padicNorm 2 (n : ℚ) * padicNorm 3 (n : ℚ) := by
  rw [ordCompl_cast_eq_mul_padicNorm 2 _ Nat.prime_two,
    padicNorm_natCast_ordCompl_of_ne 2 3 n Nat.prime_two (by decide),
    ordCompl_cast_eq_mul_padicNorm 3 n (by decide)]
  ring

theorem padicNorm_natAbs_int (p : ℕ) (z : ℤ) :
    padicNorm p (z.natAbs : ℚ) = padicNorm p (z : ℚ) := by
  rw [Nat.cast_natAbs]
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz]
  · rw [abs_of_neg (lt_of_not_ge hz), Int.cast_neg, padicNorm.neg]

/-- Real-valued form of the two-prime complement, with zero included. -/
theorem two_three_ordCompl_natAbs_real (z : ℤ) :
    ((ordCompl[2] (ordCompl[3] z.natAbs) : ℕ) : ℝ) =
      |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) *
        (padicNorm 3 (z : ℚ) : ℝ) := by
  by_cases hz : z = 0
  · subst z
    norm_num
  have h := congrArg (fun q : ℚ => (q : ℝ)) (two_three_ordCompl_cast z.natAbs)
  simp only [Rat.cast_mul, Rat.cast_natCast, padicNorm_natAbs_int] at h
  simpa only [Nat.cast_natAbs, Int.cast_abs] using h

/-- The exact archimedean and finite-place product appearing in Evertse's
rational corollary, at the two primes 2 and 3. -/
theorem two_three_ordCompl_natAbs_prime_prod (z : ℤ) :
    ((ordCompl[2] (ordCompl[3] z.natAbs) : ℕ) : ℝ) =
      (|z| : ℝ) * ∏ p ∈
        ({⟨2, Nat.prime_two⟩, ⟨3, by decide⟩} : Finset Nat.Primes),
          (padicNorm (p : ℕ) (z : ℚ) : ℝ) := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, by decide⟩
  have h23 : p2 ≠ p3 := by
    intro he
    have hv := congrArg (fun p : Nat.Primes => (p : ℕ)) he
    norm_num [p2, p3] at hv
  change _ = (|z| : ℝ) * ∏ p ∈ ({p2, p3} : Finset Nat.Primes),
    (padicNorm (p : ℕ) (z : ℚ) : ℝ)
  rw [Finset.prod_pair h23]
  simpa only [p2, p3, Int.cast_abs, mul_assoc] using two_three_ordCompl_natAbs_real z

/-- The accepted six-free part is the product of the archimedean absolute
value and the 2-adic and 3-adic norms. No nonzero hypothesis is required. -/
theorem sixFree_eq_abs_mul_padicNorm (z : ℤ) :
    (sixFree z : ℝ) = |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) *
      (padicNorm 3 (z : ℚ) : ℝ) := by
  simpa only [sixFree, core] using two_three_ordCompl_natAbs_real z

theorem sixFree_eq_intAbs_mul_padicNorm (z : ℤ) :
    (sixFree z : ℝ) = ((|z| : ℤ) : ℝ) * (padicNorm 2 (z : ℚ) : ℝ) *
      (padicNorm 3 (z : ℚ) : ℝ) := by
  simpa only [Int.cast_abs] using sixFree_eq_abs_mul_padicNorm z

/-- The exact two-prime specialization of the local product in the
upstream rational Evertse corollary. -/
theorem sixFree_eq_intAbs_mul_prime_prod (z : ℤ) :
    (sixFree z : ℝ) = ((|z| : ℤ) : ℝ) * ∏ p ∈
      ({⟨2, Nat.prime_two⟩, ⟨3, by decide⟩} : Finset Nat.Primes),
        (padicNorm (p : ℕ) (z : ℚ) : ℝ) := by
  simpa only [sixFree, core, Int.cast_abs] using two_three_ordCompl_natAbs_prime_prod z

end CollatzConjecture.HV18RunCarry

/-! Exact list/vector transport for the existing HV18 Evertse predicate.
Finite subsets below select positions in their original order, so repeated
coordinate values are never discarded from a subsum.
-/

namespace CollatzConjecture.HV18RunCarry.EvertseListAdapter

open scoped BigOperators
open Finset List

/-- Select coordinates in their original order, retaining repeated values. -/
def selected {n : ℕ} (x : Fin n → ℤ) (I : Finset (Fin n)) : List ℤ :=
  ((List.finRange n).filter fun i => decide (i ∈ I)).map x

theorem selected_index_set {n : ℕ} (I : Finset (Fin n)) :
    ((List.finRange n).filter fun i => decide (i ∈ I)).toFinset = I := by
  ext i
  simp

theorem selected_sublist {n : ℕ} (x : Fin n → ℤ) (I : Finset (Fin n)) :
    selected x I <+ List.ofFn x := by
  simpa only [selected, List.ofFn_eq_map] using
    (List.filter_sublist (p := fun i => decide (i ∈ I))
      (l := List.finRange n)).map x

theorem selected_length {n : ℕ} (x : Fin n → ℤ) (I : Finset (Fin n)) :
    (selected x I).length = I.card := by
  rw [selected, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    selected_index_set]

theorem selected_sum {n : ℕ} (x : Fin n → ℤ) (I : Finset (Fin n)) :
    (selected x I).sum = ∑ i ∈ I, x i := by
  rw [selected, ← List.sum_toFinset x ((List.nodup_finRange n).filter _),
    selected_index_set]

/-- List indecomposability implies the upstream index-subsum condition.
Cardinality is used only on the selected index list, never on its values. -/
theorem index_subsum_nonzero {n : ℕ} (x : Fin n → ℤ)
    (h : Indecomposable (List.ofFn x)) (I : Finset (Fin n))
    (hI : I.Nonempty) (hproper : I ≠ Finset.univ) :
    ∑ i ∈ I, x i ≠ 0 := by
  intro hzero
  have hs : (selected x I).sum = 0 := by rw [selected_sum]; exact hzero
  rcases h.2 _ (selected_sublist x I) hs with hempty | hfull
  · have hl := congrArg List.length hempty
    rw [selected_length, List.length_nil] at hl
    exact hI.ne_empty (Finset.card_eq_zero.mp hl)
  · apply hproper
    apply Finset.eq_univ_of_card
    have hl := congrArg List.length hfull
    simpa only [selected_length, List.length_ofFn, Fintype.card_fin] using hl

/-- The normalized integer gcd agrees with the cast natural gcd used by
the accepted list predicate, including zero and repeated coordinates. -/
theorem common_ofFn {n : ℕ} (x : Fin n → ℤ) :
    (common (List.ofFn x) : ℤ) = Finset.univ.gcd x := by
  apply Int.dvd_antisymm (by positivity) Finset.Int.finsetGcd_nonneg
  · apply Finset.dvd_gcd
    intro i _
    exact common_dvd_int (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · have hg0 : 0 ≤ Finset.univ.gcd x := Finset.Int.finsetGcd_nonneg
    have hnat : (Finset.univ.gcd x).toNat ∣ common (List.ofFn x) := by
      apply Multiset.dvd_gcd.mpr
      intro a ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      have hd : Finset.univ.gcd x ∣ x i := Finset.gcd_dvd (Finset.mem_univ i)
      have hdabs := Int.dvd_natAbs.mpr hd
      rw [← Int.toNat_of_nonneg hg0] at hdabs
      exact Int.natCast_dvd_natCast.mp hdabs
    simpa only [Int.toNat_of_nonneg hg0] using
      (Int.natCast_dvd_natCast.mpr hnat)

/-- The list maximum equals the upstream integer supremum. Nonemptiness
is explicit, matching the application's dimension n≥2. -/
theorem height_ofFn {n : ℕ} (hn : 0 < n) (x : Fin n → ℤ) :
    (height (List.ofFn x) : ℤ) = ⨆ i, |x i| := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j : Fin n => (x j).natAbs) Finset.univ_nonempty
  have he : height (List.ofFn x) = (x i).natAbs := by
    apply Nat.le_antisymm
    · apply height_bound
      intro z hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
      exact hmax j (Finset.mem_univ j)
    · exact le_height (List.mem_ofFn.mpr ⟨i, rfl⟩)
  apply le_antisymm
  · rw [he, Int.natCast_natAbs]
    exact le_ciSup (f := fun j : Fin n => |x j|) (Finite.bddAbove_range _) i
  · apply ciSup_le
    intro j
    have hle := le_height (L := List.ofFn x) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle

theorem freeProduct_ofFn {n : ℕ} (x : Fin n → ℤ) :
    (freeProduct (List.ofFn x) : ℝ) = ∏ i, (sixFree (x i) : ℝ) := by
  simp [freeProduct, List.map_ofFn, List.prod_ofFn]

/-- Exact transport of the upstream finite-vector conclusion to the
accepted list predicate. The two inputs will be supplied by the proved
upstream corollary and the independently proved six-free/p-adic identity. -/
theorem finite_lists_of_finite_vectors (n : ℕ) (hn : 2 ≤ n) (d : ℝ)
    (S₀ : Finset Nat.Primes)
    (hsix : ∀ z : ℤ, (sixFree z : ℝ) =
      (|z| : ℝ) * ∏ p ∈ S₀, (padicNorm (p : ℕ) (z : ℚ) : ℝ))
    (hfinite : Set.Finite {x : Fin n → ℤ | ∑ i, x i = 0 ∧
      (∀ I : Finset (Fin n), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) ∧
      Finset.univ.gcd x = 1 ∧
      ∏ k, ((|x k| : ℝ) * ∏ p ∈ S₀, (padicNorm (p : ℕ) (x k : ℚ) : ℝ)) ≤
        ((⨆ k, |x k| : ℤ) : ℝ) ^ d}) :
    Set.Finite {L : List ℤ | L.length = n ∧ Indecomposable L ∧ common L = 1 ∧
      (freeProduct L : ℝ) ≤ (height L : ℝ) ^ d} := by
  classical
  apply (hfinite.image List.ofFn).subset
  intro L hL
  obtain ⟨hlen, hindecomp, hcommon, hbound⟩ := hL
  subst n
  let x : Fin L.length → ℤ := L.get
  have hof : List.ofFn x = L := List.ofFn_get L
  refine ⟨x, ?_, hof⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.sum_ofFn, hof]
    exact hindecomp.1
  · exact index_subsum_nonzero x (by rwa [hof])
  · rw [← common_ofFn, hof, hcommon]
    rfl
  · have hprod :
        ∏ k, ((|x k| : ℝ) * ∏ p ∈ S₀, (padicNorm (p : ℕ) (x k : ℚ) : ℝ)) =
          (freeProduct (List.ofFn x) : ℝ) := by
      rw [freeProduct_ofFn]
      exact Finset.prod_congr rfl (fun i _ => (hsix (x i)).symm)
    have hh : (height (List.ofFn x) : ℝ) = ((⨆ i, |x i| : ℤ) : ℝ) := by
      exact_mod_cast height_ofFn (by omega : 0 < L.length) x
    rw [hprod, ← hh, hof]
    exact hbound

end CollatzConjecture.HV18RunCarry.EvertseListAdapter

/-! The precise published arithmetic input used by the accepted HV18 run
theorems is proved here, rather than supplied as a hypothesis. The generic
number-theoretic theorem is Ralf Stephan's Lean proof of Evertse (1984);
the exact lists/p-adic translations are proved against the existing ledger.
-/

namespace CollatzConjecture.HV18RunCarry

/-- The exact existing HV18 finiteness proposition, with no unproved
Subspace Theorem, Evertse or finite-convergence input. -/
theorem evertse_unconditional : Evertse := by
  intro n hn d hd0 hd1
  let S₀ : Finset Nat.Primes := {⟨2, Nat.prime_two⟩, ⟨3, by decide⟩}
  apply EvertseListAdapter.finite_lists_of_finite_vectors n hn d S₀
    (fun z => by simpa only [S₀, Int.cast_abs] using sixFree_eq_intAbs_mul_prime_prod z)
  simpa only [one_mul] using
    Rat.finite_setOf_sum_eq_zero_of_gcd_eq_one (Fin n) S₀ (c := 1) hd0 hd1

end CollatzConjecture.HV18RunCarry

/-! Specialize the accepted actual-path and JointShell results using the
proved Evertse proposition. Each threshold depends on the fixed run budget;
no bound uniform over growing run budgets is asserted.
-/

namespace CollatzConjecture.HV18RunCarry

open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds

/-- The all-path 4/3 survival inequality for every fixed run budget,
with the published finiteness input now discharged. -/
theorem bounded_run_survival_unconditional (k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (W : List Letter) (w u : ℕ),
      Path W w u → 0 < w → runs W ≤ k →
      2 ^ (3 * binaryCost W) ≤ C * w ^ 4 :=
  bounded_run_survival evertse_unconditional k

/-- For a fixed k, every sufficiently deep actual backward witness has
more than k runs. The threshold is independent of the chosen path and states. -/
theorem no_deep_bounded_runs_unconditional (k : ℕ) :
    ∃ K0 : ℕ, ∀ K ≥ K0, ∀ (W : List Letter) (w u : ℕ),
      0 < w → Path W w u → u < 2 ^ (K + 1) →
      2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost W) → k < runs W :=
  no_deep_bounded_runs evertse_unconditional k

/-- Every deep witness of an actual JointShell point eventually exceeds
each fixed run budget. The existential JointShell predicate is unchanged. -/
theorem jointShell_witness_runs_unbounded_unconditional (k : ℕ) :
    ∃ K0 : ℕ, ∀ K ≥ K0, ∀ u, JointShell K u →
      ∀ (W : List Letter) (w : ℕ), 0 < w → Path W w u →
        2 ^ (5 * K) ≤ 3 ^ (2 * ternaryCost W) → k < runs W :=
  jointShell_witness_runs_unbounded evertse_unconditional k

end CollatzConjecture.HV18RunCarry

end
