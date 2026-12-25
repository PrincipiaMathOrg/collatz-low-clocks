import Mathlib
import Collatz.Community.Ledger.ParitySpectrum

/-! # The window identity of n-654253c9bb §4: (G) ⇒ a coefficient of size `≥ c/k`

With `V`, `epsk` from `RealPlaceD` and `B_k(j) = Σ_s V_k(s, j-s)`, `b_{k,j} = conj B_k(j)` from
`ParitySpectrum`:

* `eps_lin`: (D) on the linear range, `ε_k(t) ≤ C/t²` for `t ≠ 0`, `20|t| ≤ k` (both signs, from
  `real_place_Dplus` and `real_place_Dminus`).
* `Pb`, `Vf_norm_le`: `|V_k(s,t)| ≤ P(Bin(k,½) = s)`; `Pb_sum_var`: `Σ_s P(s)(2s-k)² = k`;
  `tail_le`: Chebyshev, `P(|S - ⌊k/2⌋| > x) ≤ k/(2x+1)²`.
* `window`: for `0 ≤ T ≤ W ≤ R`, with `J = [⌊k/2⌋ - W, ⌊k/2⌋ + W]`,
  `|Σ_{j∈J} B_k(j) - Σ_{|t|≤T} Z_k(t)| ≤ Σ_{T<|t|≤R} ε_k(t) + (2T+1)P(|S-k/2|>W-T) + (2W+1)P(|S-k/2|>R-W)`.
* `int_tail`: `Σ_{T<|t|≤R} 1/t² ≤ 2/T`.
* **`coef_lower_of_G`**: if `Z_k(t) → G(t)` for each `t` (proved on paper, n-654253c9bb §2),
  `G` is summable and `Σ_t G(t) ≠ 0` (hypothesis (G), open), then for all large `k` some Fourier
  coefficient of `F_k(x) = (-1)^{T^k x}` has `|c^{(k)}_l| ≥ c/k`.
-/


namespace CollatzConjecture.ParityWindow
open Real Finset Filter Topology CollatzConjecture.RealPlaceFourier CollatzConjecture.RealPlaceDplus
open CollatzConjecture.RealPlaceDminus CollatzConjecture.ParitySpectrum

/-! ### (D) on the linear range `20|t| ≤ k`, both signs -/

theorem eps_lin : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℤ) (k : ℕ), t ≠ 0 → 20 * t.natAbs ≤ k →
    epsk k t ≤ C / (t.natAbs : ℝ) ^ 2 := by
  obtain ⟨Cp, hCp⟩ := real_place_Dplus 2
  obtain ⟨Cm, hCm⟩ := real_place_Dminus 2
  refine ⟨max Cp 0 + max Cm 0, by positivity, fun t k ht hk => ?_⟩
  have hn1 : 1 ≤ t.natAbs := Int.natAbs_pos.mpr ht
  have hn : (0 : ℝ) < t.natAbs := by exact_mod_cast hn1
  have hpow : ((t.natAbs : ℝ)) ^ (-(2 : ℝ)) = 1 / (t.natAbs : ℝ) ^ 2 := by
    rw [Real.rpow_neg hn.le, Real.rpow_two, one_div]
  have hd : 0 ≤ 1 / (t.natAbs : ℝ) ^ 2 := by positivity
  rcases lt_or_gt_of_ne ht with h | h
  · have ht' : -((t.natAbs : ℕ) : ℤ) = t := by
      have := Int.ofNat_natAbs_of_nonpos h.le; omega
    have h1 := hCm t.natAbs k hn1 (by omega)
    rw [ht', hpow] at h1
    calc epsk k t ≤ Cm * (1 / (t.natAbs : ℝ) ^ 2) := h1
      _ ≤ (max Cp 0 + max Cm 0) * (1 / (t.natAbs : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by have := le_max_left Cm 0; have := le_max_right Cp 0; linarith) hd
      _ = _ := by ring
  · have ht' : ((t.natAbs : ℕ) : ℤ) = t := Int.natAbs_of_nonneg h.le
    have h1 := hCp t.natAbs k hn1 (by omega)
    rw [← epsk_nat, ht', hpow] at h1
    calc epsk k t ≤ Cp * (1 / (t.natAbs : ℝ) ^ 2) := h1
      _ ≤ (max Cp 0 + max Cm 0) * (1 / (t.natAbs : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by have := le_max_left Cp 0; have := le_max_right Cm 0; linarith) hd
      _ = _ := by ring

/-! ### The binomial weights `P(S = s)` -/

/-- `P(Bin(L, ½) = s)`. -/
noncomputable def Pb (L : ℕ) (s : ℤ) : ℝ := if 0 ≤ s then (L.choose s.toNat : ℝ) / 2 ^ L else 0

lemma Pb_nonneg (L : ℕ) (s : ℤ) : 0 ≤ Pb L s := by unfold Pb; split_ifs <;> positivity

lemma Pb_supp (L : ℕ) (s : ℤ) (h : s < 0 ∨ (L : ℤ) < s) : Pb L s = 0 := by
  unfold Pb; split_ifs with h0
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
  · rfl

lemma Pb_succ (L : ℕ) (s : ℤ) : Pb (L + 1) s = (1 / 2 : ℝ) * Pb L s + (1 / 2 : ℝ) * Pb L (s - 1) := by
  unfold Pb
  rcases lt_or_ge s 0 with h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rcases n with _ | n
    · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [Nat.cast_zero, Int.toNat_zero, Nat.choose_zero_right, Nat.cast_one, pow_succ]
      field_simp
      ring
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have h1 : ((n + 1 : ℕ) : ℤ).toNat = n + 1 := by omega
      have h2 : (((n + 1 : ℕ) : ℤ) - 1).toNat = n := by omega
      rw [h1, h2, Nat.choose_succ_succ', pow_succ]; push_cast; field_simp; ring

lemma Vf_norm_le : ∀ (L d : ℕ) (e s : ℤ), ‖Vf L d e s‖ ≤ Pb L s := by
  intro L
  induction L with
  | zero =>
    intro d e s
    simp only [Vf]
    split_ifs with h
    · subst h; simp [Pb]
    · rw [norm_zero]; exact Pb_nonneg _ _
  | succ L ih =>
    intro d e s
    rw [Vf, Pb_succ]
    calc ‖(1 / 2 : ℂ) * Vf L (d + 1) e s + (1 / 2 : ℂ) * (ce (ph e (d + 1)) * Vf L (d + 1) (e + 1) (s - 1))‖
        ≤ ‖(1 / 2 : ℂ) * Vf L (d + 1) e s‖ + ‖(1 / 2 : ℂ) * (ce (ph e (d + 1)) * Vf L (d + 1) (e + 1) (s - 1))‖ :=
          norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖Vf L (d + 1) e s‖ + (1 / 2 : ℝ) * ‖Vf L (d + 1) (e + 1) (s - 1)‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_ce, one_mul]; norm_num
      _ ≤ _ := by
          have := ih (d + 1) e s; have := ih (d + 1) (e + 1) (s - 1); linarith

lemma V_norm_le (k : ℕ) (t s : ℤ) : ‖V k t s‖ ≤ Pb k s := Vf_norm_le k 1 t s

lemma Pb0 (s : ℤ) (hs : s ≠ 0) : Pb 0 s = 0 := by
  unfold Pb; split_ifs with h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rfl

lemma Pb_summable (L : ℕ) (c : ℤ) (f : ℤ → ℝ) : Summable fun s : ℤ => Pb L (s - c) * f s :=
  summable_of_ne_finset_zero (s := Finset.Icc c ((L : ℤ) + c)) fun s hs => by
    rw [Finset.mem_Icc] at hs; rw [Pb_supp L _ (by omega), zero_mul]

lemma Pb_summable0 (L : ℕ) (f : ℤ → ℝ) : Summable fun s : ℤ => Pb L s * f s := by
  simpa using Pb_summable L 0 f

lemma Pb_tsum_succ (L : ℕ) (f : ℤ → ℝ) : ∑' s : ℤ, Pb (L + 1) s * f s =
    (1 / 2 : ℝ) * ∑' s : ℤ, Pb L s * f s + (1 / 2 : ℝ) * ∑' s : ℤ, Pb L s * f (s + 1) := by
  have hs : ∀ s : ℤ, Pb (L + 1) s * f s =
      (1 / 2 : ℝ) * (Pb L s * f s) + (1 / 2 : ℝ) * (Pb L (s - 1) * f s) := by
    intro s; rw [Pb_succ]; ring
  simp_rw [hs]
  rw [Summable.tsum_add ((Pb_summable0 L f).mul_left _) ((Pb_summable L 1 f).mul_left _),
    tsum_mul_left, tsum_mul_left]
  congr 2
  have := tsum_shift (fun s => Pb L s * f (s + 1)) 1
  simp only [sub_add_cancel] at this
  exact this

lemma Pb_tsum_one : ∀ L : ℕ, ∑' s : ℤ, Pb L s * 1 = 1 := by
  intro L
  induction L with
  | zero =>
    rw [tsum_eq_single 0 fun s hs => by rw [Pb0 s hs, zero_mul]]
    simp [Pb]
  | succ L ih => rw [Pb_tsum_succ, ih]; norm_num

lemma Pb_tsum_var : ∀ L : ℕ, ∑' s : ℤ, Pb L s * (2 * (s : ℝ) - L) ^ 2 = (L : ℝ) := by
  intro L
  induction L with
  | zero =>
    rw [tsum_eq_single 0 fun s hs => by rw [Pb0 s hs, zero_mul]]
    simp
  | succ L ih =>
    rw [Pb_tsum_succ]
    have e1 : ∀ s : ℤ, Pb L s * (2 * (s : ℝ) - ((L + 1 : ℕ) : ℝ)) ^ 2 =
        Pb L s * (2 * (s : ℝ) - L) ^ 2 + (-2) * (Pb L s * (2 * (s : ℝ) - L)) + Pb L s * 1 := by
      intro s; push_cast; ring
    have e2 : ∀ s : ℤ, Pb L s * (2 * (((s + 1 : ℤ)) : ℝ) - ((L + 1 : ℕ) : ℝ)) ^ 2 =
        Pb L s * (2 * (s : ℝ) - L) ^ 2 + 2 * (Pb L s * (2 * (s : ℝ) - L)) + Pb L s * 1 := by
      intro s; push_cast; ring
    simp_rw [e1, e2]
    have hA := Pb_summable0 L (fun s => (2 * (s : ℝ) - L) ^ 2)
    have hB := Pb_summable0 L (fun s => (2 * (s : ℝ) - L))
    have hC := Pb_summable0 L (fun _ => (1 : ℝ))
    rw [Summable.tsum_add (hA.add (hB.mul_left _)) hC, Summable.tsum_add hA (hB.mul_left _),
      Summable.tsum_add (hA.add (hB.mul_left _)) hC, Summable.tsum_add hA (hB.mul_left _),
      tsum_mul_left, tsum_mul_left, ih, Pb_tsum_one]
    push_cast; ring

/-- Finite forms over `S = [0, k]`. -/
lemma Pb_sum_one (k : ℕ) : ∑ s ∈ Finset.Icc (0 : ℤ) k, Pb k s = 1 := by
  have := Pb_tsum_one k
  rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) k) fun s hs => by
    rw [Finset.mem_Icc] at hs; rw [Pb_supp k s (by omega), zero_mul]] at this
  simpa using this

lemma Pb_sum_var (k : ℕ) : ∑ s ∈ Finset.Icc (0 : ℤ) k, Pb k s * (2 * (s : ℝ) - k) ^ 2 = (k : ℝ) := by
  have := Pb_tsum_var k
  rwa [tsum_eq_sum (s := Finset.Icc (0 : ℤ) k) fun s hs => by
    rw [Finset.mem_Icc] at hs; rw [Pb_supp k s (by omega), zero_mul]] at this

/-- The two-sided tail `P(|S - ⌊k/2⌋| > x)`. -/
noncomputable def tail (k : ℕ) (x : ℤ) : ℝ :=
  ∑ s ∈ Finset.Icc (0 : ℤ) k, if x < |s - (k : ℤ) / 2| then Pb k s else 0

lemma tail_nonneg (k : ℕ) (x : ℤ) : 0 ≤ tail k x :=
  Finset.sum_nonneg fun s _ => by split_ifs; exact Pb_nonneg _ _; exact le_rfl

lemma sq_far (k : ℕ) (s x : ℤ) (hx : 0 ≤ x) (h : x < |s - (k : ℤ) / 2|) :
    (2 * x + 1) ^ 2 ≤ (2 * s - k) ^ 2 := by
  rcases lt_abs.mp h with h | h
  · have : 2 * x + 1 ≤ 2 * s - k := by omega
    nlinarith
  · have : 2 * x + 1 ≤ -(2 * s - k) := by omega
    nlinarith

/-- **Chebyshev**: `P(|S - ⌊k/2⌋| > x) ≤ k / (2x+1)²`. -/
theorem tail_le (k : ℕ) (x : ℤ) (hx : 0 ≤ x) : tail k x ≤ k / (2 * (x : ℝ) + 1) ^ 2 := by
  have hpos : (0 : ℝ) < (2 * (x : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ x := by exact_mod_cast hx
    positivity
  rw [le_div_iff₀ hpos, ← Pb_sum_var k, tail, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with h
  · have := sq_far k s x hx h
    have h' : ((2 * x + 1 : ℤ) : ℝ) ^ 2 ≤ ((2 * s - k : ℤ) : ℝ) ^ 2 := by exact_mod_cast this
    push_cast at h'
    exact mul_le_mul_of_nonneg_left h' (Pb_nonneg _ _)
  · rw [zero_mul]; exact mul_nonneg (Pb_nonneg _ _) (sq_nonneg _)


/-! ### The window identity of n-654253c9bb §4 -/

/-- `Z_k(t) = Σ_s V_k(s, t)`. -/
noncomputable def Z (k : ℕ) (t : ℤ) : ℂ := ∑' s : ℤ, V k t s

lemma V_out (k : ℕ) (t s : ℤ) (hs : s ∉ Finset.Icc (0 : ℤ) k) : V k t s = 0 := by
  rw [Finset.mem_Icc] at hs; exact Vf_supp k 1 t s (by omega)

lemma Bk_eq_sum (k : ℕ) (j : ℤ) : Bk k j = ∑ s ∈ Finset.Icc (0 : ℤ) k, V k (j - s) s :=
  tsum_eq_sum fun s hs => V_out k _ s hs

lemma Z_eq_sum (k : ℕ) (t : ℤ) : Z k t = ∑ s ∈ Finset.Icc (0 : ℤ) k, V k t s :=
  tsum_eq_sum fun s hs => V_out k t s hs

lemma epsk_eq_sum (k : ℕ) (t : ℤ) : epsk k t = ∑ s ∈ Finset.Icc (0 : ℤ) k, ‖V k t s‖ :=
  tsum_eq_sum fun s hs => by rw [V_out k t s hs, norm_zero]

lemma reidx {β : Type*} [AddCommMonoid β] (I : Finset ℤ) (s : ℤ) (f : ℤ → β) :
    ∑ t ∈ I, f t = ∑ j ∈ I.map (addRightEmbedding s), f (j - s) := by
  rw [Finset.sum_map]; simp

lemma card_Icc_real (a b : ℤ) (h : a ≤ b + 1) : ((Finset.Icc a b).card : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
  rw [Int.card_Icc]
  have : ((b + 1 - a).toNat : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  exact_mod_cast this

/-- **Window inequality.** With `j_c = ⌊k/2⌋`, `J = [j_c - W, j_c + W]` and `0 ≤ T ≤ W ≤ R`,
`|Σ_{j∈J} B_k(j) - Σ_{|t|≤T} Z_k(t)| ≤ Σ_{T<|t|≤R} ε_k(t) + (2T+1) P(|S-j_c|>W-T) + (2W+1) P(|S-j_c|>R-W)`. -/
theorem window (k : ℕ) (T W R : ℤ) (hT : 0 ≤ T) (hTW : T ≤ W) (hWR : W ≤ R) :
    ‖∑ j ∈ Finset.Icc ((k : ℤ) / 2 - W) ((k : ℤ) / 2 + W), Bk k j - ∑ t ∈ Finset.Icc (-T) T, Z k t‖ ≤
      ∑ t ∈ Finset.Icc (-R) R \ Finset.Icc (-T) T, epsk k t +
        ((2 * T + 1 : ℤ) : ℝ) * tail k (W - T) + ((2 * W + 1 : ℤ) : ℝ) * tail k (R - W) := by
  set jc : ℤ := (k : ℤ) / 2 with hjc
  set S := Finset.Icc (0 : ℤ) k with hS
  set X := Finset.Icc (jc - W) (jc + W) with hX
  set Y : ℤ → Finset ℤ := fun s => Finset.Icc (-T + s) (T + s) with hY
  set N : ℤ → Finset ℤ := fun s => Finset.Icc (-R + s) (R + s) with hN
  set h : ℤ → ℤ → ℂ := fun s j => V k (j - s) s with hh
  set ind : ℤ → ℤ → ℝ := fun x s => if x < |s - jc| then Pb k s else 0 with hind
  -- step 1, 2: both sums as sums over `s`
  have h1 : ∑ j ∈ X, Bk k j = ∑ s ∈ S, ∑ j ∈ X, h s j := by
    simp_rw [Bk_eq_sum]; exact Finset.sum_comm
  have h2 : ∑ t ∈ Finset.Icc (-T) T, Z k t = ∑ s ∈ S, ∑ j ∈ Y s, h s j := by
    simp_rw [Z_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [reidx (Finset.Icc (-T) T) s, Finset.map_add_right_Icc]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sdiff_sub_sum_sdiff (s₁ := Y _) (s₂ := X)]
  -- step 5a
  have ha : ∀ s ∈ S, ‖∑ j ∈ Y s \ X, h s j‖ ≤ ((2 * T + 1 : ℤ) : ℝ) * ind (W - T) s := by
    intro s _
    by_cases hc : W - T < |s - jc|
    · simp only [hind, if_pos hc]
      calc ‖∑ j ∈ Y s \ X, h s j‖ ≤ ∑ j ∈ Y s \ X, ‖h s j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Y s \ X, Pb k s := Finset.sum_le_sum fun j _ => V_norm_le k _ s
        _ ≤ ∑ j ∈ Y s, Pb k s :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Pb_nonneg _ _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hY, card_Icc_real _ _ (by omega)]; ring_nf
    · have hE : Y s \ X = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro j hj
        simp only [hY, hX, Finset.mem_Icc] at hj ⊢
        rw [not_lt, abs_le] at hc
        omega
      rw [hE, Finset.sum_empty, norm_zero]
      have : 0 ≤ ind (W - T) s := by simp only [hind]; split_ifs <;> first | exact Pb_nonneg _ _ | exact le_rfl
      have : (0 : ℝ) ≤ ((2 * T + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * T + 1)
      positivity
  -- step 5b
  have hb : ∀ s ∈ S, ‖∑ j ∈ X \ Y s, h s j‖ ≤
      ∑ j ∈ N s \ Y s, ‖h s j‖ + ((2 * W + 1 : ℤ) : ℝ) * ind (R - W) s := by
    intro s _
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (X \ Y s) (fun j => j ∈ N s)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hj ⊢
      exact ⟨hj.2, hj.1.2⟩
    · by_cases hc : R - W < |s - jc|
      · simp only [hind, if_pos hc]
        calc ∑ j ∈ (X \ Y s).filter (fun j => j ∉ N s), ‖h s j‖ ≤ ∑ j ∈ X, ‖h s j‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg
                ((Finset.filter_subset _ _).trans Finset.sdiff_subset) fun _ _ _ => norm_nonneg _
          _ ≤ ∑ j ∈ X, Pb k s := Finset.sum_le_sum fun j _ => V_norm_le k _ s
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hX, card_Icc_real _ _ (by omega)]; ring_nf
      · have hE : (X \ Y s).filter (fun j => j ∉ N s) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j hj
          simp only [Finset.mem_sdiff, hX, hN, Finset.mem_Icc, not_not] at hj ⊢
          rw [not_lt, abs_le] at hc
          omega
        rw [hE, Finset.sum_empty]
        have : 0 ≤ ind (R - W) s := by simp only [hind]; split_ifs <;> first | exact Pb_nonneg _ _ | exact le_rfl
        have : (0 : ℝ) ≤ ((2 * W + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ 2 * W + 1)
        positivity
  -- step 6
  have h6 : ∑ s ∈ S, ∑ j ∈ N s \ Y s, ‖h s j‖ =
      ∑ t ∈ Finset.Icc (-R) R \ Finset.Icc (-T) T, epsk k t := by
    simp_rw [epsk_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [reidx (Finset.Icc (-R) R \ Finset.Icc (-T) T) s, Finset.map_sdiff, Finset.map_add_right_Icc,
      Finset.map_add_right_Icc]
  have h7 : ∀ x, ∑ s ∈ S, ind x s = tail k x := fun x => rfl
  calc ‖∑ s ∈ S, (∑ j ∈ X \ Y s, h s j - ∑ j ∈ Y s \ X, h s j)‖
      ≤ ∑ s ∈ S, ‖∑ j ∈ X \ Y s, h s j - ∑ j ∈ Y s \ X, h s j‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ S, (‖∑ j ∈ X \ Y s, h s j‖ + ‖∑ j ∈ Y s \ X, h s j‖) :=
        Finset.sum_le_sum fun s _ => norm_sub_le _ _
    _ ≤ ∑ s ∈ S, ((∑ j ∈ N s \ Y s, ‖h s j‖ + ((2 * W + 1 : ℤ) : ℝ) * ind (R - W) s) +
          ((2 * T + 1 : ℤ) : ℝ) * ind (W - T) s) :=
        Finset.sum_le_sum fun s hs => add_le_add (hb s hs) (ha s hs)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h6, ← Finset.mul_sum, ← Finset.mul_sum,
          h7, h7]
        ring


/-! ### `Σ_{T<|t|≤R} 1/t² ≤ 2/T` -/

lemma nat_tail (T : ℕ) (hT : 1 ≤ T) : ∀ m : ℕ,
    ∑ n ∈ Finset.Icc (T + 1) (T + m), 1 / (n : ℝ) ^ 2 ≤ 1 / (T : ℝ) - 1 / ((T + m : ℕ) : ℝ) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show T + (m + 1) = T + m + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    have hp : (0 : ℝ) < (T + m : ℕ) := by exact_mod_cast (by omega : 0 < T + m)
    have key : 1 / ((T + m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (T + m : ℕ) - 1 / (T + m + 1 : ℕ) := by
      push_cast at hp ⊢
      rw [div_sub_div _ _ hp.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma nat_tail' (T : ℕ) (hT : 1 ≤ T) (R : ℕ) : ∑ n ∈ Finset.Icc (T + 1) R, 1 / (n : ℝ) ^ 2 ≤ 1 / (T : ℝ) := by
  rcases le_or_gt R T with h | h
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · obtain ⟨m, rfl⟩ : ∃ m, R = T + m := ⟨R - T, by omega⟩
    have := nat_tail T hT m
    have : (0 : ℝ) ≤ 1 / ((T + m : ℕ) : ℝ) := by positivity
    linarith

lemma int_tail (T : ℕ) (hT : 1 ≤ T) (R : ℤ) :
    ∑ t ∈ Finset.Icc (-R) R \ Finset.Icc (-(T : ℤ)) T, 1 / (t.natAbs : ℝ) ^ 2 ≤ 2 / (T : ℝ) := by
  have hsub : Finset.Icc (-R) R \ Finset.Icc (-(T : ℤ)) T ⊆
      Finset.Icc ((T : ℤ) + 1) R ∪ Finset.Icc (-R) (-(T : ℤ) - 1) := by
    intro t ht; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_Icc] at ht ⊢; omega
  have hdisj : Disjoint (Finset.Icc ((T : ℤ) + 1) R) (Finset.Icc (-R) (-(T : ℤ) - 1)) := by
    rw [Finset.disjoint_left]; intro t h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hpos : ∑ t ∈ Finset.Icc ((T : ℤ) + 1) R, 1 / (t.natAbs : ℝ) ^ 2 =
      ∑ n ∈ Finset.Icc (T + 1) R.toNat, 1 / (n : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun t => t.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at ht ⊢; omega
    · intro n hn; simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at hn ⊢; omega
    · intro t ht; simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at ht; omega
    · intro n _; simp
    · intro t ht; simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at ht
      congr 2; exact_mod_cast (by omega : t.natAbs = t.toNat)
  have hneg : ∑ t ∈ Finset.Icc (-R) (-(T : ℤ) - 1), 1 / (t.natAbs : ℝ) ^ 2 =
      ∑ n ∈ Finset.Icc (T + 1) R.toNat, 1 / (n : ℝ) ^ 2 := by
    refine Finset.sum_nbij' (fun t => (-t).toNat) (fun n => -(n : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at ht ⊢; omega
    · intro n hn; simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at hn ⊢; omega
    · intro t ht; simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at ht; omega
    · intro n _; simp
    · intro t ht; simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc] at ht
      congr 2; exact_mod_cast (by omega : t.natAbs = (-t).toNat)
  calc _ ≤ ∑ t ∈ Finset.Icc ((T : ℤ) + 1) R ∪ Finset.Icc (-R) (-(T : ℤ) - 1), 1 / (t.natAbs : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = _ := by rw [Finset.sum_union hdisj]
    _ ≤ 1 / (T : ℝ) + 1 / (T : ℝ) := by rw [hpos, hneg]; have := nat_tail' T hT R.toNat; linarith
    _ = 2 / (T : ℝ) := by ring

/-! ### The conditional lower bound -/

lemma exists_big {f : ℤ → ℂ} (J : Finset ℤ) (hJ : J.Nonempty) :
    ∃ j ∈ J, ‖∑ i ∈ J, f i‖ ≤ J.card * ‖f j‖ := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image J (fun i => ‖f i‖) hJ
  refine ⟨j, hj, (norm_sum_le _ _).trans ?_⟩
  calc ∑ i ∈ J, ‖f i‖ ≤ ∑ _i ∈ J, ‖f j‖ := Finset.sum_le_sum hmax
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

lemma div_nat_ge (k M : ℕ) (hM : 0 < M) : (k : ℝ) / M - 1 < ((k / M : ℕ) : ℝ) := by
  have h := Nat.lt_mul_div_succ k hM
  have h' : (k : ℝ) < M * ((k / M : ℕ) + 1) := by exact_mod_cast h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_sub_one hM'.ne', div_lt_iff₀ hM']; linarith

lemma div_nat_le (k M : ℕ) (hM : 0 < M) : ((k / M : ℕ) : ℝ) ≤ (k : ℝ) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hM']; exact_mod_cast Nat.div_mul_le_self k M

set_option maxHeartbeats 1600000 in
/-- **(G) ⇒ a large parity coefficient (n-654253c9bb §4, Corollary).** Let `G(t) = lim_k Z_k(t)`
(hypothesis `hconv`, proved on paper in n-654253c9bb §2) be summable with `Σ_t G(t) ≠ 0`
(hypothesis (G), open; n-88c35627fb). Then for all large `k` some Fourier coefficient of
`F_k(x) = (-1)^{T^k x}` has `|c^{(k)}_l| ≥ c/k`. -/
theorem coef_lower_of_G (g : ℤ → ℂ) (hconv : ∀ t, Tendsto (fun k : ℕ => Z k t) atTop (𝓝 (g t)))
    (hsum : Summable g) (hne : ∑' t, g t ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∃ l : ℤ, c / k ≤ ‖coef k l‖ := by
  set δ := ‖∑' t, g t‖ with hδd
  have hδ : 0 < δ := norm_pos_iff.mpr hne
  obtain ⟨C, hC0, hC⟩ := eps_lin
  -- choose `T`
  have htend : Tendsto (fun T : ℕ => Finset.Icc (-(T : ℤ)) T) atTop atTop := by
    apply Filter.tendsto_atTop_finset_of_monotone
    · intro a b hab; apply Finset.Icc_subset_Icc <;> omega
    · intro x; exact ⟨x.natAbs, by simp only [Finset.mem_Icc]; omega⟩
  have hpart : Tendsto (fun T : ℕ => ∑ t ∈ Finset.Icc (-(T : ℤ)) T, g t) atTop (𝓝 (∑' t, g t)) :=
    hsum.hasSum.comp htend
  obtain ⟨T, hTa, hTg⟩ := ((eventually_ge_atTop (max 1 ⌈20 * C / δ⌉₊)).and
    (hpart.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 10)))).exists
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hTa
  have hTC : 20 * C / δ ≤ (T : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hTa)
  rw [dist_eq_norm] at hTg
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hTpos : (0 : ℝ) < T := by linarith
  -- choose `M`
  set M : ℕ := max 40 ⌈32000 / δ⌉₊ with hMd
  have hM40 : 40 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMδ : 32000 / δ ≤ M := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _)
  -- the `k`-conditions
  have hZ : Tendsto (fun k : ℕ => ∑ t ∈ Finset.Icc (-(T : ℤ)) T, Z k t) atTop
      (𝓝 (∑ t ∈ Finset.Icc (-(T : ℤ)) T, g t)) := tendsto_finsetSum _ fun t _ => hconv t
  set K0 : ℕ := max (max 80 (2 * M * (T + 1))) (max ⌈16000 / δ⌉₊ ⌈10 * (2 * T + 1) * (M : ℝ) ^ 2 / δ⌉₊)
  refine ⟨2 * δ / 5, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K0, hZ.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 10))]
    with k hk hkZ
  rw [dist_eq_norm] at hkZ
  have hk80 : 80 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkM : 2 * M * (T + 1) ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk1 : 16000 / δ ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
  have hk2 : 10 * (2 * T + 1) * (M : ℝ) ^ 2 / δ ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk80' : (80 : ℝ) ≤ k := by exact_mod_cast hk80
  have hkM' : 2 * (M : ℝ) * (T + 1) ≤ k := by exact_mod_cast hkM
  -- parameters
  set W : ℕ := k / M with hWd
  set R : ℕ := k / 20 with hRd
  have hTW : T ≤ W := by
    rw [hWd, Nat.le_div_iff_mul_le (by omega)]; nlinarith
  have hWR : W ≤ R := Nat.div_le_div_left (by omega) (by norm_num)
  have hW1 : (k : ℝ) / M - 1 < W := div_nat_ge k M (by omega)
  have hW2 : (W : ℝ) ≤ k / M := div_nat_le k M (by omega)
  have hR1 : (k : ℝ) / 20 - 1 < R := by exact_mod_cast div_nat_ge k 20 (by norm_num)
  have hR20 : 20 * R ≤ k := Nat.mul_div_le k 20
  have hW40 : (k : ℝ) / M ≤ k / 40 :=
    div_le_div_of_nonneg_left hkpos.le (by norm_num) (by exact_mod_cast hM40)
  have hwin := window k T W R (by positivity) (by exact_mod_cast hTW) (by exact_mod_cast hWR)
  -- the ε part
  have hE1 : ∑ t ∈ Finset.Icc (-(R : ℤ)) R \ Finset.Icc (-(T : ℤ)) T, epsk k t ≤ δ / 10 := by
    calc _ ≤ ∑ t ∈ Finset.Icc (-(R : ℤ)) R \ Finset.Icc (-(T : ℤ)) T, C * (1 / (t.natAbs : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun t ht => ?_
          simp only [Finset.mem_sdiff, Finset.mem_Icc] at ht
          have := hC t k (by omega) (by omega)
          rw [mul_one_div]; exact this
      _ = C * ∑ t ∈ Finset.Icc (-(R : ℤ)) R \ Finset.Icc (-(T : ℤ)) T, 1 / (t.natAbs : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ C * (2 / T) := mul_le_mul_of_nonneg_left (int_tail T hT1 R) hC0
      _ ≤ δ / 10 := by
          have : 20 * C / δ ≤ T := hTC
          rw [div_le_iff₀ hδ] at this
          rw [mul_div_assoc', div_le_div_iff₀ hTpos (by norm_num)]; nlinarith
  -- the tail `W - T`
  have hE2 : ((2 * (T : ℤ) + 1 : ℤ) : ℝ) * tail k ((W : ℤ) - T) ≤ δ / 10 := by
    have hx : (k : ℝ) / M ≤ 2 * (((W : ℤ) - T : ℤ) : ℝ) + 1 := by
      push_cast
      have : (k : ℝ) / (2 * M) ≥ T + 1 := by rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
      have : (k : ℝ) / M = 2 * (k / (2 * M)) := by field_simp
      linarith
    have hkM0 : (0 : ℝ) < k / M := by positivity
    have ht := tail_le k ((W : ℤ) - T) (by omega)
    have hsq : (k / M : ℝ) ^ 2 ≤ (2 * (((W : ℤ) - T : ℤ) : ℝ) + 1) ^ 2 := by
      exact pow_le_pow_left₀ hkM0.le hx 2
    have ht2 : tail k ((W : ℤ) - T) ≤ (M : ℝ) ^ 2 / k := by
      calc _ ≤ (k : ℝ) / (2 * (((W : ℤ) - T : ℤ) : ℝ) + 1) ^ 2 := ht
        _ ≤ (k : ℝ) / (k / M : ℝ) ^ 2 := div_le_div_of_nonneg_left hkpos.le (by positivity) hsq
        _ = (M : ℝ) ^ 2 / k := by field_simp
    push_cast
    calc (2 * (T : ℝ) + 1) * tail k ((W : ℤ) - T) ≤ (2 * T + 1) * ((M : ℝ) ^ 2 / k) :=
          mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ ≤ δ / 10 := by
          rw [mul_div_assoc', div_le_div_iff₀ hkpos (by norm_num)]
          rw [div_le_iff₀ hδ] at hk2; nlinarith
  -- the tail `R - W`
  have hE3 : ((2 * (W : ℤ) + 1 : ℤ) : ℝ) * tail k ((R : ℤ) - W) ≤ 2 * (δ / 10) := by
    have hx : (k : ℝ) / 40 ≤ 2 * (((R : ℤ) - W : ℤ) : ℝ) + 1 := by push_cast; linarith
    have ht := tail_le k ((R : ℤ) - W) (by omega)
    have hsq : ((k : ℝ) / 40) ^ 2 ≤ (2 * (((R : ℤ) - W : ℤ) : ℝ) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx 2
    have ht2 : tail k ((R : ℤ) - W) ≤ 1600 / k := by
      calc _ ≤ (k : ℝ) / (2 * (((R : ℤ) - W : ℤ) : ℝ) + 1) ^ 2 := ht
        _ ≤ (k : ℝ) / ((k : ℝ) / 40) ^ 2 := div_le_div_of_nonneg_left hkpos.le (by positivity) hsq
        _ = 1600 / k := by field_simp; ring
    push_cast
    have hW0 : (0 : ℝ) ≤ W := by positivity
    calc (2 * (W : ℝ) + 1) * tail k ((R : ℤ) - W) ≤ (2 * (k / M) + 1) * (1600 / k) :=
          mul_le_mul (by linarith) ht2 (tail_nonneg _ _) (by positivity)
      _ = 3200 / M + 1600 / k := by field_simp; ring
      _ ≤ δ / 10 + δ / 10 := by
          refine add_le_add ?_ ?_
          · rw [div_le_iff₀ hMpos]; rw [div_le_iff₀ hδ] at hMδ; nlinarith
          · rw [div_le_iff₀ hkpos]; rw [div_le_iff₀ hδ] at hk1; nlinarith
      _ = 2 * (δ / 10) := by ring
  -- assemble
  set J := Finset.Icc ((k : ℤ) / 2 - W) ((k : ℤ) / 2 + W) with hJd
  have hsumJ : 4 * δ / 10 ≤ ‖∑ j ∈ J, Bk k j‖ := by
    have hZT : 8 * δ / 10 ≤ ‖∑ t ∈ Finset.Icc (-(T : ℤ)) T, Z k t‖ := by
      have h1 : ‖∑ t ∈ Finset.Icc (-(T : ℤ)) T, g t‖ ≥ δ - δ / 10 := by
        have := norm_sub_norm_le (∑' t, g t) (∑ t ∈ Finset.Icc (-(T : ℤ)) T, g t)
        rw [norm_sub_rev] at this; linarith
      have := norm_sub_norm_le (∑ t ∈ Finset.Icc (-(T : ℤ)) T, g t) (∑ t ∈ Finset.Icc (-(T : ℤ)) T, Z k t)
      rw [norm_sub_rev] at this; linarith
    have := norm_sub_norm_le (∑ t ∈ Finset.Icc (-(T : ℤ)) T, Z k t) (∑ j ∈ J, Bk k j)
    rw [norm_sub_rev] at this
    push_cast at hwin hE2 hE3
    linarith
  obtain ⟨j, hj, hjb⟩ := exists_big (f := Bk k) J ⟨(k : ℤ) / 2, by rw [hJd, Finset.mem_Icc]; omega⟩
  have hcard : (J.card : ℝ) ≤ k := by
    rw [hJd, card_Icc_real _ _ (by omega)]; push_cast
    have : (k : ℝ) / M ≤ k / 40 := hW40
    linarith
  refine ⟨lam j (k + 1), ?_⟩
  have hb : ‖coef k (lam j (k + 1))‖ = ‖Bk k j‖ := by
    rw [show coef k (lam j (k + 1)) = bk k j from rfl, bk_eq, Complex.norm_conj]
  rw [hb, div_le_iff₀ hkpos]
  have hBn : 0 ≤ ‖Bk k j‖ := norm_nonneg _
  nlinarith

end CollatzConjecture.ParityWindow
