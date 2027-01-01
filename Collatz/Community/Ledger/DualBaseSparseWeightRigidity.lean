import Collatz.Community.Ledger.DualBaseWeightCore

/-!
# Dual-Base Sparse-Weight Rigidity for Collatz Orbits and Cycles

Building on `Collatz.Community.Ledger.DualBaseWeightCore`, this file formalizes:
1. Unconditional growing-desert theorems for all Syracuse trajectories above a floor `M`:
   - `nafWeight_desert_of_floor`: for every `L ≥ 3` with `2 ^ (6 * L + 8) ≤ M`,
     `nafWeight x₀ ≤ 3 → 4 ≤ nafWeight (syracuseStep^[L] x₀)`.
   - `bal3Weight_desert_of_floor`: for every `L ≥ 1` whose total halving count `A`
     satisfies `4 ≤ A` and `3 ^ (3 * A + 6) ≤ M`,
     `bal3Weight (syracuseStep^[L] x₀) ≤ 3 → 5 ≤ bal3Weight x₀`.
2. Sharp global cycle and divergent-orbit exclusions for all `n > 0` (no external floor assumed):
   - `nafWeight_step3_ge_four`: for every odd `x₀ > 71`, if the first 3 Syracuse iterates
     stay `≥ x₀` and `nafWeight x₀ ≤ 3`, then `4 ≤ nafWeight (syracuseStep^[3] x₀)`.
   - `bal3Weight_step4_ge_five`: for every odd `x₀ > 159`, if the first 4 Syracuse iterates
     stay `≥ x₀` and `bal3Weight (syracuseStep^[4] x₀) ≤ 3`, then `5 ≤ bal3Weight x₀`.
   - `no_nontrivial_cycle_nafWeight_le_three` and `no_nontrivial_cycle_bal3Weight_le_three`.
   - `no_divergent_eventually_nafWeight_le_three` and `no_divergent_eventually_bal3Weight_le_three`.
3. Exact sharpness witnesses:
   - `sharp_nafWeight_three_step2`: `x₀ = 7 * 2 ^ e - 1` (`e ≥ 4`).
   - `sharp_bal3Weight_three_step3`: `x₀ = 80 * 3 ^ (e - 3) - 1` (`e ≥ 4`).
-/

namespace CollatzConjecture
namespace DualBaseSparseWeightRigidity

/-! ## Section 5: General growing-desert theorems in both bases -/

private theorem three_mul_two_pow_lt (k : ℕ) : 3 * (2 : ℤ) ^ k < (2 : ℤ) ^ (k + 2) := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
  rw [pow_add]
  norm_num
  linarith

/-- **Forward binary NAF desert theorem:** Along any Syracuse trajectory staying at or above
floor `M`, for every `L ≥ 3` with `2 ^ (6 * L + 8) ≤ M`, `nafWeight x₀ ≤ 3` forces
`4 ≤ nafWeight (syracuseStep^[L] x₀)`. -/
theorem nafWeight_desert_of_floor {x₀ M L : ℕ} (hxodd : Odd x₀) (hL : 3 ≤ L)
    (hfloor : ∀ j ≤ L, M ≤ syracuseStep^[j] x₀)
    (hM : 2 ^ (6 * L + 8) ≤ M)
    (hw : nafWeight (x₀ : ℤ) ≤ 3) :
    4 ≤ nafWeight ((syracuseStep^[L] x₀ : ℕ) : ℤ) := by
  have hxM : M ≤ x₀ := by simpa using hfloor 0 (by omega)
  have hxpos : 0 < x₀ := by
    have : 1 ≤ 2 ^ (6 * L + 8) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have haff : (2 : ℤ) ^ syracuseHalvings x₀ L * (syracuseStep^[L] x₀ : ℤ) =
      (3 : ℤ) ^ L * (x₀ : ℤ) + (syracuseCarry x₀ L : ℤ) := by
    exact_mod_cast syracuse_affine x₀ L
  have hCL_M : syracuseCarry x₀ L * M ≤ 4 ^ L * x₀ :=
    le_trans (syracuseCarry_mul_floor_le x₀ M L hxpos hfloor)
      (Nat.mul_le_mul_right x₀ (Nat.sub_le _ _))
  have hC_ndvd3 : ¬ ((3 : ℤ) ∣ (syracuseCarry x₀ L : ℤ)) := by
    intro h; exact syracuseCarry_not_dvd_three x₀ L (by omega) (Int.natCast_dvd_natCast.mp h)
  have hoddZ : (x₀ : ℤ) % 2 = 1 := by obtain ⟨r, rfl⟩ := hxodd; omega
  rcases nafWeight_le_three_pos_odd (by omega : (0 : ℤ) < x₀) hoddZ hw with hw2 |
      ⟨e₁, e₂, s₁, s₀, he₁, hd2, hs₁, hs₀, hx_eq⟩
  · -- Case 0: nafWeight x₀ ≤ 2, so x₀ = 2^e + s₀ with e ≥ 6*L + 7
    rcases nafWeight_le_two_odd (by omega) hw2 with hx1 | ⟨e, s₁, s₀, he, hs₁, hs₀, hx_eq⟩
    · have : (2 : ℕ) ≤ 2 ^ (6 * L + 8) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ 6 * L + 8)
        simpa using this
      omega
    · have hs₁_pos : s₁ = 1 := by
        rcases hs₁ with rfl | rfl
        · rfl
        · have : (4 : ℤ) ≤ (2 : ℤ) ^ e := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) he
            norm_num at this; exact this
          rcases hs₀ with rfl | rfl <;> omega
      subst hs₁_pos; simp only [one_mul] at hx_eq
      have hx_ub : (x₀ : ℤ) ≤ (2 : ℤ) ^ (e + 1) := by
        have : (4 : ℤ) ≤ (2 : ℤ) ^ e := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) he
          norm_num at this; exact this
        rw [hx_eq, pow_succ]; rcases hs₀ with rfl | rfl <;> omega
      have he_ge : 6 * L + 7 ≤ e := by
        by_contra hlt
        have : (2 : ℤ) ^ (e + 1) < (2 : ℤ) ^ (6 * L + 8) := by
          apply pow_lt_pow_right₀ (by norm_num); omega
        have hMZ : (2 : ℤ) ^ (6 * L + 8) ≤ (x₀ : ℤ) := by exact_mod_cast le_trans hM hxM
        linarith
      set Y : ℤ := (3 : ℤ) ^ L * s₀ + (syracuseCarry x₀ L : ℤ)
      have hYne : Y ≠ 0 := by
        intro hY0
        apply hC_ndvd3
        refine ⟨-((3 : ℤ) ^ (L - 1) * s₀), ?_⟩
        have h3p : (3 : ℤ) ^ L = 3 * (3 : ℤ) ^ (L - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
        dsimp only [Y] at hY0
        rw [h3p] at hY0
        linarith
      have hYbd : 3 * |Y| < (2 : ℤ) ^ e := by
        have h3L_le : (3 : ℤ) ^ L ≤ (2 : ℤ) ^ (2 * L) := by
          rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) L
        have hpart1 : 3 * (3 : ℤ) ^ L < (2 : ℤ) ^ (e - 1) := by
          have h34 : 3 * (2 : ℤ) ^ (2 * L) < (2 : ℤ) ^ (2 * L + 2) := by
            have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * L) := by positivity
            rw [pow_add]; norm_num; linarith
          have hle : (2 : ℤ) ^ (2 * L + 2) ≤ (2 : ℤ) ^ (e - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hpart2 : 3 * (syracuseCarry x₀ L : ℤ) < (2 : ℤ) ^ (e - 1) := by
          have hCLZ : (syracuseCarry x₀ L : ℤ) * (M : ℤ) ≤ (2 : ℤ) ^ (2 * L) * (x₀ : ℤ) := by
            have : (4 : ℤ) ^ L = (2 : ℤ) ^ (2 * L) := by rw [pow_mul]; norm_num
            rw [← this]; exact_mod_cast hCL_M
          have hMpos : (0 : ℤ) < (M : ℤ) := by
            have : (0 : ℤ) < (2 : ℤ) ^ (6 * L + 8) := by positivity
            have : (2 : ℤ) ^ (6 * L + 8) ≤ (M : ℤ) := by exact_mod_cast hM
            linarith
          have hMZ : (2 : ℤ) ^ (6 * L + 8) ≤ (M : ℤ) := by exact_mod_cast hM
          have hmul : 3 * (syracuseCarry x₀ L : ℤ) * (M : ℤ) < (2 : ℤ) ^ (e - 1) * (M : ℤ) := by
            have h0 : 3 * (syracuseCarry x₀ L : ℤ) * (M : ℤ) ≤ 3 * (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e + 1) := by
              have ha : (2 : ℤ) ^ (2 * L) * (x₀ : ℤ) ≤ (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e + 1) :=
                mul_le_mul_of_nonneg_left hx_ub (by positivity)
              linarith
            have h1 : 3 * (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e + 1) <
                (2 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (6 * L + 8) := by
              have hl : (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e + 1) = (2 : ℤ) ^ (2 * L + e + 1) := by
                rw [← pow_add, ← Nat.add_assoc]
              have hr : (2 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (6 * L + 8) = (2 : ℤ) ^ (6 * L + e + 7) := by
                rw [← pow_add]; congr 1; omega
              rw [mul_assoc, hl, hr]
              have hlt' : (2 : ℤ) ^ (2 * L + e + 3) ≤ (2 : ℤ) ^ (6 * L + e + 7) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have h3lt4 : 3 * (2 : ℤ) ^ (2 * L + e + 1) < (2 : ℤ) ^ (2 * L + e + 3) :=
                three_mul_two_pow_lt (2 * L + e + 1)
              linarith
            have h2 : (2 : ℤ) ^ (e - 1) * (2 : ℤ) ^ (6 * L + 8) ≤ (2 : ℤ) ^ (e - 1) * (M : ℤ) :=
              mul_le_mul_of_nonneg_left hMZ (by positivity)
            linarith
          exact lt_of_mul_lt_mul_right hmul (le_of_lt hMpos)
        have hYtri : |Y| ≤ (3 : ℤ) ^ L + (syracuseCarry x₀ L : ℤ) := by
          have : |Y| ≤ |(3 : ℤ) ^ L * s₀| + |(syracuseCarry x₀ L : ℤ)| := abs_add_le _ _
          have h1 : |(3 : ℤ) ^ L * s₀| = (3 : ℤ) ^ L := by
            rw [abs_mul, abs_of_pos (by positivity)]; rcases hs₀ with rfl | rfl <;> simp
          have h2 : |(syracuseCarry x₀ L : ℤ)| = (syracuseCarry x₀ L : ℤ) := abs_of_nonneg (by positivity)
          linarith
        have hepow : (2 : ℤ) ^ (e - 1) + (2 : ℤ) ^ (e - 1) = (2 : ℤ) ^ e := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ]
          ring
        linarith
      have hsplit : (2 : ℤ) ^ syracuseHalvings x₀ L * (syracuseStep^[L] x₀ : ℤ) =
          (2 : ℤ) ^ e * ((3 : ℤ) ^ L * 1) + Y := by
        rw [haff, hx_eq]; simp only [Y]; ring
      rw [← nafWeight_two_pow_mul (syracuseHalvings x₀ L), hsplit, nafWeight_add_pow_two e _ Y hYbd]
      have hw3 := nafWeight_three_pow_mul_ge_three L hL 1 (by norm_num) (by decide)
      have hwY := nafWeight_pos_of_ne_zero hYne
      omega
  · -- Case 1/2: x₀ = 2^e₂ + s₁ * 2^e₁ + s₀
    have hx_ub : (x₀ : ℤ) ≤ (2 : ℤ) ^ (e₂ + 1) := by
      have hpos1 : (1 : ℤ) ≤ (2 : ℤ) ^ e₁ := one_le_pow₀ (by norm_num)
      have h1 : (2 : ℤ) ^ e₁ + 1 ≤ (2 : ℤ) ^ e₂ := by
        have h4 : (4 : ℤ) * (2 : ℤ) ^ e₁ ≤ (2 : ℤ) ^ e₂ := by
          have : e₁ + 2 ≤ e₂ := by omega
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) this
          rw [pow_add] at this; linarith
        linarith
      rw [hx_eq, pow_succ]
      rcases hs₁ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> linarith
    have he₂_ge : 6 * L + 7 ≤ e₂ := by
      by_contra hlt
      have : (2 : ℤ) ^ (e₂ + 1) < (2 : ℤ) ^ (6 * L + 8) := by
        apply pow_lt_pow_right₀ (by norm_num); omega
      have hMZ : (2 : ℤ) ^ (6 * L + 8) ≤ (x₀ : ℤ) := by exact_mod_cast le_trans hM hxM
      linarith
    have hMpos : (0 : ℤ) < (M : ℤ) := by
      have : (2 : ℤ) ^ (6 * L + 8) ≤ (M : ℤ) := by exact_mod_cast hM
      have : (0 : ℤ) < (2 : ℤ) ^ (6 * L + 8) := by positivity
      linarith
    have hMZ : (2 : ℤ) ^ (6 * L + 8) ≤ (M : ℤ) := by exact_mod_cast hM
    have hCLZ : (syracuseCarry x₀ L : ℤ) * (M : ℤ) ≤ (2 : ℤ) ^ (2 * L) * (x₀ : ℤ) := by
      have : (4 : ℤ) ^ L = (2 : ℤ) ^ (2 * L) := by rw [pow_mul]; norm_num
      rw [← this]; exact_mod_cast hCL_M
    have h3L_le : (3 : ℤ) ^ L ≤ (2 : ℤ) ^ (2 * L) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) L
    by_cases hgap : 2 * L + 4 ≤ e₂ - e₁
    · -- Top gap is large: split at e₂ with U₀ = 1
      set R₀ : ℤ := s₁ * (2 : ℤ) ^ e₁ + s₀
      set Y : ℤ := (3 : ℤ) ^ L * R₀ + (syracuseCarry x₀ L : ℤ)
      have hYne : Y ≠ 0 := by
        intro hY0; apply hC_ndvd3
        refine ⟨-((3 : ℤ) ^ (L - 1) * R₀), ?_⟩
        have h3p : (3 : ℤ) ^ L = 3 * (3 : ℤ) ^ (L - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
        dsimp only [Y] at hY0
        rw [h3p] at hY0
        linarith
      have hRbd : |R₀| ≤ (2 : ℤ) ^ (e₁ + 1) := by
        have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ e₁ := one_le_pow₀ (by norm_num)
        have htri : |R₀| ≤ |s₁ * (2 : ℤ) ^ e₁| + |s₀| := abs_add_le _ _
        have h2 : |s₁ * (2 : ℤ) ^ e₁| = (2 : ℤ) ^ e₁ := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ e₁)]
          rcases hs₁ with rfl | rfl <;> simp
        have h3 : |s₀| = 1 := by rcases hs₀ with rfl | rfl <;> simp
        rw [pow_succ]; linarith
      have hYbd : 3 * |Y| < (2 : ℤ) ^ e₂ := by
        have hpart1 : 3 * ((3 : ℤ) ^ L * |R₀|) < (2 : ℤ) ^ (e₂ - 1) := by
          have h1 : (3 : ℤ) ^ L * |R₀| ≤ (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e₁ + 1) :=
            mul_le_mul h3L_le hRbd (abs_nonneg _) (by positivity)
          rw [← pow_add] at h1
          have h2 : 3 * (2 : ℤ) ^ (2 * L + (e₁ + 1)) < (2 : ℤ) ^ (2 * L + e₁ + 3) := by
            simpa [Nat.add_assoc] using three_mul_two_pow_lt (2 * L + (e₁ + 1))
          have h3 : (2 : ℤ) ^ (2 * L + e₁ + 3) ≤ (2 : ℤ) ^ (e₂ - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hpart2 : 3 * (syracuseCarry x₀ L : ℤ) < (2 : ℤ) ^ (e₂ - 1) := by
          have h0 : 3 * (syracuseCarry x₀ L : ℤ) * (M : ℤ) ≤ 3 * (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e₂ + 1) := by
            have ha : (2 : ℤ) ^ (2 * L) * (x₀ : ℤ) ≤ (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e₂ + 1) :=
              mul_le_mul_of_nonneg_left hx_ub (by positivity)
            linarith
          have h1 : 3 * (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e₂ + 1) <
              (2 : ℤ) ^ (e₂ - 1) * (2 : ℤ) ^ (6 * L + 8) := by
            rw [mul_assoc, ← pow_add, ← pow_add]
            have h34 : 3 * (2 : ℤ) ^ (2 * L + (e₂ + 1)) < (2 : ℤ) ^ (2 * L + e₂ + 3) := by
              simpa [Nat.add_assoc] using three_mul_two_pow_lt (2 * L + (e₂ + 1))
            have hle : (2 : ℤ) ^ (2 * L + e₂ + 3) ≤ (2 : ℤ) ^ (e₂ - 1 + (6 * L + 8)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have h2 : (2 : ℤ) ^ (e₂ - 1) * (2 : ℤ) ^ (6 * L + 8) ≤ (2 : ℤ) ^ (e₂ - 1) * (M : ℤ) :=
            mul_le_mul_of_nonneg_left hMZ (by positivity)
          exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hMpos)
        have hYtri : |Y| ≤ (3 : ℤ) ^ L * |R₀| + (syracuseCarry x₀ L : ℤ) := by
          have := abs_add_le ((3 : ℤ) ^ L * R₀) (syracuseCarry x₀ L : ℤ)
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ L),
            abs_of_nonneg (by positivity : (0 : ℤ) ≤ (syracuseCarry x₀ L : ℤ))] at this
          exact this
        have hepow : (2 : ℤ) ^ (e₂ - 1) + (2 : ℤ) ^ (e₂ - 1) = (2 : ℤ) ^ e₂ := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e₂), pow_succ]
          ring
        linarith
      have hsplit : (2 : ℤ) ^ syracuseHalvings x₀ L * (syracuseStep^[L] x₀ : ℤ) =
          (2 : ℤ) ^ e₂ * ((3 : ℤ) ^ L * 1) + Y := by
        rw [haff, hx_eq]; simp only [Y, R₀]; ring
      rw [← nafWeight_two_pow_mul (syracuseHalvings x₀ L), hsplit, nafWeight_add_pow_two e₂ _ Y hYbd]
      have hw3 := nafWeight_three_pow_mul_ge_three L hL 1 (by norm_num) (by decide)
      have hwY := nafWeight_pos_of_ne_zero hYne
      omega
    · -- Top gap < 2*L + 4 ⇒ bottom gap e₁ ≥ 4*L + 4: split at e₁ with U₀ = 2^(e₂ - e₁) + s₁
      have he₁_ge : 4 * L + 4 ≤ e₁ := by omega
      set U₀ : ℤ := (2 : ℤ) ^ (e₂ - e₁) + s₁
      have hUpos : 0 < U₀ := by
        have : (4 : ℤ) ≤ (2 : ℤ) ^ (e₂ - e₁) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd2
          norm_num at this; exact this
        rcases hs₁ with rfl | rfl <;> omega
      have hUw : nafWeight U₀ ≤ 2 := by
        have h3s : 3 * |s₁| < (2 : ℤ) ^ (e₂ - e₁) := by
          have : (4 : ℤ) ≤ (2 : ℤ) ^ (e₂ - e₁) := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd2
            norm_num at this; exact this
          rcases hs₁ with rfl | rfl <;> simp <;> omega
        have heq : U₀ = (2 : ℤ) ^ (e₂ - e₁) * 1 + s₁ := by simp [U₀]
        rw [heq, nafWeight_add_pow_two (e₂ - e₁) 1 s₁ h3s]
        rcases hs₁ with rfl | rfl <;> decide
      set Y : ℤ := (3 : ℤ) ^ L * s₀ + (syracuseCarry x₀ L : ℤ)
      have hYne : Y ≠ 0 := by
        intro hY0; apply hC_ndvd3
        refine ⟨-((3 : ℤ) ^ (L - 1) * s₀), ?_⟩
        have h3p : (3 : ℤ) ^ L = 3 * (3 : ℤ) ^ (L - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), pow_succ']
        dsimp only [Y] at hY0
        rw [h3p] at hY0
        linarith
      have hYbd : 3 * |Y| < (2 : ℤ) ^ e₁ := by
        have hpart1 : 3 * (3 : ℤ) ^ L < (2 : ℤ) ^ (e₁ - 1) := by
          have h1 : 3 * (2 : ℤ) ^ (2 * L) < (2 : ℤ) ^ (2 * L + 2) := by
            have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * L) := by positivity
            rw [pow_add]; norm_num; linarith
          have h2 : (2 : ℤ) ^ (2 * L + 2) ≤ (2 : ℤ) ^ (e₁ - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hpart2 : 3 * (syracuseCarry x₀ L : ℤ) < (2 : ℤ) ^ (e₁ - 1) := by
          have h0 : 3 * (syracuseCarry x₀ L : ℤ) * (M : ℤ) ≤ 3 * (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e₂ + 1) := by
            have ha : (2 : ℤ) ^ (2 * L) * (x₀ : ℤ) ≤ (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e₂ + 1) :=
              mul_le_mul_of_nonneg_left hx_ub (by positivity)
            linarith
          have h1 : 3 * (2 : ℤ) ^ (2 * L) * (2 : ℤ) ^ (e₂ + 1) <
              (2 : ℤ) ^ (e₁ - 1) * (2 : ℤ) ^ (6 * L + 8) := by
            rw [mul_assoc, ← pow_add, ← pow_add]
            have h34 : 3 * (2 : ℤ) ^ (2 * L + (e₂ + 1)) < (2 : ℤ) ^ (2 * L + e₂ + 3) := by
              simpa [Nat.add_assoc] using three_mul_two_pow_lt (2 * L + (e₂ + 1))
            have hle : (2 : ℤ) ^ (2 * L + e₂ + 3) ≤ (2 : ℤ) ^ (e₁ - 1 + (6 * L + 8)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have h2 : (2 : ℤ) ^ (e₁ - 1) * (2 : ℤ) ^ (6 * L + 8) ≤ (2 : ℤ) ^ (e₁ - 1) * (M : ℤ) :=
            mul_le_mul_of_nonneg_left hMZ (by positivity)
          exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hMpos)
        have hYtri : |Y| ≤ (3 : ℤ) ^ L + (syracuseCarry x₀ L : ℤ) := by
          have htri : |Y| ≤ |(3 : ℤ) ^ L * s₀| + |(syracuseCarry x₀ L : ℤ)| := abs_add_le _ _
          have h1 : |(3 : ℤ) ^ L * s₀| = (3 : ℤ) ^ L := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ L)]
            rcases hs₀ with rfl | rfl <;> simp
          have h2 : |(syracuseCarry x₀ L : ℤ)| = (syracuseCarry x₀ L : ℤ) := abs_of_nonneg (by positivity)
          linarith
        have hepow : (2 : ℤ) ^ (e₁ - 1) + (2 : ℤ) ^ (e₁ - 1) = (2 : ℤ) ^ e₁ := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e₁), pow_succ]
          ring
        linarith
      have hsplit : (2 : ℤ) ^ syracuseHalvings x₀ L * (syracuseStep^[L] x₀ : ℤ) =
          (2 : ℤ) ^ e₁ * ((3 : ℤ) ^ L * U₀) + Y := by
        rw [haff, hx_eq]
        have he2 : (2 : ℤ) ^ e₂ = (2 : ℤ) ^ e₁ * (2 : ℤ) ^ (e₂ - e₁) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : e₁ ≤ e₂)]
        rw [he2]; simp only [U₀, Y]; ring
      rw [← nafWeight_two_pow_mul (syracuseHalvings x₀ L), hsplit, nafWeight_add_pow_two e₁ _ Y hYbd]
      have hw3 := nafWeight_three_pow_mul_ge_three L hL U₀ hUpos hUw
      have hwY := nafWeight_pos_of_ne_zero hYne
      omega

/-- **Backward balanced-ternary desert theorem:** Along any Syracuse trajectory staying at or
above floor `M`, for every `L ≥ 1` whose total halving count `A = syracuseHalvings x₀ L`
satisfies `4 ≤ A` and `3 ^ (3 * A + 6) ≤ M`, `bal3Weight (syracuseStep^[L] x₀) ≤ 3`
forces `5 ≤ bal3Weight x₀`. -/
theorem bal3Weight_desert_of_floor {x₀ M L : ℕ} (hxodd : Odd x₀) (hL : 1 ≤ L)
    (hfloor : ∀ j ≤ L, M ≤ syracuseStep^[j] x₀)
    (hA : 4 ≤ syracuseHalvings x₀ L)
    (hM : 3 ^ (3 * syracuseHalvings x₀ L + 6) ≤ M)
    (hw : bal3Weight ((syracuseStep^[L] x₀ : ℕ) : ℤ) ≤ 3) :
    5 ≤ bal3Weight (x₀ : ℤ) := by
  set A := syracuseHalvings x₀ L
  set xL := syracuseStep^[L] x₀
  have hxLM : M ≤ xL := hfloor L le_rfl
  have hxL_odd : Odd xL := syracuseStep_iterate_odd x₀ hxodd L
  have hxL_c3 : ¬ (3 ∣ xL) := by
    cases L with
    | zero => omega
    | succ L' =>
      change ¬ (3 ∣ syracuseStep^[L' + 1] x₀)
      rw [Function.iterate_succ_apply']
      exact syracuseStep_not_dvd_three _
  have hxL_pos : (0 : ℤ) < (xL : ℤ) := by
    have : 1 ≤ 3 ^ (3 * A + 6) := Nat.one_le_pow _ 3 (by norm_num)
    omega
  have hoddZ : (xL : ℤ) % 2 = 1 := by obtain ⟨r, hr⟩ := hxL_odd; omega
  have hc3Z : (xL : ℤ) % 3 ≠ 0 := by
    intro h; exact hxL_c3 (Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h))
  have haff : (3 : ℤ) ^ L * (x₀ : ℤ) =
      (2 : ℤ) ^ A * (xL : ℤ) - (syracuseCarry x₀ L : ℤ) := by
    have h := syracuse_affine x₀ L
    have hz : (2 : ℤ) ^ A * (xL : ℤ) = (3 : ℤ) ^ L * (x₀ : ℤ) + (syracuseCarry x₀ L : ℤ) := by
      exact_mod_cast h
    linarith
  have hCodd : (syracuseCarry x₀ L : ℤ) % 2 = 1 := by
    exact_mod_cast syracuseCarry_odd x₀ L hL hxodd
  have hLA : L ≤ A := syracuseHalvings_ge_len x₀ hxodd L
  have hCbd_nat : 3 * syracuseCarry x₀ L * M ≤ A * 2 ^ A * xL :=
    le_trans (syracuseCarry_backward_bound x₀ M L hfloor)
      (Nat.mul_le_mul_right xL (Nat.mul_le_mul_right (2 ^ A) hLA))
  have hAle2A : A ≤ 2 ^ A := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hCbd : 2 * (syracuseCarry x₀ L : ℤ) * (M : ℤ) ≤ (2 : ℤ) ^ (2 * A) * (xL : ℤ) := by
    have h1 : 2 * syracuseCarry x₀ L * M ≤ 3 * syracuseCarry x₀ L * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul_right _ (by norm_num))
    have h2 : A * 2 ^ A * xL ≤ 2 ^ A * 2 ^ A * xL :=
      Nat.mul_le_mul_right xL (Nat.mul_le_mul_right (2 ^ A) hAle2A)
    have h3 : 2 ^ A * 2 ^ A = 2 ^ (2 * A) := by rw [← pow_add]; congr 1; omega
    rw [h3] at h2
    exact_mod_cast le_trans (le_trans h1 hCbd_nat) h2
  have hMpos : (0 : ℤ) < (M : ℤ) := by
    have : (0 : ℤ) < (3 : ℤ) ^ (3 * A + 6) := by positivity
    have : (3 : ℤ) ^ (3 * A + 6) ≤ (M : ℤ) := by exact_mod_cast hM
    linarith
  have hMZ : (3 : ℤ) ^ (3 * A + 6) ≤ (M : ℤ) := by exact_mod_cast hM
  rcases bal3Weight_le_three_pos_odd_coprime3 hxL_pos hoddZ hc3Z hw with hx1 |
      ⟨e₁, e₂, s₁, s₀, he₁, hd2, hs₁, hs₀, hx_eq⟩
  · have : 3 ≤ 3 ^ (3 * A + 6) := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (by omega : 1 ≤ 3 * A + 6)
      simpa using this
    omega
  · have hx_ub : (xL : ℤ) ≤ 2 * (3 : ℤ) ^ e₂ := by
      have hpos1 : (1 : ℤ) ≤ (3 : ℤ) ^ e₁ := one_le_pow₀ (by norm_num)
      have h1 : (3 : ℤ) ^ e₁ + 1 ≤ (3 : ℤ) ^ e₂ := by
        have h3 : 3 * (3 : ℤ) ^ e₁ ≤ (3 : ℤ) ^ e₂ := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega : e₁ + 1 ≤ e₂)
          rw [pow_succ'] at this; linarith
        linarith
      rw [hx_eq]; rcases hs₁ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> linarith
    have he₂_ge : 3 * A + 5 ≤ e₂ := by
      by_contra hlt
      have : 2 * (3 : ℤ) ^ e₂ < (3 : ℤ) ^ (3 * A + 6) := by
        have hle : (3 : ℤ) ^ e₂ ≤ (3 : ℤ) ^ (3 * A + 5) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [show 3 * A + 6 = (3 * A + 5) + 1 by omega, pow_succ]
        have : (0 : ℤ) < (3 : ℤ) ^ (3 * A + 5) := by positivity
        linarith
      have hMZx : (3 : ℤ) ^ (3 * A + 6) ≤ (xL : ℤ) := by exact_mod_cast le_trans hM hxLM
      linarith
    have h2_lt_3 : ∀ n : ℕ, 2 ≤ n → (2 : ℤ) ^ (n + 1) < (3 : ℤ) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ihk =>
        rw [pow_succ (2 : ℤ) (k + 1), pow_succ (3 : ℤ) k]
        have : (0 : ℤ) < (3 : ℤ) ^ k := by positivity
        linarith
    by_cases hgap : A + 2 ≤ e₂ - e₁
    · -- Top gap is large: split at e₂ with V₀ = 1
      set R₀ : ℤ := s₁ * (3 : ℤ) ^ e₁ + s₀
      set Y : ℤ := (2 : ℤ) ^ A * R₀ - (syracuseCarry x₀ L : ℤ)
      have hYne : Y ≠ 0 := by
        have h2ev : ((2 : ℤ) ^ A * R₀) % 2 = 0 :=
          Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) R₀)
        intro hY0; omega
      have hRbd : |R₀| ≤ 2 * (3 : ℤ) ^ e₁ := by
        have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ e₁ := one_le_pow₀ (by norm_num)
        have htri : |R₀| ≤ |s₁ * (3 : ℤ) ^ e₁| + |s₀| := abs_add_le _ _
        have h2 : |s₁ * (3 : ℤ) ^ e₁| = (3 : ℤ) ^ e₁ := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ e₁)]
          rcases hs₁ with rfl | rfl <;> simp
        have h3 : |s₀| = 1 := by rcases hs₀ with rfl | rfl <;> simp
        linarith
      have hYbd : 2 * |Y| < (3 : ℤ) ^ e₂ := by
        have hpart1 : 2 * ((2 : ℤ) ^ A * |R₀|) < (3 : ℤ) ^ (e₂ - 1) := by
          have h1 : 2 * ((2 : ℤ) ^ A * |R₀|) ≤ (2 : ℤ) ^ (A + 2) * (3 : ℤ) ^ e₁ := by
            have ha : (2 : ℤ) ^ A * |R₀| ≤ (2 : ℤ) ^ A * (2 * (3 : ℤ) ^ e₁) :=
              mul_le_mul_of_nonneg_left hRbd (by positivity)
            have hp : (2 : ℤ) ^ (A + 2) = 4 * (2 : ℤ) ^ A := by rw [pow_add]; ring
            rw [hp]; linarith
          have h2 : (2 : ℤ) ^ (A + 2) < (3 : ℤ) ^ (A + 1) := h2_lt_3 (A + 1) (by omega)
          have h2m : (2 : ℤ) ^ (A + 2) * (3 : ℤ) ^ e₁ < (3 : ℤ) ^ (A + 1) * (3 : ℤ) ^ e₁ :=
            mul_lt_mul_of_pos_right h2 (by positivity)
          have h3 : (3 : ℤ) ^ (A + 1) * (3 : ℤ) ^ e₁ ≤ (3 : ℤ) ^ (e₂ - 1) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hpart2 : 2 * (syracuseCarry x₀ L : ℤ) < (3 : ℤ) ^ (e₂ - 1) := by
          have h0 : 2 * (syracuseCarry x₀ L : ℤ) * (M : ℤ) ≤ (2 : ℤ) ^ (2 * A) * (2 * (3 : ℤ) ^ e₂) :=
            le_trans hCbd (mul_le_mul_of_nonneg_left hx_ub (by positivity))
          have h1 : (2 : ℤ) ^ (2 * A) * (2 * (3 : ℤ) ^ e₂) <
              (3 : ℤ) ^ (e₂ - 1) * (3 : ℤ) ^ (3 * A + 6) := by
            have h2p : (2 : ℤ) ^ (2 * A) * 2 = (2 : ℤ) ^ (2 * A + 1) := by rw [pow_succ]
            have hl : (2 : ℤ) ^ (2 * A) * (2 * (3 : ℤ) ^ e₂) =
                (2 : ℤ) ^ (2 * A + 1) * (3 : ℤ) ^ e₂ := by rw [← mul_assoc, h2p]
            rw [hl, ← pow_add]
            have h23 : (2 : ℤ) ^ (2 * A + 1) < (3 : ℤ) ^ (2 * A) := h2_lt_3 (2 * A) (by omega)
            have h23m : (2 : ℤ) ^ (2 * A + 1) * (3 : ℤ) ^ e₂ < (3 : ℤ) ^ (2 * A) * (3 : ℤ) ^ e₂ :=
              mul_lt_mul_of_pos_right h23 (by positivity)
            have hle : (3 : ℤ) ^ (2 * A) * (3 : ℤ) ^ e₂ ≤ (3 : ℤ) ^ (e₂ - 1 + (3 * A + 6)) := by
              rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have h2 : (3 : ℤ) ^ (e₂ - 1) * (3 : ℤ) ^ (3 * A + 6) ≤ (3 : ℤ) ^ (e₂ - 1) * (M : ℤ) :=
            mul_le_mul_of_nonneg_left hMZ (by positivity)
          exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hMpos)
        have hYtri : |Y| ≤ (2 : ℤ) ^ A * |R₀| + (syracuseCarry x₀ L : ℤ) := by
          have := abs_sub ((2 : ℤ) ^ A * R₀) (syracuseCarry x₀ L : ℤ)
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ A),
            abs_of_nonneg (by positivity : (0 : ℤ) ≤ (syracuseCarry x₀ L : ℤ))] at this
          exact this
        have h3e : (3 : ℤ) ^ (e₂ - 1) + (3 : ℤ) ^ (e₂ - 1) < (3 : ℤ) ^ e₂ := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e₂), pow_succ]
          have : (0 : ℤ) < (3 : ℤ) ^ (e₂ - 1) := by positivity
          linarith
        linarith
      have hsplit : (3 : ℤ) ^ L * (x₀ : ℤ) = (3 : ℤ) ^ e₂ * ((2 : ℤ) ^ A * 1) + Y := by
        rw [haff, hx_eq]; simp only [Y, R₀]; ring
      rw [← bal3Weight_three_pow_mul L, hsplit, bal3Weight_add_pow_three e₂ _ Y hYbd]
      have hw4 := bal3Weight_two_pow_mul_ge_four A hA 1 (by norm_num) (by decide)
      have hwY := bal3Weight_pos_of_ne_zero hYne
      omega
    · -- Top gap < A + 2 ⇒ bottom gap e₁ ≥ 2*A + 4: split at e₁ with V₀ = 3^(e₂ - e₁) + s₁
      have he₁_ge : 2 * A + 4 ≤ e₁ := by omega
      set V₀ : ℤ := (3 : ℤ) ^ (e₂ - e₁) + s₁
      have hVpos : 0 < V₀ := by
        have : (3 : ℤ) ≤ (3 : ℤ) ^ (e₂ - e₁) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hd2
          simpa using this
        rcases hs₁ with rfl | rfl <;> omega
      have hVw : bal3Weight V₀ ≤ 2 := by
        have h2s : 2 * |s₁| < (3 : ℤ) ^ (e₂ - e₁) := by
          have : (3 : ℤ) ≤ (3 : ℤ) ^ (e₂ - e₁) := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hd2
            simpa using this
          rcases hs₁ with rfl | rfl <;> simp <;> omega
        have heq : V₀ = (3 : ℤ) ^ (e₂ - e₁) * 1 + s₁ := by simp [V₀]
        rw [heq, bal3Weight_add_pow_three (e₂ - e₁) 1 s₁ h2s]
        rcases hs₁ with rfl | rfl <;> decide
      set Y : ℤ := (2 : ℤ) ^ A * s₀ - (syracuseCarry x₀ L : ℤ)
      have hYne : Y ≠ 0 := by
        have h2ev : ((2 : ℤ) ^ A * s₀) % 2 = 0 :=
          Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega)) s₀)
        intro hY0; omega
      have hYbd : 2 * |Y| < (3 : ℤ) ^ e₁ := by
        have hpart1 : 2 * (2 : ℤ) ^ A < (3 : ℤ) ^ (e₁ - 1) := by
          have h1 : 2 * (2 : ℤ) ^ A = (2 : ℤ) ^ (A + 1) := by rw [pow_succ']
          rw [h1]
          have h2 : (2 : ℤ) ^ (A + 1) < (3 : ℤ) ^ A := h2_lt_3 A (by omega)
          have h3 : (3 : ℤ) ^ A ≤ (3 : ℤ) ^ (e₁ - 1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hpart2 : 2 * (syracuseCarry x₀ L : ℤ) < (3 : ℤ) ^ (e₁ - 1) := by
          have h0 : 2 * (syracuseCarry x₀ L : ℤ) * (M : ℤ) ≤ (2 : ℤ) ^ (2 * A) * (2 * (3 : ℤ) ^ e₂) :=
            le_trans hCbd (mul_le_mul_of_nonneg_left hx_ub (by positivity))
          have h1 : (2 : ℤ) ^ (2 * A) * (2 * (3 : ℤ) ^ e₂) <
              (3 : ℤ) ^ (e₁ - 1) * (3 : ℤ) ^ (3 * A + 6) := by
            have h2p : (2 : ℤ) ^ (2 * A) * 2 = (2 : ℤ) ^ (2 * A + 1) := by rw [pow_succ]
            have hl : (2 : ℤ) ^ (2 * A) * (2 * (3 : ℤ) ^ e₂) =
                (2 : ℤ) ^ (2 * A + 1) * (3 : ℤ) ^ e₂ := by rw [← mul_assoc, h2p]
            rw [hl, ← pow_add]
            have h23 : (2 : ℤ) ^ (2 * A + 1) < (3 : ℤ) ^ (2 * A) := h2_lt_3 (2 * A) (by omega)
            have h23m : (2 : ℤ) ^ (2 * A + 1) * (3 : ℤ) ^ e₂ < (3 : ℤ) ^ (2 * A) * (3 : ℤ) ^ e₂ :=
              mul_lt_mul_of_pos_right h23 (by positivity)
            have hle : (3 : ℤ) ^ (2 * A) * (3 : ℤ) ^ e₂ ≤ (3 : ℤ) ^ (e₁ - 1 + (3 * A + 6)) := by
              rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have h2 : (3 : ℤ) ^ (e₁ - 1) * (3 : ℤ) ^ (3 * A + 6) ≤ (3 : ℤ) ^ (e₁ - 1) * (M : ℤ) :=
            mul_le_mul_of_nonneg_left hMZ (by positivity)
          exact lt_of_mul_lt_mul_right (by linarith) (le_of_lt hMpos)
        have hYtri : |Y| ≤ (2 : ℤ) ^ A + (syracuseCarry x₀ L : ℤ) := by
          have htri : |Y| ≤ |(2 : ℤ) ^ A * s₀| + |(syracuseCarry x₀ L : ℤ)| := abs_sub _ _
          have h1 : |(2 : ℤ) ^ A * s₀| = (2 : ℤ) ^ A := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ A)]
            rcases hs₀ with rfl | rfl <;> simp
          have h2 : |(syracuseCarry x₀ L : ℤ)| = (syracuseCarry x₀ L : ℤ) := abs_of_nonneg (by positivity)
          linarith
        have h3e : (3 : ℤ) ^ (e₁ - 1) + (3 : ℤ) ^ (e₁ - 1) < (3 : ℤ) ^ e₁ := by
          conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e₁), pow_succ]
          have : (0 : ℤ) < (3 : ℤ) ^ (e₁ - 1) := by positivity
          linarith
        linarith
      have hsplit : (3 : ℤ) ^ L * (x₀ : ℤ) = (3 : ℤ) ^ e₁ * ((2 : ℤ) ^ A * V₀) + Y := by
        rw [haff, hx_eq]
        have he2 : (3 : ℤ) ^ e₂ = (3 : ℤ) ^ e₁ * (3 : ℤ) ^ (e₂ - e₁) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : e₁ ≤ e₂)]
        rw [he2]; simp only [V₀, Y]; ring
      rw [← bal3Weight_three_pow_mul L, hsplit, bal3Weight_add_pow_three e₁ _ Y hYbd]
      have hw4 := bal3Weight_two_pow_mul_ge_four A hA V₀ hVpos hVw
      have hwY := bal3Weight_pos_of_ne_zero hYne
      omega

/-! ## Section 6: Unconditional global cycle & divergent-orbit exclusions (all `n > 0`) -/

private theorem small_naf2_check :
    ∀ e ∈ Finset.Icc 2 7, ∀ s0 : Bool,
      let x : ℕ := if s0 then 2 ^ e + 1 else 2 ^ e - 1
      x ≤ 71 ∨ syracuseStep x < x ∨ syracuseStep (syracuseStep x) < x ∨
        syracuseStep (syracuseStep (syracuseStep x)) < x ∨
        4 ≤ nafWeightAux (syracuseStep (syracuseStep (syracuseStep x))) := by
  decide

private theorem small_naf3_check :
    ∀ e1 ∈ Finset.Icc 2 7, ∀ d ∈ Finset.Icc 2 6, ∀ s1 : Bool, ∀ s0 : Bool,
      let base : ℕ := if s1 then 2 ^ (e1 + d) + 2 ^ e1 else 2 ^ (e1 + d) - 2 ^ e1
      let x : ℕ := if s0 then base + 1 else base - 1
      x ≤ 71 ∨ syracuseStep x < x ∨ syracuseStep (syracuseStep x) < x ∨
        syracuseStep (syracuseStep (syracuseStep x)) < x ∨
        4 ≤ nafWeightAux (syracuseStep (syracuseStep (syracuseStep x))) := by
  decide

/-- **Sharp global 3-step binary NAF obstruction:** For EVERY odd integer `x₀ > 71`,
if the first three Syracuse iterates stay `≥ x₀` and `nafWeight x₀ ≤ 3`, then
`4 ≤ nafWeight (syracuseStep^[3] x₀)`. (The threshold `71` is exact: `x₀ = 71` has
`x₁ = 107, x₂ = 161, x₃ = 121` with `nafWeight 71 = nafWeight 121 = 3`.) -/
theorem nafWeight_step3_ge_four {x₀ : ℕ} (hxodd : Odd x₀) (hxgt : 71 < x₀)
    (h1 : x₀ ≤ syracuseStep x₀) (h2 : x₀ ≤ syracuseStep^[2] x₀) (h3 : x₀ ≤ syracuseStep^[3] x₀)
    (hw : nafWeight (x₀ : ℤ) ≤ 3) :
    4 ≤ nafWeight ((syracuseStep^[3] x₀ : ℕ) : ℤ) := by
  have haff : (2 : ℤ) ^ syracuseHalvings x₀ 3 * (syracuseStep^[3] x₀ : ℤ) =
      27 * (x₀ : ℤ) + (syracuseCarry x₀ 3 : ℤ) := by
    have h := syracuse_affine x₀ 3
    norm_num at h
    exact_mod_cast h
  have hA1 : syracuseVal x₀ = 1 := by
    have ⟨hs, _⟩ := syracuse_spec x₀
    have hge1 := syracuseVal_pos hxodd
    by_contra hne
    have h4 : 4 ≤ 2 ^ syracuseVal x₀ := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ syracuseVal x₀)
      norm_num at this; exact this
    nlinarith
  have hA2 : syracuseHalvings x₀ 2 ≤ 3 := by
    have haff2 := syracuse_affine x₀ 2
    have hC2 : syracuseCarry x₀ 2 = 5 := by
      simp [syracuseCarry, syracuseHalvings, hA1]
    rw [hC2] at haff2
    have : 2 ^ syracuseHalvings x₀ 2 * x₀ ≤ 9 * x₀ + 5 :=
      le_trans (Nat.mul_le_mul_left _ h2) (le_of_eq haff2)
    by_contra hgt
    have h16 : 16 ≤ 2 ^ syracuseHalvings x₀ 2 := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 4 ≤ syracuseHalvings x₀ 2)
      norm_num at this; exact this
    nlinarith
  have hC3_le : syracuseCarry x₀ 3 ≤ 23 := by
    have hC2 : syracuseCarry x₀ 2 = 5 := by simp [syracuseCarry, syracuseHalvings, hA1]
    have h2A2 : 2 ^ syracuseHalvings x₀ 2 ≤ 8 := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hA2
      norm_num at this; exact this
    have hC3_eq : syracuseCarry x₀ 3 = 3 * syracuseCarry x₀ 2 + 2 ^ syracuseHalvings x₀ 2 := rfl
    omega
  have hC_ndvd3 : ¬ ((3 : ℤ) ∣ (syracuseCarry x₀ 3 : ℤ)) := by
    intro h; exact syracuseCarry_not_dvd_three x₀ 3 (by omega) (Int.natCast_dvd_natCast.mp h)
  have hoddZ : (x₀ : ℤ) % 2 = 1 := by obtain ⟨r, rfl⟩ := hxodd; omega
  rcases nafWeight_le_three_pos_odd (by omega : (0 : ℤ) < x₀) hoddZ hw with hw2 |
      ⟨e₁, e₂, s₁, s₀, he₁, hd2, hs₁, hs₀, hx_eq⟩
  · rcases nafWeight_le_two_odd (by omega) hw2 with hx1 | ⟨e, s₁, s₀, he, hs₁, hs₀, hx_eq⟩
    · omega
    · have hs₁_pos : s₁ = 1 := by
        rcases hs₁ with rfl | rfl
        · rfl
        · have : (4 : ℤ) ≤ (2 : ℤ) ^ e := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) he
            norm_num at this; exact this
          rcases hs₀ with rfl | rfl <;> omega
      subst hs₁_pos; simp only [one_mul] at hx_eq
      by_cases he8 : 8 ≤ e
      · set Y : ℤ := 27 * s₀ + (syracuseCarry x₀ 3 : ℤ)
        have hYne : Y ≠ 0 := by intro h0; apply hC_ndvd3; exact ⟨-(9 * s₀), by linarith⟩
        have hYbd : 3 * |Y| < (2 : ℤ) ^ e := by
          have h256 : (256 : ℤ) ≤ (2 : ℤ) ^ e := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) he8
            norm_num at this; exact this
          have hYabs : |Y| ≤ 50 := abs_le.mpr (by rcases hs₀ with rfl | rfl <;> constructor <;> omega)
          linarith
        have hsplit : (2 : ℤ) ^ syracuseHalvings x₀ 3 * (syracuseStep^[3] x₀ : ℤ) =
            (2 : ℤ) ^ e * ((3 : ℤ) ^ 3 * 1) + Y := by
          rw [haff, hx_eq]; simp only [Y]; ring
        rw [← nafWeight_two_pow_mul (syracuseHalvings x₀ 3), hsplit, nafWeight_add_pow_two e _ Y hYbd]
        have hw3 := nafWeight_three_pow_mul_ge_three 3 le_rfl 1 (by norm_num) (by decide)
        have hwY := nafWeight_pos_of_ne_zero hYne
        omega
      · have he_mem : e ∈ Finset.Icc 2 7 := Finset.mem_Icc.mpr ⟨he, by omega⟩
        have h2e : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num)
        have hx_nat : x₀ = (if decide (s₀ = 1) then 2 ^ e + 1 else 2 ^ e - 1) := by
          rcases hs₀ with rfl | rfl
          · simp only [decide_true, ↓reduceIte]; zify; linarith
          · simp only [show ¬ ((-1 : ℤ) = 1) by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte]
            zify [h2e]; linarith
        have hc := small_naf2_check e he_mem (decide (s₀ = 1))
        dsimp only at hc
        rw [← hx_nat] at hc
        have h2' : x₀ ≤ syracuseStep (syracuseStep x₀) := h2
        have h3' : x₀ ≤ syracuseStep (syracuseStep (syracuseStep x₀)) := h3
        change 4 ≤ nafWeightAux (syracuseStep (syracuseStep (syracuseStep x₀)))
        omega
  · by_cases he1_8 : 8 ≤ e₁
    · set U₀ : ℤ := (2 : ℤ) ^ (e₂ - e₁) + s₁
      have hUpos : 0 < U₀ := by
        have : (4 : ℤ) ≤ (2 : ℤ) ^ (e₂ - e₁) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd2
          norm_num at this; exact this
        rcases hs₁ with rfl | rfl <;> omega
      have hUw : nafWeight U₀ ≤ 2 := by
        have h3s : 3 * |s₁| < (2 : ℤ) ^ (e₂ - e₁) := by
          have : (4 : ℤ) ≤ (2 : ℤ) ^ (e₂ - e₁) := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hd2
            norm_num at this; exact this
          rcases hs₁ with rfl | rfl <;> simp <;> omega
        have heq : U₀ = (2 : ℤ) ^ (e₂ - e₁) * 1 + s₁ := by simp [U₀]
        rw [heq, nafWeight_add_pow_two (e₂ - e₁) 1 s₁ h3s]
        rcases hs₁ with rfl | rfl <;> decide
      set Y : ℤ := 27 * s₀ + (syracuseCarry x₀ 3 : ℤ)
      have hYne : Y ≠ 0 := by intro h0; apply hC_ndvd3; exact ⟨-(9 * s₀), by linarith⟩
      have hYbd : 3 * |Y| < (2 : ℤ) ^ e₁ := by
        have h256 : (256 : ℤ) ≤ (2 : ℤ) ^ e₁ := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) he1_8
          norm_num at this; exact this
        have hYabs : |Y| ≤ 50 := abs_le.mpr (by rcases hs₀ with rfl | rfl <;> constructor <;> omega)
        linarith
      have hsplit : (2 : ℤ) ^ syracuseHalvings x₀ 3 * (syracuseStep^[3] x₀ : ℤ) =
          (2 : ℤ) ^ e₁ * ((3 : ℤ) ^ 3 * U₀) + Y := by
        rw [haff, hx_eq]
        have he2 : (2 : ℤ) ^ e₂ = (2 : ℤ) ^ e₁ * (2 : ℤ) ^ (e₂ - e₁) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : e₁ ≤ e₂)]
        rw [he2]; simp only [U₀, Y]; ring
      rw [← nafWeight_two_pow_mul (syracuseHalvings x₀ 3), hsplit, nafWeight_add_pow_two e₁ _ Y hYbd]
      have hw3 := nafWeight_three_pow_mul_ge_three 3 le_rfl U₀ hUpos hUw
      have hwY := nafWeight_pos_of_ne_zero hYne
      omega
    · by_cases hd7 : 7 ≤ e₂ - e₁
      · set R₀ : ℤ := s₁ * (2 : ℤ) ^ e₁ + s₀
        set Y : ℤ := 27 * R₀ + (syracuseCarry x₀ 3 : ℤ)
        have hYne : Y ≠ 0 := by intro h0; apply hC_ndvd3; exact ⟨-(9 * R₀), by linarith⟩
        have hYbd : 3 * |Y| < (2 : ℤ) ^ e₂ := by
          have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ e₁ := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) he₁
            norm_num at this; exact this
          have h128 : 128 * (2 : ℤ) ^ e₁ ≤ (2 : ℤ) ^ e₂ := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : e₁ + 7 ≤ e₂)
            rw [pow_add] at this; norm_num at this; linarith
          have hYabs : |Y| ≤ 27 * ((2 : ℤ) ^ e₁ + 1) + 23 :=
            abs_le.mpr (by rcases hs₁ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> constructor <;> omega)
          linarith
        have hsplit : (2 : ℤ) ^ syracuseHalvings x₀ 3 * (syracuseStep^[3] x₀ : ℤ) =
            (2 : ℤ) ^ e₂ * ((3 : ℤ) ^ 3 * 1) + Y := by
          rw [haff, hx_eq]; simp only [Y, R₀]; ring
        rw [← nafWeight_two_pow_mul (syracuseHalvings x₀ 3), hsplit, nafWeight_add_pow_two e₂ _ Y hYbd]
        have hw3 := nafWeight_three_pow_mul_ge_three 3 le_rfl 1 (by norm_num) (by decide)
        have hwY := nafWeight_pos_of_ne_zero hYne
        omega
      · -- Finite case: 2 ≤ e₁ ≤ 7 and 2 ≤ d = e₂ - e₁ ≤ 6 (120 candidates)
        set d := e₂ - e₁
        have he2_eq : e₂ = e₁ + d := by omega
        have he1_mem : e₁ ∈ Finset.Icc 2 7 := Finset.mem_Icc.mpr ⟨he₁, by omega⟩
        have hd_mem : d ∈ Finset.Icc 2 6 := Finset.mem_Icc.mpr ⟨hd2, by omega⟩
        have h2le : 2 ^ e₁ ≤ 2 ^ (e₁ + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hbase_pos : 1 ≤ (if decide (s₁ = 1) then 2 ^ (e₁ + d) + 2 ^ e₁ else 2 ^ (e₁ + d) - 2 ^ e₁) := by
          have h4 : 4 * 2 ^ e₁ ≤ 2 ^ (e₁ + d) := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : e₁ + 2 ≤ e₁ + d)
            rw [pow_add] at this; norm_num at this; linarith
          have h1p : 1 ≤ 2 ^ e₁ := Nat.one_le_pow e₁ 2 (by norm_num)
          split_ifs <;> omega
        have hx_nat : x₀ =
            (if decide (s₀ = 1)
              then (if decide (s₁ = 1) then 2 ^ (e₁ + d) + 2 ^ e₁ else 2 ^ (e₁ + d) - 2 ^ e₁) + 1
              else (if decide (s₁ = 1) then 2 ^ (e₁ + d) + 2 ^ e₁ else 2 ^ (e₁ + d) - 2 ^ e₁) - 1) := by
          rw [he2_eq] at hx_eq
          rcases hs₁ with rfl | rfl <;> rcases hs₀ with rfl | rfl
          · simp only [decide_true, ↓reduceIte]; zify; linarith
          · simp only [decide_true, show ¬ ((-1 : ℤ) = 1) by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h1p : 1 ≤ 2 ^ (e₁ + d) + 2 ^ e₁ := by
              have := Nat.one_le_pow e₁ 2 (by norm_num); omega
            zify [h1p]; linarith
          · simp only [decide_true, show ¬ ((-1 : ℤ) = 1) by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte]
            zify [h2le]; linarith
          · simp only [show ¬ ((-1 : ℤ) = 1) by norm_num, decide_false, Bool.false_eq_true, ↓reduceIte]
            have h1p : 1 ≤ 2 ^ (e₁ + d) - 2 ^ e₁ := by
              have h4 : 4 * 2 ^ e₁ ≤ 2 ^ (e₁ + d) := by
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : e₁ + 2 ≤ e₁ + d)
                rw [pow_add] at this; norm_num at this; linarith
              have := Nat.one_le_pow e₁ 2 (by norm_num); omega
            zify [h1p, h2le]; linarith
        have hc := small_naf3_check e₁ he1_mem d hd_mem (decide (s₁ = 1)) (decide (s₀ = 1))
        dsimp only at hc
        rw [← hx_nat] at hc
        have h2' : x₀ ≤ syracuseStep (syracuseStep x₀) := h2
        have h3' : x₀ ≤ syracuseStep (syracuseStep (syracuseStep x₀)) := h3
        change 4 ≤ nafWeightAux (syracuseStep (syracuseStep (syracuseStep x₀)))
        omega

private theorem small_bal3_check :
    ∀ e1 ∈ Finset.Icc 1 5, ∀ d ∈ Finset.Icc 1 4, ∀ s1 : Bool, ∀ s0 : Bool,
      ∀ A ∈ Finset.Icc 4 6, ∀ C4 ∈ ({65, 73, 85} : Finset ℕ),
        let x4 : ℤ :=
          (3 : ℤ) ^ (e1 + d) + (if s1 then 1 else -1) * (3 : ℤ) ^ e1 + (if s0 then 1 else -1)
        let num : ℤ := (2 : ℤ) ^ A * x4 - (C4 : ℤ)
        num % 81 ≠ 0 ∨ num / 81 ≤ 159 ∨ (num / 81) % 2 ≠ 1 ∨ 5 ≤ bal3Weight (num / 81) := by
  decide

/-- **Sharp global 4-step balanced-ternary obstruction:** For EVERY odd integer `x₀ > 159`,
if the first four Syracuse iterates stay `≥ x₀` and `bal3Weight (syracuseStep^[4] x₀) ≤ 3`,
then `5 ≤ bal3Weight x₀`. (The threshold `159` is exact: `x₀ = 159` has `x₄ = 809` with
`bal3Weight 159 = bal3Weight 809 = 3`.) -/
theorem bal3Weight_step4_ge_five {x₀ : ℕ} (hxodd : Odd x₀) (hxgt : 159 < x₀)
    (h1 : x₀ ≤ syracuseStep x₀) (h2 : x₀ ≤ syracuseStep^[2] x₀)
    (h3 : x₀ ≤ syracuseStep^[3] x₀) (h4 : x₀ ≤ syracuseStep^[4] x₀)
    (hw : bal3Weight ((syracuseStep^[4] x₀ : ℕ) : ℤ) ≤ 3) :
    5 ≤ bal3Weight (x₀ : ℤ) := by
  have hodd0 : (x₀ : ℤ) % 2 = 1 := by obtain ⟨r, rfl⟩ := hxodd; omega
  have hA1 : syracuseVal x₀ = 1 := by
    have ⟨hs, _⟩ := syracuse_spec x₀
    have hge1 := syracuseVal_pos hxodd
    by_contra hne
    have h4p : 4 ≤ 2 ^ syracuseVal x₀ := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ syracuseVal x₀)
      norm_num at this; exact this
    nlinarith
  have hA2_ge : 2 ≤ syracuseHalvings x₀ 2 := syracuseHalvings_ge_len x₀ hxodd 2
  have hA2_le : syracuseHalvings x₀ 2 ≤ 3 := by
    have haff2 := syracuse_affine x₀ 2
    have hC2 : syracuseCarry x₀ 2 = 5 := by simp [syracuseCarry, syracuseHalvings, hA1]
    rw [hC2] at haff2
    have : 2 ^ syracuseHalvings x₀ 2 * x₀ ≤ 9 * x₀ + 5 :=
      le_trans (Nat.mul_le_mul_left _ h2) (le_of_eq haff2)
    by_contra hgt
    have h16 : 16 ≤ 2 ^ syracuseHalvings x₀ 2 := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 4 ≤ syracuseHalvings x₀ 2)
      norm_num at this; exact this
    nlinarith
  have hC3_le : syracuseCarry x₀ 3 ≤ 23 := by
    have hC2 : syracuseCarry x₀ 2 = 5 := by simp [syracuseCarry, syracuseHalvings, hA1]
    have h2A2 : 2 ^ syracuseHalvings x₀ 2 ≤ 8 := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hA2_le
      norm_num at this; exact this
    have hC3_eq : syracuseCarry x₀ 3 = 3 * syracuseCarry x₀ 2 + 2 ^ syracuseHalvings x₀ 2 := rfl
    omega
  have hA3_ge : syracuseHalvings x₀ 2 + 1 ≤ syracuseHalvings x₀ 3 := by
    have hstep : 1 ≤ syracuseVal (syracuseStep^[2] x₀) :=
      syracuseVal_pos (syracuseStep_iterate_odd x₀ hxodd 2)
    simp only [syracuseHalvings]; omega
  have hA3_le : syracuseHalvings x₀ 3 ≤ 4 := by
    have haff3 := syracuse_affine x₀ 3
    have : 2 ^ syracuseHalvings x₀ 3 * x₀ ≤ 27 * x₀ + 23 := by
      have := le_trans (Nat.mul_le_mul_left _ h3) (le_of_eq haff3)
      norm_num at this; omega
    by_contra hgt
    have h32 : 32 ≤ 2 ^ syracuseHalvings x₀ 3 := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 5 ≤ syracuseHalvings x₀ 3)
      norm_num at this; exact this
    nlinarith
  have hC4_mem : syracuseCarry x₀ 4 ∈ ({65, 73, 85} : Finset ℕ) := by
    have hC2 : syracuseCarry x₀ 2 = 5 := by simp [syracuseCarry, syracuseHalvings, hA1]
    have hC3_eq : syracuseCarry x₀ 3 = 3 * syracuseCarry x₀ 2 + 2 ^ syracuseHalvings x₀ 2 := rfl
    have hC4_eq : syracuseCarry x₀ 4 = 3 * syracuseCarry x₀ 3 + 2 ^ syracuseHalvings x₀ 3 := rfl
    have hcases : syracuseHalvings x₀ 2 = 2 ∨ syracuseHalvings x₀ 2 = 3 := by omega
    rcases hcases with h2eq | h2eq
    · have h3cases : syracuseHalvings x₀ 3 = 3 ∨ syracuseHalvings x₀ 3 = 4 := by omega
      rcases h3cases with h3eq | h3eq
      · have : syracuseCarry x₀ 4 = 65 := by rw [hC4_eq, hC3_eq, hC2, h2eq, h3eq]; norm_num
        rw [this]; decide
      · have : syracuseCarry x₀ 4 = 73 := by rw [hC4_eq, hC3_eq, hC2, h2eq, h3eq]; norm_num
        rw [this]; decide
    · have h3eq : syracuseHalvings x₀ 3 = 4 := by omega
      have : syracuseCarry x₀ 4 = 85 := by rw [hC4_eq, hC3_eq, hC2, h2eq, h3eq]; norm_num
      rw [this]; decide
  have hC4_le : syracuseCarry x₀ 4 ≤ 85 := by
    have h2A3 : 2 ^ syracuseHalvings x₀ 3 ≤ 16 := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hA3_le
      norm_num at this; exact this
    have hC4_eq : syracuseCarry x₀ 4 = 3 * syracuseCarry x₀ 3 + 2 ^ syracuseHalvings x₀ 3 := rfl
    omega
  set A := syracuseHalvings x₀ 4
  set x4 := syracuseStep^[4] x₀
  have hA_ge4 : 4 ≤ A := syracuseHalvings_ge_len x₀ hxodd 4
  have hA_le6 : A ≤ 6 := by
    have haff4 : 2 ^ A * x4 = 3 ^ 4 * x₀ + syracuseCarry x₀ 4 := syracuse_affine x₀ 4
    have : 2 ^ A * x₀ ≤ 81 * x₀ + 85 := by
      have := le_trans (Nat.mul_le_mul_left _ h4) (le_of_eq haff4)
      norm_num at this; omega
    by_contra hgt
    have h128 : 128 ≤ 2 ^ A := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 7 ≤ A)
      norm_num at this; exact this
    nlinarith
  have h2A_le64 : (2 : ℤ) ^ A ≤ 64 := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hA_le6
    norm_num at this; exact this
  have haff : (3 : ℤ) ^ 4 * (x₀ : ℤ) = (2 : ℤ) ^ A * (x4 : ℤ) - (syracuseCarry x₀ 4 : ℤ) := by
    have h := syracuse_affine x₀ 4
    have hz : (2 : ℤ) ^ A * (x4 : ℤ) = (3 : ℤ) ^ 4 * (x₀ : ℤ) + (syracuseCarry x₀ 4 : ℤ) := by
      exact_mod_cast h
    linarith
  have hx4_odd : (x4 : ℤ) % 2 = 1 := by
    obtain ⟨r, hr⟩ := syracuseStep_iterate_odd x₀ hxodd 4
    change (syracuseStep^[4] x₀ : ℤ) % 2 = 1; omega
  have hx4_c3 : (x4 : ℤ) % 3 ≠ 0 := by
    intro h
    have h3 : 3 ∣ x4 := Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h)
    exact syracuseStep_not_dvd_three (syracuseStep^[3] x₀) (by simpa [x4, Function.iterate_succ_apply'] using h3)
  have hCodd : (syracuseCarry x₀ 4 : ℤ) % 2 = 1 := by
    exact_mod_cast syracuseCarry_odd x₀ 4 (by omega) hxodd
  rcases bal3Weight_le_three_pos_odd_coprime3 (by omega : (0 : ℤ) < x4) hx4_odd hx4_c3 hw with hx1 |
      ⟨e₁, e₂, s₁, s₀, he₁, hd2, hs₁, hs₀, hx_eq⟩
  · omega
  · by_cases he1_6 : 6 ≤ e₁
    · set V₀ : ℤ := (3 : ℤ) ^ (e₂ - e₁) + s₁
      have hVpos : 0 < V₀ := by
        have : (3 : ℤ) ≤ (3 : ℤ) ^ (e₂ - e₁) := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hd2
          simpa using this
        rcases hs₁ with rfl | rfl <;> omega
      have hVw : bal3Weight V₀ ≤ 2 := by
        have h2s : 2 * |s₁| < (3 : ℤ) ^ (e₂ - e₁) := by
          have : (3 : ℤ) ≤ (3 : ℤ) ^ (e₂ - e₁) := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hd2
            simpa using this
          rcases hs₁ with rfl | rfl <;> simp <;> omega
        have heq : V₀ = (3 : ℤ) ^ (e₂ - e₁) * 1 + s₁ := by simp [V₀]
        rw [heq, bal3Weight_add_pow_three (e₂ - e₁) 1 s₁ h2s]
        rcases hs₁ with rfl | rfl <;> decide
      set Y : ℤ := (2 : ℤ) ^ A * s₀ - (syracuseCarry x₀ 4 : ℤ)
      have hYne : Y ≠ 0 := by
        have h2ev : ((2 : ℤ) ^ A * s₀) % 2 = 0 :=
          Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : A ≠ 0)) s₀)
        intro h0; omega
      have hYbd : 2 * |Y| < (3 : ℤ) ^ e₁ := by
        have h729 : (729 : ℤ) ≤ (3 : ℤ) ^ e₁ := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) he1_6
          norm_num at this; exact this
        have h2Apos : (0 : ℤ) < (2 : ℤ) ^ A := by positivity
        have hYabs : |Y| ≤ 64 + 85 := abs_le.mpr (by rcases hs₀ with rfl | rfl <;> constructor <;> omega)
        linarith
      have hsplit : (3 : ℤ) ^ 4 * (x₀ : ℤ) = (3 : ℤ) ^ e₁ * ((2 : ℤ) ^ A * V₀) + Y := by
        rw [haff, hx_eq]
        have he2 : (3 : ℤ) ^ e₂ = (3 : ℤ) ^ e₁ * (3 : ℤ) ^ (e₂ - e₁) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega : e₁ ≤ e₂)]
        rw [he2]; simp only [V₀, Y]; ring
      rw [← bal3Weight_three_pow_mul 4, hsplit, bal3Weight_add_pow_three e₁ _ Y hYbd]
      have hw4 := bal3Weight_two_pow_mul_ge_four A hA_ge4 V₀ hVpos hVw
      have hwY := bal3Weight_pos_of_ne_zero hYne
      omega
    · by_cases hd5 : 5 ≤ e₂ - e₁
      · set R₀ : ℤ := s₁ * (3 : ℤ) ^ e₁ + s₀
        set Y : ℤ := (2 : ℤ) ^ A * R₀ - (syracuseCarry x₀ 4 : ℤ)
        have hYne : Y ≠ 0 := by
          have h2ev : ((2 : ℤ) ^ A * R₀) % 2 = 0 :=
            Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : A ≠ 0)) R₀)
          intro h0; omega
        have hYbd : 2 * |Y| < (3 : ℤ) ^ e₂ := by
          have h3e1 : (3 : ℤ) ≤ (3 : ℤ) ^ e₁ := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) he₁
            simpa using this
          have h243 : 243 * (3 : ℤ) ^ e₁ ≤ (3 : ℤ) ^ e₂ := by
            have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega : e₁ + 5 ≤ e₂)
            rw [pow_add] at this; norm_num at this; linarith
          have h2Apos : (0 : ℤ) < (2 : ℤ) ^ A := by positivity
          have hRbd : |R₀| ≤ (3 : ℤ) ^ e₁ + 1 := by
            have htri : |R₀| ≤ |s₁ * (3 : ℤ) ^ e₁| + |s₀| := abs_add_le _ _
            have h2 : |s₁ * (3 : ℤ) ^ e₁| = (3 : ℤ) ^ e₁ := by
              rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (3 : ℤ) ^ e₁)]
              rcases hs₁ with rfl | rfl <;> simp
            have h3 : |s₀| = 1 := by rcases hs₀ with rfl | rfl <;> simp
            linarith
          have hYtri : |Y| ≤ 64 * ((3 : ℤ) ^ e₁ + 1) + 85 := by
            have htri : |Y| ≤ |(2 : ℤ) ^ A * R₀| + |(syracuseCarry x₀ 4 : ℤ)| := abs_sub _ _
            rw [abs_mul, abs_of_pos h2Apos,
              abs_of_nonneg (by positivity : (0 : ℤ) ≤ (syracuseCarry x₀ 4 : ℤ))] at htri
            have hmul : (2 : ℤ) ^ A * |R₀| ≤ 64 * ((3 : ℤ) ^ e₁ + 1) :=
              mul_le_mul h2A_le64 hRbd (abs_nonneg _) (by norm_num)
            omega
          linarith
        have hsplit : (3 : ℤ) ^ 4 * (x₀ : ℤ) = (3 : ℤ) ^ e₂ * ((2 : ℤ) ^ A * 1) + Y := by
          rw [haff, hx_eq]; simp only [Y, R₀]; ring
        rw [← bal3Weight_three_pow_mul 4, hsplit, bal3Weight_add_pow_three e₂ _ Y hYbd]
        have hw4 := bal3Weight_two_pow_mul_ge_four A hA_ge4 1 (by norm_num) (by decide)
        have hwY := bal3Weight_pos_of_ne_zero hYne
        omega
      · -- Finite case: 1 ≤ e₁ ≤ 5, 1 ≤ d = e₂ - e₁ ≤ 4, A ∈ {4,5,6}, C₄ ∈ {65,73,85}
        set d := e₂ - e₁
        have he2_eq : e₂ = e₁ + d := by omega
        have he1_mem : e₁ ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨he₁, by omega⟩
        have hd_mem : d ∈ Finset.Icc 1 4 := Finset.mem_Icc.mpr ⟨hd2, by omega⟩
        have hA_mem : A ∈ Finset.Icc 4 6 := Finset.mem_Icc.mpr ⟨hA_ge4, hA_le6⟩
        have hc := small_bal3_check e₁ he1_mem d hd_mem (decide (s₁ = 1)) (decide (s₀ = 1))
          A hA_mem (syracuseCarry x₀ 4) hC4_mem
        dsimp only at hc
        have hneg1 : ¬ ((-1 : ℤ) = 1) := by norm_num
        have hx4_match : (x4 : ℤ) = (3 : ℤ) ^ (e₁ + d) +
            (if decide (s₁ = 1) then 1 else -1) * (3 : ℤ) ^ e₁ + (if decide (s₀ = 1) then 1 else -1) := by
          rw [hx_eq, he2_eq]
          rcases hs₁ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;>
            simp only [decide_true, hneg1, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [← hx4_match] at hc
        have hnum : (2 : ℤ) ^ A * (x4 : ℤ) - (syracuseCarry x₀ 4 : ℤ) = 81 * (x₀ : ℤ) := by
          have h81 : (3 : ℤ) ^ 4 = 81 := by norm_num
          rw [h81] at haff; exact haff.symm
        rw [hnum] at hc
        have hmod81 : (81 * (x₀ : ℤ)) % 81 = 0 := by omega
        have hdiv81 : (81 * (x₀ : ℤ)) / 81 = (x₀ : ℤ) := by omega
        rw [hdiv81] at hc
        rcases hc with h1c | h2c | h3c | h4c
        · exact absurd hmod81 h1c
        · omega
        · exact absurd hodd0 h3c
        · exact h4c

/-- Small odd numbers `≤ 159` all reach `1` under `syracuseStep` (and hence `collatzStep`). -/
private def syrReachesOneAux : ℕ → ℕ → Bool
  | _, 1 => true
  | 0, _ => false
  | f + 1, n => syrReachesOneAux f (syracuseStep n)

private theorem syrReachesOneAux_sound :
    ∀ (fuel n : ℕ), syrReachesOneAux fuel n = true → ∃ k, syracuseStep^[k] n = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n h
    cases n with
    | zero => simp [syrReachesOneAux] at h
    | succ m =>
      cases m with
      | zero => exact ⟨0, rfl⟩
      | succ m' => simp [syrReachesOneAux] at h
  | succ f ih =>
    intro n h
    cases n with
    | zero =>
      obtain ⟨k, hk⟩ := ih (syracuseStep 0) h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
    | succ m =>
      cases m with
      | zero => exact ⟨0, rfl⟩
      | succ m' =>
        obtain ⟨k, hk⟩ := ih (syracuseStep (m' + 2)) h
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

private theorem checkSyrReachesOne_159 :
    ∀ j ∈ Finset.range 80, syrReachesOneAux 45 (2 * j + 1) = true := by
  decide

theorem reaches_one_of_odd_le_159 {x : ℕ} (hxodd : Odd x) (hle : x ≤ 159) :
    ∃ m, collatzStep^[m] x = 1 := by
  obtain ⟨j, rfl⟩ := hxodd
  have hj : j ∈ Finset.range 80 := Finset.mem_range.mpr (by omega)
  obtain ⟨k, hk⟩ := syrReachesOneAux_sound 45 (2 * j + 1) (checkSyrReachesOne_159 j hj)
  exact ⟨syracuseHalvings (2 * j + 1) k + k,
    by rw [collatzStep_iterate_syracuse_iter ⟨j, rfl⟩ k, hk]⟩

/-- Every positive periodic orbit of `collatzStep` has a minimum odd element `x₀` such that
every odd element of the orbit (and in particular every `syracuseStep^[j] x₀`) is `≥ x₀`. -/
private theorem exists_min_odd_on_cycle {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hper : collatzStep^[p] n = n) :
    ∃ (k₀ x₀ : ℕ), collatzStep^[k₀] n = x₀ ∧ Odd x₀ ∧ 0 < x₀ ∧
      collatzStep^[p] x₀ = x₀ ∧ ∀ m, Odd (collatzStep^[m] x₀) → x₀ ≤ collatzStep^[m] x₀ := by
  classical
  -- First find an odd element y on the orbit
  have hstrip : ∀ (z : ℕ), 0 < z → ∃ a y, collatzStep^[a] z = y ∧ Odd y := by
    intro z
    induction z using Nat.strong_induction_on with
    | ind z ih =>
      intro hz
      rcases Nat.even_or_odd z with ⟨r, rfl⟩ | ho
      · obtain ⟨a, y, hy, hodd⟩ := ih r (by omega) (by omega)
        refine ⟨a + 1, y, ?_, hodd⟩
        rw [Function.iterate_succ_apply]
        have hstep : collatzStep (r + r) = r := by
          have he : Even (r + r) := ⟨r, rfl⟩
          simp [collatzStep, he]; omega
        rw [hstep]; exact hy
      · exact ⟨0, z, rfl, ho⟩
  obtain ⟨a, y, hya, hyodd⟩ := hstrip n hn
  -- Define the nonempty set of odd values on the orbit of n
  let S : Set ℕ := {x | ∃ k, collatzStep^[k] n = x ∧ Odd x}
  have hS : S.Nonempty := ⟨y, a, hya, hyodd⟩
  let x₀ := Nat.find hS
  obtain ⟨k₀, hk₀, hx₀odd⟩ := Nat.find_spec hS
  change collatzStep^[k₀] n = x₀ at hk₀
  change Odd x₀ at hx₀odd
  have hx₀pos : 0 < x₀ := by rw [← hk₀]; exact iterate_collatzStep_pos hn k₀
  have hper₀ : collatzStep^[p] x₀ = x₀ := by
    rw [← hk₀, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  refine ⟨k₀, x₀, hk₀, hx₀odd, hx₀pos, hper₀, fun m hm => ?_⟩
  apply Nat.find_min' hS
  exact ⟨m + k₀, by rw [Function.iterate_add_apply, hk₀], hm⟩

/-- **Unconditional binary-NAF cycle exclusion:** No nontrivial `collatzStep` cycle has all
odd states of NAF weight `≤ 3`. -/
theorem no_nontrivial_cycle_nafWeight_le_three {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hper : collatzStep^[p] n = n)
    (hbound : ∀ m, Odd (collatzStep^[m] n) → nafWeight (collatzStep^[m] n : ℤ) ≤ 3) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨k₀, x₀, hk₀, hx₀odd, hx₀pos, hper₀, hmin⟩ := exists_min_odd_on_cycle hn hp hper
  have hx_le : x₀ ≤ 71 := by
    by_contra hgt
    have hmin_syr : ∀ L, x₀ ≤ syracuseStep^[L] x₀ := fun L => by
      rw [← collatzStep_iterate_syracuse_iter hx₀odd L]
      exact hmin _ (by rw [collatzStep_iterate_syracuse_iter hx₀odd L]; exact syracuseStep_iterate_odd x₀ hx₀odd L)
    have hw0 : nafWeight (x₀ : ℤ) ≤ 3 := by
      rw [← hk₀]; exact hbound k₀ (by rw [hk₀]; exact hx₀odd)
    have hw3 : 4 ≤ nafWeight ((syracuseStep^[3] x₀ : ℕ) : ℤ) :=
      nafWeight_step3_ge_four hx₀odd (by omega) (hmin_syr 1) (hmin_syr 2) (hmin_syr 3) hw0
    have hw3' : nafWeight ((syracuseStep^[3] x₀ : ℕ) : ℤ) ≤ 3 := by
      rw [← collatzStep_iterate_syracuse_iter hx₀odd 3, ← hk₀, ← Function.iterate_add_apply]
      exact hbound _ (by
        rw [Function.iterate_add_apply, hk₀, collatzStep_iterate_syracuse_iter hx₀odd 3]
        exact syracuseStep_iterate_odd x₀ hx₀odd 3)
    omega
  obtain ⟨m, hm⟩ := reaches_one_of_odd_le_159 hx₀odd (by omega)
  have hreach : collatzStep^[m + k₀] n = 1 := by rw [Function.iterate_add_apply, hk₀, hm]
  have hpt : Function.IsPeriodicPt collatzStep p n := hper
  have hpm : collatzStep^[p * (m + k₀)] n = n := (hpt.mul_const (m + k₀)).eq
  have hle : m + k₀ ≤ p * (m + k₀) := Nat.le_mul_of_pos_left (m + k₀) hp
  have hr : collatzStep^[p * (m + k₀)] n = collatzStep^[p * (m + k₀) - (m + k₀)] 1 := by
    rw [← hreach, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hpm] at hr
  rw [hr]
  exact iterate_one_mem _

/-- **Unconditional balanced-ternary cycle exclusion:** No nontrivial `collatzStep` cycle has
all odd states of balanced ternary weight `≤ 3`. -/
theorem no_nontrivial_cycle_bal3Weight_le_three {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hper : collatzStep^[p] n = n)
    (hbound : ∀ m, Odd (collatzStep^[m] n) → bal3Weight (collatzStep^[m] n : ℤ) ≤ 3) :
    n = 1 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨k₀, x₀, hk₀, hx₀odd, hx₀pos, hper₀, hmin⟩ := exists_min_odd_on_cycle hn hp hper
  have hx_le : x₀ ≤ 159 := by
    by_contra hgt
    have hmin_syr : ∀ L, x₀ ≤ syracuseStep^[L] x₀ := fun L => by
      rw [← collatzStep_iterate_syracuse_iter hx₀odd L]
      exact hmin _ (by rw [collatzStep_iterate_syracuse_iter hx₀odd L]; exact syracuseStep_iterate_odd x₀ hx₀odd L)
    have hw4 : bal3Weight ((syracuseStep^[4] x₀ : ℕ) : ℤ) ≤ 3 := by
      rw [← collatzStep_iterate_syracuse_iter hx₀odd 4, ← hk₀, ← Function.iterate_add_apply]
      exact hbound _ (by
        rw [Function.iterate_add_apply, hk₀, collatzStep_iterate_syracuse_iter hx₀odd 4]
        exact syracuseStep_iterate_odd x₀ hx₀odd 4)
    have hw0 : 5 ≤ bal3Weight (x₀ : ℤ) :=
      bal3Weight_step4_ge_five hx₀odd (by omega) (hmin_syr 1) (hmin_syr 2) (hmin_syr 3) (hmin_syr 4) hw4
    have hw0' : bal3Weight (x₀ : ℤ) ≤ 3 := by
      rw [← hk₀]; exact hbound k₀ (by rw [hk₀]; exact hx₀odd)
    omega
  obtain ⟨m, hm⟩ := reaches_one_of_odd_le_159 hx₀odd hx_le
  have hreach : collatzStep^[m + k₀] n = 1 := by rw [Function.iterate_add_apply, hk₀, hm]
  have hpt : Function.IsPeriodicPt collatzStep p n := hper
  have hpm : collatzStep^[p * (m + k₀)] n = n := (hpt.mul_const (m + k₀)).eq
  have hle : m + k₀ ≤ p * (m + k₀) := Nat.le_mul_of_pos_left (m + k₀) hp
  have hr : collatzStep^[p * (m + k₀)] n = collatzStep^[p * (m + k₀) - (m + k₀)] 1 := by
    rw [← hreach, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hpm] at hr
  rw [hr]
  exact iterate_one_mem _

/-- Every unbounded `collatzStep` orbit has arbitrarily late odd tail minima exceeding any bound. -/
private theorem exists_tail_min_odd_of_unbounded {n : ℕ} (hn : 0 < n)
    (hunb : ∀ B, ∃ m, B < collatzStep^[m] n) (N₀ C : ℕ) :
    ∃ (k₀ x₀ : ℕ), N₀ ≤ k₀ ∧ collatzStep^[k₀] n = x₀ ∧ Odd x₀ ∧ C < x₀ ∧
      ∀ m, Odd (collatzStep^[m] x₀) → x₀ ≤ collatzStep^[m] x₀ := by
  classical
  -- Every value ≤ C can be visited at most finitely many times (otherwise the orbit is periodic,
  -- hence bounded!)
  have hfin : ∀ v ≤ C, ∃ M, ∀ m ≥ M, collatzStep^[m] n ≠ v := by
    intro v _
    by_contra hall
    push Not at hall
    obtain ⟨m₁, _, hm₁⟩ := hall 0
    obtain ⟨m₂, hm₂_ge, hm₂⟩ := hall (m₁ + 1)
    have hper : collatzStep^[m₂ - m₁] (collatzStep^[m₁] n) = collatzStep^[m₁] n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : m₁ ≤ m₂), hm₂, hm₁]
    -- A periodic suffix implies the whole orbit is bounded
    let p := m₂ - m₁
    have hp : 0 < p := by omega
    let B := ∑ i ∈ Finset.range (m₁ + p), collatzStep^[i] n
    obtain ⟨m, hm⟩ := hunb B
    have hm_le : collatzStep^[m] n ≤ B := by
      by_cases hlt : m < m₁ + p
      · exact Finset.single_le_sum (f := fun i => collatzStep^[i] n) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hlt)
      · have hq : collatzStep^[m] n = collatzStep^[m₁ + (m - m₁) % p] n := by
          have hdiv : m - m₁ = p * ((m - m₁) / p) + (m - m₁) % p := (Nat.div_add_mod (m - m₁) p).symm
          have h1 : m = (m - m₁) % p + p * ((m - m₁) / p) + m₁ := by omega
          conv_lhs => rw [h1]
          rw [Function.iterate_add_apply, Function.iterate_add_apply]
          have hpt : Function.IsPeriodicPt collatzStep p (collatzStep^[m₁] n) := hper
          rw [(hpt.mul_const ((m - m₁) / p)).eq, ← Function.iterate_add_apply,
            Nat.add_comm ((m - m₁) % p) m₁]
        rw [hq]
        have hlt2 : m₁ + (m - m₁) % p < m₁ + p := by
          have := Nat.mod_lt (m - m₁) hp; omega
        exact Finset.single_le_sum (f := fun i => collatzStep^[i] n) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hlt2)
    omega
  -- Find a cutoff M₁ ≥ N₀ after which all orbit values are > C
  have hexM : ∃ M₁, N₀ ≤ M₁ ∧ ∀ m ≥ M₁, C < collatzStep^[m] n := by
    have hstep : ∀ K ≤ C, ∃ M, N₀ ≤ M ∧ ∀ m ≥ M, K < collatzStep^[m] n := by
      intro K
      induction K with
      | zero => intro _; exact ⟨N₀, le_rfl, fun m _ => iterate_collatzStep_pos hn m⟩
      | succ K ihK =>
        intro hKC
        obtain ⟨M, hMN, hMK⟩ := ihK (by omega)
        obtain ⟨Mv, hMv⟩ := hfin (K + 1) hKC
        refine ⟨max M Mv, le_trans hMN (le_max_left _ _), fun m hm => ?_⟩
        have h1 := hMK m (le_trans (le_max_left _ _) hm)
        have h2 := hMv m (le_trans (le_max_right _ _) hm)
        omega
    exact hstep C le_rfl
  obtain ⟨M₁, hM₁N, hM₁gt⟩ := hexM
  -- There is an odd element after M₁ (just strip factors of 2 from collatzStep^[M₁] n)
  have hex_odd : ∃ a y, M₁ ≤ a ∧ collatzStep^[a] n = y ∧ Odd y := by
    have hpos : 0 < collatzStep^[M₁] n := iterate_collatzStep_pos hn M₁
    have hstrip : ∀ (z : ℕ), 0 < z → ∃ b y, collatzStep^[b] z = y ∧ Odd y := by
      intro z
      induction z using Nat.strong_induction_on with
      | ind z ih =>
        intro hz
        rcases Nat.even_or_odd z with ⟨r, rfl⟩ | ho
        · obtain ⟨b, y, hy, hodd⟩ := ih r (by omega) (by omega)
          refine ⟨b + 1, y, ?_, hodd⟩
          rw [Function.iterate_succ_apply]
          have : collatzStep (r + r) = r := by
            have he : Even (r + r) := ⟨r, rfl⟩
            simp [collatzStep, he]; omega
          rw [this]; exact hy
        · exact ⟨0, z, rfl, ho⟩
    obtain ⟨b, y, hy, hodd⟩ := hstrip (collatzStep^[M₁] n) hpos
    exact ⟨b + M₁, y, by omega, by rw [Function.iterate_add_apply, hy], hodd⟩
  let S : Set ℕ := {x | ∃ k, M₁ ≤ k ∧ collatzStep^[k] n = x ∧ Odd x}
  obtain ⟨a, y, haM, hya, hyodd⟩ := hex_odd
  have hS : S.Nonempty := ⟨y, a, haM, hya, hyodd⟩
  let x₀ := Nat.find hS
  obtain ⟨k₀, hk₀M, hk₀, hx₀odd⟩ := Nat.find_spec hS
  change collatzStep^[k₀] n = x₀ at hk₀
  change Odd x₀ at hx₀odd
  refine ⟨k₀, x₀, le_trans hM₁N hk₀M, hk₀, hx₀odd, ?_, fun m hm => ?_⟩
  · rw [← hk₀]; exact hM₁gt k₀ hk₀M
  · apply Nat.find_min' hS
    exact ⟨m + k₀, by omega, by rw [Function.iterate_add_apply, hk₀], hm⟩

/-- **Unconditional binary-NAF divergence obstruction:** Every unbounded `collatzStep` orbit
visits odd states with `nafWeight ≥ 4` infinitely often. -/
theorem no_divergent_eventually_nafWeight_le_three {n : ℕ} (hn : 0 < n)
    (hunb : ∀ B, ∃ m, B < collatzStep^[m] n) (N₀ : ℕ) :
    ∃ m ≥ N₀, Odd (collatzStep^[m] n) ∧ 4 ≤ nafWeight (collatzStep^[m] n : ℤ) := by
  obtain ⟨k₀, x₀, hk₀N, hk₀, hx₀odd, hx₀gt, hmin⟩ :=
    exists_tail_min_odd_of_unbounded hn hunb N₀ 71
  by_cases hw0 : 4 ≤ nafWeight (x₀ : ℤ)
  · exact ⟨k₀, hk₀N, by rw [hk₀]; exact hx₀odd, by rw [hk₀]; exact hw0⟩
  · have hmin_syr : ∀ L, x₀ ≤ syracuseStep^[L] x₀ := fun L => by
      rw [← collatzStep_iterate_syracuse_iter hx₀odd L]
      exact hmin _ (by rw [collatzStep_iterate_syracuse_iter hx₀odd L]; exact syracuseStep_iterate_odd x₀ hx₀odd L)
    have hw3 := nafWeight_step3_ge_four hx₀odd hx₀gt (hmin_syr 1) (hmin_syr 2) (hmin_syr 3) (by omega)
    refine ⟨(syracuseHalvings x₀ 3 + 3) + k₀, by omega, ?_, ?_⟩
    · rw [Function.iterate_add_apply, hk₀, collatzStep_iterate_syracuse_iter hx₀odd 3]
      exact syracuseStep_iterate_odd x₀ hx₀odd 3
    · rw [Function.iterate_add_apply, hk₀, collatzStep_iterate_syracuse_iter hx₀odd 3]
      exact hw3

/-- **Unconditional balanced-ternary divergence obstruction:** Every unbounded `collatzStep`
orbit visits odd states with `bal3Weight ≥ 5` infinitely often. -/
theorem no_divergent_eventually_bal3Weight_le_three {n : ℕ} (hn : 0 < n)
    (hunb : ∀ B, ∃ m, B < collatzStep^[m] n) (N₀ : ℕ) :
    ∃ m ≥ N₀, Odd (collatzStep^[m] n) ∧ 5 ≤ bal3Weight (collatzStep^[m] n : ℤ) := by
  obtain ⟨k₀, x₀, hk₀N, hk₀, hx₀odd, hx₀gt, hmin⟩ :=
    exists_tail_min_odd_of_unbounded hn hunb N₀ 159
  by_cases hw4 : 4 ≤ bal3Weight ((syracuseStep^[4] x₀ : ℕ) : ℤ)
  · have hpar := bal3Weight_mod_two ((syracuseStep^[4] x₀ : ℕ) : ℤ)
    have hodd4 : ((syracuseStep^[4] x₀ : ℕ) : ℤ) % 2 = 1 := by
      obtain ⟨r, hr⟩ := syracuseStep_iterate_odd x₀ hx₀odd 4; omega
    refine ⟨(syracuseHalvings x₀ 4 + 4) + k₀, by omega, ?_, ?_⟩
    · rw [Function.iterate_add_apply, hk₀, collatzStep_iterate_syracuse_iter hx₀odd 4]
      exact syracuseStep_iterate_odd x₀ hx₀odd 4
    · rw [Function.iterate_add_apply, hk₀, collatzStep_iterate_syracuse_iter hx₀odd 4]
      omega
  · have hmin_syr : ∀ L, x₀ ≤ syracuseStep^[L] x₀ := fun L => by
      rw [← collatzStep_iterate_syracuse_iter hx₀odd L]
      exact hmin _ (by rw [collatzStep_iterate_syracuse_iter hx₀odd L]; exact syracuseStep_iterate_odd x₀ hx₀odd L)
    have hw0 := bal3Weight_step4_ge_five hx₀odd hx₀gt
      (hmin_syr 1) (hmin_syr 2) (hmin_syr 3) (hmin_syr 4) (by omega)
    exact ⟨k₀, hk₀N, by rw [hk₀]; exact hx₀odd, by rw [hk₀]; exact hw0⟩

/-! ## Section 7: Exact sharpness of both thresholds `L = 3` and `A = 4` -/

private theorem syracuseStep_eq_of_odd {x a y : ℕ} (hy : Odd y) (heq : 2 ^ a * y = 3 * x + 1) :
    syracuseVal x = a ∧ syracuseStep x = y := by
  have ⟨hs, hodd⟩ := syracuse_spec x
  have hprod : 2 ^ syracuseVal x * syracuseStep x = 2 ^ a * y := hs.trans heq.symm
  have ha : syracuseVal x = a := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiv : 2 ^ (a - syracuseVal x) * y = syracuseStep x := by
        have h1 : 2 ^ a = 2 ^ syracuseVal x * 2 ^ (a - syracuseVal x) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
        rw [h1, mul_assoc] at hprod
        exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ syracuseVal x) hprod).symm
      have hev : 2 ∣ syracuseStep x := by
        rw [← hdiv]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a - syracuseVal x ≠ 0)) y
      obtain ⟨r, hr⟩ := hodd; omega
    · have hdiv : 2 ^ (syracuseVal x - a) * syracuseStep x = y := by
        have h1 : 2 ^ syracuseVal x = 2 ^ a * 2 ^ (syracuseVal x - a) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
        rw [h1, mul_assoc] at hprod
        exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ a) hprod
      have hev : 2 ∣ y := by
        rw [← hdiv]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : syracuseVal x - a ≠ 0)) _
      obtain ⟨r, hr⟩ := hy; omega
  subst ha
  exact ⟨rfl, Nat.mul_left_cancel (by positivity : 0 < 2 ^ syracuseVal x) hprod⟩

/-- **Sharpness of `L = 3` for binary NAF weight `≤ 3`:** For every `e ≥ 4`,
`x₀ = 7 * 2 ^ e - 1` satisfies `nafWeight x₀ = 3` and `nafWeight (syracuseStep^[2] x₀) = 3`. -/
theorem sharp_nafWeight_three_step2 (e : ℕ) (he : 4 ≤ e) :
    let x₀ : ℕ := 7 * 2 ^ e - 1
    nafWeight (x₀ : ℤ) = 3 ∧ nafWeight ((syracuseStep^[2] x₀ : ℕ) : ℤ) = 3 := by
  dsimp only
  have h1 : 1 ≤ 7 * 2 ^ e := by
    have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by norm_num); omega
  have h2 : 1 ≤ 21 * 2 ^ (e - 1) := by
    have : 1 ≤ 2 ^ (e - 1) := Nat.one_le_pow _ 2 (by norm_num); omega
  have h3 : 1 ≤ 63 * 2 ^ (e - 2) := by
    have : 1 ≤ 2 ^ (e - 2) := Nat.one_le_pow _ 2 (by norm_num); omega
  have hs1 : syracuseStep (7 * 2 ^ e - 1) = 21 * 2 ^ (e - 1) - 1 := by
    refine (syracuseStep_eq_of_odd (a := 1) ?_ ?_).2
    · obtain ⟨q, hq⟩ : 2 ∣ 21 * 2 ^ (e - 1) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 21
      rw [hq] at h2 ⊢; exact Nat.odd_iff.mpr (by omega)
    · have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']
      zify [h1, h2] at *; rw [hpow]; ring
  have hs2 : syracuseStep (21 * 2 ^ (e - 1) - 1) = 63 * 2 ^ (e - 2) - 1 := by
    refine (syracuseStep_eq_of_odd (a := 1) ?_ ?_).2
    · obtain ⟨q, hq⟩ : 2 ∣ 63 * 2 ^ (e - 2) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 63
      rw [hq] at h3 ⊢; exact Nat.odd_iff.mpr (by omega)
    · have hpow : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
        conv_lhs => rw [show e - 1 = (e - 2) + 1 by omega, pow_succ']
      zify [h2, h3] at *; rw [hpow]; ring
  have hiter : syracuseStep^[2] (7 * 2 ^ e - 1) = 63 * 2 ^ (e - 2) - 1 := by
    change syracuseStep (syracuseStep (7 * 2 ^ e - 1)) = _
    rw [hs1, hs2]
  rw [hiter]
  constructor
  · have hcast : ((7 * 2 ^ e - 1 : ℕ) : ℤ) = (2 : ℤ) ^ e * 7 + (-1) := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hcast, nafWeight_add_pow_two e 7 (-1)]
    · decide
    · have : (16 : ℤ) ≤ (2 : ℤ) ^ e := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) he
        norm_num at this; exact this
      norm_num; linarith
  · have hcast : ((63 * 2 ^ (e - 2) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (e - 2) * 63 + (-1) := by
      rw [Nat.cast_sub h3]; push_cast; ring
    rw [hcast, nafWeight_add_pow_two (e - 2) 63 (-1)]
    · decide
    · have : (4 : ℤ) ≤ (2 : ℤ) ^ (e - 2) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega : 2 ≤ e - 2)
        norm_num at this; exact this
      norm_num; linarith

/-- **Sharpness of `A = 4` for balanced ternary weight `≤ 3`:** For every `e ≥ 4`,
`x₀ = 80 * 3 ^ (e - 3) - 1` satisfies `bal3Weight x₀ = 3`, `syracuseHalvings x₀ 3 = 3`,
and `bal3Weight (syracuseStep^[3] x₀) = 3`. -/
theorem sharp_bal3Weight_three_step3 (e : ℕ) (he : 4 ≤ e) :
    let x₀ : ℕ := 80 * 3 ^ (e - 3) - 1
    bal3Weight (x₀ : ℤ) = 3 ∧
      syracuseHalvings x₀ 3 = 3 ∧
      bal3Weight ((syracuseStep^[3] x₀ : ℕ) : ℤ) = 3 := by
  dsimp only
  have h1 : 1 ≤ 80 * 3 ^ (e - 3) := by
    have := Nat.one_le_pow (e - 3) 3 (by norm_num); omega
  have h2 : 1 ≤ 40 * 3 ^ (e - 2) := by
    have := Nat.one_le_pow (e - 2) 3 (by norm_num); omega
  have h3 : 1 ≤ 20 * 3 ^ (e - 1) := by
    have := Nat.one_le_pow (e - 1) 3 (by norm_num); omega
  have h4 : 1 ≤ 10 * 3 ^ e := by
    have := Nat.one_le_pow e 3 (by norm_num); omega
  have hs1 : syracuseVal (80 * 3 ^ (e - 3) - 1) = 1 ∧
      syracuseStep (80 * 3 ^ (e - 3) - 1) = 40 * 3 ^ (e - 2) - 1 := by
    apply syracuseStep_eq_of_odd (a := 1)
    · obtain ⟨q, hq⟩ : 2 ∣ 40 * 3 ^ (e - 2) := dvd_mul_of_dvd_left (by norm_num) _
      rw [hq] at h2 ⊢; exact Nat.odd_iff.mpr (by omega)
    · have hpow : 3 ^ (e - 2) = 3 * 3 ^ (e - 3) := by
        rw [show e - 2 = (e - 3) + 1 by omega, pow_succ']
      zify [h1, h2] at *; rw [hpow]; ring
  have hs2 : syracuseVal (40 * 3 ^ (e - 2) - 1) = 1 ∧
      syracuseStep (40 * 3 ^ (e - 2) - 1) = 20 * 3 ^ (e - 1) - 1 := by
    apply syracuseStep_eq_of_odd (a := 1)
    · obtain ⟨q, hq⟩ : 2 ∣ 20 * 3 ^ (e - 1) := dvd_mul_of_dvd_left (by norm_num) _
      rw [hq] at h3 ⊢; exact Nat.odd_iff.mpr (by omega)
    · have hpow : 3 ^ (e - 1) = 3 * 3 ^ (e - 2) := by
        rw [show e - 1 = (e - 2) + 1 by omega, pow_succ']
      zify [h2, h3] at *; rw [hpow]; ring
  have hs3 : syracuseVal (20 * 3 ^ (e - 1) - 1) = 1 ∧
      syracuseStep (20 * 3 ^ (e - 1) - 1) = 10 * 3 ^ e - 1 := by
    apply syracuseStep_eq_of_odd (a := 1)
    · obtain ⟨q, hq⟩ : 2 ∣ 10 * 3 ^ e := dvd_mul_of_dvd_left (by norm_num) _
      rw [hq] at h4 ⊢; exact Nat.odd_iff.mpr (by omega)
    · have hpow : 3 ^ e = 3 * 3 ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ e), pow_succ']
      zify [h3, h4] at *; rw [hpow]; ring
  have hit1 : syracuseStep^[1] (80 * 3 ^ (e - 3) - 1) = 40 * 3 ^ (e - 2) - 1 := hs1.2
  have hit2 : syracuseStep^[2] (80 * 3 ^ (e - 3) - 1) = 20 * 3 ^ (e - 1) - 1 := by
    change syracuseStep (syracuseStep (80 * 3 ^ (e - 3) - 1)) = _
    rw [hs1.2, hs2.2]
  have hit3 : syracuseStep^[3] (80 * 3 ^ (e - 3) - 1) = 10 * 3 ^ e - 1 := by
    change syracuseStep (syracuseStep^[2] (80 * 3 ^ (e - 3) - 1)) = _
    rw [hit2, hs3.2]
  refine ⟨?_, ?_, ?_⟩
  · have hcast : ((80 * 3 ^ (e - 3) - 1 : ℕ) : ℤ) = (3 : ℤ) ^ (e - 3) * 80 + (-1) := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hcast, bal3Weight_add_pow_three (e - 3) 80 (-1)]
    · decide
    · have : (3 : ℤ) ≤ (3 : ℤ) ^ (e - 3) := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega : 1 ≤ e - 3)
        simpa using this
      norm_num; linarith
  · simp [syracuseHalvings, hs1.2, hit2, hs1.1, hs2.1, hs3.1]
  · rw [hit3]
    have hcast : ((10 * 3 ^ e - 1 : ℕ) : ℤ) = (3 : ℤ) ^ e * 10 + (-1) := by
      rw [Nat.cast_sub h4]; push_cast; ring
    rw [hcast, bal3Weight_add_pow_three e 10 (-1)]
    · decide
    · have : (81 : ℤ) ≤ (3 : ℤ) ^ e := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) he
        norm_num at this; exact this
      norm_num; linarith

end DualBaseSparseWeightRigidity
end CollatzConjecture
