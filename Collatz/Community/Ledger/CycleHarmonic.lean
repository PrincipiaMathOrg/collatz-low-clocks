import Mathlib
import Collatz.Community.Ledger.PrimitiveCycleReduction
import Collatz.Community.Ledger.GeneralMatchingCycles

namespace CollatzConjecture.CycleHarmonic

open scoped BigOperators
open BinaryAlphabet

theorem sorted_odd_lower {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f)
    (hpos : ∀ i, 0 < f i) (hodd : ∀ i, ¬Even (f i)) (i : Fin k) :
    2 * i.val + 1 ≤ f i := by
  have haux : ∀ n (hn : n < k), 2 * n + 1 ≤ f ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro hn; have := hpos ⟨0, hn⟩; omega
    | succ n ih =>
      intro hn
      have hn' : n < k := by omega
      have hprev := ih hn'
      have hlt := hf (show (⟨n, hn'⟩ : Fin k) < ⟨n + 1, hn⟩ from by
        change n < n + 1; omega)
      have hodd0 := hodd ⟨n, hn'⟩
      have hodd1 := hodd ⟨n + 1, hn⟩
      rw [Nat.even_iff] at hodd0 hodd1
      omega
  exact haux i.val i.isLt

theorem odd_reciprocal_sum_le (S : Finset ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hodd : ∀ x ∈ S, ¬Even x) :
    (∑ x ∈ S, (x : ℝ)⁻¹) ≤
      ∑ j ∈ Finset.range S.card, (2 * (j : ℝ) + 1)⁻¹ := by
  let e := S.orderEmbOfFin rfl
  have hlo (i : Fin S.card) : 2 * i.val + 1 ≤ e i :=
    sorted_odd_lower e e.strictMono
      (fun i => hpos _ (S.orderEmbOfFin_mem rfl i))
      (fun i => hodd _ (S.orderEmbOfFin_mem rfl i)) i
  have heq : (∑ i : Fin S.card, (e i : ℝ)⁻¹) = ∑ x ∈ S, (x : ℝ)⁻¹ := by
    calc
      _ = ∑ x ∈ Finset.univ.image e, (x : ℝ)⁻¹ := by
        rw [Finset.sum_image]
        exact fun i _ j _ hij => e.injective hij
      _ = _ := by rw [Finset.image_orderEmbOfFin_univ]
  rw [← heq, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  apply inv_anti₀ (by positivity : (0 : ℝ) < 2 * (i.val : ℝ) + 1)
  exact_mod_cast hlo i

theorem injective_odd_reciprocal_sum_le {I : Type*} [Fintype I]
    (y : I → ℕ) (hy : Function.Injective y)
    (hpos : ∀ i, 0 < y i) (hodd : ∀ i, ¬Even (y i)) :
    (∑ i, (y i : ℝ)⁻¹) ≤
      ∑ j ∈ Finset.range (Fintype.card I), (2 * (j : ℝ) + 1)⁻¹ := by
  classical
  let S := Finset.univ.image y
  have hc : S.card = Fintype.card I := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ]
  have heq : (∑ x ∈ S, (x : ℝ)⁻¹) = ∑ i, (y i : ℝ)⁻¹ := by
    dsimp [S]
    rw [Finset.sum_image]
    exact fun i _ j _ hij => hy hij
  have hb := odd_reciprocal_sum_le S
    (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hpos i)
    (by intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hodd i)
  rwa [heq, hc] at hb

theorem odd_harmonic_le_one_add_log (k : ℕ) :
    (∑ j ∈ Finset.range k, (2 * (j : ℝ) + 1)⁻¹) ≤ 1 + Real.log k := by
  calc
    _ ≤ ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ := by
      apply Finset.sum_le_sum
      intro j _
      exact inv_anti₀ (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) j] : (j : ℝ) + 1 ≤ 2 * j + 1)
    _ = (harmonic k : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one,
        Rat.cast_natCast, Nat.cast_add, Nat.cast_one]
    _ ≤ _ := harmonic_le_one_add_log k

theorem log_multiplier_lt (x : ℕ) (hx : 0 < x) :
    Real.log (1 + 1 / (3 * (x : ℝ))) < (1 / 3 : ℝ) * (x : ℝ)⁻¹ := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hratio : (1 : ℝ) < 1 + 1 / (3 * (x : ℝ)) := by
    have : (0 : ℝ) < 1 / (3 * (x : ℝ)) := by positivity
    linarith
  have hl := Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hratio) hratio.ne'
  have heq : (1 + 1 / (3 * (x : ℝ))) - 1 = (1 / 3 : ℝ) * (x : ℝ)⁻¹ := by
    field_simp
    ring
  rwa [heq] at hl

theorem sum_log_multiplier_bounds {I : Type*} [Fintype I] [Nonempty I]
    (y : I → ℕ) (hy : Function.Injective y)
    (hpos : ∀ i, 0 < y i) (hodd : ∀ i, ¬Even (y i)) :
    0 < (∑ i, Real.log (1 + 1 / (3 * (y i : ℝ)))) ∧
    (∑ i, Real.log (1 + 1 / (3 * (y i : ℝ)))) <
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range (Fintype.card I), (2 * (j : ℝ) + 1)⁻¹ := by
  constructor
  · apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    apply Real.log_pos
    have hx : (0 : ℝ) < y i := by exact_mod_cast hpos i
    have : (0 : ℝ) < 1 / (3 * (y i : ℝ)) := by positivity
    linarith
  · calc
      _ < ∑ i, (1 / 3 : ℝ) * (y i : ℝ)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          (fun i _ => log_multiplier_lt (y i) (hpos i))
      _ = (1 / 3 : ℝ) * ∑ i, (y i : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (injective_odd_reciprocal_sum_le y hy hpos hodd) (by norm_num)

/-- The exact product identity for the actual integral phases, in real scalars. -/
theorem phase_multiplier_eq_real (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    (∏ i : Fin w.length, (1 + 1 / (3 * (phaseHeight w i : ℝ)))) =
      (2 : ℝ) ^ w.sum / (3 : ℝ) ^ w.length := by
  have he (i : Fin w.length) :
      3 * (phaseHeight w i : ℝ) + 1 =
        2 ^ phaseExponent w i * (phaseHeight w ((finRotate w.length) i) : ℝ) := by
    have h := (phaseHeight_edge w hd i).symm
    simp only [hi] at h
    exact_mod_cast h
  have hprod : (∏ i : Fin w.length, (3 * (phaseHeight w i : ℝ) + 1)) =
      2 ^ w.sum * ∏ i : Fin w.length, (phaseHeight w i : ℝ) := by
    calc
      _ = ∏ i : Fin w.length,
          2 ^ phaseExponent w i * (phaseHeight w ((finRotate w.length) i) : ℝ) :=
        Finset.prod_congr rfl (fun i _ => he i)
      _ = (∏ i : Fin w.length, (2 : ℝ) ^ phaseExponent w i) *
          ∏ i : Fin w.length, (phaseHeight w ((finRotate w.length) i) : ℝ) :=
        Finset.prod_mul_distrib
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, MatchingBlocks.sum_phaseExponent,
          Equiv.prod_comp (finRotate w.length) (fun i => (phaseHeight w i : ℝ))]
  have hp : (∏ i : Fin w.length, (phaseHeight w i : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (phaseHeight_pos w hd i).ne'
  calc
    _ = ∏ i : Fin w.length,
        (3 * (phaseHeight w i : ℝ) + 1) / (3 * (phaseHeight w i : ℝ)) := by
      apply Finset.prod_congr rfl
      intro i _
      have hx : (phaseHeight w i : ℝ) ≠ 0 := by exact_mod_cast (phaseHeight_pos w hd i).ne'
      field_simp
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, hprod]
      field_simp

/-- The cycle logarithmic form is the exact sum of its positive phase multipliers. -/
theorem phase_log_identity (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 =
      ∑ i : Fin w.length, Real.log (1 + 1 / (3 * (phaseHeight w i : ℝ))) := by
  have h := congrArg Real.log (phase_multiplier_eq_real w hd hi)
  rw [Real.log_prod, Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at h
  · exact h.symm
  · intro i _
    have hx : (0 : ℝ) < phaseHeight w i := by exact_mod_cast phaseHeight_pos w hd i
    positivity

theorem primitive_harmonic_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    0 < (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ∧
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 <
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range w.length, (2 * (j : ℝ) + 1)⁻¹ := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  let : Nonempty (Fin w.length) := ⟨⟨0, List.length_pos_iff.mpr hw⟩⟩
  have hb := sum_log_multiplier_bounds (phaseHeight w)
    (phaseHeight_injective w hd hpos hp) (phaseHeight_pos w hd)
    (PrimitiveCycleReduction.phaseHeight_not_even w hpos hd hi)
  simpa only [Fintype.card_fin, ← phase_log_identity w hd hi] using hb

theorem primitive_log_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) :
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 <
      (1 + Real.log w.length) / 3 := by
  have hb := (primitive_harmonic_bound w hpos hp hd hi).2
  have hh := mul_le_mul_of_nonneg_left (odd_harmonic_le_one_add_log w.length)
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  nlinarith

#print axioms primitive_harmonic_bound
#print axioms primitive_log_bound

end CollatzConjecture.CycleHarmonic
