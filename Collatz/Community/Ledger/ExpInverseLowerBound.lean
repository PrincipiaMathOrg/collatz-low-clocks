import Mathlib

/-!
# Analytic core of the exponential inverse lower bound (n-616acfdd8c)

The shadow dynamics of the note (distinct integral inputs at `I` moves, the per-move ratio loss
`1 + 1/(2a)`, the starting bound and the inverse count) enter as explicit hypotheses.  Proved here:

* `step_loss_sq`: `(1 + 1/(2a))^2 ≤ a/(a-1)` for real `a ≥ 2`.
* `prod_ratio_le_card_succ`: for a finite set `S` of naturals `≥ 2`, `∏_{a∈S} a/(a-1) ≤ |S| + 1`.
* `attenuation_le_sqrt`: hence `∏_{a∈S} (1 + 1/(2a)) ≤ √(|S| + 1)`.
* `length_lower_bound`: `λ^n B/2 < Z₀+1 < 6B√L` gives `λ^(2n) < 144 L`.
* `no_affordable_endpoint`: with `L < 2(J+c+1)` and `288(J+c+1) ≤ λ^(2n)` this is impossible.
-/

namespace ExpInverseLowerBound

open Finset Real

theorem step_loss_sq (a : ℝ) (ha : 2 ≤ a) : (1 + 1 / (2 * a)) ^ 2 ≤ a / (a - 1) := by
  have h1 : 0 < a - 1 := by linarith
  have h0 : 0 < a := by linarith
  have key : a / (a - 1) - (1 + 1 / (2 * a)) ^ 2 = (3 * a + 1) / (4 * a ^ 2 * (a - 1)) := by
    field_simp; ring
  have hnn : 0 ≤ (3 * a + 1) / (4 * a ^ 2 * (a - 1)) := by
    apply div_nonneg <;> [linarith; positivity]
  linarith

theorem ratio_mono {M k : ℕ} (hk : 1 ≤ k) (hM : k + 1 ≤ M) :
    (M : ℝ) / (M - 1) ≤ ((k : ℝ) + 1) / k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM' : (k : ℝ) + 1 ≤ M := by exact_mod_cast hM
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem prod_ratio_le_card_succ :
    ∀ S : Finset ℕ, (∀ a ∈ S, 2 ≤ a) →
      ∏ a ∈ S, ((a : ℝ) / ((a : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · set M := S.max' hne
      have hMS : M ∈ S := S.max'_mem hne
      set T := S.erase M
      have hTcard : T.card + 1 = S.card := Finset.card_erase_add_one hMS
      have hT := ih T (Finset.erase_ssubset hMS) (fun a ha => hS a (Finset.mem_of_mem_erase ha))
      -- every element of S is ≤ M and distinct, so M ≥ |S| + 1
      have hMbig : S.card + 1 ≤ M := by
        have hsub : S ⊆ Finset.Icc 2 M := fun a ha =>
          Finset.mem_Icc.mpr ⟨hS a ha, S.le_max' a ha⟩
        have := Finset.card_le_card hsub
        simp at this
        omega
      rw [← Finset.mul_prod_erase S _ hMS]
      have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hS M hMS
      have hpos : 0 ≤ (M : ℝ) / ((M : ℝ) - 1) := by
        apply div_nonneg <;> linarith
      have hTnn : 0 ≤ ∏ a ∈ T, ((a : ℝ) / ((a : ℝ) - 1)) := by
        apply Finset.prod_nonneg
        intro a ha
        have : (2 : ℝ) ≤ a := by exact_mod_cast hS a (Finset.mem_of_mem_erase ha)
        apply div_nonneg <;> linarith
      have hc : ((S.card : ℝ)) = T.card + 1 := by rw [← hTcard]; push_cast; ring
      rcases Nat.eq_zero_or_pos T.card with h0 | hpos'
      · have hTe : S.erase M = ∅ := Finset.card_eq_zero.mp h0
        rw [hTe, Finset.prod_empty, mul_one]
        have hS1 : (1 : ℝ) ≤ S.card := by
          have : 1 ≤ S.card := Finset.card_pos.mpr hne
          exact_mod_cast this
        have h2 : (M : ℝ) / ((M : ℝ) - 1) ≤ 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        linarith
      · have hr := ratio_mono (k := T.card + 1) (M := M) (by omega) (by omega)
        calc (M : ℝ) / ((M : ℝ) - 1) * ∏ a ∈ T, ((a : ℝ) / ((a : ℝ) - 1))
            ≤ (((T.card + 1 : ℕ) : ℝ) + 1) / ((T.card + 1 : ℕ) : ℝ) * ((T.card : ℝ) + 1) := by
              apply mul_le_mul hr hT hTnn
              positivity
          _ = (S.card : ℝ) + 1 := by
              rw [hc]; push_cast; field_simp

theorem attenuation_le_sqrt (S : Finset ℕ) (hS : ∀ a ∈ S, 2 ≤ a) :
    ∏ a ∈ S, (1 + 1 / (2 * (a : ℝ))) ≤ Real.sqrt ((S.card : ℝ) + 1) := by
  have hnn : 0 ≤ ∏ a ∈ S, (1 + 1 / (2 * (a : ℝ))) :=
    Finset.prod_nonneg (fun a _ => by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [← Finset.prod_pow]
  calc ∏ a ∈ S, (1 + 1 / (2 * (a : ℝ))) ^ 2 ≤ ∏ a ∈ S, ((a : ℝ) / ((a : ℝ) - 1)) := by
        apply Finset.prod_le_prod₀
        · intro a _; positivity
        · intro a ha; exact step_loss_sq a (by exact_mod_cast hS a ha)
    _ ≤ (S.card : ℝ) + 1 := prod_ratio_le_card_succ S hS

/-- Starting bound and affordability give `λ^(2n) < 144 L`. -/
theorem length_lower_bound {lam B Z L : ℝ} {n : ℕ} (hB : 0 < B) (hL : 0 ≤ L)
    (start : lam ^ n * B / 2 < Z + 1) (afford : Z + 1 < 6 * B * Real.sqrt L)
    (hlam : 0 ≤ lam) :
    lam ^ (2 * n) < 144 * L := by
  have h1 : lam ^ n < 12 * Real.sqrt L := by
    have : lam ^ n * B < 12 * Real.sqrt L * B := by nlinarith
    exact lt_of_mul_lt_mul_right this hB.le
  have hn : 0 ≤ lam ^ n := pow_nonneg hlam n
  have hs := Real.sq_sqrt hL
  calc lam ^ (2 * n) = (lam ^ n) ^ 2 := by rw [pow_mul']
    _ < (12 * Real.sqrt L) ^ 2 := by
        apply pow_lt_pow_left₀ h1 hn (by norm_num)
    _ = 144 * L := by rw [mul_pow, hs]; norm_num

/-- The exclusion: no affordable endpoint at or before the first ternary disagreement when
`288 (J + c + 1) ≤ λ^(2n)`. -/
theorem no_affordable_endpoint {lam B Z : ℝ} {n L J c : ℕ} (hB : 0 < B) (hlam : 0 ≤ lam)
    (start : lam ^ n * B / 2 < Z + 1) (afford : Z + 1 < 6 * B * Real.sqrt L)
    (count : L < 2 * (J + c + 1)) (big : 288 * ((J + c + 1 : ℕ) : ℝ) ≤ lam ^ (2 * n)) :
    False := by
  have h := length_lower_bound hB (by positivity) start afford hlam
  have hc : (L : ℝ) < 2 * ((J + c + 1 : ℕ) : ℝ) := by exact_mod_cast count
  linarith

end ExpInverseLowerBound

#print axioms ExpInverseLowerBound.attenuation_le_sqrt
#print axioms ExpInverseLowerBound.length_lower_bound
#print axioms ExpInverseLowerBound.no_affordable_endpoint
