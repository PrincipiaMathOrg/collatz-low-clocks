import Mathlib

/-!
# Finite decoder errors and endpoint separation
The laws are finite real weight functions. Every normalization and positivity
condition needed for a probability interpretation is stated explicitly.
-/

namespace CollatzConjecture.FiniteDecoderSeparation

open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {Ω ι κ : Type*} [Fintype Ω]

noncomputable def totalVariation (p q : Ω → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ y, |p y-q y|

noncomputable def eventMass (p : Ω → ℝ) (A : Ω → Prop) : ℝ :=
  ∑ y, if A y then p y else 0

noncomputable def decoderError (p : Ω → ℝ) (d : Ω → Bool) (b : Bool) : ℝ :=
  eventMass p (fun y => d y ≠ b)

theorem tv_nonneg (p q : Ω → ℝ) : 0 ≤ totalVariation p q := by
  unfold totalVariation
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun y _ => abs_nonneg (p y-q y))

theorem eventMass_add_compl (p : Ω → ℝ) (A : Ω → Prop) :
    eventMass p A + eventMass p (fun y => ¬A y) = ∑ y, p y := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : A y <;> simp [hy]

/-- Equal total mass suffices for the event test; signs need not be positive. -/
theorem event_gap_le_tv (p q : Ω → ℝ) (A : Ω → Prop)
    (hsum : ∑ y, p y = ∑ y, q y) :
    eventMass p A-eventMass q A ≤ totalVariation p q := by
  let Δ : Ω → ℝ := fun y => p y-q y
  have hzero : (∑ y, Δ y) = 0 := by
    dsimp [Δ]
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hpoint (y : Ω) :
      2*(if A y then Δ y else 0)-Δ y ≤ |Δ y| := by
    by_cases hy : A y
    · rw [ite_eq_left hy]
      linarith [le_abs_self (Δ y)]
    · rw [ite_eq_right hy]
      linarith [neg_le_abs (Δ y)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hpoint y)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, sub_zero] at hs
  have hgap : eventMass p A-eventMass q A =
      ∑ y, if A y then Δ y else 0 := by
    unfold eventMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : A y <;> simp [hy, Δ]
  unfold totalVariation
  change eventMass p A-eventMass q A ≤ (1/2 : ℝ)*(∑ y, |Δ y|)
  rw [hgap]
  linarith

theorem tv_le_one (p q : Ω → ℝ)
    (hp0 : ∀ y, 0 ≤ p y) (hq0 : ∀ y, 0 ≤ q y)
    (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1) :
    totalVariation p q ≤ 1 := by
  have h : (∑ y, |p y-q y|) ≤ ∑ y, (p y+q y) := by
    apply Finset.sum_le_sum
    intro y _
    exact abs_le.mpr ⟨by linarith [hp0 y], by linarith [hq0 y]⟩
  rw [Finset.sum_add_distrib, hp, hq] at h
  unfold totalVariation
  linarith

theorem decoder_correct_add_error (p : Ω → ℝ) (d : Ω → Bool) (b : Bool) :
    eventMass p (fun y => d y = b)+decoderError p d b = ∑ y, p y :=
  eventMass_add_compl p (fun y => d y = b)

theorem decoder_true_error (p : Ω → ℝ) (d : Ω → Bool) :
    decoderError p d true = eventMass p (fun y => d y = false) := by
  unfold decoderError eventMass
  apply Finset.sum_congr rfl
  intro y _
  cases hd : d y <;> simp [hd]

theorem decoder_separation (p q : Ω → ℝ) (d : Ω → Bool)
    (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1) :
    1-decoderError p d false-decoderError q d true ≤ totalVariation p q := by
  have hcorrect := decoder_correct_add_error p d false
  rw [hp] at hcorrect
  have hother := decoder_true_error q d
  have htest := event_gap_le_tv p q (fun y => d y = false) (hp.trans hq.symm)
  linarith

theorem perfect_decoder_tv_eq_one (p q : Ω → ℝ) (d : Ω → Bool)
    (hp0 : ∀ y, 0 ≤ p y) (hq0 : ∀ y, 0 ≤ q y)
    (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1)
    (he0 : decoderError p d false = 0) (he1 : decoderError q d true = 0) :
    totalVariation p q = 1 := by
  have hlo := decoder_separation p q d hp hq
  have hhi := tv_le_one p q hp0 hq0 hp hq
  rw [he0, he1] at hlo
  linarith

noncomputable def pushforward [Fintype ι] (w : ι → ℝ) (Y : ι → Ω) (y : Ω) : ℝ :=
  ∑ i, if Y i = y then w i else 0

omit [Fintype Ω] in
theorem pushforward_nonneg [Fintype ι] (w : ι → ℝ) (Y : ι → Ω)
    (hw : ∀ i, 0 ≤ w i) (y : Ω) : 0 ≤ pushforward w Y y := by
  unfold pushforward
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hw i
  · exact le_rfl

theorem pushforward_sum [Fintype ι] (w : ι → ℝ) (Y : ι → Ω) (F : Ω → ℝ) :
    (∑ y, pushforward w Y y*F y) = ∑ i, w i*F (Y i) := by
  calc
    _ = ∑ y, ∑ i, (if Y i = y then w i else 0)*F y := by
      simp only [pushforward, Finset.sum_mul]
    _ = ∑ i, ∑ y, (if Y i = y then w i else 0)*F y :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [ite_mul, zero_mul]
      simp

theorem pushforward_total [Fintype ι] (w : ι → ℝ) (Y : ι → Ω) :
    (∑ y, pushforward w Y y) = ∑ i, w i := by
  simpa using pushforward_sum w Y (fun _ => 1)

theorem pushforward_event [Fintype ι] (w : ι → ℝ) (Y : ι → Ω) (A : Ω → Prop) :
    eventMass (pushforward w Y) A = ∑ i, if A (Y i) then w i else 0 := by
  calc
    _ = ∑ y, pushforward w Y y*(if A y then 1 else 0) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : A y <;> simp [hy]
    _ = ∑ i, w i*(if A (Y i) then 1 else 0) :=
      pushforward_sum w Y (fun y => if A y then 1 else 0)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : A (Y i) <;> simp [hi]

theorem decoder_error_pushforward [Fintype ι]
    (w : ι → ℝ) (Y : ι → Ω) (d : Ω → Bool) (b : Bool) :
    decoderError (pushforward w Y) d b =
      ∑ i, if d (Y i) ≠ b then w i else 0 := by
  unfold decoderError
  rw [pushforward_event]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : d (Y i) ≠ b <;> simp [hi]

/-- The two endpoint maps may be chosen by entirely different stopping rules. -/
theorem endpoint_laws_separated [Fintype ι] [Fintype κ]
    (w0 : ι → ℝ) (w1 : κ → ℝ) (Y0 : ι → Ω) (Y1 : κ → Ω) (d : Ω → Bool)
    (hw0 : ∀ i, 0 ≤ w0 i) (hw1 : ∀ i, 0 ≤ w1 i)
    (h0 : ∑ i, w0 i = 1) (h1 : ∑ i, w1 i = 1) :
    (1-(∑ i, if d (Y0 i) ≠ false then w0 i else 0)-
      (∑ i, if d (Y1 i) ≠ true then w1 i else 0) ≤
        totalVariation (pushforward w0 Y0) (pushforward w1 Y1)) ∧
    totalVariation (pushforward w0 Y0) (pushforward w1 Y1) ≤ 1 := by
  have hp : (∑ y, pushforward w0 Y0 y) = 1 :=
    (pushforward_total w0 Y0).trans h0
  have hq : (∑ y, pushforward w1 Y1 y) = 1 :=
    (pushforward_total w1 Y1).trans h1
  constructor
  · simpa only [decoder_error_pushforward] using
      decoder_separation (pushforward w0 Y0) (pushforward w1 Y1) d hp hq
  · exact tv_le_one _ _ (pushforward_nonneg w0 Y0 hw0)
      (pushforward_nonneg w1 Y1 hw1) hp hq

theorem perfect_endpoint_tv_eq_one [Fintype ι] [Fintype κ]
    (w0 : ι → ℝ) (w1 : κ → ℝ) (Y0 : ι → Ω) (Y1 : κ → Ω) (d : Ω → Bool)
    (hw0 : ∀ i, 0 ≤ w0 i) (hw1 : ∀ i, 0 ≤ w1 i)
    (h0 : ∑ i, w0 i = 1) (h1 : ∑ i, w1 i = 1)
    (hd0 : ∀ i, d (Y0 i) = false) (hd1 : ∀ i, d (Y1 i) = true) :
    totalVariation (pushforward w0 Y0) (pushforward w1 Y1) = 1 := by
  obtain ⟨hlo, hhi⟩ := endpoint_laws_separated w0 w1 Y0 Y1 d hw0 hw1 h0 h1
  have he0 : (∑ i, if d (Y0 i) ≠ false then w0 i else 0) = 0 := by simp [hd0]
  have he1 : (∑ i, if d (Y1 i) ≠ true then w1 i else 0) = 0 := by simp [hd1]
  rw [he0, he1] at hlo
  linarith

/-- Without equal total mass, the event-testing inequality can be false. -/
theorem unequal_mass_event_counterexample :
    totalVariation (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) = 1/2 ∧
    totalVariation (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) <
      eventMass (fun _ : Fin 1 => (1 : ℝ)) (fun _ => True)-
        eventMass (fun _ : Fin 1 => (0 : ℝ)) (fun _ => True) := by
  norm_num [totalVariation, eventMass]

#print axioms event_gap_le_tv
#print axioms tv_le_one
#print axioms decoder_separation
#print axioms pushforward_sum
#print axioms endpoint_laws_separated
#print axioms perfect_endpoint_tv_eq_one
#print axioms unequal_mass_event_counterexample

end CollatzConjecture.FiniteDecoderSeparation
