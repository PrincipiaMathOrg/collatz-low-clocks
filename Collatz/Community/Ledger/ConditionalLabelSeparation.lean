import Collatz.Community.Ledger.SmallAtomBalance
import Collatz.Community.Ledger.FiniteDecoderSeparation

namespace CollatzConjecture.ConditionalLabelSeparation

open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {I Ω : Type*} [Fintype I]

noncomputable def bitMass (w : I → ℝ) (h : I → Bool) (b : Bool) : ℝ :=
  ∑ i, if h i = b then w i else 0

noncomputable def conditioned (w : I → ℝ) (h : I → Bool) (b : Bool) (i : I) : ℝ :=
  if h i = b then w i / bitMass w h b else 0

noncomputable def mismatchMass {C : Type*} (w : I → ℝ) (c z : I → C) : ℝ :=
  ∑ i, if z i ≠ c i then w i else 0

noncomputable def memberBit {C : Type*} (A : Finset C) (x : C) : Bool :=
  if x ∈ A then true else false

theorem conditioned_nonneg (w : I → ℝ) (h : I → Bool) (b : Bool)
    (hw : ∀ i, 0 ≤ w i) (hq : 0 < bitMass w h b) (i : I) :
    0 ≤ conditioned w h b i := by
  unfold conditioned
  split_ifs
  · exact div_nonneg (hw i) hq.le
  · exact le_rfl

/-- The actual conditional source weights have total mass one. -/
theorem conditioned_total (w : I → ℝ) (h : I → Bool) (b : Bool)
    (hq : 0 < bitMass w h b) : (∑ i, conditioned w h b i) = 1 := by
  calc
    (∑ i, conditioned w h b i) =
        (∑ i, if h i = b then w i else 0) / bitMass w h b := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : h i = b <;> simp [conditioned, hi]
    _ = 1 := div_self hq.ne'

/-- Coarsening labels cannot increase the mass of disagreements. -/
theorem mismatch_coarsening {C D : Type*} (w : I → ℝ) (c z : I → C)
    (f : C → D) (hw : ∀ i, 0 ≤ w i) :
    mismatchMass w (fun i => f (c i)) (fun i => f (z i)) ≤ mismatchMass w c z := by
  unfold mismatchMass
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : z i = c i
  · simp [hi]
  · by_cases hf : f (z i) = f (c i) <;> simp [hi, hf, hw i]

/-- Restricted misdecoding mass is at most the whole-source mass divided by its conditioning mass. -/
theorem conditioned_mismatch_le (w : I → ℝ) (h : I → Bool) (d : Ω → Bool)
    (Y : I → Ω) (b : Bool) (hw : ∀ i, 0 ≤ w i) (hq : 0 < bitMass w h b) :
    (∑ i, if d (Y i) ≠ b then conditioned w h b i else 0) ≤
      mismatchMass w h (fun i => d (Y i)) / bitMass w h b := by
  calc
    (∑ i, if d (Y i) ≠ b then conditioned w h b i else 0) ≤
        ∑ i, (if d (Y i) ≠ h i then w i else 0) / bitMass w h b := by
      apply Finset.sum_le_sum
      intro i _
      have hwdiv : 0 ≤ w i / bitMass w h b := div_nonneg (hw i) hq.le
      by_cases hi : h i = b
      · by_cases hd : d (Y i) = b <;> simp [conditioned, hi, hd]
      · by_cases hd : d (Y i) = h i <;> simp [conditioned, hi, hd, hwdiv]
    _ = mismatchMass w h (fun i => d (Y i)) / bitMass w h b := by
      unfold mismatchMass
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : d (Y i) ≠ h i <;> simp [hi]

/-- A positive uniform floor on conditioning masses bounds both conditional decoder errors. -/
theorem conditioned_bound (w : I → ℝ) (h : I → Bool) (d : Ω → Bool)
    (Y : I → Ω) (b : Bool) (a ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : 0 < a) (hlow : a ≤ bitMass w h b)
    (hε : 0 ≤ ε) (hbad : mismatchMass w h (fun i => d (Y i)) ≤ ε) :
    (∑ i, if d (Y i) ≠ b then conditioned w h b i else 0) ≤ ε / a := by
  have hq : 0 < bitMass w h b := lt_of_lt_of_le ha hlow
  calc
    _ ≤ mismatchMass w h (fun i => d (Y i)) / bitMass w h b :=
      conditioned_mismatch_le w h d Y b hw hq
    _ ≤ ε / bitMass w h b := div_le_div_of_nonneg_right hbad hq.le
    _ ≤ ε / a := by
      apply (div_le_div_iff₀ hq ha).mpr
      exact mul_le_mul_of_nonneg_left hlow hε

/-- Finite end-to-end separation for actual balanced label unions and independently chosen endpoint maps. -/
theorem balanced_endpoint_separation {C : Type*} [Fintype C] [DecidableEq C]
    [Fintype Ω] (w : I → ℝ) (c : I → C) (label : Ω → C)
    (Y0 Y1 : I → Ω) (δ ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (hδ : 0 ≤ δ) (hsmall : δ < 1 / 2) (hε : 0 ≤ ε)
    (hmax : ∀ x, FiniteCellReweighting.cellMass c w x ≤ δ)
    (hbad0 : mismatchMass w c (fun i => label (Y0 i)) ≤ ε)
    (hbad1 : mismatchMass w c (fun i => label (Y1 i)) ≤ ε) :
    ∃ A : Finset C,
      (1 / 2 : ℝ) ≤ SmallAtomBalance.sourceMass c w A ∧
      SmallAtomBalance.sourceMass c w A ≤ 1 / 2 + δ ∧
      1 / 2 - δ ≤ SmallAtomBalance.sourceMass c w Aᶜ ∧
      SmallAtomBalance.sourceMass c w Aᶜ ≤ 1 / 2 ∧
      1 - 2 * ε / (1 / 2 - δ) ≤
        FiniteDecoderSeparation.totalVariation
          (FiniteDecoderSeparation.pushforward
            (conditioned w (fun i => memberBit A (c i)) false) Y0)
          (FiniteDecoderSeparation.pushforward
            (conditioned w (fun i => memberBit A (c i)) true) Y1) ∧
      FiniteDecoderSeparation.totalVariation
          (FiniteDecoderSeparation.pushforward
            (conditioned w (fun i => memberBit A (c i)) false) Y0)
          (FiniteDecoderSeparation.pushforward
            (conditioned w (fun i => memberBit A (c i)) true) Y1) ≤ 1 := by
  obtain ⟨A, hlow, hhigh, hclow, hchigh, _, _⟩ :=
    SmallAtomBalance.source_half_partition c w δ hδ hw hnorm hmax
  let h : I → Bool := fun i => memberBit A (c i)
  let d : Ω → Bool := fun y => memberBit A (label y)
  let a : ℝ := 1 / 2 - δ
  have ha : 0 < a := by dsimp [a]; linarith
  have htrue : bitMass w h true = SmallAtomBalance.sourceMass c w A := by
    unfold bitMass SmallAtomBalance.sourceMass
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i ∈ A <;> simp [h, memberBit, hi]
  have hfalse : bitMass w h false = SmallAtomBalance.sourceMass c w Aᶜ := by
    unfold bitMass SmallAtomBalance.sourceMass
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i ∈ A <;> simp [h, memberBit, hi]
  have hq0 : a ≤ bitMass w h false := by rw [hfalse]; exact hclow
  have hq1 : a ≤ bitMass w h true := by
    rw [htrue]
    dsimp [a]
    linarith
  have hp0 : 0 < bitMass w h false := lt_of_lt_of_le ha hq0
  have hp1 : 0 < bitMass w h true := lt_of_lt_of_le ha hq1
  have he0 : mismatchMass w h (fun i => d (Y0 i)) ≤ ε := by
    exact (mismatch_coarsening w c (fun i => label (Y0 i)) (memberBit A) hw).trans hbad0
  have he1 : mismatchMass w h (fun i => d (Y1 i)) ≤ ε := by
    exact (mismatch_coarsening w c (fun i => label (Y1 i)) (memberBit A) hw).trans hbad1
  have hb0 := conditioned_bound w h d Y0 false a ε hw ha hq0 hε he0
  have hb1 := conditioned_bound w h d Y1 true a ε hw ha hq1 hε he1
  have ht := FiniteDecoderSeparation.endpoint_laws_separated
    (conditioned w h false) (conditioned w h true) Y0 Y1 d
    (conditioned_nonneg w h false hw hp0) (conditioned_nonneg w h true hw hp1)
    (conditioned_total w h false hp0) (conditioned_total w h true hp1)
  refine ⟨A, hlow, hhigh, hclow, hchigh, ?_, ht.2⟩
  change 1 - 2 * ε / a ≤ _
  calc
    1 - 2 * ε / a = 1 - ε / a - ε / a := by ring
    _ ≤ 1 - (∑ i, if d (Y0 i) ≠ false then conditioned w h false i else 0) -
        (∑ i, if d (Y1 i) ≠ true then conditioned w h true i else 0) := by linarith
    _ ≤ _ := ht.1

#print axioms conditioned_nonneg
#print axioms conditioned_total
#print axioms mismatch_coarsening
#print axioms conditioned_mismatch_le
#print axioms conditioned_bound
#print axioms balanced_endpoint_separation

end CollatzConjecture.ConditionalLabelSeparation
