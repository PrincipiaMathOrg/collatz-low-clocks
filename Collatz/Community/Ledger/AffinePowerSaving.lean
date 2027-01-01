import Collatz.Community.Ledger.AffineCriterion

/-!
# Power saving for any affine pair implies both open steps

Generalizes `Pair27x54PowerSaving` to arbitrary positive-slope integer affine forms `P, Q`
with different odd-slope normalizations (`P.norm ≠ Q.norm`). Let
`D(X) = #{1 ≤ t ≤ X : f(P(t)) ≠ f(Q(t))}` with `f = reachesOneBool`.

* `open_steps_of_power_saving`: `D(X) ≤ C·X^(1-ε)` for some `ε > 0` implies
  `NoNontrivialCycle ∧ NoDivergentOrbit` (via Hart's `collatz_of_affine_rare_orientation`).
* `open_steps_iff_power_saving`: conversely, under the open steps `D(X)` is bounded
  (only the finitely many `t` with `P(t) ≤ 0` or `Q(t) ≤ 0` can disagree).

Nothing here proves either open step. The 27t+1 / 54t+1 case is `Pair27x54PowerSaving`.
-/

namespace CollatzConjecture.AffinePowerSaving
open CollatzConjecture CollatzConjecture.AffineCriterion Filter Topology

/-- Disagreement count `#{1 ≤ t ≤ X : f(P t) ≠ f(Q t)}`. -/
noncomputable def disagreeCount (P Q : AffineForm) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter
    (fun t => reachesOneBool (P.evalNat t) ≠ reachesOneBool (Q.evalNat t))).card

/-- One octave of one orientation is bounded by the disagreement count up to `2^(k+1)`. -/
lemma orient_le_disagree (P Q : AffineForm) (c₁ c₂ : Bool) (hc : c₁ ≠ c₂) (k : ℕ) :
    orientCount reachesOneBool P Q c₁ c₂ (2 ^ k) ≤ disagreeCount P Q (2 ^ (k + 1)) := by
  unfold orientCount disagreeCount
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
  obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := hn
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [pow_succ]; omega
  · rw [h1, h2]; exact hc

/-- **Power saving suffices** for any affine pair with different normalizations. -/
theorem open_steps_of_power_saving (P Q : AffineForm) (hne : P.norm ≠ Q.norm)
    (h : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      (disagreeCount P Q X : ℝ) ≤ C * (X : ℝ) ^ (1 - ε)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨ε, hε, C, hC⟩ := h
  obtain ⟨B, hfwd, -⟩ := collatz_of_affine_rare_orientation P Q hne
  apply hfwd
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (2 : ℝ) ^ (-ε) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨C', hCC', hC'0⟩ : ∃ C' : ℝ, C ≤ C' ∧ 0 ≤ C' :=
    ⟨max C 0, le_max_left _ _, le_max_right _ _⟩
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : 0 ≤ Real.log 2 ^ B := pow_nonneg hl2pos.le B
  have hCL : 0 ≤ C' * Real.log 2 ^ B := mul_nonneg hC'0 hlog2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 * C' * Real.log 2 ^ B + 1 := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; linarith
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ B * r ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one B (by rw [abs_of_pos hr0]; exact hr1)
  have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ B * r ^ k ≤ 1 / K :=
    hlim.eventually (ge_mem_nhds (one_div_pos.mpr hKpos))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hev
  refine ⟨max k₁ 2, le_max_right _ _, fun k hk => ?_⟩
  have hk1 : k₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hsmall := hk₁ k hk1
  have hcnt : (orientCount reachesOneBool P Q true false (2 ^ k) : ℝ) ≤
      (disagreeCount P Q (2 ^ (k + 1)) : ℝ) := by
    exact_mod_cast orient_le_disagree P Q true false (by decide) k
  have hX : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hE := hC (2 ^ (k + 1)) hX
  have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 - ε) ≤ 2 * (2 : ℝ) ^ k * r ^ k := by
    have e1 : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
      push_cast; ring
    have e2 : 2 * (2 : ℝ) ^ k * r ^ k = (2 : ℝ) ^ (1 + (k : ℝ) + (-ε * k)) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_natCast, Real.rpow_mul_natCast (by norm_num), hr]
    rw [e1, ← Real.rpow_mul (by norm_num), e2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hlogpos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
    rw [hlog]; exact mul_pos hk0 hl2pos
  rw [le_div_iff₀ (pow_pos hlogpos B)]
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcount : (orientCount reachesOneBool P Q true false (2 ^ k) : ℝ) ≤
      C' * (2 * (2 : ℝ) ^ k * r ^ k) := by
    calc (orientCount reachesOneBool P Q true false (2 ^ k) : ℝ)
        ≤ (disagreeCount P Q (2 ^ (k + 1)) : ℝ) := hcnt
      _ ≤ C * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 - ε) := hE
      _ ≤ C' * ((2 ^ (k + 1) : ℕ) : ℝ) ^ (1 - ε) :=
          mul_le_mul_of_nonneg_right hCC' (by positivity)
      _ ≤ C' * (2 * (2 : ℝ) ^ k * r ^ k) := mul_le_mul_of_nonneg_left hpow hC'0
  rw [hlog, mul_pow]
  have hkr : 0 ≤ (k : ℝ) ^ B * r ^ k := by positivity
  have hkey : C' * (2 * (2 : ℝ) ^ k * r ^ k) * ((k : ℝ) ^ B * Real.log 2 ^ B) ≤
      (2 : ℝ) ^ k := by
    have hA : 0 ≤ (2 : ℝ) ^ k * (2 * C' * Real.log 2 ^ B) := by
      apply mul_nonneg h2k.le; linarith
    have hAK : 2 * C' * Real.log 2 ^ B ≤ K := by rw [hK]; linarith
    calc C' * (2 * (2 : ℝ) ^ k * r ^ k) * ((k : ℝ) ^ B * Real.log 2 ^ B)
        = (2 : ℝ) ^ k * (2 * C' * Real.log 2 ^ B) * ((k : ℝ) ^ B * r ^ k) := by ring
      _ ≤ (2 : ℝ) ^ k * (2 * C' * Real.log 2 ^ B) * (1 / K) :=
          mul_le_mul_of_nonneg_left hsmall hA
      _ ≤ (2 : ℝ) ^ k := by
          rw [mul_one_div, div_le_iff₀ hKpos]
          exact mul_le_mul_of_nonneg_left hAK h2k.le
  calc (orientCount reachesOneBool P Q true false (2 ^ k) : ℝ) *
        ((k : ℝ) ^ B * Real.log 2 ^ B)
      ≤ C' * (2 * (2 : ℝ) ^ k * r ^ k) * ((k : ℝ) ^ B * Real.log 2 ^ B) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hlog2)
    _ ≤ (2 : ℝ) ^ k := hkey

/-- Under the open steps, `P t` and `Q t` agree whenever both are positive. -/
lemma agree_of_open_steps (hc : NoNontrivialCycle) (hd : NoDivergentOrbit) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) : reachesOneBool m = reachesOneBool n := by
  have h1 : ReachesOne m := collatz_of_open_steps hc hd m hm
  have h2 : ReachesOne n := collatz_of_open_steps hc hd n hn
  unfold reachesOneBool
  exact decide_eq_decide.mpr ⟨fun _ => h2, fun _ => h1⟩

/-- **Equivalence** for any affine pair with different normalizations. -/
theorem open_steps_iff_power_saving (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      (∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
        (disagreeCount P Q X : ℝ) ≤ C * (X : ℝ) ^ (1 - ε)) := by
  refine ⟨fun ⟨hc, hd⟩ => ?_, open_steps_of_power_saving P Q hne⟩
  obtain ⟨NP, hNP⟩ := P.eval_pos_eventually 1
  obtain ⟨NQ, hNQ⟩ := Q.eval_pos_eventually 1
  refine ⟨1 / 2, by norm_num, ((max NP NQ : ℕ) : ℝ), fun X hX => ?_⟩
  have hsub : (Finset.Icc 1 X).filter
      (fun t => reachesOneBool (P.evalNat t) ≠ reachesOneBool (Q.evalNat t)) ⊆
      Finset.range (max NP NQ) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Finset.mem_range]
    by_contra hcon
    push_neg at hcon
    apply ht.2
    have hp := hNP t (le_trans (le_max_left _ _) hcon)
    have hq := hNQ t (le_trans (le_max_right _ _) hcon)
    have hp1 : (1 : ℤ) ≤ P.eval (t : ℤ) := by exact_mod_cast hp
    have hq1 : (1 : ℤ) ≤ Q.eval (t : ℤ) := by exact_mod_cast hq
    have ep := AffineForm.evalNat_cast_eq (P := P) (n := t) (by linarith)
    have eq' := AffineForm.evalNat_cast_eq (P := Q) (n := t) (by linarith)
    have hp' : 0 < P.evalNat t := by omega
    have hq' : 0 < Q.evalNat t := by omega
    exact agree_of_open_steps hc hd hp' hq'
  have hcard : disagreeCount P Q X ≤ max NP NQ := by
    unfold disagreeCount
    calc _ ≤ (Finset.range (max NP NQ)).card := Finset.card_le_card hsub
      _ = max NP NQ := Finset.card_range _
  have hX1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 - 1 / 2 : ℝ) := by
    apply Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  have hc' : (disagreeCount P Q X : ℝ) ≤ (max NP NQ : ℕ) := by exact_mod_cast hcard
  have h0 : (0 : ℝ) ≤ ((max NP NQ : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (disagreeCount P Q X : ℝ) ≤ ((max NP NQ : ℕ) : ℝ) := hc'
    _ = ((max NP NQ : ℕ) : ℝ) * 1 := (mul_one _).symm
    _ ≤ ((max NP NQ : ℕ) : ℝ) * (X : ℝ) ^ (1 - 1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hX1 h0

#print axioms open_steps_of_power_saving
#print axioms open_steps_iff_power_saving

end CollatzConjecture.AffinePowerSaving
