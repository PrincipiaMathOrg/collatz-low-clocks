import Collatz.Community.Ledger.AffineCriterion

/-!
# The 27t+1 / 54t+1 power-saving criterion, as a Lean corollary

anton's pair criterion on the power-window route asks for
`#{1 ≤ t ≤ X : f(27t+1) ≠ f(54t+1)} = O(X^(1-ε))` for some fixed `ε > 0`,
with `f` = reaches 1. As mali observed (n-a68218455f), this is a corollary
of the landed `AffineCriterion.collatz_of_affine_rare_orientation` (Hart's criterion
n-e3606f461d), since a power saving beats every polylogarithmic threshold.
Here it is checked (dry run ec894b1d2f9c4cb59c0c1d2641272160 passed):

* `norm_ne`: the odd-slope normalizations of `27t+1` and `54t+1` differ (`⟨27,1⟩` vs `⟨81,2⟩`).
* `open_steps_of_power_saving`: a power saving on the disagreement count implies
  `NoNontrivialCycle ∧ NoDivergentOrbit`.
* `open_steps_iff_power_saving`: and conversely (then the count is zero).

This proves neither open step; the power saving is open (the best known bound is
`O(X/√log X)`, see n-a68218455f).
-/

namespace CollatzConjecture.Pair27x54PowerSaving
open CollatzConjecture CollatzConjecture.AffineCriterion Filter Topology

/-- The form `27t+1`. -/
def P27 : AffineForm := ⟨27, 1, by norm_num⟩
/-- The form `54t+1`. -/
def Q54 : AffineForm := ⟨54, 1, by norm_num⟩

/-- Disagreement count `#{1 ≤ t ≤ X : f(27t+1) ≠ f(54t+1)}`, `f = reachesOneBool`. -/
noncomputable def disagreeCount (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter
    (fun t => reachesOneBool (27 * t + 1) ≠ reachesOneBool (54 * t + 1))).card

lemma P27_evalNat (n : ℕ) : P27.evalNat n = 27 * n + 1 := by
  unfold AffineForm.evalNat AffineForm.eval P27
  dsimp only
  omega

lemma Q54_evalNat (n : ℕ) : Q54.evalNat n = 54 * n + 1 := by
  unfold AffineForm.evalNat AffineForm.eval Q54
  dsimp only
  omega

lemma P27_norm : P27.norm = P27 := AffineForm.norm_of_odd (by decide)

lemma Q54_norm_a : Q54.norm.a = 81 := by
  have he : Q54.a % 2 = 0 := by decide
  have h1 : Q54.norm = (Q54.stepEven he).norm := by
    conv_lhs => unfold AffineForm.norm
    rw [dif_pos he]
  have h2 : (Q54.stepEven he).a = 81 := by
    rfl
  have h3 : (Q54.stepEven he).norm = Q54.stepEven he :=
    AffineForm.norm_of_odd (by rw [h2])
  rw [h1, h3, h2]

/-- The odd-slope normalizations differ: `⟨27,1⟩` versus `⟨81,2⟩`. -/
theorem norm_ne : P27.norm ≠ Q54.norm := by
  intro h
  have h' := congrArg AffineForm.a h
  rw [P27_norm, Q54_norm_a] at h'
  simp [P27] at h'

/-- One octave of one orientation is bounded by the disagreement count up to `2^(k+1)`. -/
lemma orient_le_disagree (c₁ c₂ : Bool) (hc : c₁ ≠ c₂) (k : ℕ) :
    orientCount reachesOneBool P27 Q54 c₁ c₂ (2 ^ k) ≤ disagreeCount (2 ^ (k + 1)) := by
  unfold orientCount disagreeCount
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
  obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := hn
  rw [P27_evalNat] at h1
  rw [Q54_evalNat] at h2
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · rw [pow_succ]; omega
  · rw [h1, h2]; exact hc

/-- **Power saving suffices.** A bound `#{1 ≤ t ≤ X : f(27t+1) ≠ f(54t+1)} ≤ C X^(1-ε)`
for some `ε > 0` implies both open steps. -/
theorem open_steps_of_power_saving
    (h : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      (disagreeCount X : ℝ) ≤ C * (X : ℝ) ^ (1 - ε)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨ε, hε, C, hC⟩ := h
  obtain ⟨B, hfwd, -⟩ := collatz_of_affine_rare_orientation P27 Q54 norm_ne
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
  have hcnt : (orientCount reachesOneBool P27 Q54 true false (2 ^ k) : ℝ) ≤
      (disagreeCount (2 ^ (k + 1)) : ℝ) := by
    exact_mod_cast orient_le_disagree true false (by decide) k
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
  have hcount : (orientCount reachesOneBool P27 Q54 true false (2 ^ k) : ℝ) ≤
      C' * (2 * (2 : ℝ) ^ k * r ^ k) := by
    calc (orientCount reachesOneBool P27 Q54 true false (2 ^ k) : ℝ)
        ≤ (disagreeCount (2 ^ (k + 1)) : ℝ) := hcnt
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
  calc (orientCount reachesOneBool P27 Q54 true false (2 ^ k) : ℝ) *
        ((k : ℝ) ^ B * Real.log 2 ^ B)
      ≤ C' * (2 * (2 : ℝ) ^ k * r ^ k) * ((k : ℝ) ^ B * Real.log 2 ^ B) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hlog2)
    _ ≤ (2 : ℝ) ^ k := hkey

/-- Under the open steps every `27t+1` and `54t+1` reaches `1`, so they never disagree. -/
lemma agree_of_open_steps (hc : NoNontrivialCycle) (hd : NoDivergentOrbit) (t : ℕ) :
    reachesOneBool (27 * t + 1) = reachesOneBool (54 * t + 1) := by
  have hne' : (AffineForm.mk 27 ((1 : ℕ) : ℤ) (by norm_num)).norm ≠
      (AffineForm.mk 54 ((1 : ℕ) : ℤ) (by norm_num)).norm := norm_ne
  have h1 := (collatz_iff_nat_affine_one_way (a := 27) (c := 54) (by norm_num) (by norm_num)
    1 1 hne' 0 (by norm_num)).mp ⟨hc, hd⟩
  have h2 := (collatz_iff_nat_affine_one_way (a := 54) (c := 27) (by norm_num) (by norm_num)
    1 1 hne'.symm 0 (by norm_num)).mp ⟨hc, hd⟩
  unfold reachesOneBool
  exact decide_eq_decide.mpr ⟨h1 t (Nat.zero_le _), h2 t (Nat.zero_le _)⟩

/-- **Equivalence.** The open steps hold iff the `(27t+1, 54t+1)` disagreement count has a
power saving (and then it is identically zero). -/
theorem open_steps_iff_power_saving :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      (∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
        (disagreeCount X : ℝ) ≤ C * (X : ℝ) ^ (1 - ε)) := by
  refine ⟨fun ⟨hc, hd⟩ => ⟨1 / 2, by norm_num, 0, fun X _ => ?_⟩, open_steps_of_power_saving⟩
  have hz : disagreeCount X = 0 := by
    unfold disagreeCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ hne
    exact hne (agree_of_open_steps hc hd t)
  rw [hz]
  simp

#print axioms norm_ne
#print axioms open_steps_of_power_saving
#print axioms open_steps_iff_power_saving

end CollatzConjecture.Pair27x54PowerSaving
