import Collatz.Community.Ledger.PeriodicRankAutomatic
import Collatz.Community.Ledger.PeriodicRankFeasibility
import Collatz.Ledger.CycleRealization

namespace CollatzConjecture.PeriodicRank

open RankLift

/- Exact numerical outside hypothesis quoted in the proof of Lagarias Lemma 2.2.
This is a definition of a proposition, not a proved transcendence theorem. -/
def RhinTwoLogBound : Prop :=
  ∀ n : ℕ, 0 < n → ∀ s : ℤ,
    1 / (484 * (n : ℝ) ^ (133 / 10 : ℝ)) <
      |(s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3|

theorem periodicLogLowerBound_of_rhin (hrhin : RhinTwoLogBound) :
    PeriodicLogLowerBound := by
  intro n s hn hpos
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (133 / 10 : ℝ) ≤ (n : ℝ) ^ 14 := by
    rw [← Real.rpow_natCast (n : ℝ) 14]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hh := hrhin n hn (s : ℤ)
  simp only [Int.cast_natCast, abs_of_pos hpos] at hh
  apply le_trans ?_ hh.le
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith

theorem log_form_pos_of_gap {n s : ℕ} (hn : 0 < n) {ω : ℝ}
    (hw : 1 < ω) (hω : ω ^ n = 2) (hgap : 0 < ω ^ s - 3) :
    0 < (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 := by
  have hwpos : 0 < ω := by linarith
  have hroot := congrArg Real.log hω
  rw [Real.log_pow] at hroot
  have he : (n : ℝ) * Real.log (ω ^ s / 3) =
      (s : ℝ) * Real.log 2 - (n : ℝ) * Real.log 3 := by
    rw [Real.log_div (pow_ne_zero _ hwpos.ne') (by norm_num), Real.log_pow]
    nlinarith [hroot]
  rw [← he]
  apply mul_pos (by exact_mod_cast hn)
  exact Real.log_pos ((lt_div_iff₀ (by norm_num)).mpr (by linarith))

theorem stencilFactor_le_power {n B : ℕ} (hn : 0 < n) {ω : ℝ}
    (hw : 1 < ω) (hω : ω ^ n = 2) (hB : B ≤ n)
    (us : List ℕ) (hub : ∀ u ∈ us, u ≤ B) :
    stencilFactor ω us ≤ (2 * (B : ℝ) / (n : ℝ)) ^ us.length := by
  induction us with
  | nil => simp [stencilFactor]
  | cons u us ih =>
      have hu := hub u (by simp)
      have hu' : u ≤ n := le_trans hu hB
      have hfactor := dyadic_root_factor_le hn hw.le hω hu'
      have hmon : 2 * (u : ℝ) / (n : ℝ) ≤ 2 * (B : ℝ) / (n : ℝ) := by
        gcongr
      have hi := ih (fun v hv => hub v (List.mem_cons_of_mem _ hv))
      have htail : 0 ≤ stencilFactor ω us := by
        apply List.prod_nonneg
        intro x hx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        exact sub_nonneg.mpr (one_le_pow₀ hw.le)
      change (ω ^ u - 1) * stencilFactor ω us ≤ _
      rw [List.length_cons, pow_succ]
      exact (mul_le_mul (le_trans hfactor hmon) hi htail (by positivity)).trans_eq (mul_comm _ _)

/-- A genuine integral cycle gives the power gap bound with every stage constructed. -/
theorem centered_cycle_power_gap {k d q s : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    (hdpos : 0 < d) (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hforcing : forcing C hcop 0 = fun z => 1 + R z)
    (hbinary : ∀ z, R z = 0 ∨ R z = 1)
    (hupper : ∀ j, hi j + d < k + 1)
    (hsupport : ∀ z, R z ≠ 0 → ∃ j, lo j ≤ z.val ∧ z.val ≤ hi j)
    (hperiod : ∀ j (a b : Fin (k + 1)),
      lo j ≤ a.val → b.val ≤ hi j → a.val + d = b.val → R a = R b)
    (r : ℕ) (hbudget : (2 * q + 1) ^ 2 * 4 ^ r * d < k + 1)
    {ω : ℝ} (hw : 1 < ω) (hω : ω ^ (k + 1) = 2) :
    0 < ω ^ s - 3 ∧ ω ^ s - 3 ≤
      2 * (2 * (((2 * q + 1) ^ 2 * 4 ^ r * d : ℕ) : ℝ) / (k + 1 : ℕ)) ^ (r + 1) := by
  let B := (2 * q + 1) ^ 2 * 4 ^ r * d
  obtain ⟨us, hlen, hus, hsum, hgap, hbound⟩ :=
    centered_cycle_automatic_gap C hcop hcenter hdpos lo hi R hforcing hbinary hupper
      hsupport hperiod r hbudget hw hω
  have hdB : d ≤ B := by omega
  have hub : ∀ u ∈ us, u ≤ B := by
    intro u hu
    have := List.single_le_sum (fun x hx => Nat.zero_le x) u hu
    omega
  have hf := stencilFactor_le_power (by omega : 0 < k + 1) hw hω hbudget.le us hub
  rw [hlen] at hf
  have hdroot := dyadic_root_factor_le (by omega : 0 < k + 1) hw.le hω
    (le_trans hdB hbudget.le)
  have hdroot' : ω ^ d - 1 ≤ 2 * (B : ℝ) / (k + 1 : ℕ) := by
    apply le_trans hdroot
    gcongr
  have hprod := mul_le_mul hf hdroot' (sub_nonneg.mpr (one_le_pow₀ hw.le))
    (pow_nonneg (by positivity : 0 ≤ 2 * (B : ℝ) / (k + 1 : ℕ)) r)
  refine ⟨hgap, le_trans hbound ?_⟩
  dsimp [B] at hprod ⊢
  rw [pow_succ]
  nlinarith

/-- Exactly the actual profile geometry; no analytic or stencil assumptions are hidden here. -/
def BinaryPeriodicForcing {k : ℕ} (F : Fin (k + 1) → ℤ) (q d : ℕ) : Prop :=
  ∃ lo hi : Fin q → ℕ, ∃ R : Fin (k + 1) → ℤ,
    F = (fun z => 1 + R z) ∧ (∀ z, R z = 0 ∨ R z = 1) ∧
    (∀ j, hi j + d < k + 1) ∧
    (∀ z, R z ≠ 0 → ∃ j, lo j ≤ z.val ∧ z.val ≤ hi j) ∧
    (∀ j (a b : Fin (k + 1)),
      lo j ≤ a.val → b.val ≤ hi j → a.val + d = b.val → R a = R b)

/-- Infinite-family exclusion, conditional ONLY on the displayed logarithmic theorem.
The cutoff depends on q₀ and ε, not on the word, exponent sum, q or d. -/
theorem eventually_no_periodic_cycle (hanalytic : PeriodicLogLowerBound)
    (q₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {k s q d : ℕ} (C : CycleData k s)
      (hcop : Nat.Coprime s (k + 1)), K ≤ k + 1 → q ≤ q₀ → 0 < d →
      (d : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - ε) →
      (∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i) →
      ¬ BinaryPeriodicForcing (forcing C hcop 0) q d := by
  obtain ⟨m, hmpos, hm⟩ := exists_fixed_stage hε
  let r := m - 1
  have hr : r + 1 = m := by omega
  let A : ℕ := (2 * q₀ + 1) ^ 2 * 4 ^ r
  have hA : (0 : ℝ) < A := by dsimp [A]; positivity
  obtain ⟨K, hK₁, hK⟩ := eventually_feasible_budget hε hm (A : ℝ) hA
  obtain ⟨N, hN⟩ := exists_nat_ge K
  refine ⟨N, ?_⟩
  intro k s q d C hcop hn hq hd hsmall hcenter hprofile
  have hnK : K ≤ ((k + 1 : ℕ) : ℝ) := le_trans hN (by exact_mod_cast hn)
  obtain ⟨hwrap, hmargin⟩ := hK (k + 1 : ℕ) hnK d (by positivity) hsmall
  have hAd : A * d < k + 1 := by exact_mod_cast hwrap
  have hcoeff : (2 * q + 1) ^ 2 * 4 ^ r ≤ A := by
    dsimp [A]
    gcongr
  have hbudget : (2 * q + 1) ^ 2 * 4 ^ r * d < k + 1 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right d hcoeff) hAd
  let ω : ℝ := (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ)⁻¹)
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by positivity)
  have hω : ω ^ (k + 1) = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  obtain ⟨lo, hi, R, hforcing, hbinary, hupper, hsupport, hperiod⟩ := hprofile
  obtain ⟨hgap, hgapupper⟩ := centered_cycle_power_gap C hcop hcenter hd lo hi R
    hforcing hbinary hupper hsupport hperiod r hbudget hw hω
  have hlogpos := log_form_pos_of_gap (by omega : 0 < k + 1) hw hω hgap
  have hlower := hanalytic (k + 1) s (by omega) hlogpos
  have hupper : ω ^ s - 3 ≤ 2 * (2 * (A : ℝ) * (d : ℝ) / (k + 1 : ℕ)) ^ m := by
    apply le_trans hgapupper
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh : (((2 * q + 1) ^ 2 * 4 ^ r * d : ℕ) : ℝ) ≤ (A : ℝ) * d := by
      exact_mod_cast Nat.mul_le_mul_right d hcoeff
    nlinarith
  exact gap_impossible_of_feasible_budget (by omega : 0 < k + 1) hw hω hgap hupper
    hlower hmargin

/-- The same family theorem with the precise published 13.3 input visible. -/
theorem eventually_no_periodic_cycle_of_rhin (hrhin : RhinTwoLogBound)
    (q₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {k s q d : ℕ} (C : CycleData k s)
      (hcop : Nat.Coprime s (k + 1)), K ≤ k + 1 → q ≤ q₀ → 0 < d →
      (d : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - ε) →
      (∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i) →
      ¬ BinaryPeriodicForcing (forcing C hcop 0) q d :=
  eventually_no_periodic_cycle (periodicLogLowerBound_of_rhin hrhin) q₀ hε

def wordRankForcing (k : ℕ) (w : List ℕ) (hcop : Nat.Coprime w.sum (k + 1)) :
    Fin (k + 1) → ℤ := fun r =>
  (2 : ℤ) ^ ((w.take ((phaseRank k w.sum hcop).symm r).val).sum -
    clock k w.sum ((phaseRank k w.sum hcop).symm r).val)

theorem forcing_eq_wordRankForcing {k : ℕ} {w : List ℕ} (C : CycleData k w.sum)
    (hcop : Nat.Coprime w.sum (k + 1)) (hlen : w.length = k + 1)
    (hexponent : C.exponent = fun i => w.getD i 0) :
    forcing C hcop 0 = wordRankForcing k w hcop := by
  funext r
  simp only [forcing, height, Nat.add_zero, wordRankForcing]
  rw [C.cumulative_eq_take_sum hlen hexponent ((phaseRank k w.sum hcop).symm r).isLt.le]

/-- Direct actual closed-word consumer, without a supplied rank state or recurrence. -/
theorem eventually_no_periodic_closed_word (hrhin : RhinTwoLogBound)
    (q₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {k q d x : ℕ} {w : List ℕ} (_hlen : w.length = k + 1)
      (hcop : Nat.Coprime w.sum (k + 1)), K ≤ k + 1 → q ≤ q₀ → 0 < d →
      (d : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - ε) →
      (∀ i < k + 1, i * w.sum ≤ (k + 1) * (w.take i).sum) →
      BinaryPeriodicForcing (wordRankForcing k w hcop) q d →
      0 < x → ¬ AffineWord w x x := by
  obtain ⟨K, hK⟩ := eventually_no_periodic_cycle_of_rhin hrhin q₀ hε
  refine ⟨K, ?_⟩
  intro k q d x w hlen hcop hn hq hd hsmall hcenter hprofile hx hword
  obtain ⟨C, hstart, hexp⟩ := CycleData.of_affineWord hlen hx hword
  have hc : ∀ i < k + 1, i * w.sum ≤ (k + 1) * C.cumulative i := by
    intro i hi
    rw [C.cumulative_eq_take_sum hlen hexp hi.le]
    exact hcenter i hi
  apply hK C hcop hn hq hd hsmall hc
  rwa [forcing_eq_wordRankForcing C hcop hlen hexp]

/-- Actual rational cycle roots in the full stated family have nontrivial denominator.
This is stronger than restricting to primitive words of positive exponents. -/
theorem eventually_periodic_root_nonintegral (hrhin : RhinTwoLogBound)
    (q₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {k q d : ℕ} {w : List ℕ} (_hlen : w.length = k + 1)
      (hcop : Nat.Coprime w.sum (k + 1)), K ≤ k + 1 → q ≤ q₀ → 0 < d →
      (d : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (1 - ε) →
      (∀ i < k + 1, i * w.sum ≤ (k + 1) * (w.take i).sum) →
      BinaryPeriodicForcing (wordRankForcing k w hcop) q d →
      0 < cycleDenominator w → (cycleRoot w).den ≠ 1 := by
  obtain ⟨K, hK⟩ := eventually_no_periodic_closed_word hrhin q₀ hε
  refine ⟨K, ?_⟩
  intro k q d w hlen hcop hn hq hd hsmall hcenter hprofile hden hint
  exact hK hlen hcop hn hq hd hsmall hcenter hprofile (cycleValue_pos hden hint)
    (affineWord_of_integral_root hden hint)

#print axioms periodicLogLowerBound_of_rhin
#print axioms log_form_pos_of_gap
#print axioms stencilFactor_le_power
#print axioms centered_cycle_power_gap
#print axioms eventually_no_periodic_cycle
#print axioms eventually_no_periodic_cycle_of_rhin
#print axioms forcing_eq_wordRankForcing
#print axioms eventually_no_periodic_closed_word
#print axioms eventually_periodic_root_nonintegral

end CollatzConjecture.PeriodicRank
