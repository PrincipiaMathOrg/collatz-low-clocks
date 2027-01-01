import Collatz.Reduction
import Collatz.Community.Ledger.InitialIntervalStages
import Collatz.Community.Ledger.ParityRepeatFloor

/-!
# An even-step floor above `1 − 1/log₂ 3` excludes divergent orbits (conditional)

`Pcond δ B` is `e_s(z) ≥ δ·s − B·log₂(2z)` for all `z ≥ 1` and all `s`. If
`log₂ 3·(1 − δ) < 1`, then `Pcond δ B` implies `NoDivergentOrbit` (`noDivergentOrbit_of_Pcond`)
and puts all positive periodic points of `Td 1` in one bounded set (`periodic_le_of_Pcond`).
Everything here is conditional: the hypothesis is at least as hard as the open step.

`collatz_mem` restates, for `Td 1` on `ℤ`, `StepOnSGateBridge.collatz_or_shortcut`; that file is
not imported because its import chain is unrelated and long.
-/

namespace CollatzConjecture.Ledger.EvenFloorNoEscape

open CollatzConjecture.Ledger.OffCoherentDecay (Td pw)
open CollatzConjecture.Ledger.FewEvenBlockRecursion (epar count_false_pw)
open CollatzConjecture.Ledger.ParityRepeatFloor (oc oc_le oc_succ_even oc_succ_odd)
open CollatzConjecture.Ledger.InitialIntervalStages (Pcond iterate_pos)

/-- While the orbit stays `≥ M`, an odd step costs at most the factor `(3 + 1/M)/2` and an even
step exactly `1/2`. -/
theorem growth_above {M : ℝ} (hM : 0 < M) (t : ℕ) : ∀ x : ℤ,
    (∀ i < t, M ≤ (((Td 1)^[i] x : ℤ) : ℝ)) →
      (2 : ℝ) ^ t * (((Td 1)^[t] x : ℤ) : ℝ) ≤ (3 + 1 / M) ^ oc t x * (x : ℝ) := by
  induction t with
  | zero => intro x _; simp [oc, pw]
  | succ t ih =>
    intro x h
    have h0 : M ≤ (x : ℝ) := by simpa using h 0 (Nat.succ_pos t)
    have ih' := ih (Td 1 x) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    rw [Function.iterate_succ_apply]
    have hc : (0 : ℝ) < 3 + 1 / M := by positivity
    rcases Int.emod_two_eq_zero_or_one x with h2 | h2
    · rw [oc_succ_even h2]
      have hT : 2 * Td 1 x = x := by unfold Td; rw [ite_eq_left h2]; omega
      have hT' : 2 * ((Td 1 x : ℤ) : ℝ) = x := by exact_mod_cast hT
      calc (2 : ℝ) ^ (t + 1) * (((Td 1)^[t] (Td 1 x) : ℤ) : ℝ)
          = 2 * (2 ^ t * (((Td 1)^[t] (Td 1 x) : ℤ) : ℝ)) := by ring
        _ ≤ 2 * ((3 + 1 / M) ^ oc t (Td 1 x) * ((Td 1 x : ℤ) : ℝ)) := by linarith
        _ = (3 + 1 / M) ^ oc t (Td 1 x) * (2 * ((Td 1 x : ℤ) : ℝ)) := by ring
        _ = _ := by rw [hT']
    · rw [oc_succ_odd h2]
      have hT : 2 * Td 1 x = 3 * x + 1 := by unfold Td; rw [ite_eq_right (by omega)]; omega
      have hT' : 2 * ((Td 1 x : ℤ) : ℝ) = 3 * x + 1 := by exact_mod_cast hT
      have h1 : 1 ≤ 1 / M * (x : ℝ) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hM]; linarith
      calc (2 : ℝ) ^ (t + 1) * (((Td 1)^[t] (Td 1 x) : ℤ) : ℝ)
          = 2 * (2 ^ t * (((Td 1)^[t] (Td 1 x) : ℤ) : ℝ)) := by ring
        _ ≤ 2 * ((3 + 1 / M) ^ oc t (Td 1 x) * ((Td 1 x : ℤ) : ℝ)) := by linarith
        _ = (3 + 1 / M) ^ oc t (Td 1 x) * (2 * ((Td 1 x : ℤ) : ℝ)) := by ring
        _ ≤ (3 + 1 / M) ^ oc t (Td 1 x) * ((3 + 1 / M) * x) :=
            mul_le_mul_of_nonneg_left (by rw [hT']; linarith) (by positivity)
        _ = _ := by ring

/-- The threshold: `log₂(3 + 1/M)·(1 − δ) < 1` for some integer `M ≥ 1`. -/
theorem exists_threshold {δ : ℝ} (hδ : Real.logb 2 3 * (1 - δ) < 1) :
    ∃ M : ℕ, 1 ≤ M ∧ Real.logb 2 (3 + 1 / (M : ℝ)) * (1 - δ) < 1 := by
  have h1 : Filter.Tendsto (fun k : ℕ => (3 : ℝ) + 1 / ((k : ℝ) + 1)) Filter.atTop
      (nhds (3 + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h1
  have h2 := ((h1.log (by norm_num)).div_const (Real.log 2)).mul_const (1 - δ)
  obtain ⟨k, hk⟩ := (h2.eventually_lt_const (show Real.log 3 / Real.log 2 * (1 - δ) < 1 from hδ)).exists
  exact ⟨k + 1, by omega, by simpa [Real.logb] using hk⟩

/-- Every positive orbit gets below `M`; `M` depends on `δ` only. -/
theorem exists_reach {δ : ℝ} (hδ : Real.logb 2 3 * (1 - δ) < 1) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ B : ℝ, Pcond δ B → ∀ z : ℤ, 1 ≤ z → ∃ t, (Td 1)^[t] z < M := by
  obtain ⟨M, hM1, hM⟩ := exists_threshold hδ
  refine ⟨M, hM1, fun B hP z hz => ?_⟩
  by_contra hcon
  push Not at hcon
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  set c : ℝ := 3 + 1 / (M : ℝ) with hc
  have hc1 : 1 < c := by have : 0 < 1 / (M : ℝ) := by positivity
                         linarith
  have hl : 0 < Real.logb 2 c := Real.logb_pos (by norm_num) hc1
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  set l := Real.logb 2 c with hldef
  set C := B * Real.logb 2 (2 * (z : ℝ)) with hC
  have key : ∀ t : ℕ, (t : ℝ) * (1 - l * (1 - δ)) ≤ C * l + Real.logb 2 z := by
    intro t
    have hg := growth_above hM0 t z (fun i _ => by exact_mod_cast hcon i)
    have h1 : (1 : ℝ) ≤ (((Td 1)^[t] z : ℤ) : ℝ) := by
      exact_mod_cast iterate_pos (by norm_num) t z hz
    have h2 : (2 : ℝ) ^ t ≤ c ^ oc t z * z :=
      le_trans (le_mul_of_one_le_right (by positivity) h1) hg
    have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h3
    have h4 := hP z hz t
    have h5 : epar t z + oc t z = t := by
      have e1 := count_false_pw z t
      have e2 := oc_le t z
      unfold epar oc at *
      omega
    have h5' : (epar t z : ℝ) + oc t z = t := by exact_mod_cast h5
    have h6 : (oc t z : ℝ) ≤ (1 - δ) * t + C := by linarith
    have h7 := mul_le_mul_of_nonneg_right h6 hl.le
    nlinarith
  have hpos : 0 < 1 - l * (1 - δ) := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt ((C * l + Real.logb 2 z) / (1 - l * (1 - δ)))
  rw [div_lt_iff₀ hpos] at ht
  linarith [key t]

/-- If every positive orbit gets below `M`, the orbits of `1, …, 2M` have a common bound `W`, and
every positive orbit is bounded. -/
theorem bounded_of_reach {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ z : ℤ, 1 ≤ z → ∃ t, (Td 1)^[t] z < M) :
    (∃ W : ℤ, ∀ z : ℤ, 1 ≤ z → z ≤ 2 * M → ∀ n, (Td 1)^[n] z ≤ W) ∧
      ∀ z : ℤ, 1 ≤ z → ∃ K : ℤ, ∀ n, (Td 1)^[n] z ≤ K := by
  choose! τ hτ using h
  have hp : ∀ n, ∀ x : ℤ, 1 ≤ x → 1 ≤ (Td 1)^[n] x := fun n => iterate_pos (by norm_num) n
  set S : ℤ → ℤ := fun z => ∑ i ∈ Finset.range (τ z + 1), (Td 1)^[i] z with hS
  have hS1 : ∀ z, 1 ≤ z → ∀ n ≤ τ z, (Td 1)^[n] z ≤ S z := fun z hz n hn =>
    Finset.single_le_sum (f := fun i => (Td 1)^[i] z)
      (fun i _ => by have := hp i z hz; omega) (Finset.mem_range.2 (by omega))
  have hS0 : ∀ z, 1 ≤ z → 0 ≤ S z := fun z hz => by
    have := hS1 z hz 0 (Nat.zero_le _); simp only [Function.iterate_zero, id] at this; omega
  set W : ℤ := ∑ z ∈ Finset.Icc (1 : ℤ) (2 * M), S z with hW
  have hSW : ∀ z : ℤ, 1 ≤ z → z ≤ 2 * M → S z ≤ W := fun z h1 h2 =>
    Finset.single_le_sum (f := S) (fun i hi => hS0 i (Finset.mem_Icc.1 hi).1)
      (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have hret : ∀ z, 1 ≤ z → 1 ≤ (Td 1)^[τ z + 1] z ∧ (Td 1)^[τ z + 1] z ≤ 2 * M := by
    intro z hz
    refine ⟨hp _ z hz, ?_⟩
    have h1 := hτ z hz
    have h2 := hp (τ z) z hz
    rw [Function.iterate_succ_apply']
    generalize (Td 1)^[τ z] z = y at h1 h2 ⊢
    unfold Td; split_ifs <;> omega
  have hsplit : ∀ z n, τ z < n → (Td 1)^[n] z = (Td 1)^[n - (τ z + 1)] ((Td 1)^[τ z + 1] z) := by
    intro z n hn
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  have hWb : ∀ n, ∀ z : ℤ, 1 ≤ z → z ≤ 2 * M → (Td 1)^[n] z ≤ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z h1 h2
      rcases Nat.lt_or_ge (τ z) n with hn | hn
      · rw [hsplit z n hn]
        exact ih _ (by omega) _ (hret z h1).1 (hret z h1).2
      · exact (hS1 z h1 n hn).trans (hSW z h1 h2)
  refine ⟨⟨W, fun z h1 h2 n => hWb n z h1 h2⟩, fun z hz => ⟨max (S z) W, fun n => ?_⟩⟩
  rcases Nat.lt_or_ge (τ z) n with hn | hn
  · rw [hsplit z n hn]
    exact (hWb _ _ (hret z hz).1 (hret z hz).2).trans (le_max_right _ _)
  · exact (hS1 z hz n hn).trans (le_max_left _ _)

/-- Under the floor, every positive orbit of `Td 1` is bounded. -/
theorem bounded_of_Pcond {δ B : ℝ} (hδ : Real.logb 2 3 * (1 - δ) < 1) (hP : Pcond δ B)
    {z : ℤ} (hz : 1 ≤ z) : ∃ K : ℤ, ∀ n, (Td 1)^[n] z ≤ K := by
  obtain ⟨M, hM, h⟩ := exists_reach hδ
  exact (bounded_of_reach hM (h B hP)).2 z hz

/-- Cycles: all positive periodic points lie in one bounded set. -/
theorem periodic_le_of_Pcond {δ B : ℝ} (hδ : Real.logb 2 3 * (1 - δ) < 1) (hP : Pcond δ B) :
    ∃ W : ℤ, ∀ z : ℤ, 1 ≤ z → ∀ p, 0 < p → (Td 1)^[p] z = z → z ≤ W := by
  obtain ⟨M, hM, h⟩ := exists_reach hδ
  obtain ⟨W, hW⟩ := (bounded_of_reach hM (h B hP)).1
  refine ⟨W, fun z hz p hp hper => ?_⟩
  obtain ⟨t, ht⟩ := h B hP z hz
  have h1 : 1 ≤ (Td 1)^[t] z := iterate_pos (by norm_num) t z hz
  have hpt : Function.IsPeriodicPt (Td 1) p z := hper
  have h2 : (Td 1)^[p * t - t] ((Td 1)^[t] z) = z := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hp)]
    exact (hpt.mul_const t).eq
  have h3 := hW _ h1 (by omega) (p * t - t)
  rwa [h2] at h3

lemma cs_even {c : ℕ} {y : ℤ} (h : (c : ℤ) = y) (he : y % 2 = 0) :
    (collatzStep c : ℤ) = Td 1 y := by
  subst h
  have : Even c := Nat.even_iff.2 (by omega)
  unfold collatzStep Td
  rw [ite_eq_left this, ite_eq_left he]; push_cast; rfl

lemma cs_odd {c : ℕ} {y : ℤ} (h : (c : ℤ) = y) (ho : y % 2 = 1) :
    (collatzStep c : ℤ) = 3 * y + 1 := by
  subst h
  have : ¬ Even c := by rw [Nat.even_iff]; omega
  unfold collatzStep
  rw [ite_eq_right this]; push_cast; rfl

lemma cs_second {c : ℕ} {y : ℤ} (h : (c : ℤ) = 3 * y + 1) (ho : y % 2 = 1) :
    (collatzStep c : ℤ) = Td 1 y := by
  have : Even c := Nat.even_iff.2 (by omega)
  unfold collatzStep Td
  rw [ite_eq_left this, ite_eq_right (by omega)]; push_cast; rw [h]

/-- Every `collatzStep` iterate is a `Td 1` iterate `y`, or `3y + 1` for an odd one. -/
theorem collatz_mem (n : ℕ) : ∀ i, ∃ k, (collatzStep^[i] n : ℤ) = (Td 1)^[k] (n : ℤ) ∨
    ((Td 1)^[k] (n : ℤ) % 2 = 1 ∧ (collatzStep^[i] n : ℤ) = 3 * (Td 1)^[k] (n : ℤ) + 1) := by
  intro i
  induction i with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨k, h | ⟨ho, h⟩⟩ := ih
    · rw [Function.iterate_succ_apply']
      rcases Int.emod_two_eq_zero_or_one ((Td 1)^[k] (n : ℤ)) with he | ho
      · exact ⟨k + 1, Or.inl (by rw [Function.iterate_succ_apply']; exact cs_even h he)⟩
      · exact ⟨k, Or.inr ⟨ho, cs_odd h ho⟩⟩
    · rw [Function.iterate_succ_apply']
      exact ⟨k + 1, Or.inl (by rw [Function.iterate_succ_apply']; exact cs_second h ho)⟩

/-- **Conditional.** An even-step floor with `log₂ 3·(1 − δ) < 1` implies `NoDivergentOrbit`. -/
theorem noDivergentOrbit_of_Pcond {δ B : ℝ} (hδ : Real.logb 2 3 * (1 - δ) < 1)
    (hP : Pcond δ B) : NoDivergentOrbit := by
  intro n hn
  obtain ⟨K, hK⟩ := bounded_of_Pcond hδ hP (z := (n : ℤ)) (by omega)
  refine ⟨(3 * K + 1).toNat, fun m => ?_⟩
  have h0 := hK 0
  simp only [Function.iterate_zero, id] at h0
  obtain ⟨k, h | ⟨_, h⟩⟩ := collatz_mem n m <;> have := hK k <;> omega

end CollatzConjecture.Ledger.EvenFloorNoEscape
