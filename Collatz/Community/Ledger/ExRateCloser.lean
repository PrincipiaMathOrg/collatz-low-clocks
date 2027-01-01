import Collatz.Reduction
import Collatz.Community.Ledger.MeetsOrbitFloor

/-!
# The Ex-rate closer (old-launch OL4 corollary, critic-150 §3)

With `A` the constant of `uniform_cells` (`exists_cellConstant`) and
`Ex(Y) = {n : ∀ t, Y ≤ T^t n}`:

* every positive start that does not reach `1` lies in the component of a component minimum
  `a` (`CompMin a`) that does not reach `1` (`exists_compMin_of_not_reach`);
* such an `a` with `2^k ≤ a < 2^{k+1}`, `a ≥ 5`, forces `1/(34A·2^k) < d̲(Ex(2^k))`
  (`compMin_rate_floor`, from `component_escape_budget` with `S = {a}`);
* hence (`exrate_closer`): if every `0 < n < 2^K` reaches `1` (`K ≥ 3`; Barina's verification
  gives `K = 68`, cited, NOT on the ledger, so it is an explicit hypothesis) and
  `d̲(Ex(2^k)) ≤ 1/(34A·2^k)` for every `k ≥ K`, then `NoNontrivialCycle ∧ NoDivergentOrbit`.
  `exrate_closer_35` is OL4's stated form `d̲(Ex(2^k)) < 2^{−k}/(35A)`, `k ≥ 68`.
-/

namespace CollatzConjecture.Ceiling.ExRateCloser

open Filter Topology Function Finset
open CollatzConjecture
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor
open CollatzConjecture.Ceiling.HeightGapBasinFloorDiv
open CollatzConjecture.Ceiling.MeetsOrbitFloor

lemma meets_trans {n a m : ℕ} (h1 : MeetsOrbit n a) (h2 : MeetsOrbit a m) : MeetsOrbit n m := by
  obtain ⟨i, j, h1⟩ := h1
  obtain ⟨k, l, h2⟩ := h2
  refine ⟨i + k, l + j, ?_⟩
  calc collatzStep^[i + k] m = collatzStep^[i] (collatzStep^[k] m) := iterate_add_apply _ _ _ _
    _ = collatzStep^[i] (collatzStep^[l] a) := by rw [h2]
    _ = collatzStep^[l] (collatzStep^[i] a) := by
        rw [← iterate_add_apply, ← iterate_add_apply, add_comm]
    _ = collatzStep^[l] (collatzStep^[j] n) := by rw [h1]
    _ = collatzStep^[l + j] n := (iterate_add_apply _ _ _ _).symm

lemma iterate_zero_eq (t : ℕ) : collatzStep^[t] 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', ih]; simp [collatzStep]

lemma not_meets_zero {a : ℕ} (ha : 0 < a) : ¬MeetsOrbit a 0 := by
  rintro ⟨i, j, h⟩
  rw [iterate_zero_eq] at h
  exact (iterate_collatzStep_pos ha j).ne' h.symm

/-- A positive start that does not reach `1` meets a component minimum that does not reach `1`. -/
theorem exists_compMin_of_not_reach {n : ℕ} (hn : 0 < n) (hr : ¬reachesTarget 1 n) :
    ∃ a, CompMin a ∧ MeetsOrbit n a ∧ ¬reachesTarget 1 a := by
  have hP : ∃ m, 0 < m ∧ MeetsOrbit n m := ⟨n, hn, meets_self n⟩
  classical
  set a := Nat.find hP with ha
  obtain ⟨hapos, hna⟩ := Nat.find_spec hP
  refine ⟨a, ⟨hapos, fun m hm => ?_⟩, hna, fun ⟨i, hi⟩ => hr ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact absurd hm (not_meets_zero hapos)
    · exact Nat.find_min' hP ⟨hm0, meets_trans hna hm⟩
  · exact meets_one_reach (meets_trans (show MeetsOrbit 1 a from ⟨i, 0, by simpa using hi⟩)
      (meets_symm hna))

/-- **Rate floor.** A component minimum `a ≥ 5` with `2^k ≤ a < 2^{k+1}` gives
`1/(34A·2^k) < d̲(Ex(2^k))`. -/
theorem compMin_rate_floor {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {a k : ℕ}
    (h : CompMin a) (h5 : 5 ≤ a) (hlo : 2 ^ k ≤ a) (hhi : a < 2 ^ (k + 1)) :
    1 / (34 * A * 2 ^ k) <
      liminf (positiveStartsFraction (fun n => ∀ t, 2 ^ k ≤ collatzStep^[t] n)) atTop := by
  have hb := component_escape_budget hA {a} (2 ^ k) (by
    intro b hb; rw [mem_singleton] at hb; subst hb; exact ⟨h, h5, hlo⟩)
  rw [sum_singleton] at hb
  refine lt_of_lt_of_le ?_ hb
  have hA0 := hA.1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hhi' : (a : ℝ) < 2 * 2 ^ k := by
    have : (a : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
    simpa [pow_succ, mul_comm] using this
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith

/-- **The Ex-rate closer.** Verification below `2^K` (`K ≥ 3`) and
`d̲(Ex(2^k)) ≤ 1/(34A·2^k)` for all `k ≥ K` imply both open steps. -/
theorem exrate_closer {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) (K : ℕ) (hK : 3 ≤ K)
    (hver : ∀ n, 0 < n → n < 2 ^ K → reachesTarget 1 n)
    (hrate : ∀ k, K ≤ k →
      liminf (positiveStartsFraction (fun n => ∀ t, 2 ^ k ≤ collatzStep^[t] n)) atTop ≤
        1 / (34 * A * 2 ^ k)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine open_steps_of_collatz fun n hn => ?_
  by_contra hr
  obtain ⟨a, ha, -, har⟩ := exists_compMin_of_not_reach hn hr
  have hKa : 2 ^ K ≤ a := by
    by_contra hlt
    exact har (hver a ha.1 (by omega))
  have h8 : 8 ≤ 2 ^ K := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have ha0 : a ≠ 0 := by omega
  have hlo : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha0
  have hhi : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hk : K ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by norm_num) hKa
  have := compMin_rate_floor hA ha (by omega) hlo hhi
  linarith [hrate _ hk]

/-- OL4's form: with `A` from `uniform_cells`, verification below `2^68` and
`d̲(Ex(2^k)) < 2^{−k}/(35A)` for all `k ≥ 68` imply both open steps. -/
theorem exrate_closer_35 :
    ∃ A : ℝ, 0 < A ∧
      ((∀ n, 0 < n → n < 2 ^ 68 → reachesTarget 1 n) →
        (∀ k, 68 ≤ k →
          liminf (positiveStartsFraction (fun n => ∀ t, 2 ^ k ≤ collatzStep^[t] n)) atTop <
            (2 ^ k)⁻¹ / (35 * A)) →
        NoNontrivialCycle ∧ NoDivergentOrbit) := by
  obtain ⟨A, w, hA⟩ := exists_cellConstant
  refine ⟨A, hA.1, fun hver hrate => exrate_closer hA 68 (by norm_num) hver fun k hk => ?_⟩
  have hA0 := hA.1
  refine (hrate k hk).le.trans ?_
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [show ((2 : ℝ) ^ k)⁻¹ / (35 * A) = 1 / (35 * A * 2 ^ k) by field_simp]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

end CollatzConjecture.Ceiling.ExRateCloser

#print axioms CollatzConjecture.Ceiling.ExRateCloser.exists_compMin_of_not_reach
#print axioms CollatzConjecture.Ceiling.ExRateCloser.compMin_rate_floor
#print axioms CollatzConjecture.Ceiling.ExRateCloser.exrate_closer
#print axioms CollatzConjecture.Ceiling.ExRateCloser.exrate_closer_35
