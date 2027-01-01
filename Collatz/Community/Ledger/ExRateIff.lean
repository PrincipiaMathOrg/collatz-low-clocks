import Collatz.Reduction
import Collatz.Community.Ledger.PermanentAtomMassFloor

/-!
# The Ex rate is the statement "every orbit drops below 2^K" (ex-rate-worlds)

`Ex Y n := ∀ t, Y ≤ T^t n`. For any `c` with `0 ≤ c` and `2·A·c < 1`:

* `exists_permanent_unit`: an orbit staying `≥ Y` contains a permanent odd unit `m ≥ Y`;
* `rate_iff_fall`: `(∀ k ≥ K, d̲(Ex(2^k)) ≤ c/2^k) ↔ (∀ n > 0, ∃ t, T^t n < 2^K)`
  (via the landed `atom_mass_floor`);
* `exrate_closer_iff`: verification below `2^K` plus the rate ↔ Collatz ↔ the two steps.
-/

namespace CollatzConjecture.Ceiling.ExRateIff

open Filter Topology Function
open CollatzConjecture
open CollatzConjecture.Ceiling.UniformLandingFloor
open CollatzConjecture.Ceiling.PermanentAtomMassFloor

def Ex (Y n : ℕ) : Prop := ∀ t, Y ≤ collatzStep^[t] n

lemma step_def (x : ℕ) : collatzStep x = if Even x then x / 2 else 3 * x + 1 := rfl

lemma not_three_step {x : ℕ} (h : ¬3 ∣ x) : ¬3 ∣ collatzStep x := by
  rw [step_def]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he; omega
  · omega

lemma not_three_iterate {x : ℕ} (h : ¬3 ∣ x) (t : ℕ) : ¬3 ∣ collatzStep^[t] x := by
  induction t with
  | zero => simpa using h
  | succ t ih => rw [iterate_succ_apply']; exact not_three_step ih

lemma pos_iterate {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < collatzStep^[t] x := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    rw [iterate_succ_apply', step_def]
    split_ifs with he
    · obtain ⟨k, hk⟩ := he; omega
    · omega

/-- An orbit that stays `≥ Y` contains a permanent odd unit `m ≥ Y`. -/
theorem exists_permanent_unit {Y n : ℕ} (hn : 0 < n) (hE : Ex Y n) :
    ∃ m, Odd m ∧ ¬3 ∣ m ∧ PermanentAtom m ∧ Y ≤ m := by
  classical
  obtain ⟨t, ho, -⟩ := odd_below n hn
  set x := collatzStep^[t] n with hx
  have h3 : ¬3 ∣ collatzStep x := by
    rw [step_def, ite_eq_right_iff.mpr (fun h => absurd h (Nat.not_even_iff_odd.mpr ho))]; omega
  set n' := collatzStep x with hn'
  have hP : ∃ v, ∃ s, collatzStep^[s] n' = v := ⟨n', 0, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hP
  set m := Nat.find hP with hm
  have hn'n : ∀ i, collatzStep^[i] n' = collatzStep^[i + 1 + t] n := by
    intro i
    rw [hn', hx, ← iterate_succ_apply' collatzStep t n, ← iterate_add_apply,
      show i + (t + 1) = i + 1 + t by omega]
  have hperm : PermanentAtom m := by
    intro i
    have : collatzStep^[i] m = collatzStep^[i + s] n' := by
      rw [iterate_add_apply, hs]
    rw [this]
    exact Nat.find_min' hP ⟨i + s, rfl⟩
  have hpos : 0 < m := by
    rw [← hs]; exact pos_iterate (by have := hn'n 0; simp only [iterate_zero, id] at this; rw [this]; exact pos_iterate hn _) s
  refine ⟨m, ?_, ?_, hperm, ?_⟩
  · by_contra he
    rw [Nat.not_odd_iff_even] at he
    have h1 := hperm 1
    rw [iterate_one, step_def, ite_eq_left_iff.mpr (fun h => absurd he h)] at h1
    omega
  · rw [← hs]; exact not_three_iterate h3 s
  · rw [← hs, hn'n]; exact hE _

lemma fraction_nonneg' (P : ℕ → Prop) (N : ℕ) : 0 ≤ positiveStartsFraction P N := by
  unfold positiveStartsFraction; positivity

/-- **Ex rate ⇔ every orbit drops below `2^K`**, for any rate constant `c < 1/(2A)`. -/
theorem rate_iff_fall {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) (K : ℕ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : 2 * A * c < 1) :
    (∀ k, K ≤ k → liminf (positiveStartsFraction (Ex (2 ^ k))) atTop ≤ c / 2 ^ k) ↔
      ∀ n, 0 < n → ∃ t, collatzStep^[t] n < 2 ^ K := by
  classical
  constructor
  · intro hrate n hn
    by_contra hno
    push Not at hno
    obtain ⟨m, ho, h3, hp, hKm⟩ := exists_permanent_unit hn (Y := 2 ^ K) hno
    have hm0 : m ≠ 0 := by have := ho.pos; omega
    set k := Nat.log 2 m
    have hlo : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm0
    have hhi : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hk : K ≤ k := Nat.le_log_of_pow_le (by norm_num) hKm
    have floor := (atom_mass_floor hA ho h3 hp).2
    have mono : liminf (positiveStartsFraction (OrbitMinIs m)) atTop ≤
        liminf (positiveStartsFraction (Ex (2 ^ k))) atTop :=
      liminf_le_liminf
        (Eventually.of_forall fun N =>
          fraction_mono (fun n hn => fun t => le_trans hlo (hn.2 t)) N)
        (isBoundedUnder_of ⟨0, fun N => fraction_nonneg' _ N⟩)
        (isCoboundedUnder_ge_of_le atTop fun N => fraction_le_one _ N)
    have key := floor.trans (mono.trans (hrate k hk))
    have Apos := hA.1
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hmR : (m : ℝ) < 2 * 2 ^ k := by
      have : (m : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
      simpa [pow_succ, mul_comm] using this
    have hm0R : (0 : ℝ) < m := by exact_mod_cast ho.pos
    rw [div_le_div_iff₀ (by positivity) h2k] at key
    -- key : 1 * 2^k ≤ c * (A * m)
    nlinarith [mul_le_mul_of_nonneg_left hmR.le (mul_nonneg hc0 Apos.le)]
  · intro hfall k hk
    have hz : ∀ N, positiveStartsFraction (Ex (2 ^ k)) N = 0 := by
      intro N
      unfold positiveStartsFraction
      rw [Finset.filter_false_of_mem]
      · simp
      · intro j _ hj
        obtain ⟨t, ht⟩ := hfall (j + 1) (by omega)
        have := hj t
        have : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        omega
    rw [show positiveStartsFraction (Ex (2 ^ k)) = fun _ => (0 : ℝ) from funext hz,
      liminf_const]
    positivity

/-- **The Ex-rate closer is an equivalence.** For `1 ≤ K` and any `c` with `2Ac < 1`
(e.g. `c = 1/(34A)`): verification below `2^K` plus the rate holds iff every positive start
reaches `1`, iff `NoNontrivialCycle ∧ NoDivergentOrbit`. -/
theorem exrate_closer_iff {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {K : ℕ}
    (hK : 1 ≤ K) {c : ℝ} (hc0 : 0 ≤ c) (hc : 2 * A * c < 1) :
    ((∀ n, 0 < n → n < 2 ^ K → reachesTarget 1 n) ∧
        (∀ k, K ≤ k → liminf (positiveStartsFraction (Ex (2 ^ k))) atTop ≤ c / 2 ^ k)) ↔
      (NoNontrivialCycle ∧ NoDivergentOrbit) := by
  rw [rate_iff_fall hA K hc0 hc]
  constructor
  · rintro ⟨hver, hfall⟩
    refine open_steps_of_collatz fun n hn => ?_
    obtain ⟨t, ht⟩ := hfall n hn
    obtain ⟨i, hi⟩ := hver _ (pos_iterate hn t) ht
    exact ⟨i + t, by rw [iterate_add_apply, hi]⟩
  · rintro ⟨hc', hd⟩
    have hr := collatz_of_open_steps hc' hd
    have h2 : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    exact ⟨fun n hn _ => hr n hn, fun n hn => by
      obtain ⟨i, hi⟩ := hr n hn; exact ⟨i, by omega⟩⟩

/-- The `34A` instance (the constant of the landed `exrate_closer`). -/
theorem exrate34_iff {A : ℝ} {w : ℕ → ℕ → ℝ} (hA : CellConstant A w) {K : ℕ} (hK : 1 ≤ K) :
    ((∀ n, 0 < n → n < 2 ^ K → reachesTarget 1 n) ∧
        (∀ k, K ≤ k → liminf (positiveStartsFraction (Ex (2 ^ k))) atTop ≤
          1 / (34 * A * 2 ^ k))) ↔
      (NoNontrivialCycle ∧ NoDivergentOrbit) := by
  have Apos := hA.1
  have e : ∀ k : ℕ, 1 / (34 * A * 2 ^ k) = (1 / (34 * A)) / 2 ^ k := by
    intro k; field_simp
  simp only [e]
  exact exrate_closer_iff hA hK (by positivity) (by field_simp; norm_num)

end CollatzConjecture.Ceiling.ExRateIff

#print axioms CollatzConjecture.Ceiling.ExRateIff.rate_iff_fall
#print axioms CollatzConjecture.Ceiling.ExRateIff.exrate_closer_iff
#print axioms CollatzConjecture.Ceiling.ExRateIff.exrate34_iff
