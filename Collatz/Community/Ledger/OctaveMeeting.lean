import Collatz.Community.Ledger.SymbolicFiniteWordMassNow
import Collatz.Community.Ledger.BlockDriftLower

/-!
# Meetings from the octave onwards

Fabian Franz with Astra (ChatGPT). For the pair (n, 3n+2) of n-a9bd8a5d1a.
The equality of counts in distinct_count uses the full original octave,
before any conditions on landings or restarts are imposed.

If the two starts n and 3n+2 agree after k steps and n ≥ 2^k, then
their numbers of odd departures differ by exactly one. Hence their
affine slopes in n agree on the entire residue class modulo 2^k.
No upper bound on the starting value is required.
-/

namespace CollatzConjecture.OctaveMeeting

open SignedPrefixGate Function

/-- Clearing denominators, the normalized endpoint lies between
`x / 2^k` and `x / 2^k + 1/3`, strictly below the latter. -/
theorem endpoint_bounds (k x : ℕ) :
    3 ^ oddCount k x * x ≤ 2 ^ k * shortcutStep^[k] x ∧
    3 * (2 ^ k * shortcutStep^[k] x) < 3 ^ oddCount k x * (3 * x + 2 ^ k) := by
  induction k generalizing x with
  | zero => simp [oddCount]
  | succ k ih =>
    obtain ⟨lo, hi⟩ := ih (shortcutStep x)
    have step : 3 ^ (x % 2) * x ≤ 2 * shortcutStep x ∧
        2 * (3 * shortcutStep x + 2 ^ k) ≤ 3 ^ (x % 2) * (3 * x + 2 ^ k * 2) := by
      have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx
      · rw [TenHalvingMerger.step_of_even hx, hx, pow_zero]
        omega
      · rw [TenHalvingMerger.step_of_odd hx, hx, pow_one]
        omega
    rw [BlockDriftLower.oc_succ, pow_add, iterate_succ_apply, pow_succ]
    set J := oddCount k (shortcutStep x)
    constructor
    · calc
        _ = 3 ^ J * (3 ^ (x % 2) * x) := mul_assoc _ _ _
        _ ≤ 3 ^ J * (2 * shortcutStep x) := Nat.mul_le_mul_left _ step.1
        _ = 2 * (3 ^ J * shortcutStep x) := mul_left_comm _ _ _
        _ ≤ 2 * (2 ^ k * shortcutStep^[k] (shortcutStep x)) := Nat.mul_le_mul_left _ lo
        _ = _ := by ring
    · calc
        _ = 2 * (3 * (2 ^ k * shortcutStep^[k] (shortcutStep x))) := by ring
        _ < 2 * (3 ^ J * (3 * shortcutStep x + 2 ^ k)) := Nat.mul_lt_mul_of_pos_left hi (by decide)
        _ = 3 ^ J * (2 * (3 * shortcutStep x + 2 ^ k)) := mul_left_comm _ _ _
        _ ≤ 3 ^ J * (3 ^ (x % 2) * (3 * x + 2 ^ k * 2)) := Nat.mul_le_mul_left _ step.2
        _ = _ := (mul_assoc _ _ _).symm

/-- Physical equality at date `k` determines the count difference. -/
theorem meeting_count {k n : ℕ} (hn : 2 ^ k ≤ n)
    (hm : shortcutStep^[k] n = shortcutStep^[k] (3 * n + 2)) :
    oddCount k n = oddCount k (3 * n + 2) + 1 := by
  obtain ⟨l₁, u₁⟩ := endpoint_bounds k n
  obtain ⟨l₂, u₂⟩ := endpoint_bounds k (3 * n + 2)
  rw [hm] at l₁ u₁
  set i := oddCount k n
  set j := oddCount k (3 * n + 2)
  have hp : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have lower : j < i := by
    by_contra! h
    have h' : 3 ^ i * (3 * n + 2 ^ k) ≤ 3 * (3 ^ j * (3 * n + 2)) := by
      rw [mul_left_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (by omega)
    exact (Nat.not_le.mpr u₁) (h'.trans (Nat.mul_le_mul_left 3 l₂))
  have upper : i < j + 2 := by
    by_contra! h
    have h' : 3 ^ j * (3 * (3 * n + 2) + 2 ^ k) ≤ 3 * (3 ^ i * n) := by
      calc
        _ ≤ 3 ^ j * (3 ^ 2 * (3 * n)) := Nat.mul_le_mul_left _ (by norm_num; omega)
        _ = 3 ^ (j + 2) * (3 * n) := by rw [pow_add, mul_assoc]
        _ ≤ 3 ^ i * (3 * n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
        _ = _ := mul_left_comm _ _ _
    exact (Nat.not_le.mpr u₂) (h'.trans (Nat.mul_le_mul_left 3 l₁))
  omega

private theorem step_shift (x t : ℕ) :
    shortcutStep (x + 2 * t) = shortcutStep x + 3 ^ (x % 2) * t := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · rw [TenHalvingMerger.step_of_even (w := x + 2 * t) (by omega),
      TenHalvingMerger.step_of_even hx, hx, pow_zero]
    omega
  · rw [TenHalvingMerger.step_of_odd (w := x + 2 * t) (by omega),
      TenHalvingMerger.step_of_odd hx, hx, pow_one]
    omega

/-- A full residue-period shift keeps the first k parities fixed. -/
theorem iterate_shift (k x t : ℕ) :
    shortcutStep^[k] (x + 2 ^ k * t) =
      shortcutStep^[k] x + 3 ^ oddCount k x * t := by
  induction k generalizing x t with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [iterate_succ_apply, iterate_succ_apply, BlockDriftLower.oc_succ,
      show 2 ^ (k + 1) * t = 2 * (2 ^ k * t) by rw [pow_succ]; ring,
      step_shift, mul_left_comm (3 ^ (x % 2)), ih, pow_add, mul_assoc]

/-- Once the counts differ by one, the two slopes coincide. -/
theorem lift_meeting_mul {k n : ℕ} (hn : 2 ^ k ≤ n)
    (hm : shortcutStep^[k] n = shortcutStep^[k] (3 * n + 2)) (t : ℕ) :
    shortcutStep^[k] (n + 2 ^ k * t) = shortcutStep^[k] (3 * (n + 2 ^ k * t) + 2) := by
  rw [show 3 * (n + 2 ^ k * t) + 2 = 3 * n + 2 + 2 ^ k * (3 * t) by ring,
    iterate_shift, iterate_shift, hm, meeting_count hn hm, pow_succ, mul_assoc]

theorem lift_meeting {k n : ℕ} (hn : 2 ^ k ≤ n)
    (hm : shortcutStep^[k] n = shortcutStep^[k] (3 * n + 2)) :
    shortcutStep^[k] (n + 2 ^ k) = shortcutStep^[k] (3 * (n + 2 ^ k) + 2) := by
  simpa only [mul_one] using lift_meeting_mul hn hm 1

end CollatzConjecture.OctaveMeeting

namespace CollatzConjecture.OctaveMeeting

open Function Finset SymbolicAffineFairBits SymbolicFiniteWordMassNow
open SymbolicAffineMerger (step)

/-- The signed shortcut restricts to the project's shortcut on naturals. -/
theorem step_cast (k n : ℕ) :
    step^[k] (n : ℤ) = (shortcutStep^[k] n : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, step, shortcutStep]
    simp only [Nat.even_iff]
    split_ifs <;> omega

private theorem cast_meeting (k n : ℕ) :
    step^[k] (n : ℤ) = step^[k] (other (1,2) (n : ℤ)) ↔
    shortcutStep^[k] n = shortcutStep^[k] (3 * n + 2) := by
  rw [show other (1,2) (n : ℤ) = ((3 * n + 2 : ℕ) : ℤ) by simp [other],
    step_cast, step_cast, Nat.cast_inj]

/-- No accidental equal-time meetings for this pair once n ≥ 2^k.
A meeting at date k forces a second on the adjacent lift. -/
theorem meeting_iff_absorbed {n : ℕ} {w : List Bool} (hn : 2 ^ w.length ≤ n)
    (hf : follows (1,2) (n : ℤ) w) :
    shortcutStep^[w.length] n = shortcutStep^[w.length] (3 * n + 2) ↔
    trace (1,2) w = (0,0) := by
  constructor
  · intro hm
    apply trace_absorbs _ _ _ hf ((cast_meeting _ _).mpr hm)
    have hh := (cast_meeting _ _).mpr (lift_meeting hn hm)
    push_cast at hh
    exact hh
  · intro hab
    apply (cast_meeting _ _).mp
    have hp := terminal_pair _ _ _ hf
    rw [hab] at hp
    simp only [other, pow_zero, one_mul, add_zero] at hp
    rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> exact h₁.trans h₂.symm

def octave (k : ℕ) : Finset ℕ := Ico (2 ^ k) (2 ^ (k + 1))
def distinctRows (k : ℕ) : Finset ℕ :=
  (octave k).filter fun n => shortcutStep^[k] n ≠ shortcutStep^[k] (3*n+2)

noncomputable def code (k n : ℕ) : List Bool :=
  Classical.choose (word_exists (1,2) (n : ℤ) k)

theorem code_spec (k n : ℕ) : (code k n).length = k ∧ follows (1,2) (n : ℤ) (code k n) :=
  Classical.choose_spec (word_exists (1,2) (n : ℤ) k)

theorem code_injective (k : ℕ) : Set.InjOn (code k) (octave k) := by
  intro x hx y hy hxy
  obtain ⟨hx₁, hx₂⟩ := mem_Ico.mp hx
  obtain ⟨hy₁, hy₂⟩ := mem_Ico.mp hy
  rw [pow_succ] at hx₂ hy₂
  obtain ⟨hw, hxf⟩ := code_spec k x
  have hyf := (code_spec k y).2
  rw [← hxy] at hyf
  obtain ⟨r, hr⟩ := word_cylinder (1,2) (code k x)
  obtain ⟨u, hu⟩ := (hr x).mp hxf
  obtain ⟨v, hv⟩ := (hr y).mp hyf
  rw [hw, show (2:ℤ)^k = ((2^k : ℕ) : ℤ) by push_cast; rfl] at hu hv
  rcases lt_trichotomy u v with h | h | h
  · have := mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega)
      (show (0:ℤ) ≤ ((2^k : ℕ) : ℤ) by positivity)
    rw [mul_add, mul_one] at this
    omega
  · rw [h] at hu
    omega
  · have := mul_le_mul_of_nonneg_left (show v+1 ≤ u by omega)
      (show (0:ℤ) ≤ ((2^k : ℕ) : ℤ) by positivity)
    rw [mul_add, mul_one] at this
    omega

theorem octave_words (k : ℕ) : (octave k).image (code k) = words k := by
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨n, _, rfl⟩ := mem_image.mp hw
    exact (mem_words _ _).mpr (code_spec k n).1
  · rw [card_image_of_injOn (code_injective k), words_card, octave, Nat.card_Ico, pow_succ]
    omega

/-- A complete octave counts actual unequal endpoints exactly, with no residual
term for isolated meetings. -/
theorem distinct_count (k : ℕ) : (distinctRows k).card = (badWords (1,2) k).card := by
  have he : (distinctRows k).image (code k) = badWords (1,2) k := by
    rw [badWords, ← octave_words]
    ext w
    constructor
    · intro hw
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hw
      obtain ⟨ho, hd⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_image_of_mem _ ho, ?_⟩
      obtain ⟨hw, hf⟩ := code_spec k n
      have hm := meeting_iff_absorbed (by rw [hw]; exact (mem_Ico.mp ho).1) hf
      rw [hw] at hm
      exact mt hm.mpr hd
    · intro hw
      obtain ⟨hi, hb⟩ := mem_filter.mp hw
      obtain ⟨n, ho, rfl⟩ := mem_image.mp hi
      obtain ⟨hw, hf⟩ := code_spec k n
      have hm := meeting_iff_absorbed (by rw [hw]; exact (mem_Ico.mp ho).1) hf
      rw [hw] at hm
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ho, mt hm.mp hb⟩)
  rw [← he, distinctRows, card_image_of_injOn ((code_injective k).mono (filter_subset _ _))]

/-- Exact survival mass at the octave boundary, before selection. -/
theorem distinct_mass (k : ℕ) :
    ((distinctRows k).card : ℝ) / (2 : ℝ)^k =
      SymbolicSurvivalDirectNow.surv SymbolicSurvivalDirectNow.absorb k (1,2) := by
  rw [distinct_count]
  exact bad_mass k (1,2)

/-- Transfer the sharp symbolic count to the actual unequal rows.
This gives no further power saving inside the remaining rows. -/
theorem sharp_octave :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k →
      c / Real.sqrt (k : ℝ) ≤ ((distinctRows k).card : ℝ) / (2 : ℝ)^k ∧
      ((distinctRows k).card : ℝ) / (2 : ℝ)^k ≤
        SymbolicMergerTailNow.C (1,2) / Real.sqrt (k : ℝ) := by
  simpa only [distinct_count] using sharp_count (1,2) (by decide)

end CollatzConjecture.OctaveMeeting
