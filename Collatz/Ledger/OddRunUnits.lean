import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.LastExit

/-!
# Shifted heights at the ends of odd runs

An odd run followed by a run of divisions gives an additive equation for
the two shifted odd heights. A finite bound for the corresponding unit
equation can be used as an explicit hypothesis.
-/

namespace CollatzConjecture

open Function

/-- During an even prefix the state is divided by the corresponding power of two. -/
theorem shortcutIterate_mul_of_allEven {f n : ℕ}
    (h : ∀ j < f, Even (shortcutStep^[j] n)) :
    2 ^ f * shortcutStep^[f] n = n := by
  induction f with
  | zero => simp
  | succ f ih =>
    let y := shortcutStep^[f] n
    have hy : Even y := h f (by omega)
    have hstep : 2 * shortcutStep y = y := by
      rw [shortcutStep, ite_eq_left hy]
      have hmod := Nat.even_iff.mp hy
      omega
    calc
      2 ^ (f + 1) * shortcutStep^[f + 1] n = 2 ^ f * (2 * shortcutStep y) := by
        rw [pow_succ, iterate_succ_apply']
        change 2 ^ f * 2 * shortcutStep y = _
        ring
      _ = 2 ^ f * y := by rw [hstep]
      _ = n := ih (fun j hj => h j (by omega))

/-- The exact additive equation across an odd run and its following halving run. -/
theorem shifted_odd_run_even_bridge {x r t : ℕ}
    (hodd : AllOddShortcutPrefix r x)
    (heven : ∀ j < t, Even (shortcutStep^[r + j] x)) :
    ∃ u : ℕ, 0 < u ∧
      x + 1 = 2 ^ r * u ∧
      3 ^ r * u + 2 ^ t = 2 ^ t * (shortcutStep^[r + t] x + 1) + 1 := by
  let y := shortcutStep^[r] x
  have hy : 2 ^ r * (y + 1) = 3 ^ r * (x + 1) := shortcutIterate_add_one_of_allOdd hodd
  have hcop : Nat.Coprime ((2 : ℕ) ^ r) ((3 : ℕ) ^ r) :=
    ((by decide : Nat.Coprime 2 3).pow_left r).pow_right r
  obtain ⟨u, hu⟩ := hcop.dvd_of_dvd_mul_left (show 2 ^ r ∣ 3 ^ r * (x + 1) by
    rw [← hy]
    exact dvd_mul_right _ _)
  have hprod : 2 ^ r * (y + 1) = 2 ^ r * (3 ^ r * u) := by rw [hy, hu]; ring
  have hyu : y + 1 = 3 ^ r * u := Nat.mul_left_cancel (by positivity) hprod
  have ht : 2 ^ t * shortcutStep^[r + t] x = y := by
    rw [Nat.add_comm r t, iterate_add_apply]
    apply shortcutIterate_mul_of_allEven
    intro j hj
    have h := heven j hj
    rwa [Nat.add_comm r j, iterate_add_apply] at h
  refine ⟨u, Nat.pos_of_ne_zero fun h => by simp [h] at hu, hu, ?_⟩
  rw [mul_add, mul_one, ht, ← hyu]
  omega

/-- Common odd factors of consecutive shifted run starts divide the correction
from the intervening halving run. -/
theorem common_shifted_run_factor_dvd {x r t m : ℕ}
    (hodd : AllOddShortcutPrefix r x)
    (heven : ∀ j < t, Even (shortcutStep^[r + j] x))
    (hm : Nat.Coprime m 2) (h₀ : m ∣ x + 1)
    (h₁ : m ∣ shortcutStep^[r + t] x + 1) :
    m ∣ 2 ^ t - 1 := by
  obtain ⟨u, _, hx, h⟩ := shifted_odd_run_even_bridge hodd heven
  have hu : m ∣ u := (hm.pow_right r).dvd_of_dvd_mul_left (by rwa [← hx])
  have ha : m ∣ 3 ^ r * u := hu.trans (dvd_mul_left _ _)
  have hb : m ∣ 2 ^ t * (shortcutStep^[r + t] x + 1) := h₁.trans (dvd_mul_left _ _)
  have htwo : 0 < (2 : ℕ) ^ t := by positivity
  have hab : 3 ^ r * u + (2 ^ t - 1) = 2 ^ t * (shortcutStep^[r + t] x + 1) := by omega
  apply (Nat.dvd_add_iff_right ha).mpr
  rwa [hab]

/-- The additive part of a shortcut path in the shifted coordinate `x + 1`. -/
def shortcutShiftedCorrection : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => 2 * shortcutShiftedCorrection k (shortcutStep x) +
      if Even x then shortcutSlope k (shortcutStep x) else 0

private theorem shortcut_shifted_step (x : ℕ) :
    2 * (shortcutStep x + 1) =
      (if Even x then 1 else 3) * (x + 1) + (if Even x then 1 else 0) := by
  by_cases he : Even x
  · have hmod := Nat.even_iff.mp he
    simp only [shortcutStep, ite_eq_left he, one_mul]
    omega
  · have hmod : x % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
    simp only [shortcutStep, ite_eq_right he, Nat.add_zero]
    omega

/-- The slope and shifted correction give the exact endpoint on any finite shortcut path. -/
theorem shortcutShifted_affine (k x : ℕ) :
    2 ^ k * (shortcutStep^[k] x + 1) =
      shortcutSlope k x * (x + 1) + shortcutShiftedCorrection k x := by
  induction k generalizing x with
  | zero => simp [shortcutSlope, shortcutShiftedCorrection]
  | succ k ih =>
    let y := shortcutStep x
    calc
      2 ^ (k + 1) * (shortcutStep^[k + 1] x + 1) =
          2 * (2 ^ k * (shortcutStep^[k] y + 1)) := by
        rw [pow_succ, iterate_succ_apply]
        change 2 ^ k * 2 * (shortcutStep^[k] y + 1) = _
        ring
      _ = shortcutSlope k y * (2 * (y + 1)) + 2 * shortcutShiftedCorrection k y := by
        rw [ih y]
        ring
      _ = _ := by
        dsimp only [y]
        rw [shortcut_shifted_step]
        by_cases he : Even x <;> simp [shortcutSlope, shortcutShiftedCorrection, he] <;> ring

/-- A shifted correction is positive exactly on paths with an even input. -/
theorem shortcutShiftedCorrection_pos_iff (k x : ℕ) :
    0 < shortcutShiftedCorrection k x ↔ ∃ j < k, Even (shortcutStep^[j] x) := by
  induction k generalizing x with
  | zero => simp [shortcutShiftedCorrection]
  | succ k ih =>
    have h :
        (∃ j < k + 1, Even (shortcutStep^[j] x)) ↔
          Even x ∨ ∃ j < k, Even (shortcutStep^[j] (shortcutStep x)) := by
      constructor
      · rintro ⟨j, hj, hjEven⟩
        cases j with
        | zero => exact .inl (by simpa only [iterate_zero_apply] using hjEven)
        | succ j =>
          exact .inr ⟨j, by omega, by simpa only [iterate_succ_apply] using hjEven⟩
      · rintro (he | ⟨j, hj, hjEven⟩)
        · exact ⟨0, by omega, by simpa only [iterate_zero_apply] using he⟩
        · exact ⟨j + 1, by omega, by simpa only [iterate_succ_apply] using hjEven⟩
    rw [h, ← ih, shortcutShiftedCorrection]
    have hs := shortcutSlope_pos k (shortcutStep x)
    by_cases he : Even x
    · have hp : 0 < 2 * shortcutShiftedCorrection k (shortcutStep x) +
          shortcutSlope k (shortcutStep x) := by omega
      simpa [he] using hp
    · simp [he]

/-- Between shifted endpoints separated by an even step, every common factor
divides a positive offset smaller than three to the full shortcut clock. -/
theorem common_shifted_factor_le_correction {x k m : ℕ}
    (he : ∃ j < k, Even (shortcutStep^[j] x))
    (h₀ : m ∣ x + 1) (h₁ : m ∣ shortcutStep^[k] x + 1) :
    m ≤ shortcutShiftedCorrection k x ∧ shortcutShiftedCorrection k x < 3 ^ k := by
  have hleft : m ∣ 2 ^ k * (shortcutStep^[k] x + 1) := h₁.trans (dvd_mul_left _ _)
  have hright : m ∣ shortcutSlope k x * (x + 1) := h₀.trans (dvd_mul_left _ _)
  rw [shortcutShifted_affine] at hleft
  have hdiv := (Nat.dvd_add_iff_right hright).mpr hleft
  refine ⟨Nat.le_of_dvd ((shortcutShiftedCorrection_pos_iff k x).2 he) hdiv, ?_⟩
  have hbound := (shortcutIterate_add_one_bounds k x).2
  have hpos := shortcutSlope_pos k x
  rw [shortcutShifted_affine, mul_add, mul_one] at hbound
  omega

/-- Every prime factor of the indicated height belongs to the given finite set. -/
def ShiftedRunPrimeSupport (P : Finset ℕ) (a : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P

private theorem shiftedRunPrimeSupport_mul {P : Finset ℕ} {a b : ℕ}
    (ha : ShiftedRunPrimeSupport P a) (hb : ShiftedRunPrimeSupport P b) :
    ShiftedRunPrimeSupport P (a * b) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact ha p hp h
  · exact hb p hp h

private theorem shiftedRunPrimeSupport_prime_pow {P : Finset ℕ} {a : ℕ}
    (ha : a.Prime) (haP : a ∈ P) (k : ℕ) : ShiftedRunPrimeSupport P (a ^ k) := by
  intro p hp hd
  have h := (Nat.prime_dvd_prime_iff_eq hp ha).mp (hp.dvd_of_dvd_pow hd)
  exact h.symm ▸ haP

/-- An explicit finite-height bound for the positive unit equation bounds the
initial height whenever both shifted endpoints have the prescribed prime support. -/
theorem shiftedHeight_le_of_odd_run_unit_bound {P : Finset ℕ} {x r t B : ℕ}
    (h₂ : 2 ∈ P) (h₃ : 3 ∈ P)
    (hbound : ∀ a b c : ℕ, 1 < a → 1 < b → ShiftedRunPrimeSupport P a →
      ShiftedRunPrimeSupport P b → ShiftedRunPrimeSupport P c → a + b = c + 1 → a ≤ B)
    (hr : 0 < r) (ht : 0 < t)
    (hodd : AllOddShortcutPrefix r x)
    (heven : ∀ j < t, Even (shortcutStep^[r + j] x))
    (h₀ : ShiftedRunPrimeSupport P (x + 1))
    (h₁ : ShiftedRunPrimeSupport P (shortcutStep^[r + t] x + 1)) :
    x + 1 ≤ B := by
  obtain ⟨u, hu, hx, heq⟩ := shifted_odd_run_even_bridge hodd heven
  have huP : ShiftedRunPrimeSupport P u := by
    intro p hp hd
    apply h₀ p hp (hd.trans _)
    rw [hx]
    exact dvd_mul_left _ _
  have ha := shiftedRunPrimeSupport_mul (shiftedRunPrimeSupport_prime_pow Nat.prime_three h₃ r) huP
  have hb := shiftedRunPrimeSupport_prime_pow Nat.prime_two h₂ t
  have hc := shiftedRunPrimeSupport_mul hb h₁
  have hthree : 3 ≤ (3 : ℕ) ^ r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ r by omega)
  have htwo : 2 ≤ (2 : ℕ) ^ t := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ t by omega)
  have hgrowth : 3 ^ r ≤ 3 ^ r * u := Nat.le_mul_of_pos_right _ hu
  rw [hx]
  exact (Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : 2 ≤ 3) r)).trans
    (hbound _ _ _ (by omega) (by omega) ha hb hc heq)

private theorem shortcutIterate_pos {x : ℕ} (hx : 0 < x) (j : ℕ) :
    0 < shortcutStep^[j] x := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [iterate_succ_apply', shortcutStep]
    split_ifs with he
    · have hmod := Nat.even_iff.mp he
      omega
    · omega

private theorem exists_even_shortcutIterate (x : ℕ) : ∃ i, Even (shortcutStep^[i] x) := by
  by_contra h
  have heq := shortcutIterate_add_one_of_allOdd (f := x + 1) (n := x)
    (fun j _ he => h ⟨j, he⟩)
  have hcop : Nat.Coprime ((2 : ℕ) ^ (x + 1)) ((3 : ℕ) ^ (x + 1)) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hd : (2 : ℕ) ^ (x + 1) ∣ x + 1 :=
    hcop.dvd_of_dvd_mul_left ⟨shortcutStep^[x + 1] x + 1, heq.symm⟩
  exact (x + 1).lt_two_pow_self.not_ge (Nat.le_of_dvd (by omega) hd)

private theorem exists_even_prefix_until_odd {x : ℕ} (hx : 0 < x) (he : Even x) :
    ∃ t, 0 < t ∧ (∀ j < t, Even (shortcutStep^[j] x)) ∧ ¬Even (shortcutStep^[t] x) := by
  have hex : ∃ i, ¬Even (shortcutStep^[i] x) := by
    by_contra! h
    have heq := shortcutIterate_mul_of_allEven (f := x) (n := x) (fun j _ => h j)
    exact x.lt_two_pow_self.not_ge (Nat.le_of_dvd hx ⟨_, heq.symm⟩)
  let t := Nat.find hex
  have hs : ¬Even (shortcutStep^[t] x) := Nat.find_spec hex
  have ht : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    rw [hz, iterate_zero_apply] at hs
    exact hs he
  refine ⟨t, ht, ?_, hs⟩
  intro j hj
  by_contra h
  exact (not_le_of_gt hj) (Nat.find_min' hex h)

/-- The odd run from an odd positive start and its following halving run both terminate. -/
theorem exists_maximal_odd_then_even {x : ℕ} (hx : 0 < x) (ho : ¬Even x) :
    ∃ r t, 0 < r ∧ 0 < t ∧ AllOddShortcutPrefix r x ∧
      (∀ j < t, Even (shortcutStep^[r + j] x)) ∧ ¬Even (shortcutStep^[r + t] x) := by
  let hex := exists_even_shortcutIterate x
  let r := Nat.find hex
  have hrEven : Even (shortcutStep^[r] x) := Nat.find_spec hex
  have hr : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    rw [hz, iterate_zero_apply] at hrEven
    exact ho hrEven
  obtain ⟨t, ht, hEven, hOdd⟩ := exists_even_prefix_until_odd (shortcutIterate_pos hx r) hrEven
  refine ⟨r, t, hr, ht, ?_, ?_, ?_⟩
  · intro j hj he
    exact (not_le_of_gt hj) (Nat.find_min' hex he)
  · intro j hj
    rw [Nat.add_comm r j, iterate_add_apply]
    exact hEven j hj
  · rwa [Nat.add_comm r t, iterate_add_apply]

/-- Even-to-odd transitions occur arbitrarily late in every positive shortcut orbit. -/
theorem exists_shortcut_even_to_odd_after {x : ℕ} (hx : 0 < x) (N : ℕ) :
    ∃ i, N ≤ i ∧ Even (shortcutStep^[i] x) ∧ ¬Even (shortcutStep^[i + 1] x) := by
  obtain ⟨j, hj⟩ := exists_even_shortcutIterate (shortcutStep^[N] x)
  let e := j + N
  have he : Even (shortcutStep^[e] x) := by
    simpa only [e, iterate_add_apply] using hj
  obtain ⟨t, ht, hEven, hOdd⟩ := exists_even_prefix_until_odd (shortcutIterate_pos hx e) he
  let i := t - 1 + e
  have hi : i + 1 = t + e := by dsimp [i]; omega
  refine ⟨i, by dsimp [i, e]; omega, ?_, ?_⟩
  · rw [show i = t - 1 + e from rfl, iterate_add_apply]
    exact hEven _ (by omega)
  · rwa [hi, iterate_add_apply]

/-- Under the explicit unit equation bound, eventual fixed prime support of the
shifted starts of successive odd runs implies boundedness of the ordinary orbit. -/
theorem ordinaryOrbit_bounded_of_supported_odd_run_starts {P : Finset ℕ} {x B : ℕ}
    (h₂ : 2 ∈ P) (h₃ : 3 ∈ P)
    (hbound : ∀ a b c : ℕ, 1 < a → 1 < b → ShiftedRunPrimeSupport P a →
      ShiftedRunPrimeSupport P b → ShiftedRunPrimeSupport P c → a + b = c + 1 → a ≤ B)
    (hx : 0 < x)
    (hsupport : ∃ J, ∀ i ≥ J, Even (shortcutStep^[i] x) → ¬Even (shortcutStep^[i + 1] x) →
      ShiftedRunPrimeSupport P (shortcutStep^[i + 1] x + 1)) :
    ∃ K, ∀ i, collatzStep^[i] x ≤ K := by
  have hShort : ∃ K, ∀ i, shortcutStep^[i] x ≤ K := by
    by_contra! hUnbounded
    obtain ⟨J, hSupp⟩ := hsupport
    obtain ⟨j, _, hlast⟩ := exists_last_visit_of_unbounded (f := shortcutStep)
      (le_max_left x B) hUnbounded
    obtain ⟨i, hi, he, ho⟩ := exists_shortcut_even_to_odd_after hx (max J (j + 1))
    let y := shortcutStep^[i + 1] x
    obtain ⟨r, t, hr, ht, hOdd, hEven, hEnd⟩ :=
      exists_maximal_odd_then_even (shortcutIterate_pos hx (i + 1)) ho
    have hs₀ : ShiftedRunPrimeSupport P (y + 1) := hSupp i ((le_max_left J _).trans hi) he ho
    have hprev := hEven (t - 1) (by omega)
    have heq₀ : r + (t - 1) + (i + 1) = i + r + t := by omega
    have heq₁ : r + t + (i + 1) = i + r + t + 1 := by omega
    have heven : Even (shortcutStep^[i + r + t] x) := by
      change Even (shortcutStep^[r + (t - 1)] (shortcutStep^[i + 1] x)) at hprev
      rwa [← iterate_add_apply, heq₀] at hprev
    have hend : shortcutStep^[r + t] y = shortcutStep^[i + r + t + 1] x := by
      change shortcutStep^[r + t] (shortcutStep^[i + 1] x) = _
      rw [← iterate_add_apply, heq₁]
    have hs₁ : ShiftedRunPrimeSupport P (shortcutStep^[r + t] y + 1) := by
      rw [hend]
      exact hSupp (i + r + t) (by omega) heven (by rwa [hend] at hEnd)
    have hy := shiftedHeight_le_of_odd_run_unit_bound h₂ h₃ hbound hr ht hOdd hEven hs₀ hs₁
    have hl : max x B < y := hlast _ (by omega)
    have hBX : B ≤ max x B := le_max_right _ _
    omega
  obtain ⟨K, hK⟩ := hShort
  refine ⟨max x (3 * K + 1), ?_⟩
  intro i
  induction i with
  | zero => exact le_max_left _ _
  | succ i ih =>
    rw [iterate_succ_apply', collatzStep]
    split_ifs with he
    · omega
    · obtain ⟨j, hj⟩ := exists_shortcutIterate_eq_of_ordinary_odd i x he
      have ho := hK j
      rw [hj] at ho
      exact (by omega : 3 * collatzStep^[i] x + 1 ≤ 3 * K + 1).trans (le_max_right _ _)

#print axioms shortcutIterate_mul_of_allEven
#print axioms shifted_odd_run_even_bridge
#print axioms common_shifted_run_factor_dvd
#print axioms shortcutShifted_affine
#print axioms shortcutShiftedCorrection_pos_iff
#print axioms common_shifted_factor_le_correction
#print axioms shiftedHeight_le_of_odd_run_unit_bound
#print axioms exists_maximal_odd_then_even
#print axioms exists_shortcut_even_to_odd_after
#print axioms ordinaryOrbit_bounded_of_supported_odd_run_starts

end CollatzConjecture
