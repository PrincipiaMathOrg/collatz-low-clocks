import Collatz.Community.Ledger.R2ModularBlocks

namespace CollatzConjecture.LeastShifted.R2

theorem four_multiple_unique_near_floor {y Z : ℕ} {w : ℝ}
    (hy : 4 ∣ y) (hZ : 4 ∣ Z)
    (hl : (Z : ℝ) ≤ w) (hu : w < (Z : ℝ) + 1)
    (hylo : (y : ℝ) - 1 < w) (hyhi : w < (y : ℝ) + 3) : Z = y := by
  have h1 : (y : ℝ) < (Z : ℝ) + 2 := by linarith
  have h2 : (Z : ℝ) < (y : ℝ) + 3 := by linarith
  have h1n : y < Z + 2 := by exact_mod_cast h1
  have h2n : Z < y + 3 := by exact_mod_cast h2
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := hZ
  omega

theorem adjacent_seed_eq {d p z Z : ℕ} {v w : ℝ}
    (hs : Shape d p) (hz : 0 < z) (ht : ModularTest d p z) (hZ : 4 ∣ Z)
    (hvlo : (z : ℝ) ≤ v) (hvhi : v < (z : ℝ) + 1)
    (hwlo : (Z : ℝ) ≤ w) (hwhi : w < (Z : ℝ) + 1)
    (hratio : (2 : ℝ) ^ d * w = (3 : ℝ) ^ (d - 1) * v) :
    shortcutStep^[d] (z - 1) + 1 = Z := by
  let y := shortcutStep^[d] (z - 1) + 1
  have hy : 4 ∣ y := modular_endpoint_dvd_four hs hz ht
  have he := shifted_endpoint_equation hs ht
  have heR : (2 : ℝ) ^ d * (y : ℝ) =
      (3 : ℝ) ^ (d - 1) * (z : ℝ) + (3 : ℝ) ^ (d - p - 1) * (2 : ℝ) ^ p := by
    dsimp only [y]
    exact_mod_cast he
  have hnear : (y : ℝ) - 1 < w ∧ w < (y : ℝ) + 3 := by
    dsimp only [y] at *
    rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl <;>
      norm_num at hratio heR ⊢ <;> constructor <;> linarith
  exact (four_multiple_unique_near_floor hy hZ hwlo hwhi hnear.1 hnear.2).symm

/-- A complete sequence of modular tests and exact multiplicative heights.
This structure does not assert the existence of such a sequence. -/
structure ModularClock (θ : ℝ) where
  phase : ℕ → ℝ
  height : ℕ → ℝ
  seed : ℕ → ℕ
  length : ℕ → ℕ
  position : ℕ → ℕ
  positive : ∀ m, 0 < seed m
  allowed : ∀ m, Allowed θ (phase m) (length m) (position m)
  phase_next : ∀ m, phase (m + 1) = Int.fract (phase m + (1 - 2 * θ))
  test : ∀ m, ModularTest (length m) (position m) (seed m)
  floor_lower : ∀ m, (seed m : ℝ) ≤ height m
  floor_upper : ∀ m, height m < (seed m : ℝ) + 1
  ratio : ∀ m, (2 : ℝ) ^ length m * height (m + 1) =
    (3 : ℝ) ^ (length m - 1) * height m

namespace ModularClock

theorem shape {θ : ℝ} (C : ModularClock θ) (m : ℕ) : Shape (C.length m) (C.position m) :=
  (C.allowed m).localShape

theorem seed_four {θ : ℝ} (C : ModularClock θ) (m : ℕ) : 4 ∣ C.seed m :=
  modular_seed_dvd_four (C.shape m) (C.test m)

theorem parity {θ : ℝ} (C : ModularClock θ) (m : ℕ) :
    ParityBlock (C.length m) (C.position m) (C.seed m - 1) :=
  (modularTest_iff_parityBlock (C.shape m) (C.positive m)).mp (C.test m)

theorem adjacent_seed {θ : ℝ} (C : ModularClock θ) (m : ℕ) :
    shortcutStep^[C.length m] (C.seed m - 1) + 1 = C.seed (m + 1) :=
  adjacent_seed_eq (C.shape m) (C.positive m) (C.test m) (C.seed_four (m + 1))
    (C.floor_lower m) (C.floor_upper m) (C.floor_lower (m + 1))
    (C.floor_upper (m + 1)) (C.ratio m)

theorem step {θ : ℝ} (C : ModularClock θ) (m : ℕ) :
    shortcutStep^[C.length m] (C.seed m - 1) = C.seed (m + 1) - 1 := by
  have h := C.adjacent_seed m
  omega

def clock {θ : ℝ} (C : ModularClock θ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => C.clock m + C.length m

theorem iterate_clock {θ : ℝ} (C : ModularClock θ) (m : ℕ) :
    shortcutStep^[C.clock m] (C.seed 0 - 1) = C.seed m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [clock, Nat.add_comm (C.clock m) (C.length m), Function.iterate_add_apply, ih]
    exact C.step m

theorem phase_prefix {θ : ℝ} (C : ModularClock θ) (H i : ℕ) :
    ∃ t, PhasePrefix θ H (C.phase i) (C.seed i - 1) t
      (C.phase (i + H)) (C.seed (i + H) - 1) := by
  induction H generalizing i with
  | zero => exact ⟨0, by simpa using PhasePrefix.nil (C.phase i) (C.seed i - 1)⟩
  | succ H ih =>
    obtain ⟨t, ht⟩ := ih (i + 1)
    have hindex : i + 1 + H = i + (H + 1) := by omega
    rw [hindex, C.phase_next i, ← C.step i] at ht
    exact ⟨C.length i + t, PhasePrefix.cons (C.allowed i)
      (C.parity i).1 (C.parity i).2 ht⟩

theorem feasible_all_depths {θ : ℝ} (C : ModularClock θ) :
    ∀ H, Feasible θ H (C.seed 0) := by
  intro H
  obtain ⟨t, ht⟩ := C.phase_prefix H 0
  exact ⟨C.positive 0, C.phase 0, (C.allowed 0).1, (C.allowed 0).2.1,
    t, C.phase H, C.seed H - 1, by simpa using ht⟩

theorem ordinary_unbounded {θ : ℝ} (C : ModularClock θ) :
    0 < C.seed 0 - 1 ∧ ∀ B, ∃ m, B < collatzStep^[m] (C.seed 0 - 1) := by
  apply ordinary_unbounded_of_all_prefixes
  intro H
  exact feasible_certified (C.feasible_all_depths H)

end ModularClock

#print axioms four_multiple_unique_near_floor
#print axioms adjacent_seed_eq
#print axioms ModularClock.adjacent_seed
#print axioms ModularClock.iterate_clock
#print axioms ModularClock.phase_prefix
#print axioms ModularClock.ordinary_unbounded

end CollatzConjecture.LeastShifted.R2
