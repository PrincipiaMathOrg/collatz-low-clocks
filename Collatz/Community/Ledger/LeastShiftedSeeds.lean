import Collatz.Ledger.OddMergerObstruction

/-!
# Least positive shifted seeds of nested finite tests

The minimum argument is generic over a nested nonempty seed family.
Its specialization to a phase language requires that language's finite
feasibility, prefix closure, and block certificates as explicit inputs.
The numerical lower bound from the external enumeration is not assumed
proved by checking its decimal arithmetic.
-/

namespace CollatzConjecture.LeastShifted

/-- Every smallest-clock block has length four or five and exactly one even
input. This weaker necessary condition is sufficient for endpoint growth. -/
def ClockBlock (d x : ℕ) : Prop :=
  (d = 4 ∨ d = 5) ∧ shortcutOddCount d x = d - 1

theorem clockBlock_growth {d x : ℕ} (h : ClockBlock d x) :
    x < shortcutStep^[d] x := by
  obtain ⟨hd, hcount⟩ := h
  have hl := (shortcutIterate_add_one_bounds d x).1
  rw [shortcutSlope_eq_three_pow, hcount] at hl
  rcases hd with rfl | rfl <;> norm_num at hl ⊢ <;> omega

theorem shortcutIterate_zero (k : ℕ) : shortcutStep^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', shortcutStep, ih]

theorem clockBlock_start_pos {d x : ℕ} (h : ClockBlock d x) : 0 < x := by
  have hg := clockBlock_growth h
  by_contra hn
  have hx : x = 0 := by omega
  simp [hx, shortcutIterate_zero] at hg

/-- An exact finite certificate consisting of consecutive actual shortcut blocks. -/
inductive BlockPrefix : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : BlockPrefix 0 x 0 x
  | cons {H d x t y : ℕ} :
      ClockBlock d x → BlockPrefix H (shortcutStep^[d] x) t y →
        BlockPrefix (H + 1) x (d + t) y

theorem BlockPrefix.iterate {H x t y : ℕ} (h : BlockPrefix H x t y) :
    shortcutStep^[t] x = y := by
  induction h with
  | nil => simp
  | @cons H d x t y hb ht ih =>
    calc
      shortcutStep^[d + t] x = shortcutStep^[t] (shortcutStep^[d] x) := by
        rw [Nat.add_comm d t, Function.iterate_add_apply]
      _ = y := ih

theorem BlockPrefix.endpoint_ge {H x t y : ℕ} (h : BlockPrefix H x t y) :
    x + H ≤ y := by
  induction h with
  | nil => simp
  | @cons H d x t y hb ht ih =>
    have hg := clockBlock_growth hb
    omega

theorem BlockPrefix.clock_le {H x t y : ℕ} (h : BlockPrefix H x t y) :
    t ≤ 5 * H := by
  induction h with
  | nil => simp
  | @cons H d x t y hb ht ih =>
    have hd : d ≤ 5 := by rcases hb.1 with rfl | rfl <;> omega
    omega

theorem BlockPrefix.start_pos {H x t y : ℕ} (h : BlockPrefix H x t y) (hH : 0 < H) :
    0 < x := by
  cases h with
  | nil => omega
  | cons hb ht => exact clockBlock_start_pos hb

theorem BlockPrefix.truncate {H x t y : ℕ} (h : BlockPrefix H x t y)
    (K : ℕ) (hK : K ≤ H) : ∃ t' y', BlockPrefix K x t' y' := by
  induction h generalizing K with
  | nil x =>
    have : K = 0 := by omega
    subst K
    exact ⟨0, x, BlockPrefix.nil x⟩
  | @cons H d x t y hb ht ih =>
    cases K with
    | zero => exact ⟨0, x, BlockPrefix.nil x⟩
    | succ K =>
      obtain ⟨t', y', hp⟩ := ih K (by omega)
      exact ⟨d + t', y', BlockPrefix.cons hb hp⟩

/-- Properties to be verified for the selected phase-compatible finite tests. -/
structure SeedFamily where
  feasible : ℕ → ℕ → Prop
  positive : ∀ {H z}, feasible H z → 0 < z
  nonempty : ∀ H, ∃ z, feasible H z
  prefix_closed : ∀ {K H z}, K ≤ H → feasible H z → feasible K z

namespace SeedFamily

noncomputable def least (F : SeedFamily) (H : ℕ) : ℕ := by
  classical
  exact Nat.find (F.nonempty H)

theorem least_spec (F : SeedFamily) (H : ℕ) : F.feasible H (F.least H) := by
  classical
  exact Nat.find_spec (F.nonempty H)

theorem least_le (F : SeedFamily) {H z : ℕ} (hz : F.feasible H z) : F.least H ≤ z := by
  classical
  exact Nat.find_min' (F.nonempty H) hz

theorem least_pos (F : SeedFamily) (H : ℕ) : 0 < F.least H :=
  F.positive (F.least_spec H)

theorem least_monotone (F : SeedFamily) : Monotone F.least := by
  intro K H hKH
  exact F.least_le (F.prefix_closed hKH (F.least_spec H))

theorem cutoff_exclusion (F : SeedFamily) {H C : ℕ} (hC : C < F.least H) :
    ∀ z ≤ C, ¬ F.feasible H z := by
  intro z hz hfeas
  have := F.least_le hfeas
  omega

theorem common_seed_of_bounded_least (F : SeedFamily) (B : ℕ)
    (hB : ∀ H, F.least H ≤ B) :
    ∃ z, z ≤ B ∧ ∀ H, F.feasible H z := by
  classical
  by_contra hn
  push Not at hn
  have bad : ∀ z : Fin (B + 1), ∃ H, ¬ F.feasible H z.val := by
    intro z
    exact hn z.val (by omega)
  choose T hT using bad
  let K := Finset.univ.sup T
  let z : Fin (B + 1) := ⟨F.least K, by have := hB K; omega⟩
  have hTK : T z ≤ K := Finset.le_sup (Finset.mem_univ z)
  exact hT z (F.prefix_closed hTK (F.least_spec K))

theorem bounded_least_iff_common_seed (F : SeedFamily) :
    (∃ B, ∀ H, F.least H ≤ B) ↔ ∃ z, ∀ H, F.feasible H z := by
  constructor
  · rintro ⟨B, hB⟩
    obtain ⟨z, hz, hfeas⟩ := F.common_seed_of_bounded_least B hB
    exact ⟨z, hfeas⟩
  · rintro ⟨z, hfeas⟩
    exact ⟨z, fun H => F.least_le (hfeas H)⟩

theorem unbounded_least_iff_no_common_seed (F : SeedFamily) :
    (∀ B, ∃ H, B < F.least H) ↔ ¬ ∃ z, ∀ H, F.feasible H z := by
  constructor
  · rintro hu ⟨z, hz⟩
    obtain ⟨H, hH⟩ := hu z
    have := F.least_le (hz H)
    omega
  · intro hn B
    by_contra h
    push Not at h
    exact hn ((F.bounded_least_iff_common_seed).mp ⟨B, h⟩)

/-- A clock tail must keep one fixed seed feasible at every finite depth. -/
theorem no_tail_of_unbounded_least (F : SeedFamily)
    (hu : ∀ B, ∃ H, B < F.least H) :
    ¬ ∃ z, ∀ H, F.feasible H z :=
  (F.unbounded_least_iff_no_common_seed).mp hu

end SeedFamily

/-- Arbitrarily long certified words from a fixed seed give one actual positive
unbounded ordinary orbit. Integer strict growth suffices; no exponential limit
or consistency of the auxiliary phase schedules is assumed. -/
theorem ordinary_unbounded_of_all_prefixes (z : ℕ)
    (hprefix : ∀ H, ∃ t y, BlockPrefix H (z - 1) t y) :
    0 < z - 1 ∧ ∀ B, ∃ m, B < collatzStep^[m] (z - 1) := by
  constructor
  · obtain ⟨t, y, hp⟩ := hprefix 1
    exact hp.start_pos (by decide)
  · intro B
    obtain ⟨t, y, hp⟩ := hprefix (B + 1)
    have hg := hp.endpoint_ge
    obtain ⟨m, hm⟩ := exists_collatzIterate_eq_shortcutIterate t (z - 1)
    refine ⟨m, ?_⟩
    rw [hm, hp.iterate]
    omega

theorem ordinary_unbounded_of_bounded_least (F : SeedFamily)
    (cert : ∀ H z, F.feasible H z → ∃ t y, BlockPrefix H (z - 1) t y)
    (hbounded : ∃ B, ∀ H, F.least H ≤ B) :
    ∃ z, 0 < z - 1 ∧ ∀ B, ∃ m, B < collatzStep^[m] (z - 1) := by
  obtain ⟨z, hz⟩ := (F.bounded_least_iff_common_seed).mp hbounded
  exact ⟨z, ordinary_unbounded_of_all_prefixes z (fun H => cert H z (hz H))⟩

/-- Conditional consequence of boundedness of all positive ordinary orbits. -/
theorem least_unbounded_of_bounded_orbits (F : SeedFamily)
    (cert : ∀ H z, F.feasible H z → ∃ t y, BlockPrefix H (z - 1) t y)
    (hbounded : ∀ x, 0 < x → ∃ C, ∀ m, collatzStep^[m] x ≤ C) :
    ∀ B, ∃ H, B < F.least H := by
  apply (F.unbounded_least_iff_no_common_seed).mpr
  rintro ⟨z, hz⟩
  obtain ⟨hx, hu⟩ := ordinary_unbounded_of_all_prefixes z (fun H => cert H z (hz H))
  obtain ⟨C, hC⟩ := hbounded (z - 1) hx
  obtain ⟨m, hm⟩ := hu C
  have := hC m
  omega

/-- Decimal arithmetic only: this does not verify the enumeration producing R_56. -/
theorem reported_depth56_number_gt_two_pow_204 :
    2 ^ 204 < (39169591149745646878991045340875699733413568995943558679703664 : ℕ) := by
  decide

/-- The exhaustive lower-bound input remains explicit. -/
theorem depth56_excludes_ranks_le_204 (F : SeedFamily)
    (hcert : 39169591149745646878991045340875699733413568995943558679703664 ≤ F.least 56) :
    ∀ M ≤ 204, ∀ z ≤ 2 ^ M, ¬ F.feasible 56 z := by
  intro M hM z hz hfeas
  have hpow : 2 ^ M ≤ (2 : ℕ) ^ 204 := Nat.pow_le_pow_right (by decide) hM
  have hn := reported_depth56_number_gt_two_pow_204
  have hmin := F.least_le hfeas
  omega

#print axioms clockBlock_growth
#print axioms BlockPrefix.iterate
#print axioms BlockPrefix.endpoint_ge
#print axioms BlockPrefix.clock_le
#print axioms BlockPrefix.truncate
#print axioms SeedFamily.least_monotone
#print axioms SeedFamily.common_seed_of_bounded_least
#print axioms SeedFamily.bounded_least_iff_common_seed
#print axioms SeedFamily.unbounded_least_iff_no_common_seed
#print axioms ordinary_unbounded_of_all_prefixes
#print axioms ordinary_unbounded_of_bounded_least
#print axioms least_unbounded_of_bounded_orbits
#print axioms reported_depth56_number_gt_two_pow_204
#print axioms depth56_excludes_ranks_le_204

end CollatzConjecture.LeastShifted
