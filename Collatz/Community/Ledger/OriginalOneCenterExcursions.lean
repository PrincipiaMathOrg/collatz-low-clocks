import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-! # Sharp small excursion thresholds near one

Write the target as `1 + Q*z`. A suffix lifts a center value `v` to
`v + d*z`. The even inverse doubles both coefficients; while three
divides `d`, the odd inverse is available only at `v = 2 mod 3`.
The finite certificates bound the distance of the excursion from the
endpoint for every possible earlier trajectory.
-/
namespace CollatzConjecture.OriginalOneCenterExcursions

open Function
local notation "T" => shortcutStep

def Forces (M H : ℕ) : Prop :=
  ∀ {C Y j : ℕ}, 0 < C → C < Y → Y ≡ 1 [MOD 3^H] → T^[j] C = Y →
    ∃ i ≤ j, M*Y < T^[i] C

def ForcesLast (M H W : ℕ) : Prop :=
  ∀ {C Y j : ℕ}, 0 < C → C < Y → Y ≡ 1 [MOD 3^H] → T^[j] C = Y →
    ∃ i ≤ j, j-i ≤ W ∧ M*Y < T^[i] C

private def high (M Q v d : ℕ) : Prop := M*Q ≤ d ∧ M*(1+Q) < v+d

private instance (M Q v d : ℕ) : Decidable (high M Q v d) := by unfold high; infer_instance

private def inspect (M Q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, v, d => decide (high M Q v d)
  | n+1, v, d =>
    if high M Q v d then true else
      decide (1 ≤ v ∧ Q ≤ d ∧ d%3 = 0) &&
        inspect M Q n (2*v) (2*d) &&
        (if v%3 = 2 then inspect M Q n ((2*v-1)/3) ((2*d)/3) else true)

private theorem above {M Q v d z : ℕ} (zp : 0 < z) (test : high M Q v d) :
    M*(1+Q*z) < v+d*z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero zp.ne'
  have grow := Nat.mul_le_mul_right k test.1
  have base := test.2
  rw [Nat.mul_add] at base ⊢
  simp only [Nat.mul_succ, Nat.mul_add, ← Nat.mul_assoc] at base ⊢
  omega

private theorem odd_source {x v d z : ℕ} (div : d%3 = 0) (step : 3*x+1 = 2*(v+d*z)) :
    v%3 = 2 ∧ x = (2*v-1)/3+((2*d)/3)*z := by
  have scaled : 2*d = 3*((2*d)/3) := by omega
  have form : 3*x+1 = 2*v+3*(((2*d)/3)*z) := calc
    _ = 2*v+(2*d)*z := by rw [step]; ring
    _ = 2*v+(3*((2*d)/3))*z := congrArg (fun a => 2*v+a*z) scaled
    _ = _ := by ring
  omega

private theorem inspect_sound {M Q v d z C j W : ℕ} (zp : 0 < z) (cheap : C < 1+Q*z)
    (test : inspect M Q W v d = true) (atEnd : T^[j] C = v+d*z) :
    ∃ i ≤ j, j-i ≤ W ∧ M*(1+Q*z) < T^[i] C := by
  induction W generalizing v d j with
  | zero =>
    have peak : high M Q v d := by simpa only [inspect, decide_eq_true_eq] using test
    exact ⟨j, le_rfl, by omega, atEnd ▸ above zp peak⟩
  | succ W ih =>
    by_cases peak : high M Q v d
    · exact ⟨j, le_rfl, by omega, atEnd ▸ above zp peak⟩
    simp only [inspect, ite_eq_right peak, Bool.and_eq_true, decide_eq_true_eq] at test
    obtain ⟨⟨⟨vp, room, div⟩, even⟩, odd⟩ := test
    cases j with
    | zero =>
      change C = v+d*z at atEnd
      have lower := Nat.mul_le_mul_right z room
      omega
    | succ j =>
      rw [iterate_succ_apply'] at atEnd
      let x := T^[j] C
      change T x = v+d*z at atEnd
      have lift (data : ∃ i ≤ j, j-i ≤ W ∧ M*(1+Q*z) < T^[i] C) :
          ∃ i ≤ j+1, j+1-i ≤ W+1 ∧ M*(1+Q*z) < T^[i] C := by
        obtain ⟨i, smaller, close, hit⟩ := data
        exact ⟨i, by omega, by omega, hit⟩
      apply lift
      by_cases bit : Even x
      · rw [shortcutStep, ite_eq_left bit] at atEnd
        rw [Nat.even_iff] at bit
        have source : x = 2*(v+d*z) := by omega
        apply ih even
        change x = _
        rw [source]; ring
      · rw [shortcutStep, ite_eq_right bit] at atEnd
        rw [Nat.even_iff] at bit
        obtain ⟨phase, source⟩ := odd_source div (by omega : 3*x+1 = 2*(v+d*z))
        exact ih (by simpa [phase] using odd) source

private theorem of_check {M H W : ℕ} (test : inspect M (3^H) W 1 (3^H) = true) :
    ForcesLast M H W := by
  intro C Y j cp cheap phase path
  obtain ⟨z, form⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ Y)).mp phase.symm
  have zp : 0 < z := by by_contra! hz; rw [show z=0 by omega, Nat.mul_zero, Nat.add_zero] at form; omega
  rw [form] at cheap path ⊢
  exact inspect_sound zp cheap test path

/-- The strictly larger value occurs in the last 3, 7 or 17 steps. -/
theorem final_excursions : ForcesLast 2 2 3 ∧ ForcesLast 4 4 7 ∧ ForcesLast 16 9 17 :=
  ⟨of_check (by decide +kernel), of_check (by decide +kernel), of_check (by decide +kernel)⟩

private theorem example_fails (M H C Y j : ℕ)
    (e : 0 < C ∧ C < Y ∧ Y ≡ 1 [MOD 3^H] ∧ T^[j] C = Y ∧
      ∀ i : Fin (j+1), T^[i.val] C ≤ M*Y) : ¬ Forces M H := by
  intro every
  obtain ⟨i, bound, peak⟩ := every e.1 e.2.1 e.2.2.1 e.2.2.2.1
  exact peak.not_ge (e.2.2.2.2 ⟨i, by omega⟩)

/-- The preceding depth admits cheaper trajectories that stay within
the required multiple throughout. -/
theorem preceding_depths : ¬ Forces 2 1 ∧ ¬ Forces 4 3 ∧ ¬ Forces 16 8 :=
  ⟨example_fails 2 1 3 4 3 (by decide +kernel),
    example_fails 4 3 303 433 9 (by decide +kernel),
    example_fails 16 8 1042543 1128493 30 (by decide +kernel)⟩

private theorem threshold {M h W : ℕ} (positive : ForcesLast M (h+1) W)
    (negative : ¬ Forces M h) (H : ℕ) : Forces M H ↔ h+1 ≤ H := by
  constructor
  · intro forced
    by_contra! short
    apply negative
    intro C Y j cp cheap phase path
    exact forced cp cheap (phase.of_dvd (pow_dvd_pow 3 (by omega))) path
  · intro deep C Y j cp cheap phase path
    obtain ⟨i, bound, _, peak⟩ := positive cp cheap (phase.of_dvd (pow_dvd_pow 3 deep)) path
    exact ⟨i, bound, peak⟩

theorem exact_depths (H : ℕ) :
    (Forces 2 H ↔ 2 ≤ H) ∧ (Forces 4 H ↔ 4 ≤ H) ∧ (Forces 16 H ↔ 9 ≤ H) :=
  ⟨threshold final_excursions.1 preceding_depths.1 H,
    threshold final_excursions.2.1 preceding_depths.2.1 H,
    threshold final_excursions.2.2 preceding_depths.2.2 H⟩

#print axioms final_excursions
#print axioms exact_depths
end CollatzConjecture.OriginalOneCenterExcursions
