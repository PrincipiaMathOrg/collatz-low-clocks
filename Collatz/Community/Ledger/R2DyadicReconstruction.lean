import Collatz.Community.Ledger.R2LastDepartures

namespace CollatzConjecture.LeastShifted.R2

noncomputable section

def dyadicHeight (M m : ℕ) (u : ℝ) : ℝ :=
  (2 : ℝ) ^ (M + m) / (3 / 2 : ℝ) ^ u

theorem phase_shift_below {θ u : ℝ} (hθ : θ < 1 / 3) (hu : 0 ≤ u) (hup : u < 2 * θ) :
    Int.fract (u + (1 - 2 * θ)) = u + 1 - 2 * θ := by
  calc
    Int.fract (u + (1 - 2 * θ)) = u + (1 - 2 * θ) :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    _ = _ := by ring

theorem phase_shift_above {θ u : ℝ} (hθ : 0 < θ) (hu : u < 1) (hlo : 2 * θ ≤ u) :
    Int.fract (u + (1 - 2 * θ)) = u - 2 * θ := by
  apply Int.fract_eq_iff.mpr
  refine ⟨by linarith, by linarith, 1, ?_⟩
  norm_num

theorem phase_height_ratio {θ u R : ℝ} {d p : ℕ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3)
    (hscale : (3 / 2 : ℝ) ^ θ = 9 / 8) (ha : Allowed θ u d p) :
    (2 : ℝ) ^ d * (2 * R / (3 / 2 : ℝ) ^ Int.fract (u + (1 - 2 * θ))) =
      (3 : ℝ) ^ (d - 1) * (R / (3 / 2 : ℝ) ^ u) := by
  have hbase : (0 : ℝ) < 3 / 2 := by norm_num
  have hpow0 : (3 / 2 : ℝ) ^ u ≠ 0 := (Real.rpow_pos_of_pos hbase u).ne'
  have hdouble : (3 / 2 : ℝ) ^ (2 * θ) = 81 / 64 := by
    rw [show 2 * θ = θ + θ by ring, Real.rpow_add hbase, hscale]
    norm_num
  have hfour (hu0 : 0 ≤ u) (hup : u < 2 * θ) :
      (2 : ℝ) ^ 4 * (2 * R / (3 / 2 : ℝ) ^ Int.fract (u + (1 - 2 * θ))) =
        (3 : ℝ) ^ 3 * (R / (3 / 2 : ℝ) ^ u) := by
    have hp : (3 / 2 : ℝ) ^ (u + 1 - 2 * θ) =
        (3 / 2 : ℝ) ^ u * (32 / 27) := by
      rw [Real.rpow_sub hbase, Real.rpow_add hbase, Real.rpow_one, hdouble]
      ring
    rw [phase_shift_below hθ1 hu0 hup, hp]
    norm_num
    field_simp
    ring
  have hfive (hu1 : u < 1) (hup : 2 * θ ≤ u) :
      (2 : ℝ) ^ 5 * (2 * R / (3 / 2 : ℝ) ^ Int.fract (u + (1 - 2 * θ))) =
        (3 : ℝ) ^ 4 * (R / (3 / 2 : ℝ) ^ u) := by
    have hp : (3 / 2 : ℝ) ^ (u - 2 * θ) =
        (3 / 2 : ℝ) ^ u * (64 / 81) := by
      rw [Real.rpow_sub hbase, hdouble]
      ring
    rw [phase_shift_above hθ0 hu1 hup, hp]
    norm_num
    field_simp
    ring
  have hu0 := ha.1
  have hu1 := ha.2.1
  rcases ha.2.2 with h | h | h
  · rcases h with ⟨hu, rfl, hp⟩
    exact hfour hu0 (by linarith)
  · rcases h with ⟨hl, hu, rfl, hp⟩
    exact hfour hu0 hu
  · rcases h with ⟨hu, rfl, hp⟩
    exact hfive hu1 hu

theorem scaled_height_bounds {R u : ℝ} (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    0 < R / (3 / 2 : ℝ) ^ u ∧ R / (3 / 2 : ℝ) ^ u ≤ R ∧
      2 * R < 3 * (R / (3 / 2 : ℝ) ^ u) := by
  have hp : 0 < (3 / 2 : ℝ) ^ u := Real.rpow_pos_of_pos (by norm_num) u
  have hlo : 1 ≤ (3 / 2 : ℝ) ^ u := Real.one_le_rpow (by norm_num) hu0
  have hhi : (3 / 2 : ℝ) ^ u < 3 / 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3 / 2) hu1
  refine ⟨div_pos hR hp, ?_, ?_⟩
  · apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hlo)]
  · rw [show 3 * (R / (3 / 2 : ℝ) ^ u) = 3 * R / (3 / 2 : ℝ) ^ u by ring]
    apply (lt_div_iff₀ hp).mpr
    have hm := mul_lt_mul_of_pos_left hhi (by positivity : 0 < 2 * R)
    nlinarith

theorem scaled_height_early {θ R u : ℝ} (hR : 0 < R)
    (hscale : (3 / 2 : ℝ) ^ θ = 9 / 8) (hu : u < θ) :
    8 * R < 9 * (R / (3 / 2 : ℝ) ^ u) := by
  have hp : 0 < (3 / 2 : ℝ) ^ u := Real.rpow_pos_of_pos (by norm_num) u
  have hhi : (3 / 2 : ℝ) ^ u < 9 / 8 := by
    rw [← hscale]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hu
  rw [show 9 * (R / (3 / 2 : ℝ) ^ u) = 9 * R / (3 / 2 : ℝ) ^ u by ring]
  apply (lt_div_iff₀ hp).mpr
  have hm := mul_lt_mul_of_pos_left hhi (by positivity : 0 < 8 * R)
  nlinarith

theorem modular_seed_pos {d p z : ℕ} (hs : Shape d p) (hm : ModularTest d p z) : 0 < z := by
  have hr := (modularTest_iff_residue hs).mp hm
  rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl <;>
    norm_num [seedResidue] at hr <;> omega

def ModularClock.ofDyadicTests (θ : ℝ) (M : ℕ) (u : ℕ → ℝ) (d p : ℕ → ℕ)
    (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3) (hscale : (3 / 2 : ℝ) ^ θ = 9 / 8)
    (ha : ∀ m, Allowed θ (u m) (d m) (p m))
    (hu : ∀ m, u (m + 1) = Int.fract (u m + (1 - 2 * θ)))
    (ht : ∀ m, ModularTest (d m) (p m) ⌊dyadicHeight M m (u m)⌋₊) : ModularClock θ where
  phase := u
  height := fun m => dyadicHeight M m (u m)
  seed := fun m => ⌊dyadicHeight M m (u m)⌋₊
  length := d
  position := p
  positive := fun m => modular_seed_pos (ha m).localShape (ht m)
  allowed := ha
  phase_next := hu
  test := ht
  floor_lower := by
    intro m
    apply Nat.floor_le
    unfold dyadicHeight
    positivity
  floor_upper := fun m => Nat.lt_floor_add_one _
  ratio := by
    intro m
    have hpow : (2 : ℝ) ^ (M + (m + 1)) = 2 * (2 : ℝ) ^ (M + m) := by
      rw [show M + (m + 1) = M + m + 1 by omega, pow_succ]
      ring
    have hh := phase_height_ratio (R := (2 : ℝ) ^ (M + m)) hθ0 hθ1 hscale (ha m)
    rw [← hu m] at hh
    simpa only [dyadicHeight, hpow] using hh

/-- Every passing infinite test tail at dyadic ranks at least six reconstructs
actual shortcut last departures. This does not produce a passing intercept. -/
theorem dyadic_tests_last_departures (θ : ℝ) (M : ℕ) (u : ℕ → ℝ) (d p : ℕ → ℕ)
    (hM : 6 ≤ M) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 3)
    (hscale : (3 / 2 : ℝ) ^ θ = 9 / 8)
    (ha : ∀ m, Allowed θ (u m) (d m) (p m))
    (hu : ∀ m, u (m + 1) = Int.fract (u m + (1 - 2 * θ)))
    (ht : ∀ m, ModularTest (d m) (p m) ⌊dyadicHeight M m (u m)⌋₊) :
    ∀ m, ⌊dyadicHeight M m (u m)⌋₊ - 1 ≤ 2 ^ (M + m) ∧
      ∀ k, 0 < k → 2 ^ (M + m) <
        shortcutStep^[k] (⌊dyadicHeight M m (u m)⌋₊ - 1) := by
  let C := ModularClock.ofDyadicTests θ M u d p hθ0 hθ1 hscale ha hu ht
  have h64le (m : ℕ) : 64 ≤ (2 : ℕ) ^ (M + m) := by
    have h := Nat.pow_le_pow_right (n := 2) (by decide : 1 ≤ (2 : ℕ)) (by omega : 6 ≤ M + m)
    norm_num at h
    exact h
  have hb (m : ℕ) : 0 < C.height m ∧ C.height m ≤ (2 : ℝ) ^ (M + m) ∧
      2 * (2 : ℝ) ^ (M + m) < 3 * C.height m :=
    scaled_height_bounds (by positivity) (ha m).1 (ha m).2.1
  change ∀ m, C.seed m - 1 ≤ 2 ^ (M + m) ∧
    ∀ k, 0 < k → 2 ^ (M + m) < shortcutStep^[k] (C.seed m - 1)
  apply C.last_departures (fun m => 2 ^ (M + m))
  · intro m
    have hh : (C.seed m : ℝ) ≤ (2 : ℝ) ^ (M + m) :=
      (C.floor_lower m).trans (hb m).2.1
    exact_mod_cast hh
  · intro m
    have := h64le m
    omega
  · intro m
    refine ⟨2 ^ (M + m - 6), ?_⟩
    calc
      2 ^ (M + m) = 2 ^ (6 + (M + m - 6)) := by congr 1 <;> omega
      _ = 64 * 2 ^ (M + m - 6) := by rw [pow_add]; norm_num
  · intro m hdiv
    have htwo : (3 : ℕ) ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdiv
    norm_num at htwo
  · intro m
    exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega)
  · intro m
    have hh : 2 * (2 : ℝ) ^ (M + m) < 3 * (C.seed m : ℝ) + 3 := by
      linarith [(hb m).2.2, C.floor_upper m]
    exact_mod_cast hh
  · intro m hp
    have hup : u m < θ := by
      have hp' : p m = 2 := hp
      rcases (ha m).2.2 with h | h | h
      · exact h.1
      · have := h.2.2.2
        omega
      · rcases h.2.2 with h | h <;> omega
    have hh : 8 * (2 : ℝ) ^ (M + m) < 9 * C.height m :=
      scaled_height_early (by positivity) hscale hup
    have hf := C.floor_upper m
    have hout : 8 * (2 : ℝ) ^ (M + m) < 9 * (C.seed m : ℝ) + 9 := by linarith
    exact_mod_cast hout

#print axioms phase_height_ratio
#print axioms scaled_height_bounds
#print axioms ModularClock.ofDyadicTests
#print axioms dyadic_tests_last_departures

end

end CollatzConjecture.LeastShifted.R2
