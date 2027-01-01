import Collatz.Community.Ledger.ThreePhysicalFirstMeetings
import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.PhysicalShadowFiniteChecks
import Collatz.Community.Ledger.PhysicalShadowAffineEndpoint
import Collatz.Community.Ledger.PhysicalShadowHighClocks

/-! # First independent meeting times for every physical cofactor on the three exit charts -/

namespace CollatzConjecture.ThreeShadowAllCofactors

open Function PhysicalShadowFiniteChecks

/-- All positive physical cofactors in a shell are on the same ray through
its least admissible cofactor. The odd power of three cancels modulo the exit period. -/
private theorem on_ray {u u₀ t p r : ℕ} (hu : 9 ∣ u) (hu₀ : 9 ∣ u₀)
    (bound : u₀ < 9*2^t) (phase : (3^p*u) % 2^t = r)
    (phase₀ : (3^p*u₀) % 2^t = r) : ∃ n : ℕ, u = u₀ + 9*2^t*n := by
  have scaled : Nat.ModEq (2^t) (3^p*u) (3^p*u₀) := phase.trans phase₀.symm
  have cop : Nat.Coprime (2^t) (3^p) := ((by decide : Nat.Coprime 2 3).pow_left t).pow_right p
  have dyadic := Nat.ModEq.cancel_left_of_coprime cop scaled
  have nine : Nat.ModEq 9 u u₀ := (Nat.mod_eq_zero_of_dvd hu).trans (Nat.mod_eq_zero_of_dvd hu₀).symm
  have combined := (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 9 2).pow_right t)).mp ⟨nine,dyadic⟩
  refine ⟨u/(9*2^t), ?_⟩
  exact (Nat.mod_add_div u (9*2^t)).symm.trans (by rw [show u%(9*2^t) = u₀ from Eq.trans combined (Nat.mod_eq_of_lt bound)])

/-- A verified shell computation covers every cofactor in its congruence class. -/
private theorem checked_shell {J b e q r inv9 inv3 h u : ℕ}
    (hb : b < 2^J) (hr : 0 < r)
    (anchor : shortcutStep^[J] (9*2^J-(9*b+1)) = 3^e-1)
    (slope : shortcutSlope J (9*2^J-(9*b+1))*9 = 3^e)
    (check : checkShell J b e (q+1) r inv9 inv3 h = true)
    (h9 : 9 ∣ u) (phase : (3^(h+e)*u) % 2^(q+1) = r)
    (last : shortcutStep^[J+h+(q+1)] (2^(J+h)*u-b) =
      shortcutStep^[J+h+(q+1)] (9*(2^(J+h)*u-b)-1))
    (apart : shortcutStep^[J+h+q] (2^(J+h)*u-b) ≠
      shortcutStep^[J+h+q] (9*(2^(J+h)*u-b)-1)) :
    ThreePhysicalFirstMeetings.First (2^(J+h)*u-b) (J+h+(q+1)) := by
  let t := q+1
  let u₀ := firstU e t r inv9 inv3 h
  let A := parentSlope J t h
  let B₀ := parentBase J b h u₀
  let C := endSlope e t r h
  let D := endBase e t r h u₀
  obtain ⟨pos, bound, div9, phase₀, K, size, pass⟩ := checkShell_spec check
  obtain ⟨n, hu⟩ := on_ray h9 div9 bound phase phase₀
  have mass : b < 2^(J+h)*u₀ := by
    rw [pow_add, Nat.mul_assoc]
    exact hb.trans_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos h) pos))
  have base_pos : 0 < B₀ := Nat.sub_pos_of_lt mass
  have lo : 2^(J+h)*u-b = A*n+B₀ := by
    change u = u₀ + 9*2^t*n at hu
    rw [hu,Nat.mul_add]
    have step : 2^(J+h)*(9*2^t*n) = A*n := by
      dsimp [A, parentSlope, t]
      rw [pow_add (2:ℕ) (J+h)]
      ring
    change _ = A*n + (2^(J+h)*u₀-b)
    rw [step]
    omega
  have up : 9*(2^(J+h)*u-b)-1 = (9*A)*n+(9*B₀-1) := by
    rw [lo, Nat.mul_add, ← Nat.mul_assoc]
    omega
  have endpoint : shortcutStep^[J+h+(q+1)] (9*(2^(J+h)*u-b)-1) = C*n+D := by
    change u = u₀ + 9*2^t*n at hu
    rw [hu]
    exact PhysicalShadowAffineEndpoint.on_ray J b e t r h u₀ n hb anchor slope pos hr phase₀
  apply PhysicalClockBoundaryCertificate.first_of_boundary (F := J+h+q) (K := K) (last.trans endpoint) endpoint apart
  · exact size.trans_le (Nat.pow_le_pow_left (Nat.le_add_left D (C*n)) 2)
  intro k hk
  rw [up, lo]
  exact PhysicalClockBoundaryCertificate.check_early pass n k hk

/-- Every physical cofactor with the prescribed exit phase has the exact first meeting time. -/
theorem row224 (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u)
    (phase : (3^(h+26)*u) % 2^32 = 818748825) :
    ThreePhysicalFirstMeetings.First (2^(51+h)*u-908) (51+h+32) := by
  by_cases high : 1357 ≤ h
  · exact PhysicalShadowHighClocks.row224 h u high hu phase
  · exact checked_shell (q := 31) (e := 26) (inv9 := 954437177) (inv3 := 2863311531)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (row224_checked (by omega)) h9 phase
      (PhysicalShadowClockCharts.row224 h u hu phase)
      (PhysicalShadowClockCharts.row224_apart h u hu phase)

/-- Every physical cofactor with the prescribed exit phase has the exact first meeting time. -/
theorem row303 (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u)
    (phase : (3^(h+31)*u) % 2^18 = 7971) :
    ThreePhysicalFirstMeetings.First (2^(58+h)*u-485) (58+h+18) := by
  by_cases high : 976 ≤ h
  · exact PhysicalShadowHighClocks.row303 h u high hu phase
  · exact checked_shell (q := 17) (e := 31) (inv9 := 233017) (inv3 := 174763)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (row303_checked (by omega)) h9 phase
      (PhysicalShadowClockCharts.row303 h u hu phase)
      (PhysicalShadowClockCharts.row303_apart h u hu phase)

/-- Every physical cofactor with the prescribed exit phase has the exact first meeting time. -/
theorem row314 (h u : ℕ) (hu : 0 < u) (h9 : 9 ∣ u)
    (phase : (3^(h+44)*u) % 2^54 = 5054203067273963) :
    ThreePhysicalFirstMeetings.First (2^(82+h)*u-5102) (82+h+54) := by
  by_cases high : 2216 ≤ h
  · exact PhysicalShadowHighClocks.row314 h u high hu phase
  · exact checked_shell (q := 53) (e := 44) (inv9 := 16012798675095097) (inv3 := 12009599006321323)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (row314_checked (by omega)) h9 phase
      (PhysicalShadowClockCharts.row314 h u hu phase)
      (PhysicalShadowClockCharts.row314_apart h u hu phase)

#print axioms row224
#print axioms row303
#print axioms row314

end CollatzConjecture.ThreeShadowAllCofactors
