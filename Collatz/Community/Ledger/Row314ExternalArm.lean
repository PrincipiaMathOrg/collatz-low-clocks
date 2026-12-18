import Collatz.Community.Ledger.Row314ShieldPowerWindow

/-!
# External affine arm: signed growth and the cycle caller (n-a72d191794)

Native port of kelvinleung's locally checked `Row314SignedGrowth` and `Row314ExternalCycle`
(SHA-256 03be8183… and df5ac741…), with the import retargeted to the landed
`Collatz.Community.Ledger.Row314ShieldPowerWindow`. Added in `Row314SignedGrowth`:
`odd_run_dvd` (an odd run of length `ℓ` from `z` forces `2^ℓ ∣ z + D`), `run_length`
(hence `ℓ ≤ M` when `z + D ≠ 0` and `|z| + D ≤ 2^M`) and `envelope_iter`
(`2^t (|b_t| + D) ≤ 3^t (|b| + D)`).
-/

namespace CollatzConjecture.Row314SignedGrowth

open Function

def signedNumeratorStep (D z : ℤ) : ℤ := if Even z then z/2 else (3*z+D)/2

theorem odd_step (D z : ℤ) (hD : Odd D) (hz : Odd z) :
    2*(signedNumeratorStep D z+D) = 3*(z+D) := by
  have hn : ¬Even z := Int.not_even_iff_odd.mpr hz
  unfold signedNumeratorStep
  rw [ite_eq_right hn]
  obtain ⟨v,hv⟩ := hz
  obtain ⟨w,hw⟩ := hD
  omega

theorem numerator_envelope (D z : ℤ) (hD : 0 < D) :
    2*(|signedNumeratorStep D z|+D) ≤ 3*(|z|+D) := by
  have hz := abs_le.mp (le_refl |z|)
  unfold signedNumeratorStep
  split_ifs
  · apply (show ∀ t : ℤ, -|z| ≤ 2*t → 2*t ≤ |z| →
        2*(|t|+D) ≤ 3*(|z|+D) from by
        intro t ht1 ht2
        have hp := abs_nonneg z
        by_cases ht : 0 ≤ t
        · rw [abs_of_nonneg ht]; omega
        · rw [abs_of_nonpos (by omega)]
          omega)
    · rename_i hzEven
      obtain ⟨a,ha⟩ := hzEven
      omega
    · omega
  · have hp := abs_nonneg z
    by_cases ht : 0 ≤ (3*z+D)/2
    · rw [abs_of_nonneg ht]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega

theorem odd_run_identity (D z : ℤ) (hD : Odd D) (k : ℕ)
    (hword : ∀ i < k, Odd ((signedNumeratorStep D)^[i] z)) :
    (2:ℤ)^k*((signedNumeratorStep D)^[k] z + D) = 3^k*(z+D) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have first := ih (fun i hi => hword i (by omega))
    have last := odd_step D ((signedNumeratorStep D)^[k] z) hD (hword k (by omega))
    rw [iterate_succ_apply', pow_succ (2:ℤ), pow_succ (3:ℤ)]
    linear_combination (2:ℤ)^k * last + 3*first

theorem step_growth (x : ℕ) : 2*(shortcutStep x+1) ≤ 3*(x+1) := by
  unfold shortcutStep
  split <;> omega

theorem iter_growth (x j : ℕ) :
    2^j*(shortcutStep^[j] x+1) ≤ 3^j*(x+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_left (2^j) (step_growth (shortcutStep^[j] x))
    rw [iterate_succ_apply', pow_succ (2:ℕ), pow_succ (3:ℕ)]
    calc
      _ ≤ 3*(2^j*(shortcutStep^[j] x+1)) := by
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
      _ ≤ 3^j*3*(x+1) := by
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left 3 ih

/-- An odd run of length `k` from `z` forces `2^k ∣ z + D`. -/
theorem odd_run_dvd (D z : ℤ) (hD : Odd D) (k : ℕ)
    (hword : ∀ i < k, Odd ((signedNumeratorStep D)^[i] z)) : (2:ℤ)^k ∣ z + D := by
  have h := odd_run_identity D z hD k hword
  have h1 : (2:ℤ)^k ∣ 3^k*(z+D) := ⟨_, h.symm⟩
  exact (IsCoprime.pow (show IsCoprime (2:ℤ) 3 from ⟨-1, 1, by norm_num⟩)).dvd_of_dvd_mul_left h1

/-- Odd-run length bound: a nonzero `z + D` with `|z| + D ≤ 2^M` admits runs of length `≤ M`. -/
theorem run_length {D z : ℤ} (hD : Odd D) (hD0 : 0 < D) {k M : ℕ}
    (hword : ∀ i < k, Odd ((signedNumeratorStep D)^[i] z)) (hne : z + D ≠ 0)
    (hb : |z| + D ≤ 2^M) : k ≤ M := by
  have hd := odd_run_dvd D z hD k hword
  have h1 : (2:ℤ)^k ≤ |z+D| := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
  have h2 : |z+D| ≤ |z| + D := by
    have := abs_add_le z D
    rwa [abs_of_pos hD0] at this
  have h3 : ((2^k : ℕ) : ℤ) ≤ ((2^M : ℕ) : ℤ) := by push_cast; linarith
  have h4 : 2^k ≤ 2^M := by exact_mod_cast h3
  by_contra h
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (show M < k by omega)
  omega

/-- The signed numerator envelope over `t` steps. -/
theorem envelope_iter (D z : ℤ) (hD : 0 < D) :
    ∀ t : ℕ, (2:ℤ)^t * (|(signedNumeratorStep D)^[t] z| + D) ≤ 3^t * (|z| + D)
  | 0 => by simp
  | t + 1 => by
    rw [iterate_succ_apply', pow_succ, pow_succ]
    have h1 := numerator_envelope D ((signedNumeratorStep D)^[t] z) hD
    have h2 := envelope_iter D z hD t
    have p2 : (0:ℤ) ≤ 2^t := by positivity
    calc (2:ℤ)^t * 2 * (|signedNumeratorStep D ((signedNumeratorStep D)^[t] z)| + D)
        = 2^t * (2 * (|signedNumeratorStep D ((signedNumeratorStep D)^[t] z)| + D)) := by ring
      _ ≤ 2^t * (3 * (|(signedNumeratorStep D)^[t] z| + D)) := mul_le_mul_of_nonneg_left h1 p2
      _ = 3 * (2^t * (|(signedNumeratorStep D)^[t] z| + D)) := by ring
      _ ≤ 3 * (3^t * (|z| + D)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 3^t * 3 * (|z| + D) := by ring

#print axioms odd_run_identity
#print axioms numerator_envelope
#print axioms iter_growth
#print axioms run_length
#print axioms envelope_iter

end CollatzConjecture.Row314SignedGrowth

namespace CollatzConjecture.Row314ExternalCycle

open Function
open Row314ShieldPowerWindow (exponentAt baseExponent exponentPeriod)

set_option exponentiation.threshold 5000

def externalExponent (q : ℕ) : ℕ := exponentAt q - 2136

def external (q : ℕ) : ℕ := (4*2^(externalExponent q)-2)/3

theorem exponent_shape (q : ℕ) :
    externalExponent q = 4660752673331193 + exponentPeriod*q := by
  unfold externalExponent exponentAt baseExponent
  omega

private theorem power_phase_progression (r L a q : ℕ)
    (seed : Nat.powMod 2 r 27 = a) (period : Nat.powMod 2 L 27 = 1) :
    (2:ℕ)^(r + L*q) % 27 = a := by
  rw [Nat.powMod_def] at seed period
  calc
    _ = (2^r * (2^L)^q) % 27 := by rw [pow_add,pow_mul]
    _ = ((2^r % 27) * ((2^L)^q % 27)) % 27 := Nat.mul_mod _ _ _
    _ = (a * ((2^L % 27)^q % 27)) % 27 := by rw [seed,Nat.pow_mod]
    _ = a := by rw [period,one_pow,show 1 % 27 = 1 by decide,mul_one,← seed,Nat.mod_mod]

theorem address_phase (q : ℕ) : (2:ℕ)^(externalExponent q) % 27 = 8 := by
  rw [exponent_shape]
  exact power_phase_progression 4660752673331193 exponentPeriod 8 q (by decide +kernel)
    (by decide +kernel)

theorem address_contacts (q : ℕ) :
    0<external q ∧ external q % 9=1 ∧
    shortcutStep^[2] (external q) = 2^(externalExponent q) ∧
    9*external q-1 = 12*2^(externalExponent q)-7 := by
  let w := 2^(externalExponent q)/27
  have powShape : (2:ℕ)^(externalExponent q)=8+27*w := by
    have h := Nat.mod_add_div (2^(externalExponent q)) 27
    rw [address_phase] at h
    exact h.symm
  have addrShape : external q = 10+36*w := by
    unfold external
    rw [powShape]
    omega
  refine ⟨by rw [addrShape]; omega, by rw [addrShape]; omega, ?_, ?_⟩
  · rw [addrShape, show 10+36*w=10+2^2*(9*w) by ring, shortcutIterate_add_pow]
    rw [show shortcutStep^[2] 10=8 by decide, show shortcutSlope 2 10=3 by decide, powShape]
    ring
  · rw [addrShape,powShape]
    omega

private theorem one_cycle (a : ℕ) (ha : 0 < a) :
    shortcutStep^[3] (12*(8*a)-7) = 108*a-7 := by
  have h : 12*(8*a)-7 = 1+2^3*(12*a-1) := by omega
  rw [h, shortcutIterate_add_pow, show shortcutStep^[3] 1=2 by decide,
    show shortcutSlope 3 1=9 by decide]
  omega

private theorem full_cycles (r p : ℕ) :
    shortcutStep^[3*r] (12*(2^(3*r)*3^(2*p))-7) = 12*3^(2*(r+p))-7 := by
  induction r generalizing p with
  | zero => simp
  | succ r ih =>
    have input : 2^(3*(r+1))*3^(2*p) = 8*(2^(3*r)*3^(2*p)) := by
      rw [show 3*(r+1)=3+3*r by omega,pow_add]
      ring
    rw [input, show 3*(r+1)=3*r+3 by omega, iterate_add_apply, one_cycle _ (by positivity)]
    have next :
        108*(2^(3*r)*3^(2*p))-7 = 12*(2^(3*r)*3^(2*(p+1)))-7 := by
      rw [show 2*(p+1)=2*p+2 by omega,pow_add]
      congr 1
      ring
    rw [next, ih, show r+(p+1)=r+1+p by omega]

theorem exponent_multiple (q : ℕ) : 3 ∣ externalExponent q := by
  rw [exponent_shape]
  unfold exponentPeriod
  omega

theorem external_cycle_endpoint (q : ℕ) :
    shortcutStep^[externalExponent q] (9*external q-1) =
      12*3^(2*(externalExponent q/3))-7 := by
  rw [(address_contacts q).2.2.2]
  obtain ⟨r, hr⟩ := exponent_multiple q
  rw [hr, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  simpa using full_cycles r 0

theorem late_clock_scalars :
    (3:ℕ)^17 < 2^27 ∧ 12*2^3378 < 3^2134 := by
  decide +kernel

#print axioms address_contacts
#print axioms external_cycle_endpoint
#print axioms late_clock_scalars

end CollatzConjecture.Row314ExternalCycle
