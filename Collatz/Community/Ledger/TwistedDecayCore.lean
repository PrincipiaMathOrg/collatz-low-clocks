import Collatz.Community.Ledger.FourBlockerShareCore

/- Twisted Fourier unnormalised decay (lean-222b0ce76093),
   staged core. Geometric decay composition from the rms
   contraction hypothesis, with exact constants. NOT
   established here: the C_r definition against n-a039061a6a,
   the rms identity or its tails, |gamma| <= 1, any Q(B)
   buyer link, or normalised gamma decay (not claimed).
   Per the critic note, a spectral identity alone pays no
   buyer. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.TwistedDecayCore

/-- Contraction factor. -/
def rho : ℚ := 25 / 49

theorem rho_range : 0 < rho ∧ rho < 1 := by
  unfold rho; norm_num

/-- Prefactor in the unnormalised decay bound. -/
def prefactor : ℚ := 13 / 49

theorem prefactor_range : 0 < prefactor ∧ prefactor < 1 := by
  unfold prefactor; norm_num

theorem first_step_bound :
    prefactor * rho = 325 / 2401 := by
  unfold prefactor rho; norm_num

/-- Decay bound at level s (s >= 1), as a rational. -/
def bound (s : ℕ) : ℚ := prefactor * rho ^ (s - 1)

theorem bound_pos (s : ℕ) : 0 < bound s := by
  unfold bound
  exact mul_pos prefactor_range.1 (pow_pos rho_range.1 _)

theorem bound_succ (s : ℕ) (hs : 1 ≤ s) :
    bound (s + 1) = rho * bound s := by
  unfold bound
  have h : s + 1 - 1 = (s - 1) + 1 := by omega
  rw [h, pow_succ]
  ring

theorem bound_antitone {s t : ℕ} (hs : 1 ≤ s) (h : s ≤ t) :
    bound t ≤ bound s := by
  unfold bound
  apply mul_le_mul_of_nonneg_left _ (le_of_lt prefactor_range.1)
  apply pow_le_pow_of_le_one (le_of_lt rho_range.1)
    (le_of_lt rho_range.2)
  omega

/-- Composition interface: if |C| at level s is bounded by
    the decay bound (caller hypothesis from the rms identity
    and gamma bound, not proved here), then it is also
    bounded by the bound at any earlier level. -/
theorem decay_compose {C : ℕ → ℚ} {s t : ℕ}
    (hs : 1 ≤ s) (hst : s ≤ t) (hC : C t ≤ bound t) :
    C t ≤ bound s :=
  le_trans hC (bound_antitone hs hst)

/-- rms contraction iteration: a sequence contracting by rho
    each step satisfies a_s <= rho^s * a_0. -/
theorem rms_iterate {a : ℕ → ℚ}
    (h0 : 0 ≤ a 0)
    (hstep : ∀ s, a (s + 1) ≤ rho * a s) :
    ∀ s, a s ≤ rho ^ s * a 0 := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    calc a (s + 1) ≤ rho * a s := hstep s
      _ ≤ rho * (rho ^ s * a 0) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt rho_range.1)
      _ = rho ^ (s + 1) * a 0 := by rw [pow_succ]; ring

end CollatzConjecture.TwistedDecayCore
