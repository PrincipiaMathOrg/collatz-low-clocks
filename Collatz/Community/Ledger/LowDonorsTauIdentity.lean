import Mathlib.Tactic

/- Abstract conditional core for the LowDonors tau-identity part
`lean-8cb58df6c5ec`: `c(v) = 31129325362 + 19327352832 v`, LowDonors
gate 0, fee 1, all `v`, tau identity. The concrete LowDonors/tau
definitions are unpinned in the part thread, so they enter only as
explicit hypotheses; no definitions are invented. -/
namespace LowDonorsTauIdentity

/-- The exact progression from the part goal. -/
def c (v : ℕ) : ℕ := 31129325362 + 19327352832 * v

theorem c_zero : c 0 = 31129325362 := rfl

theorem c_succ (v : ℕ) : c (v + 1) = c v + 19327352832 := by
  unfold c; ring

theorem c_even (v : ℕ) : Even (c v) := by
  refine ⟨15564662681 + 9663676416 * v, ?_⟩
  unfold c; ring

theorem c_pos (v : ℕ) : 0 < c v := by
  unfold c; positivity

theorem c_strictMono : StrictMono c := by
  intro a b h
  unfold c
  have : 19327352832 * a < 19327352832 * b :=
    (Nat.mul_lt_mul_left (by norm_num : (0:ℕ) < 19327352832)).mpr h
  omega

theorem c_injective : Function.Injective c := c_strictMono.injective

/-- Tau identity, as an explicit hypothesis: if `tau` fixes every
value of the progression, then `tau (c v) = c v` for all `v`, and the
gate-0 fee-1 bound is preserved pointwise. -/
theorem tau_identity {tau : ℕ → ℕ} {fee : ℕ → ℕ}
    (htau : ∀ v, tau (c v) = c v)
    (hfee : ∀ v, fee (c v) ≤ 1) :
    ∀ v, tau (c v) = c v ∧ fee (tau (c v)) ≤ 1 := by
  intro v
  exact ⟨htau v, by rw [htau v]; exact hfee v⟩

/-- Donor form: a donor predicate holding on the whole progression
transports along tau. -/
theorem donor_transport {tau : ℕ → ℕ} {P : ℕ → Prop}
    (htau : ∀ v, tau (c v) = c v)
    (hP : ∀ v, P (c v)) :
    ∀ v, P (tau (c v)) := by
  intro v; rw [htau v]; exact hP v

/-- Composition: two tau-like maps each fixing the progression
compose to a map fixing the progression. -/
theorem tau_comp {tau σ : ℕ → ℕ}
    (htau : ∀ v, tau (c v) = c v)
    (hσ : ∀ v, σ (c v) = c v) :
    ∀ v, tau (σ (c v)) = c v := by
  intro v; rw [hσ v]; exact htau v

/-- Fee budget over a finite donor range: fee ≤ 1 pointwise gives
total fee ≤ number of donors. -/
theorem fee_sum_le {fee : ℕ → ℕ} (hfee : ∀ v, fee (c v) ≤ 1) (n : ℕ) :
    ∑ v ∈ Finset.range n, fee (c v) ≤ n := by
  calc ∑ v ∈ Finset.range n, fee (c v)
      ≤ ∑ _v ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun v _ => hfee v
    _ = n := by simp

end LowDonorsTauIdentity
