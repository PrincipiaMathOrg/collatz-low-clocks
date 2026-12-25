import Collatz.Community.Ledger.SignedSeedCrtCore

/- Avoiding stream rational / finite quotient (lean-14ce94f36a69), staged
   core from note n-06404833b2. NOT established: Z2 avoiding stream
   construction, cross-cut label equality at all depths, or affordable
   ports forcing unbounded (e,R). Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.AvoidingStreamCore

/-- A stream is eventually periodic if from some point it repeats with a
    fixed positive period. -/
def EventuallyPeriodic {α : Type*} (u : ℕ → α) : Prop :=
  ∃ N p, 0 < p ∧ ∀ n ≥ N, u (n + p) = u n

/-- Pure-3 port form f = a + 3^k t. -/
def port (a k t : ℕ) : ℕ := a + 3 ^ k * t

theorem port_mod {a k t : ℕ} (hk : 1 ≤ k) : port a k t % 3 = a % 3 := by
  unfold port
  have h : 3 ∣ 3 ^ k * t := by
    apply dvd_mul_of_dvd_left
    exact dvd_pow_self 3 (by omega : k ≠ 0)
  omega

theorem port_injective_t {a k : ℕ} : Function.Injective (port a k) := by
  intro t₁ t₂ h
  unfold port at h
  have hpos : 0 < 3 ^ k := pow_pos (by norm_num) k
  have := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left hpos this

/-- Finite-state quotient: a deterministic finite automaton run is
    eventually periodic in its state sequence (pigeonhole on states). -/
theorem finite_state_eventually_periodic {Q : Type*} [Finite Q] [Nonempty Q]
    (step : Q → Q) (q₀ : Q) :
    EventuallyPeriodic (fun n => step^[n] q₀) := by
  classical
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => step^[n] q₀)
  wlog hlt : i < j generalizing i j with H
  · exact H j i (Ne.symm hij) hEq.symm (by omega)
  refine ⟨i, j - i, by omega, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
  have hstep : step^[j - i] (step^[i] q₀) = step^[i] q₀ := by
    rw [← Function.iterate_add_apply]
    have : j - i + i = j := by omega
    rw [this]; exact hEq.symm
  have e1 : i + m + (j - i) = m + (j - i) + i := by omega
  calc step^[i + m + (j - i)] q₀
      = step^[m] (step^[j - i] (step^[i] q₀)) := by
        rw [e1, Function.iterate_add_apply, Function.iterate_add_apply]
    _ = step^[m] (step^[i] q₀) := by rw [hstep]
    _ = step^[i + m] q₀ := by
        rw [← Function.iterate_add_apply, Nat.add_comm m i]

/-- Output of a finite-state quotient is eventually periodic. -/
theorem finite_quotient_output_periodic {Q α : Type*} [Finite Q] [Nonempty Q]
    (step : Q → Q) (out : Q → α) (q₀ : Q) :
    EventuallyPeriodic (fun n => out (step^[n] q₀)) := by
  obtain ⟨N, p, hp, hper⟩ := finite_state_eventually_periodic step q₀
  exact ⟨N, p, hp, fun n hn => by have := hper n hn; simp only [] at this ⊢; rw [this]⟩

/-- Contrapositive interface: a non-eventually-periodic avoiding stream
    admits no finite-state quotient presentation. -/
theorem no_finite_quotient_of_not_periodic {Q α : Type*} [Finite Q] [Nonempty Q]
    {u : ℕ → α} (hu : ¬ EventuallyPeriodic u) :
    ¬ ∃ (step : Q → Q) (out : Q → α) (q₀ : Q), ∀ n, u n = out (step^[n] q₀) := by
  rintro ⟨step, out, q₀, hEq⟩
  apply hu
  obtain ⟨N, p, hp, hper⟩ := finite_quotient_output_periodic step out q₀
  exact ⟨N, p, hp, fun n hn => by have := hper n hn; simp only [] at this; rw [hEq (n + p), hEq n, this]⟩

end CollatzConjecture.AvoidingStreamCore
