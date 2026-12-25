import Mathlib

namespace CollatzConjecture.FiniteStateRationalAddress

/- Finite-state address core. The identification of the abstract state
orbit with a ray-29 wallet address, and membership of the resulting
ultimately periodic address in the bad set `E`, are explicit caller
hypotheses; this file proves the finite-state periodicity mechanism. -/

/-- A digit/address stream is ultimately periodic if from some
preperiod `μ` it repeats with a positive period `p`. -/
def UltimatelyPeriodic {α : Type*} (a : ℕ → α) : Prop :=
  ∃ μ p : ℕ, 0 < p ∧ ∀ n : ℕ, a (μ + n + p) = a (μ + n)

/-- The state orbit of a deterministic finite-state machine is
ultimately periodic: some state repeats, and determinism propagates
the repeat forever. -/
theorem orbit_ultimately_periodic {S : Type*} [Finite S]
    (next : S → S) (s₀ : S) :
    UltimatelyPeriodic (fun n => next^[n] s₀) := by
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => next^[n] s₀)
  wlog hlt : i < j generalizing i j with H
  · exact H j i (Ne.symm hij) hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
  refine ⟨i, j - i, Nat.sub_pos_of_lt hlt, fun n => ?_⟩
  have hji : i + (j - i) = j := Nat.add_sub_cancel' hlt.le
  have step : ∀ m : ℕ, next^[i + m + (j - i)] s₀ = next^[i + m] s₀ := by
    intro m
    have e1 : i + m + (j - i) = m + j := by omega
    have e2 : i + m = m + i := by omega
    rw [e1, e2, Function.iterate_add_apply, Function.iterate_add_apply, hEq]
  exact step n

/-- Any output stream read off a finite-state orbit (digits of the
address, accept/reject flags, wallet symbols) is ultimately periodic
with the same preperiod and period. -/
theorem output_ultimately_periodic {S α : Type*} [Finite S]
    (next : S → S) (s₀ : S) (out : S → α) :
    UltimatelyPeriodic (fun n => out (next^[n] s₀)) := by
  obtain ⟨μ, p, hp, hper⟩ := orbit_ultimately_periodic next s₀
  exact ⟨μ, p, hp, fun n => congrArg out (hper n)⟩

/-- Bad-address witness: if every state of the orbit lies in a bad set
`Bad`, then the ultimately periodic cycle itself consists of bad
states, so the periodic tail is a finite certificate of badness. -/
theorem bad_cycle_witness {S : Type*} [Finite S]
    (next : S → S) (s₀ : S) (Bad : S → Prop)
    (hbad : ∀ n : ℕ, Bad (next^[n] s₀)) :
    ∃ μ p : ℕ, 0 < p ∧
      (∀ n : ℕ, next^[μ + n + p] s₀ = next^[μ + n] s₀) ∧
      (∀ k : ℕ, k < p → Bad (next^[μ + k] s₀)) := by
  obtain ⟨μ, p, hp, hper⟩ := orbit_ultimately_periodic next s₀
  exact ⟨μ, p, hp, hper, fun k _ => hbad (μ + k)⟩

/-- Rational-address form: the digit stream of any finite-state
address generator is ultimately periodic, which is the digit-stream
characterisation of a rational address. Membership of that rational
address in a bad set `E` is the caller's explicit hypothesis `hE`. -/
theorem rational_bad_address {S : Type*} [Finite S]
    (next : S → S) (s₀ : S) (digit : S → ℕ)
    (E : (ℕ → ℕ) → Prop)
    (hE : E (fun n => digit (next^[n] s₀))) :
    UltimatelyPeriodic (fun n => digit (next^[n] s₀)) ∧
      E (fun n => digit (next^[n] s₀)) :=
  ⟨output_ultimately_periodic next s₀ digit, hE⟩

/-- The period can be taken no larger than the number of states plus
the preperiod bound coming from the first repeat: there is a repeat
among the first `Fintype.card S + 1` states. -/
theorem repeat_within_card {S : Type*} [Fintype S]
    (next : S → S) (s₀ : S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ next^[i] s₀ = next^[j] s₀ := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective
      (fun i : Fin (Fintype.card S + 1) => next^[i.val] s₀) := by
    intro a b hab
    by_contra hne
    by_cases hlt : a.val < b.val
    · exact absurd hab (h a.val b.val hlt (Nat.le_of_lt_succ b.isLt))
    · have hlt' : b.val < a.val :=
        lt_of_le_of_ne (not_lt.mp hlt) (fun e => hne (Fin.ext e.symm))
      exact absurd hab.symm (h b.val a.val hlt' (Nat.le_of_lt_succ a.isLt))
  have := Fintype.card_le_of_injective _ hinj
  simp at this

end CollatzConjecture.FiniteStateRationalAddress
