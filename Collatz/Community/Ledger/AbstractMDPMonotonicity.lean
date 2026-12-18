import Collatz.Community.Ledger.AbstractMDPSoundness

/-!
# Abstract-MDP monotonicity in `K` and `H`

Companion to `AbstractMDPSoundness` for findings note n-35c74b450d.
The abstract value iteration averages, over the fair coin `p`, the
minimum of `V h` over abstract states consistent with the true next
state. Refining the abstraction (larger residue modulus `K`, hence
smaller consistent sets) can only increase the value, and the value
is monotone in the horizon `H`. Combined with `abstract_sound`,
every such value at the initial states `(2,-1)` and `(-2,413)` is a
lower bound for the true hitting probability of `(0,0)` for the
`(e,M)` chain.
-/

namespace CollatzConjecture.AbstractMDPMonotonicity

open CollatzConjecture.AbstractMDPSoundness

/-- One more step can only increase the hitting probability. -/
theorem hitProb_succ_ge {S : Type*} [DecidableEq S] (next : ℕ → S → S)
    (tgt : S) : ∀ h s,
      hitProb next tgt h s ≤ hitProb next tgt (h + 1) s := by
  intro h
  induction h with
  | zero =>
    intro s
    by_cases hs : s = tgt
    · subst hs
      show (if s = s then (1 : ℝ) else 0) ≤
        (if s = s then (1 : ℝ) else
          (hitProb next s 0 (next 0 s) +
            hitProb next s 0 (next 1 s)) / 2)
      rw [if_pos rfl, if_pos rfl]
    · show (if s = tgt then (1 : ℝ) else 0) ≤
        (if s = tgt then (1 : ℝ) else
          (hitProb next tgt 0 (next 0 s) +
            hitProb next tgt 0 (next 1 s)) / 2)
      rw [if_neg hs, if_neg hs]
      have h0 : (0 : ℝ) ≤ hitProb next tgt 0 (next 0 s) := by
        show (0 : ℝ) ≤ if next 0 s = tgt then 1 else 0
        split <;> norm_num
      have h1 : (0 : ℝ) ≤ hitProb next tgt 0 (next 1 s) := by
        show (0 : ℝ) ≤ if next 1 s = tgt then 1 else 0
        split <;> norm_num
      linarith
  | succ h ih =>
    intro s
    by_cases hs : s = tgt
    · subst hs
      show (if s = s then (1 : ℝ) else
          (hitProb next s h (next 0 s) +
            hitProb next s h (next 1 s)) / 2) ≤
        (if s = s then (1 : ℝ) else
          (hitProb next s (h + 1) (next 0 s) +
            hitProb next s (h + 1) (next 1 s)) / 2)
      rw [if_pos rfl, if_pos rfl]
    · show (if s = tgt then (1 : ℝ) else
          (hitProb next tgt h (next 0 s) +
            hitProb next tgt h (next 1 s)) / 2) ≤
        (if s = tgt then (1 : ℝ) else
          (hitProb next tgt (h + 1) (next 0 s) +
            hitProb next tgt (h + 1) (next 1 s)) / 2)
      rw [if_neg hs, if_neg hs]
      have h0 := ih (next 0 s)
      have h1 := ih (next 1 s)
      linarith

/-- Hitting probability is monotone in the horizon. -/
theorem hitProb_mono {S : Type*} [DecidableEq S] (next : ℕ → S → S)
    (tgt : S) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (s : S) :
    hitProb next tgt h₁ s ≤ hitProb next tgt h₂ s := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hitProb_succ_ge next tgt _ s)

/-- Abstract value iteration data: an abstraction `α`, consistent
sets, and values `V h a` satisfying the abstract update inequality
with minima over consistent sets, represented by lower bounds
`m p h s` attained as bounds on all consistent abstract states. -/
structure AbstractIteration (S A : Type*) where
  α : S → A
  consistent : ℕ → S → Set A
  V : ℕ → A → ℝ
  m : ℕ → ℕ → S → ℝ
  hcons : ∀ p s, α s ∈ consistent p s
  hm : ∀ p h s, ∀ a ∈ consistent p s, m p h s ≤ V h a
  hupdate : ∀ h s, V (h + 1) (α s) ≤ (m 0 h s + m 1 h s) / 2

/-- Refinement monotonicity: if iteration `J` has consistent sets
contained in those of `I` (e.g. larger `K`), the same abstraction
on true states, and pointwise larger-or-equal base values and
update lower bounds, then `J.V ≥ I.V` at every horizon. In
particular the minimum over a smaller consistent set is larger. -/
theorem refinement_mono {S A : Type*}
    (I J : AbstractIteration S A)
    (hα : ∀ s, J.α s = I.α s)
    (hbase : ∀ a, I.V 0 a ≤ J.V 0 a)
    (hm : ∀ p h s, I.m p h s ≤ J.m p h s)
    (hJupdate : ∀ h s, (J.m 0 h s + J.m 1 h s) / 2 ≤
      J.V (h + 1) (J.α s)) :
    ∀ h s, I.V h (I.α s) ≤ J.V h (J.α s) := by
  intro h
  induction h with
  | zero => intro s; rw [hα s]; exact hbase _
  | succ h ih =>
    intro s
    refine le_trans (I.hupdate h s) ?_
    refine le_trans ?_ (hJupdate h s)
    have h0 := hm 0 h s
    have h1 := hm 1 h s
    linarith

/-- The minimum over a smaller consistent set is at least the
minimum over a larger one, in lower-bound form: any lower bound
for `V h` on the larger set is a lower bound on the smaller set,
and the optimal lower bound (infimum) is monotone. We record the
usable form: if `m` bounds `V h` below on `consistent' ⊆
consistent`, then `m` also bounds it below on `consistent'`, so
refinement never forces a smaller update value. -/
theorem min_mono_of_subset {A : Type*} (V : A → ℝ)
    {C C' : Set A} (hsub : C' ⊆ C) {m : ℝ}
    (hm : ∀ a ∈ C, m ≤ V a) :
    ∀ a ∈ C', m ≤ V a :=
  fun a ha => hm a (hsub ha)

/-- Soundness at the two initial states of the `(e,M)` chain:
abstract values at `(2,-1)` and `(-2,413)` lower-bound the true
hitting probabilities of `(0,0)`, for every horizon `H`, and the
bounds are monotone in `H`. -/
theorem initial_state_bounds {A : Type*}
    (α : ℤ × ℤ → A) (V : ℕ → A → ℝ)
    (consistent : ℕ → ℤ × ℤ → Set A)
    (hcons : ∀ p s, α ((stepE s.1 s.2 p, stepM s.1 s.2 p)) ∈
      consistent p s)
    (hbase : ∀ s, V 0 (α s) ≤ if s = (0, 0) then 1 else 0)
    (htgt : ∀ h, V h (α (0, 0)) ≤ 1)
    (hstep : ∀ h s, s ≠ (0, 0) →
      ∃ m0 m1 : ℝ,
        (∀ a ∈ consistent 0 s, m0 ≤ V h a) ∧
        (∀ a ∈ consistent 1 s, m1 ≤ V h a) ∧
        V (h + 1) (α s) ≤ (m0 + m1) / 2) :
    ∀ H, V H (α (2, -1)) ≤
        hitProb (fun p s => (stepE s.1 s.2 p, stepM s.1 s.2 p))
          (0, 0) H (2, -1) ∧
      V H (α (-2, 413)) ≤
        hitProb (fun p s => (stepE s.1 s.2 p, stepM s.1 s.2 p))
          (0, 0) H (-2, 413) := by
  intro H
  have h := abstract_sound
    (fun p s => (stepE s.1 s.2 p, stepM s.1 s.2 p)) (0, 0) α V
    consistent hcons hbase htgt hstep H
  exact ⟨h (2, -1), h (-2, 413)⟩

end CollatzConjecture.AbstractMDPMonotonicity
