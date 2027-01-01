import Mathlib

/-!
# Pre-collision pairs of evolved affine labels

An *evolved label* `(a, k) : ℤ × ℕ` stands for the affine family `t ↦ a + 3^k * t`
(the shortcut iterate of a dyadic class after `k` odd steps, in the usual
`T^j (r + 2^j t) = a + 3^k t` normal form).  Refining by a child bit `b`
(`t = b + 2 t'`) the value at `t' = 0` is `v = a + b * 3^k`, and one shortcut step
on the whole child family gives the label

* `(v / 2, k)` if `v` is even,
* `((3 v + 1) / 2, k + 1)` if `v` is odd.

`Pre b L M` says `L = (x, k)`, `M = (3x+1, k+1)` and `x + b * 3^k` is odd.

Main results (for every integer bit `b`, in particular `b = 0, 1`):

* `step_eq_iff` : two labels collide after one child step iff they are equal or form a
  pre-collision pair in one of the two orders;
* `step_eq_iff_of_ne`, `exists_collision_iff` : first collisions among distinct labels are
  exactly pre-collision pairs (also in finset form);
* `pairState_eq_zero_iff` : the pair state `(m, E)` is `(0,0)` iff the labels are equal;
* `pre_iff_pairState` : `Pre b L M` iff pair state `(0,1)` and the parity condition;
* `step_eq_iff_pairState` : collision iff pair state `(0,0)`, or `(0,1)` with merging parity
  in one of the two orders.

This formalizes the template of lean-e9622670f64c (note n-c3eb30e80c).
-/

namespace CollatzConjecture.PreCollisionPair

/-- An evolved label `(a, k)`: intercept and odd-step count. -/
abbrev Label := ℤ × ℕ

/-- Value of the child family at bit `b`. -/
def val (b : ℤ) (L : Label) : ℤ := L.1 + b * 3 ^ L.2

/-- One shortcut step on the child family of `L` at bit `b`. -/
def step (b : ℤ) (L : Label) : Label :=
  if val b L % 2 = 0 then (val b L / 2, L.2) else ((3 * val b L + 1) / 2, L.2 + 1)

/-- Pre-collision pair at bit `b`: `M = (3x+1, k+1)` for `L = (x, k)` with `x + b 3^k` odd. -/
def Pre (b : ℤ) (L M : Label) : Prop :=
  M = (3 * L.1 + 1, L.2 + 1) ∧ val b L % 2 = 1

/-- Pair state `(m, E)` of the ordered pair `((a,k),(c,l))`:
`m = (2c+1) 3^k - (2a+1) 3^l`, `E = l - k`. -/
def pairState (L M : Label) : ℤ × ℤ :=
  ((2 * M.1 + 1) * 3 ^ L.2 - (2 * L.1 + 1) * 3 ^ M.2, (M.2 : ℤ) - L.2)

lemma val_succ (b x : ℤ) (k : ℕ) : val b (3 * x + 1, k + 1) = 3 * val b (x, k) + 1 := by
  simp only [val, pow_succ]; ring

lemma step_of_pre {b : ℤ} {L M : Label} (h : Pre b L M) : step b L = step b M := by
  obtain ⟨a, k⟩ := L
  obtain ⟨hM, hodd⟩ := h
  subst hM
  have hv := val_succ b a k
  have he : (3 * val b (a, k) + 1) % 2 = 0 := by omega
  simp only [step, hv, he, hodd]
  simp

lemma ne_of_pre {b : ℤ} {L M : Label} (h : Pre b L M) : L ≠ M := by
  intro hLM
  obtain ⟨hM, -⟩ := h
  rw [← hLM] at hM
  have := congrArg Prod.snd hM
  simp at this

theorem step_eq_iff (b : ℤ) (L M : Label) :
    step b L = step b M ↔ L = M ∨ Pre b L M ∨ Pre b M L := by
  constructor
  · intro h
    obtain ⟨a, k⟩ := L
    obtain ⟨c, l⟩ := M
    have hvL : val b (a, k) = a + b * 3 ^ k := rfl
    have hvM : val b (c, l) = c + b * 3 ^ l := rfl
    unfold step at h
    split_ifs at h with hu hw hw
    · -- even / even
      rw [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      change k = l at h2
      have hv : val b (a, k) = val b (c, l) := by omega
      rw [hvL, hvM, ← h2] at hv
      left
      show (a, k) = (c, l)
      rw [Prod.mk.injEq]
      exact ⟨by linear_combination hv, h2⟩
    · -- L even, M odd: M is the pre-image
      rw [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      change k = l + 1 at h2
      have hv : val b (a, k) = 3 * val b (c, l) + 1 := by omega
      have hw' : val b (c, l) % 2 = 1 := by omega
      right; right
      refine ⟨?_, hw'⟩
      rw [hvL, hvM, h2, pow_succ] at hv
      show (a, k) = (3 * c + 1, l + 1)
      rw [Prod.mk.injEq]
      exact ⟨by linear_combination hv, h2⟩
    · -- L odd, M even: L is the pre-image
      rw [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      change k + 1 = l at h2
      have hv : val b (c, l) = 3 * val b (a, k) + 1 := by omega
      have hu' : val b (a, k) % 2 = 1 := by omega
      right; left
      refine ⟨?_, hu'⟩
      rw [hvL, hvM, ← h2, pow_succ] at hv
      show (c, l) = (3 * a + 1, k + 1)
      rw [Prod.mk.injEq]
      exact ⟨by linear_combination hv, h2.symm⟩
    · -- odd / odd
      rw [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      change k + 1 = l + 1 at h2
      have h2' : k = l := by omega
      have hv : val b (a, k) = val b (c, l) := by omega
      rw [hvL, hvM, ← h2'] at hv
      left
      show (a, k) = (c, l)
      rw [Prod.mk.injEq]
      exact ⟨by linear_combination hv, h2'⟩
  · rintro (h | h | h)
    · rw [h]
    · exact step_of_pre h
    · exact (step_of_pre h).symm

theorem step_eq_iff_of_ne (b : ℤ) {L M : Label} (hne : L ≠ M) :
    step b L = step b M ↔ Pre b L M ∨ Pre b M L := by
  rw [step_eq_iff]
  constructor
  · rintro (h | h)
    · exact absurd h hne
    · exact h
  · intro h; exact Or.inr h

/-- Set form: a finite set of labels has a collision among distinct members at bit `b`
iff it contains a pre-collision pair at bit `b`. -/
theorem exists_collision_iff (b : ℤ) (S : Finset Label) :
    (∃ L ∈ S, ∃ M ∈ S, L ≠ M ∧ step b L = step b M) ↔ ∃ L ∈ S, ∃ M ∈ S, Pre b L M := by
  constructor
  · rintro ⟨L, hL, M, hM, hne, h⟩
    rcases (step_eq_iff_of_ne b hne).1 h with h' | h'
    · exact ⟨L, hL, M, hM, h'⟩
    · exact ⟨M, hM, L, hL, h'⟩
  · rintro ⟨L, hL, M, hM, h⟩
    exact ⟨L, hL, M, hM, ne_of_pre h, step_of_pre h⟩

theorem pairState_eq_zero_iff (L M : Label) : pairState L M = (0, 0) ↔ L = M := by
  obtain ⟨a, k⟩ := L
  obtain ⟨c, l⟩ := M
  simp only [pairState, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have hl : l = k := by omega
    subst hl
    have hpos : (0 : ℤ) < 3 ^ l := by positivity
    have h3 : (2 * c + 1) * 3 ^ l = (2 * a + 1) * 3 ^ l := by linarith
    have h4 := mul_right_cancel₀ (ne_of_gt hpos) h3
    refine ⟨by omega, rfl⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

theorem pre_iff_pairState (b : ℤ) (L M : Label) :
    Pre b L M ↔ pairState L M = (0, 1) ∧ val b L % 2 = 1 := by
  obtain ⟨a, k⟩ := L
  obtain ⟨c, l⟩ := M
  simp only [Pre, pairState, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, hodd⟩
    refine ⟨⟨?_, ?_⟩, hodd⟩
    · ring
    · push_cast; ring
  · rintro ⟨⟨h1, h2⟩, hodd⟩
    have hl : l = k + 1 := by omega
    subst hl
    refine ⟨⟨?_, rfl⟩, hodd⟩
    have hpos : (0 : ℤ) < 3 ^ k := by positivity
    have h3 : (2 * c + 1) * 3 ^ k = (3 * (2 * a + 1)) * 3 ^ k := by
      have hp : (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [hp] at h1
      linarith
    have h4 := mul_right_cancel₀ (ne_of_gt hpos) h3
    omega

/-- Collision at bit `b` in terms of pair states. -/
theorem step_eq_iff_pairState (b : ℤ) (L M : Label) :
    step b L = step b M ↔
      pairState L M = (0, 0) ∨
      (pairState L M = (0, 1) ∧ val b L % 2 = 1) ∨
      (pairState M L = (0, 1) ∧ val b M % 2 = 1) := by
  rw [step_eq_iff, pairState_eq_zero_iff, pre_iff_pairState, pre_iff_pairState]

/-- The parity condition is essential: with even parity the same intercepts do not merge. -/
theorem not_step_eq_of_even (b x : ℤ) (k : ℕ) (h : val b (x, k) % 2 = 0) :
    step b (x, k) ≠ step b (3 * x + 1, k + 1) := by
  intro hs
  rcases (step_eq_iff b _ _).1 hs with h' | h' | h'
  · have := congrArg Prod.snd h'
    simp at this
  · have := h'.2
    omega
  · have := congrArg Prod.snd h'.1
    simp at this
    omega

end CollatzConjecture.PreCollisionPair
