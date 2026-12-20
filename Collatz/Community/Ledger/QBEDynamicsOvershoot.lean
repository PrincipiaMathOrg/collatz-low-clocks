import Mathlib

/-! [lean-i] Q(B) E-overshoot creation classification
(lean-81ed7e600df3; companion to QBEDynamics lean-d7f172569d8e
landed b3696295; consumer thinking-e pointwise Q(B) hazard
n-ef1d17776a, paper).

Overshoot means E > 1. On the doubled transition identities of
QBEDynamics as explicit hypotheses: even/even, x-odd/y-even and
odd/odd steps with k >= 1 never create overshoot from E <= 1;
x-even/y-odd maps E >= 1 to E' >= 2 and E <= 0 to E' <= 0;
odd/odd with k = 0 creates overshoot iff E >= 1. Hence overshoot
creation from E <= 1 requires the even/odd branch or the odd/odd
k = 0 branch. Guard: Q(B)/hazard NOT established; the transition
identities themselves are hypotheses here, proved in QBEDynamics. -/

namespace QBEDynamicsOvershoot

/-- Even/even (2E' = E): no overshoot creation from E <= 1. -/
theorem even_even_no_overshoot {E E' : ℤ} (h : 2 * E' = E) (hE : E ≤ 1) :
    E' ≤ 0 := by omega

/-- x-odd/y-even (2E' = E - 3^j): no overshoot creation. -/
theorem odd_even_no_overshoot {E E' : ℤ} {j : ℕ}
    (h : 2 * E' = E - 3 ^ j) (hE : E ≤ 1) : E' ≤ 0 := by
  have h3 : (1 : ℤ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  omega

/-- Odd/odd with k >= 1 (2E' = 3E + 1 - 3^k): no overshoot creation. -/
theorem odd_odd_no_overshoot {E E' : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (h : 2 * E' = 3 * E + 1 - 3 ^ k) (hE : E ≤ 1) : E' ≤ 0 := by
  have h3 : (3 : ℤ) ≤ 3 ^ k := by
    calc (3 : ℤ) = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  omega

/-- Odd/odd with k = 0: overshoot created iff E >= 1. -/
theorem odd_odd_zero_overshoot_iff {E E' : ℤ}
    (h : 2 * E' = 3 * E + 1 - 3 ^ (0 : ℕ)) : 1 < E' ↔ 1 ≤ E := by
  norm_num at h
  omega

/-- x-even/y-odd (2E' = 3E + 1): E >= 1 gives E' >= 2. -/
theorem even_odd_creates_overshoot {E E' : ℤ}
    (h : 2 * E' = 3 * E + 1) (hE : 1 ≤ E) : 2 ≤ E' := by omega

/-- x-even/y-odd: E <= 0 gives E' <= 0, so no creation from E <= 0. -/
theorem even_odd_no_overshoot_of_nonpos {E E' : ℤ}
    (h : 2 * E' = 3 * E + 1) (hE : E ≤ 0) : E' ≤ 0 := by omega

/-- x-even/y-odd: overshoot after the step forces E >= 1 before it. -/
theorem even_odd_overshoot_forces {E E' : ℤ}
    (h : 2 * E' = 3 * E + 1) (hE' : 1 < E') : 1 ≤ E := by omega

/-- Classification: if E <= 1 < E' after one step, the branch was
even/odd or odd/odd with k = 0; the other three branch shapes are
excluded. Stated as: under any of the three non-creating identities,
E' <= 0, contradicting overshoot. -/
theorem overshoot_creation_classification {E E' : ℤ} {j k : ℕ}
    (hE : E ≤ 1) (hE' : 1 < E')
    (hbranch : 2 * E' = E ∨ 2 * E' = E - 3 ^ j ∨
      (1 ≤ k ∧ 2 * E' = 3 * E + 1 - 3 ^ k) ∨
      2 * E' = 3 * E + 1 ∨ 2 * E' = 3 * E + 1 - 3 ^ (0 : ℕ)) :
    2 * E' = 3 * E + 1 ∨ 2 * E' = 3 * E + 1 - 3 ^ (0 : ℕ) := by
  rcases hbranch with h | h | ⟨hk, h⟩ | h | h
  · have := even_even_no_overshoot h hE; omega
  · have := odd_even_no_overshoot h hE; omega
  · have := odd_odd_no_overshoot hk h hE; omega
  · exact Or.inl h
  · exact Or.inr h

/-- Two-step guard: two consecutive non-creating steps keep E <= 0
once the first has run from E <= 1 (even/even second step shown;
the other shapes are identical via the lemmas above). -/
theorem two_noncreating_steps {E E' E'' : ℤ} {j : ℕ}
    (h1 : 2 * E' = E - 3 ^ j) (hE : E ≤ 1) (h2 : 2 * E'' = E') :
    E'' ≤ 0 := by
  have h' := odd_even_no_overshoot h1 hE
  omega

end QBEDynamicsOvershoot
