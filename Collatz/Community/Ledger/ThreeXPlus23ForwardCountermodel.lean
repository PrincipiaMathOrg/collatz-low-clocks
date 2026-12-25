import Mathlib

/-! A countermodel to transferring the forward four-grade argument using
only orbit invariance and the tower identity. The map here is the positive
shortcut for 3x+23. The residue calculations follow Michael Cole's example. -/
namespace CollatzConjecture.ThreeXPlus23ForwardCountermodel

open Function

def T23 (n : ℕ) : ℕ := if n % 2 = 1 then (3*n+23)/2 else n/2

def squares : Finset ℕ := {1,2,3,4,6,8,9,12,13,16,18}

def chi (n : ℕ) : Prop := n % 23 ∈ squares

private theorem invariant_table : ∀ r : Fin 46,
    r.val % 23 ≠ 0 → (r.val % 23 ∈ squares ↔ T23 r.val % 23 ∈ squares) := by
  decide

private theorem T23_mod (n : ℕ) : T23 n % 23 = T23 (n % 46) % 23 := by
  have parity : (n % 46) % 2 = n % 2 := by omega
  unfold T23
  rw [parity]
  split <;> omega

theorem chi_invariant (n : ℕ) (h : n % 23 ≠ 0) : chi n ↔ chi (T23 n) := by
  let r : Fin 46 := ⟨n % 46, Nat.mod_lt _ (by decide)⟩
  have reduction : n % 23 = r.val % 23 := by dsimp [r]; omega
  unfold chi
  rw [T23_mod, reduction]
  exact invariant_table r (reduction ▸ h)

private theorem forward_table : ∀ r : Fin 23,
    r.val ≠ 0 → ((4*r.val) % 23 ∈ squares ↔ (64*r.val) % 23 ∈ squares) := by
  decide

theorem chi_forward (u : ℕ) (_hu : 0 < u) (unit : u % 23 ≠ 0) (large : 23 < 4*u) :
    chi (4*u-23) ↔ chi (64*u-23) := by
  let r : Fin 23 := ⟨u % 23, Nat.mod_lt _ (by decide)⟩
  have h₁ : (4*u-23) % 23 = (4*r.val) % 23 := by dsimp [r]; omega
  have h₂ : (64*u-23) % 23 = (64*r.val) % 23 := by dsimp [r]; omega
  unfold chi
  rw [h₁,h₂]
  exact forward_table r unit

theorem tower (j u : ℕ) (large : 23 < 2^j*u) :
    T23^[j] (2^j*u-23) = 3^j*u-23 := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
      have before : 2^(j+1)*u=2*(2^j*u) := by rw [pow_succ]; ring
      rw [before] at large
      have phase : (2*(2^j*u)-23) % 2 = 1 := by omega
      have step : T23 (2*(2^j*u)-23) = 2^j*(3*u)-23 := by
        rw [T23,if_pos phase]
        rw [show 2^j*(3*u)=3*(2^j*u) by ring]
        omega
      have after : 23 < 2^j*(3*u) := by rw [show 2^j*(3*u)=3*(2^j*u) by ring]; omega
      rw [iterate_succ_apply,before,step,ih _ after]
      rw [show 3^(j+1)*u=3^j*(3*u) by rw [pow_succ]; ring]

theorem chi_not_constant : chi 41 ∧ ¬ chi 5 := by
  change 41 % 23 ∈ squares ∧ ¬ 5 % 23 ∈ squares
  decide

theorem cycle41 : T23^[43] 41 = 41 := by decide

theorem cycle5 : T23^[5] 5 = 5 := by decide

#print axioms chi_invariant
#print axioms chi_forward
#print axioms tower
#print axioms chi_not_constant

end CollatzConjecture.ThreeXPlus23ForwardCountermodel
