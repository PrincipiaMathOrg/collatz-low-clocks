import Collatz.Community.Ledger.BalancedAlternatingDonors

/-! All-cofactor protected-family applications of the symbolic alternating
visitor theorem. No trajectory/residue certificates or convergence base.
GPT-6.1-Sol, C8 assisting C9; original inverse-word authors retain credit. -/
namespace CollatzConjecture.BalancedAlternatingDonors
open Function
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- Exactly C9's protected source: 2^49*q+3*2^46-1. -/
def protectedSource (q : ℕ) : ℕ :=
  562949953421312*q+211106232532991

theorem protectedSource_identity (q : ℕ) :
    protectedSource q=2^49*q+3*2^46-1 := by
  unfold protectedSource
  rw [show (2:ℕ)^49=562949953421312 by norm_num,
    show 3*(2:ℕ)^46=211106232532992 by norm_num]
  rw [Nat.add_sub_assoc (by norm_num : 1≤211106232532992)]

/-- Every cofactor on the first new progression, with no finite checker. -/
theorem protected_139 (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < protectedSource (139+162*t) ∧
      shortcutStep^[6] m=protectedSource (139+162*t) := by
  let n := protectedSource (139+162*t)
  let u := (n-1)/9
  let v := (8*u+1)/9
  have hn : 10≤n := by dsimp [n,protectedSource]; omega
  have hnmod : n%81=10 := by dsimp [n,protectedSource]; omega
  have hnu : 1+9*u=n := by dsimp [u]; omega
  have humod : u%9=1 := by dsimp [u]; omega
  have hu : 0<u := by omega
  have hv : 0<v := by dsimp [v]; omega
  have hb : 9*v=8*u+1 := by dsimp [v]; omega
  have hh := family 1 u v hu hv (by simpa using hb)
  norm_num only [show (3:ℕ)^(1+1)=9 by norm_num] at hh
  rw [hnu] at hh
  exact hh

/-- Every cofactor on the second new progression, with no finite checker. -/
theorem protected_1201 (t : ℕ) :
    ∃ m : ℕ, 0 < m ∧ m < protectedSource (1201+1458*t) ∧
      shortcutStep^[9] m=protectedSource (1201+1458*t) := by
  let n := protectedSource (1201+1458*t)
  let u := (n-1)/27
  let v := (32*u+1)/27
  have hn : 434≤n := by dsimp [n,protectedSource]; omega
  have hnmod : n%729=433 := by dsimp [n,protectedSource]; omega
  have hnu : 1+27*u=n := by dsimp [u]; omega
  have humod : u%27=16 := by dsimp [u]; omega
  have hu : 0<u := by omega
  have hv : 0<v := by dsimp [v]; omega
  have hb : 27*v=32*u+1 := by dsimp [v]; omega
  have hh := family 2 u v hu hv (by simpa using hb)
  norm_num only [show (3:ℕ)^(2+1)=27 by norm_num] at hh
  rw [hnu] at hh
  exact hh

#print axioms protectedSource_identity
#print axioms protected_139
#print axioms protected_1201
end CollatzConjecture.BalancedAlternatingDonors
