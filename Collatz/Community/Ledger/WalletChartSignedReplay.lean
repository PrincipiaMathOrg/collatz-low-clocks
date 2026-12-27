import Collatz.Community.Ledger.WalletChartNaturalPrice
namespace CollatzConjecture.WalletChartSignedReplay
open WalletPositiveFareFloor (Path)
open WalletChartNaturalPrice (start Match realization Fee W)
open WalletChartNaturalPorts (owner slope)
open WalletCriticalSampleCheck (Row axis)
open WalletPumpedContacts (clock value)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
theorem shifted {j h x y} (p:Path j h x y) (d:ℤ):
    Path j h (x+2^j*d) (y+3^h*d):=by
  induction p generalizing d with
  | nil x=>simp;exact .nil _
  | @odd j h x y z p eq ih=>
    rw [pow_succ,show x+2^j*2*d=x+2^j*(2*d) by ring]
    apply Path.odd (ih (2*d))
    rw [pow_succ];linear_combination eq
  | @even j h x y z p eq ih=>
    rw [pow_succ,show x+2^j*2*d=x+2^j*(2*d) by ring]
    apply Path.even (ih (2*d));linear_combination eq
theorem actual (j a:ℕ):Path j (shortcutOddCount j a) ((a:ℤ)+1) ((T^[j] a:ℕ)+1):=by
  induction j with
  | zero=>exact .nil _
  | succ j ih=>
    rw [show j+1=j+1 by rfl,shortcutOddCount_add,Function.iterate_succ_apply']
    let z:=T^[j] a
    change Path (j+1) (shortcutOddCount j a+shortcutOddCount 1 z) _ ((T z:ℕ)+1)
    by_cases e:Even z
    · simp [shortcutOddCount,e]
      apply Path.even ih
      change 2*((T z:ℕ)+1)=(z:ℤ)+1+1
      simp [shortcutStep,e]
      rw [Nat.even_iff] at e;omega
    · simp [shortcutOddCount,e]
      apply Path.odd ih
      change 2*((T z:ℕ)+1)=3*((z:ℤ)+1)
      simp [shortcutStep,e]
      rw [Nat.even_iff] at e;omega
theorem extrapolate {z:Row} {b:Bool} {j h k R:ℕ} {n₀ R₀:ℕ} {a q:ℤ}
    (low:Path j h ((start false n₀:ℤ)+1) ((owner z b R₀:ℤ)+1))
    (hi:Path j k ((start true n₀:ℤ)+1) ((owner z (!b) R₀:ℤ)+1))
    (r:R= (R₀:ℤ)+q)
    (d₁:(slope z b:ℤ)*q=3^h*(3^19*a))
    (d₂:(slope z (!b):ℤ)*q=3^k*(3^25*a)):
    Match z b R j h k (n₀+2^j*a):=by
  obtain l:=shifted low (3^19*a)
  obtain u:=shifted hi (3^25*a)
  constructor
  · convert l using 1
    · simp [start];ring
    · unfold owner at *;push_cast at *;rw [r];linear_combination d₁
  · convert u using 1
    · simp [start];ring
    · unfold owner at *;push_cast at *;rw [r];linear_combination d₂
#print axioms actual
#print axioms extrapolate
end CollatzConjecture.WalletChartSignedReplay
