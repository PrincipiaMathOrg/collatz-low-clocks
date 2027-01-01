import Collatz.Community.Ledger.OriginalGate54Contacts
namespace CollatzConjecture.Original54HeightOne
open Function
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
def B (z : ℕ) := 46763493202+154618822656*z
def d (z : ℕ) := 8322897106+27518828544*z
theorem low (z : ℕ) : shortcutStep^[25] (B z)=shortcutStep^[13] (d z) := by
  have a : B z=46763493202+2^25*(4608*z) := by unfold B;omega
  have b : d z=8322897106+2^13*(3359232*z) := by unfold d;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[25] 46763493202=2221945310 by decide +kernel,
    show shortcutStep^[13] 8322897106=2221945310 by decide +kernel,
    show shortcutSlope 25 46763493202=1594323 by decide +kernel,
    show shortcutSlope 13 8322897106=2187 by decide +kernel]
  ring
theorem high (z : ℕ) : shortcutStep^[34] (9*B z-1)=shortcutStep^[22] (9*d z-1) := by
  have a : 9*B z-1=420871438817+2^34*(81*z) := by unfold B;omega
  have b : 9*d z-1=74906073953+2^22*(59049*z) := by unfold d;omega
  rw [a,b,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[34] 420871438817=28473014009 by decide +kernel,
    show shortcutStep^[22] 74906073953=28473014009 by decide +kernel,
    show shortcutSlope 34 420871438817=1162261467 by decide +kernel,
    show shortcutSlope 22 74906073953=1594323 by decide +kernel]
  ring

theorem rows (z : ℕ) : B z=82+576*(81186620+268435456*z) ∧
    d z=82+576*(14449474+47775744*z) := by unfold B d; constructor <;> omega

theorem strict (z : ℕ) : 5*d z<B z ∧ 4096*d z=729*B z+1918 := by unfold B d;constructor <;> omega

theorem payment {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (z : ℕ)
    (donor : P (d z) ↔ P (9*d z-1)) : P (B z) ↔ P (9*B z-1) := by
  have a:=OriginalGate54Contacts.labels inv 25 (B z)
  have c:=OriginalGate54Contacts.labels inv 34 (9*B z-1)
  rw [low] at a
  rw [high] at c
  exact (a.trans (OriginalGate54Contacts.labels inv 13 _).symm).trans
    (donor.trans ((OriginalGate54Contacts.labels inv 22 _).trans c.symm))

#print axioms rows
#print axioms strict
#print axioms payment
end CollatzConjecture.Original54HeightOne
