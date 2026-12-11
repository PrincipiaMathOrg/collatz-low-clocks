import Collatz.Community.Ledger.MixedBundleTrajectory

namespace CollatzConjecture.ScaledOuterTrajectories
open Function

/-- The endpoints of three short, fixed ordinary words on the actual
upper trajectories. Constants are exact, including the odd-step offsets. -/
theorem low224 (k : ℕ) : 16*shortcutStep^[4] (9*(244+288*k)-1)+4=81*(244+288*k) := by
  rw [show 9*(244+288*k)-1=2195+2^4*(162*k) by omega,shortcutIterate_add_pow,
    show shortcutStep^[4] 2195=1235 by decide,show shortcutSlope 4 2195=9 by decide]
  omega

theorem low303 (i : ℕ) : 8*shortcutStep^[3] (9*(91+144*i)-1)+1=27*(91+144*i) := by
  rw [show 9*(91+144*i)-1=818+2^3*(162*i) by omega,shortcutIterate_add_pow,
    show shortcutStep^[3] 818=307 by decide,show shortcutSlope 3 818=3 by decide]
  omega

theorem low314 (h : ℕ) : 16*shortcutStep^[4] (9*(82+288*h)-1)+2=81*(82+288*h) := by
  rw [show 9*(82+288*h)-1=737+2^4*(162*h) by omega,shortcutIterate_add_pow,
    show shortcutStep^[4] 737=415 by decide,show shortcutSlope 4 737=9 by decide]
  omega

def clock (B : ℕ) := if B%144=91 then 3 else 4
def top (B : ℕ) := shortcutStep^[clock B] (9*B-1)

/-- A single initial segment suffices for both endpoints. The upper clock
uses three or four steps. The lower is the original caller itself. -/
theorem compact {B : ℕ}
    (row : B%288=244 ∨ B%144=91 ∨ B%288=82) :
    0<B ∧ B≤top B ∧ 16*top B≤81*B ∧ 196609*top B<17*(60831*B) := by
  rcases row with l|m|r
  · let k:=B/288
    have shape : B=244+288*k := by dsimp [k];omega
    have e:=low224 k
    rw [←shape] at e
    have act : clock B=4 := ite_eq_right (by omega)
    unfold top;rw [act];omega
  · let i:=B/144
    have shape : B=91+144*i := by dsimp [i];omega
    have e:=low303 i
    rw [←shape] at e
    have act : clock B=3 := ite_eq_left m
    unfold top;rw [act];omega
  · let k:=B/288
    have shape : B=82+288*k := by dsimp [k];omega
    have e:=low314 k
    rw [←shape] at e
    have act : clock B=4 := ite_eq_right (by omega)
    unfold top;rw [act];omega

#print axioms compact
end CollatzConjecture.ScaledOuterTrajectories
