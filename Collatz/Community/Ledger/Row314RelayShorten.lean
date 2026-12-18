import Collatz.Community.Ledger.Row314RelayTiers
import Collatz.Community.Ledger.Row314RelayBeam

/-!
The two signed positions yield sixty-three comparisons per column.
When the descending gate holds on multiples of 3^18, 3^13 and 1,
the cutoffs improve to 28, 18 and 7.
-/
namespace CollatzConjecture.Row314RelayShorten
open Row314CriticalTransfer (Inv)
open Row314RelaySwitch (Move Given down Jump)
open Row314RelayLattice (F)
open Row314RelayPositive (unit_pow twice)
open Row314RelayElevate (Stable Falling identify combine)
open Row314RelayTiers (gain0 gain13 gain18)
open Row314RelayHinge (Run transport chain finish)
open Row314RelayStride (Period)
set_option maxRecDepth 30000
set_option maxHeartbeats 13000000

variable {P : ℕ → Prop} {s : Bool} {x m p q : ℕ}

theorem above (h : Stable P p) (b : p≤ q) : Stable P q :=
  fun v d => h v (dvd_trans (pow_dvd_pow 3 b) d)

theorem start (i : Inv P) (h : Period P 94 5) : Stable P 94 := by
  rintro v ⟨u,rfl⟩
  exact Row314RelayStride.every i h (by decide) u

theorem middle (i : Inv P) (d : Falling P 18) : Stable P 42 :=
  combine (k:=11) i d (by decide) (gain18 i d) (by decide)

theorem late (i : Inv P) (d : Falling P 13) : Stable P 27 :=
  above (p:=26) (combine (q:=26) i d (by decide) (gain13 i d) (by decide)) (by decide)

theorem last (i : Inv P) (d : Falling P 0) : Stable P 10 :=
  combine (k:=2) i d (by decide) (gain0 i d) (by decide)

theorem even (i : Inv P) (h : Stable P (3*m)) (u : x%3≠0)
    (a : Run P s x (2*m)) : Move s (F P x) (P x) := by
  have z:=identify i h u
  rw [pow_mul 3 3] at z
  exact transport (chain i a) Iff.rfl z.symm

theorem odd (i : Inv P) (h : Stable P (3*m+1)) (u : x%3≠0)
    (a : Run P s x (2*m+1)) : Move s (F P x) (P x) := by
  have z:=identify i h (x:=2*x) (by omega)
  rw [show 3^(3*m+1)*(2*x)=6*(27^m*x) by
        rw [pow_succ (3:ℕ) (3*m),pow_mul 3 3]
        ring] at z
  exact transport (finish i a) Iff.rfl (z.symm.trans (twice i x))

theorem cut63 (i : Inv P) (h : Period P 94 5) (u : x%3≠0)
    (a : Run P s x 63) : Move s (F P x) (P x) :=
  odd (m:=31) i (start i h) u a

theorem cut28 (i : Inv P) (d : Falling P 18) (u : x%3≠0)
    (a : Run P s x 28) : Move s (F P x) (P x) :=
  even (m:=14) i (middle i d) u a

theorem cut18 (i : Inv P) (d : Falling P 13) (u : x%3≠0)
    (a : Run P s x 18) : Move s (F P x) (P x) :=
  even (m:=9) i (late i d) u a

theorem cut7 (i : Inv P) (d : Falling P 0) (u : x%3≠0)
    (a : Run P s x 7) : Move s (F P x) (P x) :=
  odd (m:=3) i (last i d) u a

theorem jump (i : Inv P) (d : Falling P 0) (u : x%3≠0) :
    P x → F P x := by
  have t:=Row314RelayElevate.lifted i d u
  rwa [pow_zero,one_mul] at t

#print axioms above
#print axioms start
#print axioms middle
#print axioms late
#print axioms last
#print axioms even
#print axioms odd
#print axioms cut63
#print axioms cut28
#print axioms cut18
#print axioms cut7
#print axioms jump
end CollatzConjecture.Row314RelayShorten
