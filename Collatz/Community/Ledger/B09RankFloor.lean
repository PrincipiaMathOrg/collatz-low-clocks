import Collatz.Community.Ledger.B09Grammar

/-! The first strict rank obstruction forces a sharper floor on
every representative of the disagreeing label. In particular V
has an exit into an ordinary cheaper A comparison for every odd
source in range. The A boundary forces an exact least argument. -/
namespace CollatzConjecture.B09RankFloor
open B09Grammar B09BottomDescent AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem twoOdds {n : ℕ} (hn : n%4=3) :
    P n ↔ P (9*((n+9)/4)-19) := by
  exact (odd_label inv (x:=n) (y:=(3*n+1)/2) (by omega) (by omega)).trans
    (odd_label inv (by omega) (by omega))

/-- The price 37 n + 333 is exact at the representative 4x-9 of A. -/
theorem floor {r n : ℕ} (ih : Earlier P r) (hp : 0<n) (lt : 37*n+333<r) :
    P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n prev =>
    by_cases h : n%2=0
    · have he : P n ↔ P (n/2) := by
        simpa only [shortcutStep_of_mod_two_eq_zero h] using inv n
      exact he.trans (prev _ (by omega) (by omega) (by omega))
    by_cases h1 : n=1
    · subst n; rfl
    by_cases h3 : n=3
    · subst n
      have he : P 2 ↔ P 3 := ih (Node.adj 2) (by decide) (by decide) (by omega)
      exact he.symm.trans (prev 2 (by omega) (by omega) (by omega))
    by_cases h4 : n%4=1
    · have he : P n ↔ P (2*((3*n+1)/4)) := odd_label inv (by omega) (by omega)
      exact he.trans ((double_label inv _).trans
        (prev _ (by omega) (by omega) (by omega)))
    have k := ih (Node.node9minus19 ((n+9)/4)) (by omega) (by omega) (by omega)
    exact (twoOdds inv (by omega : n%4=3)).trans
      (k.symm.trans (prev _ (by omega) (by omega) (by omega)))

theorem noV {x : ℕ} (hx : 47≤x) (ho : x%2=1) (ih : Earlier P (85*x+157)) :
    P (3*x+14) ↔ P 1 := by
  let u := (x+9)/2
  have he : P (3*x+14) ↔ P (9*u-19) := odd_label inv (by omega) (by unfold u; omega)
  have k := ih (Node.node9minus19 u) (by unfold u; omega) (by unfold u; omega)
    (by unfold u; omega)
  exact he.trans (k.symm.trans (floor inv ih (by unfold u; omega) (by unfold u; omega)))

/-- All values disagreeing with 1 must lie above the new floor.
No meeting hypothesis is needed. -/
theorem minimumA {x : ℕ} (hx : 118≤x) (ih : Earlier P (148*x))
    (bad : ¬(P (9*x-19) ↔ P 1)) :
    ¬(P (4*x-9) ↔ P 1) ∧ ∀ n, 0<n → ¬(P n ↔ P 1) → 4*x-9≤n := by
  constructor
  · have he := twoOdds inv (by omega : (4*x-9)%4=3)
    rw [show (4*x-9+9)/4=x by omega] at he
    exact fun h => bad (he.symm.trans h)
  · intro n hn fail
    by_contra! h
    exact fail (floor inv ih hn (by omega))

/-- A strict drop from 4x-9, forward or by any other invariant
identity, suffices for this A comparison. -/
theorem exitA {x n : ℕ} (hx : 118≤x) (ih : Earlier P (148*x))
    (hn : 0<n) (lt : n<4*x-9) (he : P (4*x-9) ↔ P n) :
    P (9*x-19) ↔ P 1 := by
  by_contra bad
  exact (minimumA inv hx ih bad).1 (he.trans (floor inv ih hn (by omega)))

theorem oddB {x : ℕ} (hx : 118≤x) (h : x%4=1) (ih : Earlier P (168*x)) :
    P (9*x-8) ↔ P 1 := by
  let u := (3*x+1)/4
  have he : P (9*x-8) ↔ P (2*(9*u-8)) :=
    odd_label inv (by omega) (by unfold u; omega)
  have k := ih (Node.node9minus8 u) (by unfold u;omega)
    (by unfold u;omega) (by unfold u;omega)
  exact he.trans ((double_label inv _).trans
    (k.symm.trans (floor inv ih (by unfold u;omega) (by unfold u;omega))))

#print axioms twoOdds
#print axioms floor
#print axioms noV
#print axioms minimumA
#print axioms exitA
#print axioms oddB
end CollatzConjecture.B09RankFloor
