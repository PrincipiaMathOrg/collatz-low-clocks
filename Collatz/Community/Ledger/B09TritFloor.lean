import Collatz.Community.Ledger.B09RankFloor

/-! A first disagreeing label has simultaneous restrictions at every
representative, including every iterate after the first odd step.
These tests depend only on the rank and the representative. -/
namespace CollatzConjecture.B09TritFloor
open B09Grammar B09BottomDescent B09RankFloor
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Bounds (r n : ℕ) : Prop :=
  r ≤ 37*n+333 ∧
  (n%3 ≠ 0 → 3*r ≤ 98*(n+11)) ∧
  (n%3 = 2 → 3*r ≤ 74*n+962) ∧
  (n%9 = 1 → 9*r ≤ 168*(n+8)) ∧
  (n%9 = 2 → 9*r ≤ 196*(n+16)) ∧
  (n%9 = 8 → 9*r ≤ 148*(n+19)) ∧
  (n%27 = 20 → 27*r ≤ 253*(n+7))

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem unit {r n : ℕ} (ih : Earlier P r) (pos : 0<n)
    (bad : ¬(P n ↔ P 1)) (h : n%3≠0) : 3*r ≤ 98*(n+11) := by
  by_contra! lt
  apply bad
  by_cases h1 : n%3=1
  · by_cases hs : n≤4
    · by_cases he : n=1
      · rw [he]
      exact floor inv ih pos (by omega)
    let a := (n+11)/3
    have e := ih (Node.node3minus11 a) (by unfold a;omega) (by unfold a;omega)
      (by unfold a;omega)
    rw [show 3*a-11=n by unfold a;omega] at e
    exact e.symm.trans (floor inv ih (by unfold a;omega) (by unfold a;omega))
  · have e : P ((2*n-1)/3) ↔ P n := odd_label inv (by omega) (by omega)
    exact e.symm.trans (floor inv ih (by omega) (by omega))

theorem bounds {r n : ℕ} (ih : Earlier P r) (pos : 0<n)
    (bad : ¬(P n ↔ P 1)) : Bounds r n := by
  have lo : r ≤ 37*n+333 := le_of_not_gt (fun h => bad (floor inv ih pos h))
  refine ⟨lo,unit inv ih pos bad,?_,?_,?_,?_,?_⟩
  · intro hm
    by_contra! lt
    have e : P ((2*n-1)/3) ↔ P n := odd_label inv (by omega) (by omega)
    exact bad (e.symm.trans (floor inv ih (by omega) (by omega)))
  · intro hm
    by_contra! lt
    by_cases h : n=1
    · subst n;exact bad Iff.rfl
    let a := (n+8)/9
    have e := ih (Node.node9minus8 a) (by unfold a;omega) (by unfold a;omega)
      (by unfold a;omega)
    rw [show 9*a-8=n by unfold a;omega] at e
    have ha : P a ↔ P 1 := by
      by_cases k : a=2
      · rw [k];exact double_label inv 1
      exact floor inv ih (by unfold a;omega) (by unfold a;omega)
    exact bad (e.symm.trans ha)
  · intro hm
    have e : P ((2*n-1)/3) ↔ P n := odd_label inv (by omega) (by omega)
    have hv := unit inv ih (by omega : 0<(2*n-1)/3)
      (fun a => bad (e.symm.trans a)) (by omega)
    omega
  · intro hm
    by_contra! lt
    let a := (n+19)/9
    have e := ih (Node.node9minus19 a) (by unfold a;omega) (by unfold a;omega)
      (by unfold a;omega)
    rw [show 9*a-19=n by unfold a;omega] at e
    exact bad (e.symm.trans (floor inv ih (by unfold a;omega) (by unfold a;omega)))
  · intro hm
    by_contra! lt
    let a := (n+7)/27
    have e := ih (Node.node27minus7 a) (by unfold a;omega) (by unfold a;omega)
      (by unfold a;omega)
    rw [show 27*a-7=n by unfold a;omega] at e
    have ha : P a ↔ P 1 := by
      by_cases k : a=1
      · rw [k]
      exact floor inv ih (by unfold a;omega) (by unfold a;omega)
    exact bad (e.symm.trans ha)

/-- Every later iterate, without restricting the intervening word. -/
theorem along {r n : ℕ} (ih : Earlier P r) (pos : 0<n)
    (bad : ¬(P n ↔ P 1)) (k : ℕ) : Bounds r (shortcutStep^[k] n) :=
  bounds inv ih (shortcutIterate_pos pos k)
    (fun h => bad ((invariantLabel_iterate inv k n).trans h))

/-- Every positive clock from the A minimum is in a higher interval. -/
theorem gapA {x : ℕ} (hx : 118≤x) (ih : Earlier P (148*x))
    (bad : ¬(P (9*x-19) ↔ P 1)) (k : ℕ) :
    444*x ≤ 98*(shortcutStep^[k+1] (4*x-9)+11) := by
  have b := along inv ih (by omega : 0<4*x-9) (minimumA inv hx ih bad).1 (k+1)
  have h : shortcutStep (4*x-9)%3≠0 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega : (4*x-9)%2=1)]
    omega
  have a := b.2.1 (by rw [Function.iterate_succ_apply];exact shortcutIterate_mod_three_ne_zero h k)
  omega

/-- In the second trit branch of U, undo two odd steps and an
even step. The smaller representative has to be divisible by three. -/
theorem restrictU {x : ℕ} (hx : 118≤x) (ht : x%3=2) (ih : Earlier P (98*x))
    (bad : ¬(P (3*x-11) ↔ P 1)) : x%9=5 := by
  obtain ⟨t,et⟩ : ∃ t, x=3*t+5 := ⟨(x-5)/3,by omega⟩
  have e := twoOdds inv (by omega : (8*t+3)%4=3)
  rw [show 9*((8*t+3+9)/4)-19=2*(3*x-11) by omega, double_label inv] at e
  by_contra h
  have small := unit inv ih (by omega : 0<8*t+3)
    (fun h => bad (e.symm.trans h)) (by omega)
  omega

#print axioms unit
#print axioms bounds
#print axioms along
#print axioms gapA
#print axioms restrictU
end CollatzConjecture.B09TritFloor
