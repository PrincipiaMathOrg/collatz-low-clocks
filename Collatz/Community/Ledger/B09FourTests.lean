import Collatz.Community.Ledger.B09TritFloor
import Collatz.Community.Ledger.B09Avoid

/-! A smaller induction goal for B09. Every candidate for the first
failed rank has a witness in one of four restricted classes. -/
namespace CollatzConjecture.B09FourTests
open B09BottomDescent B09Grammar B09RankFloor B09TritFloor AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

inductive Edge : ℕ → ℕ → ℕ → Prop
  | u (x : ℕ) (bit : x%4=2) (tri : x%3=0 ∨ x%9=5) :
      Edge x (3*x-11) (98*x)
  | a (x : ℕ) (bit : x%2=0) (tri : x%3=0) (skip : x%8≠4) :
      Edge x (9*x-19) (148*x)
  | b (x : ℕ) (bit : x%4=3) :
      Edge x (9*x-8) (168*x)
  | c (x : ℕ) (bit : x%2=0) (tri : x%9≠0) :
      Edge x (27*x-7) (253*x)

/-- All restrictions apply to the same y and price. -/
def Guard (P : ℕ → Prop) (y r : ℕ) :=
  Earlier P r ∧ B09Avoid.Avoid y r ∧ B09Avoid.Restricted y r ∧
  ∀ n, 0<n → (P y ↔ P n) → Bounds r n

/-- W is the larger of the two adjacent values. The special even
branch gains by replacing W−1 with its second iterate. -/
def cap (W : ℕ) : ℕ :=
  if W%4=2 then 14*(W+10)
  else if W%2=0 then 168*(W+7)/9
  else 196*(W+16)/9

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem four {H L : ℕ} (paid : Paid P H) (base : 2048*3173<H)
    (failure : ¬ Test P L) :
    ∃ x y r, Edge x y r ∧ 118≤x ∧ r≤L ∧ Guard P y r ∧ ¬(P y ↔ P 1) := by
  obtain ⟨x,y,r,e,h,l,ih,bad,av,re⟩ := B09Avoid.first inv paid base failure
  have cuts := B09Avoid.cut re
  have guard : Guard P y r := ⟨ih,av,re,fun n p k =>
    bounds inv ih p (fun a => bad (k.trans a))⟩
  refine ⟨x,y,r,?_,h,l,guard,bad⟩
  cases e with
  | u bit trit =>
    apply Edge.u x bit
    by_cases q : x%3=0
    · exact Or.inl q
    exact Or.inr (restrictU inv h (by omega) ih bad)
  | v bit _ => exact False.elim (bad (noV inv (by omega) bit ih))
  | a bit tri => exact Edge.a x bit tri (cuts.1 x h rfl rfl)
  | b bit =>
    apply Edge.b
    by_contra f
    exact bad (oddB inv h (by omega) ih)
  | c bit => exact Edge.c x bit (cuts.2.2 x h rfl rfl)

theorem upper {W : ℕ} (hw : 100≤W) (ht : W%9=2)
    (ih : Earlier P (cap W+1)) : P W ↔ P 1 := by
  by_contra fail
  by_cases h : W%2=0
  · have e : P W ↔ P (W/2) := by
      simpa only [shortcutStep_of_mod_two_eq_zero h] using inv W
    have b := bounds inv ih (by omega : 0<W/2) (fun l => fail (e.trans l))
    have a := b.2.2.2.1 (by omega)
    unfold cap at a
    split_ifs at a <;> omega
  · have a := (bounds inv ih (by omega) fail).2.2.2.2.1 ht
    unfold cap at a
    split_ifs at a <;> omega

theorem lower {W : ℕ} (hw : 100≤W) (ht : W%9=2)
    (ih : Earlier P (cap W+1)) : P (W-1) ↔ P 1 := by
  by_contra fail
  by_cases h : W%4=2
  · let z := (3*W-2)/4
    have e : P (W-1) ↔ P (2*z) := odd_label inv (by omega) (by unfold z;omega)
    have b := bounds inv ih (by unfold z;omega : 0<z)
      (fun l => fail (e.trans ((double_label inv z).trans l)))
    have a := b.2.2.2.1 (by unfold z;omega)
    simp only [cap,h,ite_true] at a
    unfold z at a
    omega
  · have a := (bounds inv ih (by omega) fail).2.2.2.1 (by omega)
    unfold cap at a
    split_ifs at a <;> omega

theorem smaller_limit {j : ℕ} (paid : Paid P (b9 j)) (large : 22≤j)
    (tests : Test P (cap (48341+59049*j))) : Q P (b9 j) := by
  let W := 48341+59049*j
  have hb : 2048*3173 < b9 j := by unfold b9;omega
  have ih : Earlier P (cap W + 1) := fun edge a b lt =>
    induction_bound inv paid hb tests edge a b (Nat.le_of_lt_succ lt)
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=W-1 by unfold W;omega,
    show 2+(48339+59049*j)=W by unfold W;omega]
  exact (lower inv (by unfold W;omega) (by unfold W;omega) ih).trans
    (upper inv (by unfold W;omega) (by unfold W;omega) ih).symm

theorem b09 {j : ℕ} (paid : Paid P (b9 j)) (large : 22≤j)
    (tests : ∀ {x y r}, Edge x y r → 118≤x → r≤cap (48341+59049*j) →
      Guard P y r → (P y ↔ P 1)) : Q P (b9 j) := by
  apply smaller_limit inv paid large
  by_contra f
  obtain ⟨_,_,_,e,h,l,g,b⟩ := four inv paid (by unfold b9;omega) f
  exact b (tests e h l g)

#print axioms four
#print axioms lower
#print axioms upper
#print axioms smaller_limit
#print axioms b09
end CollatzConjecture.B09FourTests
