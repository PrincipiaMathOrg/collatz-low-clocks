import Collatz.Community.Ledger.Row314FourFortyOne

namespace CollatzConjecture.Row314OddProgression
open Row314SparseForward (Four value_at)
open Row314CriticalTransfer (Inv)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def Match (P : ℕ → Prop) (w : ℕ) : Prop := P (3*w) ↔ P (243*w+30)
def Test (P : ℕ → Prop) (i : ℕ) : Prop := Match P (6*i+5)

variable {P : ℕ → Prop} {w x : ℕ}

private theorem half (inv : Inv P) (z : ℕ) : P (2*z) ↔ P z := by
  have eq : shortcutStep (2*z)=z := by
    rw [shortcutStep,if_pos (Nat.even_iff.mpr (by omega))]
    omega
  exact (inv _).trans (by rw [eq])

theorem sixteen (inv : Inv P) (z : ℕ) : P (16*z) ↔ P z := by
  rw [show 16*z=2*(2*(2*(2*z))) by ring]
  exact (half inv _).trans ((half inv _).trans ((half inv _).trans (half inv z)))

/-- Odd w gives four compulsory halvings, then the two arms
are the images of 3w and 243w+30 under the odd shortcut rule. -/
theorem transform (inv : Inv P) (odd : w%2=1) : Four P (8*w+1) ↔ Match P w := by
  obtain ⟨l,r⟩ := value_at inv (v:=8*w+1) (by omega)
  have el : 9*(8*w+1)-1=16*shortcutStep (3*w) := by
    rw [shortcutStep,if_neg (fun h => by have := Nat.even_iff.mp h; omega)]
    omega
  have er : 729*(8*w+1)-1=16*shortcutStep (243*w+30) := by
    rw [shortcutStep,if_neg (fun h => by have := Nat.even_iff.mp h; omega)]
    omega
  rw [el,sixteen inv,←inv (3*w)] at l
  rw [er,sixteen inv,←inv (243*w+30)] at r
  unfold Four Match
  rw [l,r]

theorem five (inv : Inv P) (a : ℕ) : Four P (48*a+41) ↔ Test P a := by
  rw [show 48*a+41=8*(6*a+5)+1 by omega]
  exact transform inv (by omega)

theorem three (inv : Inv P) (a : ℕ) : Four P (48*a+25) ↔ Match P (6*a+3) := by
  rw [show 48*a+25=8*(6*a+3)+1 by omega]
  exact transform inv (by omega)

theorem interval (inv : Inv P) (xp : 0<x)
    (early : ∀ i, 48*i+41≤4096*x → Test P i) : P x ↔ P 1 := by
  apply Row314FourFortyOne.interval inv xp
  intro v vp bound mem
  unfold Row314FourFortyOne.Selected at mem
  have eq : v=48*(v/48)+41 := by omega
  rw [eq]
  exact (five inv _).mpr (early _ (by omega))

theorem constant (inv : Inv P) (all : ∀ i, Test P i) (x : ℕ) (xp : 0<x) :
    P x ↔ P 1 := interval inv xp (fun i _ => all i)

/-- The only remaining comparison can be indexed by ordinary natural
numbers, with no calls of any kind above its strictly smaller indices. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ i, (∀ j, j < i → Test P j) → Test P i

theorem by_index (step : Remaining P) : ∀ i, Test P i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih => exact step i ih

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  constructor
  · intro done i _
    have all := collatz_of_open_steps done.1 done.2
    exact iff_of_true (all (3*(6*i+5)) (by omega)) (all (243*(6*i+5)+30) (by omega))
  intro rest
  apply open_steps_of_collatz
  intro x xp
  exact (constant reachesOne_shortcut_invariant (by_index rest) x xp).mpr ⟨0,rfl⟩

theorem single_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    (∀ i : ℕ, ReachesOne (18*i+15) ↔ ReachesOne (1458*i+1245)) := by
  rw [open_steps_iff]
  have e (i : ℕ) : Test ReachesOne i ↔
      (ReachesOne (18*i+15) ↔ ReachesOne (1458*i+1245)) := by
    unfold Test Match
    rw [show 3*(6*i+5)=18*i+15 by omega,show 243*(6*i+5)+30=1458*i+1245 by omega]
  exact ⟨fun step i => (e i).mp (by_index step i),fun all i _ => (e i).mpr (all i)⟩

#print axioms transform
#print axioms interval
#print axioms open_steps_iff
#print axioms single_iff
end CollatzConjecture.Row314OddProgression
