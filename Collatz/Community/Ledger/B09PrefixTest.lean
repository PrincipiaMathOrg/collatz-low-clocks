import Collatz.Community.Ledger.B09DescentClock
import Collatz.Community.Ledger.B09PrefixSurvival

namespace CollatzConjecture.B09PrefixTest
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09PrefixSurvival

/-- The witnessing label is free to vary from one index to another. -/
def Possible (j : ℕ) : Prop :=
  ∃ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) ∧ Paid P (b9 j) ∧ ¬Q P (b9 j)

def Risk (k j : ℕ) : Prop :=
  High 420 k (48340+59049*j) ∨ High 420 k (48341+59049*j)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem rest {j n k C : ℕ} (paid : Paid P (b9 j)) (pos : 0<n) (l : k ≤ j+1)
    (price : 64*2048*n ≤ 63*C*b9 j) (low : ¬High C k n) : P n ↔ P 1 := by
  by_contra bad
  have all (i : ℕ) : b9 j ≤ 2048*shortcutStep^[i] n := by
    by_contra! ht
    exact bad ((invariantLabel_iterate inv i n).trans (interval inv paid (shortcutIterate_pos pos i) ht))
  apply low
  refine necessary (by omega : 0<j+1) (by unfold b9;omega : 0<b9 j) l ?_ (all k) price
  intro i _
  have z := all i
  unfold b9 at z
  omega

theorem ends {j k : ℕ} (paid : Paid P (b9 j)) (l : k ≤ j+1) (h : ¬Risk k j) :
    (P (48340+59049*j) ↔ P 1) ∧ (P (48341+59049*j) ↔ P 1) :=
  ⟨rest inv paid (by omega) l (by unfold b9;omega) (not_or.mp h).1,
   rest inv paid (by omega) l (by unfold b9;omega) (not_or.mp h).2⟩

theorem b09 {j k : ℕ} (paid : Paid P (b9 j)) (l : k ≤ j+1) (h : ¬Risk k j) :
    Q P (b9 j) := by
  obtain ⟨a,b⟩ := ends inv paid l h
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48340+59049*j by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]
  exact a.trans b.symm

omit inv in
theorem forced {j k : ℕ} (bad : Possible j) (l : k ≤ j+1) : Risk k j := by
  obtain ⟨R,h,g,t⟩ := bad
  by_contra v
  exact t (b09 h g l v)

#print axioms rest
#print axioms ends
#print axioms b09
#print axioms forced
end CollatzConjecture.B09PrefixTest
