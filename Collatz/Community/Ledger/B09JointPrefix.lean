import Collatz.Community.Ledger.B09PrefixSurvival
import Collatz.Community.Ledger.B09ThreeSmaller

namespace CollatzConjecture.B09JointPrefix
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09PrefixSurvival

def Anchor (P : ℕ → Prop) (A j : ℕ) :=
  ∀ n, 0<n → A*n<b9 j → (P n ↔ P 1)

def Fees (A C D E : ℕ) :=
  A≤2048 ∧ ∀ j, 64*A*(48341+59049*j) ≤ 63*C*b9 j ∧
    64*A*(16114+19683*j) ≤ 63*D*b9 j ∧ 64*A*(199+243*j) ≤ 63*E*b9 j

theorem standard : Fees 2048 420 140 2 := by
  refine ⟨by decide,fun j => ?_⟩
  unfold b9;omega

theorem improved : Fees 384 79 27 1 := by
  refine ⟨by decide,fun j => ?_⟩
  unfold b9;omega

def Joint (P : ℕ → Prop) (j : ℕ) :=
  Q P (b9 j) ∧ Q P (B09ThreeSmaller.a j) ∧ Q P (B09ThreeSmaller.b j) ∧ Q P (B09ThreeSmaller.c j)

def Exception (A j : ℕ) : Prop :=
  ∃ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) ∧ Anchor P A j ∧ ¬Joint P j

def Alarm (C D E k j : ℕ) :=
  (High C k (48340+59049*j) ∨ High C k (48341+59049*j)) ∨
  (High D k (16114+19683*j) ∨ High E k (199+243*j))

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem fee {A C j k n : ℕ} (anch : Anchor P A j) (size : A≤2048)
    (l : k ≤ j+1) (pos : 0<n) (p : 64*A*n ≤ 63*C*b9 j) (low : ¬High C k n) : P n ↔ P 1 := by
  by_contra bad
  have all (i : ℕ) : b9 j ≤ A*shortcutStep^[i] n := by
    by_contra! ht
    exact bad ((invariantLabel_iterate inv i n).trans (anch _ (shortcutIterate_pos pos i) ht))
  apply low
  refine necessary (by omega : 0<j+1) (by unfold b9;omega : 0<b9 j) l ?_ (all k) p
  intro i _
  have z := le_trans (all i) (Nat.mul_le_mul_right _ size)
  unfold b9 at z
  omega

theorem safe {A C D E j k : ℕ} (anch : Anchor P A j) (bill : Fees A C D E)
    (l : k ≤ j+1) (low : ¬(High C k (48340+59049*j) ∨ High C k (48341+59049*j))) :
    (P (48340+59049*j) ↔ P 1) ∧ (P (48341+59049*j) ↔ P 1) := by
  have h := (bill.2 j).1
  exact ⟨fee inv anch bill.1 l (by omega) (le_trans (Nat.mul_le_mul_left (64*A) (by omega)) h)
      (not_or.mp low).1,fee inv anch bill.1 l (by omega) h (not_or.mp low).2⟩

theorem four {A C D E j k : ℕ} (anch : Anchor P A j) (bill : Fees A C D E)
    (l : k ≤ j+1) (low : ¬Alarm C D E k j) : Joint P j := by
  obtain ⟨ab,de⟩ := not_or.mp low
  obtain ⟨a,b⟩ := safe inv anch bill l ab
  have d := fee inv anch bill.1 l (by omega) (bill.2 j).2.1 (not_or.mp de).1
  have e := fee inv anch bill.1 l (by omega) (bill.2 j).2.2 (not_or.mp de).2
  have h₁ := (B09ThreeSmaller.one inv j).mpr (d.trans a.symm)
  have h₂ := (B09ThreeSmaller.two inv j).mpr (e.trans b.symm)
  have h₃ := (B09ThreeSmaller.three inv j).mpr (e.trans d.symm)
  exact ⟨(B09ThreeSmaller.split inv j).mpr (iff_of_true h₂ (iff_of_true h₁ h₃)),h₁,h₂,h₃⟩

theorem paid {j : ℕ} (p : Paid P (b9 j)) : Anchor P 2048 j :=
  fun _ h l => interval inv p h l

#print axioms standard
#print axioms improved
#print axioms fee
#print axioms safe
#print axioms four
#print axioms paid
end CollatzConjecture.B09JointPrefix
