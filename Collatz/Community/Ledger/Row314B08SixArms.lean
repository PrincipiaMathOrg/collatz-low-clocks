import Collatz.Community.Ledger.Row314B08GateFourInterior

namespace CollatzConjecture.Row314B08SixArms

open Axis36OddGate (Agree B U N arms)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion helpers35)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
set_option autoImplicit false

def Y2 (v : ℕ) := 9*N v-5
def Y3 (v : ℕ) := 81*N v-73

private theorem six (a q z d v : ℕ) (first : shortcutStep^[6] a=z)
    (slope : shortcutSlope 6 a*q=d) :
    shortcutStep^[6] (a+64*q*v)=z+d*v := by
  rw [show a+64*q*v = a+2^6*(q*v) by ring,
      shortcutIterate_add_pow,first,← Nat.mul_assoc,slope]

theorem lower (v : ℕ) : shortcutStep^[6] (U (35+64*v)) = N v := by
  rw [show U (35+64*v)=526819535+64*14348907*v by unfold U; omega]
  exact six 526819535 14348907 666755975 1162261467 v (by decide +kernel) (by decide +kernel)

theorem upper1 (v : ℕ) : shortcutStep^[6] (3*U (35+64*v)+2) = 9*N v+2 := by
  rw [show 3*U (35+64*v)+2=1580458607+64*43046721*v by unfold U; omega,
      show 9*N v+2=6000803777+10460353203*v by unfold N; omega]
  exact six 1580458607 43046721 6000803777 10460353203 v (by decide +kernel) (by decide +kernel)

theorem upper2 (v : ℕ) : shortcutStep^[6] (9*U (35+64*v)+2) = Y2 v := by
  rw [show 9*U (35+64*v)+2=4741375817+64*129140163*v by unfold U; omega,
      show Y2 v=6000803770+10460353203*v by unfold Y2 N; omega]
  exact six 4741375817 129140163 6000803770 10460353203 v (by decide +kernel) (by decide +kernel)

theorem upper3 (v : ℕ) : shortcutStep^[6] (243*U (35+64*v)+20) = Y3 v := by
  rw [show 243*U (35+64*v)+20=128017147025+64*3486784401*v by unfold U; omega,
      show Y3 v=54007233902+94143178827*v by unfold Y3 N; omega]
  exact six 128017147025 3486784401 54007233902 94143178827 v (by decide +kernel) (by decide +kernel)

private theorem label6 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (path : shortcutStep^[6] x = y) : P x ↔ P y :=
  (show ShortcutMeets x y from ⟨6,0,path⟩).label inv

/-- The three earlier original helpers supply all four indicated ordinary labels. -/
theorem labels (excluded : BuyerExclusion) (v : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Below old P (buyer v)) :
    (P (buyer v) ↔ P (N v)) ∧
    (P (9*buyer v-1) ↔ P (9*N v+2)) ∧
    (P (9*buyer v-1) ↔ P (Y2 v)) ∧ (P (9*buyer v-1) ↔ P (Y3 v)) := by
  obtain ⟨l,u,s,t⟩ := arms inv (35+64*v) (helpers35 excluded v below)
  exact ⟨l.trans (label6 inv (lower v)), u.trans (label6 inv (upper1 v)),
         s.trans (label6 inv (upper2 v)), t.trans (label6 inv (upper3 v))⟩

/-- A single ordinary meeting on either new port suffices at this same original buyer. -/
theorem original (excluded : BuyerExclusion) (v : ℕ)
    (meet : ShortcutMeets (N v) (Y2 v) ∨ ShortcutMeets (N v) (Y3 v))
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer v)) : Agree P (buyer v) := by
  obtain ⟨l,_,s,t⟩ := labels excluded v inv below
  rcases meet with second|third
  · exact l.trans ((second.label inv).trans s.symm)
  · exact l.trans ((third.label inv).trans t.symm)

#print axioms lower
#print axioms upper1
#print axioms upper2
#print axioms upper3
#print axioms labels
#print axioms original
end CollatzConjecture.Row314B08SixArms
