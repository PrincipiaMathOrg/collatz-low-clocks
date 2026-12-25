import Collatz.Community.Ledger.B09EvenTail

namespace CollatzConjecture.B09FiveLifts
open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000


open B09PrefixSurvival B09EvenTail B09LiftMoment
def F (u t : ℕ) := u + 3486784401*t
def J (t : ℕ) := 5867+65536*t
def EitherOffset (u : ℕ) := u=312192055 ∨ u=312192058
def Five (t : ℕ) :=
  t%128=4 ∨ t%128=8 ∨ t%128=68 ∨ t%128=100 ∨ t%128=120

theorem grow {a u d k : ℕ} (b i : ℕ) :
    shortcutOddCount (d+k) (F u (a+2^d*b*i)) ≤ shortcutOddCount d (F u a)+k := by
  rw [show F u (a+2^d*b*i) = F u a+2^d*(3486784401*b)*i by unfold F;ring,
      B09LiftMoment.split]
  exact Nat.add_le_add_left (small _ _) _

theorem cheap {a : ℕ} (p : Five a) :
    ∃ u, EitherOffset u ∧ shortcutOddCount 7 (F u a) ≤ 5 := by
  have z (u : ℕ) : shortcutOddCount 7 (F u a) = shortcutOddCount 7 (F u (a%128)) := by
    rw [show F u a = F u (a%128) + 2^7*(3486784401*(a/128)) by unfold F;omega,
      shortcutOddCount_add_pow]
  rcases p with h|h|h|h|h
  · exact ⟨312192055,Or.inl rfl,by rw [z,h];decide +kernel⟩
  · exact ⟨312192058,Or.inr rfl,by rw [z,h];decide +kernel⟩
  · exact ⟨312192055,Or.inl rfl,by rw [z,h];decide +kernel⟩
  · exact ⟨312192055,Or.inl rfl,by rw [z,h];decide +kernel⟩
  · exact ⟨312192058,Or.inr rfl,by rw [z,h];decide +kernel⟩

theorem move {a b d k u : ℕ} (hb : b%2=1)
    (drop : 376*3^shortcutOddCount d (F u a) < 2^(d+k)) :
    ∃ i, i<2^k ∧ ∀ t, ¬High 376 (d+k) (F u (a+2^d*b*(i+2^k*t))) := by
  obtain ⟨i,e,h⟩ := B09EvenTail.choose (F u a) _ d k
    (B09HighCount.odd_product (by decide : 3486784401%2=1) hb)
  refine ⟨i,e,fun t => ?_⟩
  unfold High
  rw [show F u (a+2^d*b*(i+2^k*t)) = F u a+2^d*(3486784401*b)*(i+2^k*t)
        by unfold F;ring,h]
  exact not_le.mpr drop

theorem nineteen {a b : ℕ} (hb : b%2=1) (p : Five a) :
    ∃ u i, EitherOffset u ∧ i<2^19 ∧ ∀ t, ¬High 376 42 (F u (a+2^23*b*(i+2^19*t))) := by
  obtain ⟨u,h,s⟩ := cheap p
  have upper : shortcutOddCount 23 (F u a) ≤ 21 := by
    rw [show 23=7+16 by decide, shortcutOddCount_iterate_add]
    exact Nat.add_le_add s (small 16 _)
  have fee : 376*3^shortcutOddCount 23 (F u a) < 2^(23+19) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 376 (Nat.pow_le_pow_right (by decide) upper))
      (by decide)
  obtain ⟨i,t,e⟩ := move hb fee
  exact ⟨u,i,h,t,e⟩

#print axioms grow
#print axioms cheap
#print axioms move
#print axioms nineteen
end CollatzConjecture.B09FiveLifts
