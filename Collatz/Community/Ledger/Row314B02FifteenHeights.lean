import Collatz.Community.Ledger.Row314B02SixteenHeights

namespace CollatzConjecture.Row314B02FifteenHeights

open Row314B02SixteenHeights (State Need Banks B)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open ThreeLowPairRank (Q)
set_option autoImplicit false

abbrev Signed17 (P : ℕ → Prop) := ∀ t : ℕ,
  Below old P (207540370+603979776*t) → Q P (207540370+603979776*t)
abbrev Low (P : ℕ → Prop) := ∀ h : ℕ, h ≤ 14 → State P h

theorem row_coordinate (k n : ℕ) (odd : n%2=1) (shell : 210+729*k=131072*n) :
    k=90078+262144*(k/262144) := by
  have balance : k+262144*(431*k)=90078+262144*(77368+154985*(n/2)) := by omega
  have residue := congrArg (· % 262144) balance
  simp only [Nat.add_mul_mod_self_left] at residue
  omega

theorem state17 {P : ℕ → Prop} (row : Signed17 P) : State P 17 := by
  intro k n _ odd shell
  have coordinate := row_coordinate k n odd shell
  have buyer : B k = 207540370+603979776*(k/262144) := by
    unfold B
    omega
  intro below
  rw [buyer] at below ⊢
  exact row _ below

theorem coverage {P : ℕ → Prop} (low : Low P) (row : Signed17 P)
    (banks : Banks P) (k : ℕ) : Need P k := by
  apply Row314B02SixteenHeights.coverage _ banks
  intro h eligible
  rcases eligible with hh | rfl
  · exact low h hh
  · exact state17 row

#print axioms row_coordinate
#print axioms state17
#print axioms coverage

end CollatzConjecture.Row314B02FifteenHeights
