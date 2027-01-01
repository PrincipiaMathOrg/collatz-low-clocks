import Collatz.Community.Ledger.DirectedFourTowerGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single odd-cofactor return for the directed gap of four

Exchanging the extra powers of two in an append-one query for powers of
three leaves only odd cofactors. The residue-three case merges by the
ordinary shortcut map. The entire remaining criterion is one implication
on the affine progression of cofactors `4t+1`.

The established high return supplies the premise at height fifteen.
Alternatively, one forward application and one free edge supply it
already at height five, with the corresponding stronger return hypothesis.
-/
namespace CollatzConjecture.DirectedFourSingleReturn
open DirectedFourTowerGap (Forward all_high)
open private F swapFactors from Collatz.Community.Ledger.DeepTowerJumpTwo
open private free from Collatz.Community.Ledger.SameCofactorTowerGap

/-- A fixed return to height three on the one nonfree odd-cofactor progression. -/
def Return (P : ℕ → Prop) (h : ℕ) : Prop :=
  ∀ t : ℕ, P (2^h*(4*t+1)-1) → P (32*t+7)

private theorem odd_cofactor_suffices {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (nonfree : ∀ t : ℕ, P (4*(4*t+1)-1) → P (32*t+7)) :
    ∀ u : ℕ, 0< u → P (4*u-1) → P (8*u-1) := by
  intro u up
  obtain ⟨s,w,ow,rfl⟩ := Nat.exists_eq_two_pow_mul_odd up.ne'
  have wp : 0< w := by obtain ⟨q,e⟩ := ow;omega
  let v := 3^s*w
  have vp : 0< v := by dsimp [v];positivity
  have vo : v%2=1 := Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul ow)
  have lo := swapFactors inv s (4*w) (by positivity)
  have hi := swapFactors inv s (8*w) (by positivity)
  rw [show 2^s*(4*w)=4*(2^s*w) by ring,show 3^s*(4*w)=4*v by dsimp [v];ring] at lo
  rw [show 2^s*(8*w)=8*(2^s*w) by ring,show 3^s*(8*w)=8*v by dsimp [v];ring] at hi
  have oddStep : P (4*v-1) → P (8*v-1) := by
    by_cases freePhase : v%4=3
    · have before := swapFactors inv 2 v vp
      have after := swapFactors inv 3 v vp
      have middle := free inv (g:=2) (w:=v) (by omega)
      exact fun h => after.mpr (middle.mp (before.mp h))
    · obtain ⟨t,eq⟩ : ∃ t, v=4*t+1 := ⟨v/4,by omega⟩
      rw [eq,show 8*(4*t+1)-1=32*t+7 by omega]
      exact nonfree t
  exact fun h => hi.mpr (oddStep (lo.mp h))

/-- At height fifteen the premise follows from the existing high-tail
equivalence. The one affine family of returns suffices for append-one. -/
theorem append_one_of_high_return {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    (ret : Return P 15) :
    ∀ u : ℕ, 0< u → P (4*u-1) → P (8*u-1) := by
  apply odd_cofactor_suffices inv
  intro t h
  let w := 4*t+1
  have wp : 0< w := by dsimp [w];omega
  have rise (a : ℕ) : P (2^(a+2)*w-1) → P (2^(a+6)*w-1) := by
    have j := fwd (2^a*w) (by positivity)
    rw [show 4*(2^a*w)=2^(a+2)*w by rw [pow_add];ring,
      show 64*(2^a*w)=2^(a+6)*w by rw [pow_add];ring] at j
    exact j
  have at18 : P (2^18*w-1) := rise 12 (rise 8 (rise 4 (rise 0 h)))
  have at15 : P (2^15*w-1) := (all_high inv fwd (h:=15) wp (by decide) 3).mpr at18
  exact ret t at15

/-- The premise of the same return can be put at height five by one
forward application followed by the free edge from height six. -/
theorem append_one_of_height_five_return {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (fwd : Forward P)
    (ret : Return P 5) :
    ∀ u : ℕ, 0< u → P (4*u-1) → P (8*u-1) := by
  apply odd_cofactor_suffices inv
  intro t h
  let w := 4*t+1
  have wp : 0< w := by dsimp [w];omega
  have at6 : P (2^6*w-1) := fwd w wp h
  have a := swapFactors inv 5 w wp
  have b := swapFactors inv 6 w wp
  have freeStep := free inv (g:=5) (w:=w) (by dsimp [w];omega)
  exact ret t (a.mpr (freeStep.mpr (b.mp at6)))

theorem collatz_iff_high_single_return :
    (∀ n, 0< n → ReachesOne n) ↔ Forward ReachesOne ∧ Return ReachesOne 15 := by
  constructor
  · intro all
    exact ⟨fun u up _ => all _ (by omega),fun t _ => all _ (by omega)⟩
  · rintro ⟨fwd,ret⟩
    exact DeepTowerJumpTwo.collatz_iff_append_one.mpr
      (append_one_of_high_return OneFamilyChainEndToEnd.reachesOne_shortcut_invariant fwd ret)

theorem collatz_iff_height_five_single_return :
    (∀ n, 0< n → ReachesOne n) ↔ Forward ReachesOne ∧ Return ReachesOne 5 := by
  constructor
  · intro all
    exact ⟨fun u up _ => all _ (by omega),fun t _ => all _ (by omega)⟩
  · rintro ⟨fwd,ret⟩
    exact DeepTowerJumpTwo.collatz_iff_append_one.mpr
      (append_one_of_height_five_return OneFamilyChainEndToEnd.reachesOne_shortcut_invariant fwd ret)

#print axioms append_one_of_high_return
#print axioms append_one_of_height_five_return
#print axioms collatz_iff_high_single_return
#print axioms collatz_iff_height_five_single_return
end CollatzConjecture.DirectedFourSingleReturn
