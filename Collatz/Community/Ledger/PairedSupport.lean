import Collatz.Community.Ledger.PairedGapTransfer

/-!
# Finite support for a strict prefix

Only an active comparison needs to have address bounded by its own rank.
This applies also when inactive comparisons have arbitrarily large addresses.
-/
namespace CollatzConjecture.PairedSupport
open PairedGapTransfer PairedOrbitCover

theorem recover {R : ℕ → ℕ} {P : ℕ → Prop} {d : ℕ}
    (size : ∀ c, Active R c → c ≤ R c) (i : Stable P)
    (low : ∀ c, 0 < c → c%9=1 → R c < R d → c < R d → Q P c) : Below R P d := by
  classical
  intro c o h l
  by_contra miss
  let Bad (a : ℕ) : Prop := ∃ b, R b = a ∧ Valid b ∧ ¬Q P b
  have ex : ∃ a, Bad a := ⟨R c,c,rfl,⟨o,h⟩,miss⟩
  obtain ⟨b,e,v,w⟩:=Nat.find_spec ex
  have pre : Below R P b := by
    intro z pos res lt
    by_contra no
    exact (Nat.find_min ex (show R z < Nat.find ex by omega)) ⟨z,rfl,⟨pos,res⟩,no⟩
  have a : Active R b := ⟨v,P,i,pre,w⟩
  have bc := Nat.find_min' ex (show Bad (R c) from ⟨c,rfl,⟨o,h⟩,miss⟩)
  have s := size b a
  exact w (low b v.1 v.2 (by omega) (by omega))

#print axioms recover
end CollatzConjecture.PairedSupport
