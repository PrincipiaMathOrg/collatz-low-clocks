import Collatz.Community.Ledger.Row314CommonFourModNine

namespace CollatzConjecture.Row314CommonFourRowBlocks
open Row314Common13Original (SignedRow rows)
open Row314Common13Phases (modulus rawBuyer)
open Row314CommonFourModNine (Parent Fits OddSources native29)
open Row314RunOneSourceOriginalClient (Witness)

/-- A right inverse to the power-of-two row stride in each of the listed odd periods. -/
def word (p : Parent) (a : SignedRow) : Nat :=
  ((p.residue+p.period-a.offset%p.period)*
    ((((p.period+1)/2)^(a.ell-28))%p.period))%p.period

def parents : List Parent :=
  [⟨4,81,2⟩, ⟨13,81,47⟩, ⟨4,243,2⟩, ⟨85,243,164⟩, ⟨166,243,83⟩,
   ⟨409,729,569⟩, ⟨490,729,245⟩, ⟨895,2187,1541⟩]

def maps (p : Parent) (a : SignedRow) : Bool :=
  decide (word p a < p.period ∧ (a.offset+a.stride*word p a)%p.period=p.residue)

private theorem addresses (p : Parent) (hp : p ∈ parents) (a : SignedRow) (ha : a ∈ rows) :
    Fits p ∧ maps p a=true := by
  have checked : parents.all (fun q => decide (Fits q) && rows.all (maps q))=true := by
    decide +kernel
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked p hp)
  exact ⟨of_decide_eq_true pair.1,List.all_eq_true.mp pair.2 a ha⟩

abbrev block (p : Parent) (a : SignedRow) (j : Fin modulus) (n : Nat) :=
  j.val+modulus*(word p a+p.period*n)

/-- All original buyer phases, including the marked phase, are included at each
funded ternary word. Each row has the true original earlier-price assumption. -/
theorem original (p : Parent) (hp : p ∈ parents) (odd : OddSources)
    (even : ∀ n, Witness (native29 (p.evenResidue+p.period*n)))
    (a : SignedRow) (ha : a ∈ rows) (j : Fin modulus) (n : Nat)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (low : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a (block p a j n))) :
    ThreeLowPairRank.Q P (rawBuyer a (block p a j n)) := by
  obtain ⟨fits,addr⟩ := addresses p hp a ha
  have right := (of_decide_eq_true addr).2
  apply Row314CommonFourModNine.original p fits odd even a ha (block p a j n) _ inv low
  intro _
  rw [block,Nat.add_mul_div_left _ _ (by decide : 0 < modulus),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  calc
    _ = ((a.offset+a.stride*word p a) + p.period*(a.stride*n))%p.period := by congr 1; ring
    _ = p.residue := by rw [Nat.add_mul_mod_self_left]; exact right

#print axioms addresses
#print axioms original
end CollatzConjecture.Row314CommonFourRowBlocks
