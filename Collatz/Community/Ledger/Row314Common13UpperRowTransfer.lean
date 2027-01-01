import Collatz.Community.Ledger.Row314Common13NativePorts

namespace CollatzConjecture.Row314Common13UpperRowTransfer
open Row314Common13Original (issuer rows SignedRow)
open Row314Common13Phases (modulus rawBuyer)
open Row314Common13NativePorts (common34)
open Row314RunOneSourceOriginalClient (Witness)

private def aligned (r : SignedRow) : Bool := decide
  (34 ≤ r.ell → r.offset%32=9 ∧ r.stride%32=0)

theorem count : (rows.filter (fun r => decide (34 ≤ r.ell))).length=32 ∧
    rows.all aligned=true := by decide +kernel

abbrev coordinate (r : SignedRow) (j : ℕ) := (r.offset+r.stride*j)/32

private theorem header (row : SignedRow) (mem : row ∈ rows) (hi : 34≤row.ell) (j : ℕ) :
    row.offset+row.stride*j=9+32*coordinate row j := by
  have h := List.all_eq_true.mp count.2 row mem
  obtain ⟨a,b⟩ := (of_decide_eq_true h) hi
  have part : (row.offset+row.stride*j)%32=9 := by
    simp [Nat.add_mod,Nat.mul_mod,a,b]
  unfold coordinate
  rw [←part]
  exact (Nat.mod_add_div _ _).symm

/-- Transport a fully paid common34 progression to each upper signed run. -/
theorem raw_at (r m : ℕ) (supply : ∀ n, Witness (common34 (r+m*n)))
    (row : SignedRow) (mem : row ∈ rows) (hi : 34 ≤ row.ell) (k : ℕ)
    (on : k%modulus=row.first → coordinate row (k/modulus)%m=r)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  apply Row314Common13Phases.raw row mem k _ inv below
  intro marked
  let t := coordinate row (k/modulus)
  have input : r+m*(t/m)=t := by rw [←on marked]; exact Nat.mod_add_div _ _
  have issued : issuer (row.offset+row.stride*(k/modulus))=common34 t := by
    rw [header row mem hi]
    unfold issuer common34 t
    ring
  rw [issued]
  exact (congrArg (fun x => Witness (common34 x)) input).mp (supply (t/m))

private theorem only71 (z : Fin 81) (h : (9+32*z.val)%81=13) : z.val=71 :=
  (by decide +kernel : ∀ i : Fin 81, (9+32*i.val)%81=13 → i.val=71) z h

theorem raw13 (supply : ∀ n, Witness (common34 (71+81*n))) (row : SignedRow)
    (mem : row ∈ rows) (hi : 34 ≤ row.ell) (k : ℕ)
    (on : k%modulus=row.first → (row.offset+row.stride*(k/modulus))%81=13)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  apply raw_at 71 81 supply row mem hi k _ inv below
  intro marked
  let t := coordinate row (k/modulus)
  have trit := on marked
  rw [header row mem hi] at trit
  apply only71 ⟨t%81,Nat.mod_lt _ (by decide)⟩
  change (9+32*(t%81))%81=13
  calc
    _ = (9+32*t)%81 := by simp [Nat.add_mod,Nat.mul_mod]
    _ = 13 := trit

#print axioms count
#print axioms raw_at
#print axioms raw13
end CollatzConjecture.Row314Common13UpperRowTransfer
