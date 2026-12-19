import Collatz.Community.Ledger.Row314RunOneEarlyInterior
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314RunOneEarlyInteriorCharge
open Row314RunOneEarlyInterior (Ray book buyer catalogue)
open Row314CofactorCharge (reading stride decode)

abbrev base : ℕ := 3030740778559762

private def depth (c : Ray) : ℕ :=
  if c.m=1594323 then 13 else if c.m=4782969 then 14 else 15

private theorem modulus (c : Ray) (member : c ∈ book) : 3^(depth c)=c.m := by
  have h : book.all (fun entry => decide (3^(depth entry)=entry.m))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h c member)

def Selected (B : ℕ) : Prop :=
  ∃ c ∈ book, reading base 20 21 c.r 0 (depth c) B

private theorem row (s : ℕ) (c : Ray) (member : c ∈ book) :
    reading base 20 21 c.r 0 (depth c) (buyer s) ↔ s%c.m=c.r := by
  change reading base 20 21 c.r 0 (depth c) (base+stride 20 21*s) ↔ _
  rw [decode, show stride 0 (depth c)=c.m by simp [stride,modulus c member]]
  constructor
  · rintro ⟨n,rfl⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt (catalogue c member).1]
  · intro h
    exact ⟨s/c.m, by rw [←h]; exact (Nat.mod_add_div _ _).symm⟩

theorem support (s : ℕ) : Selected (buyer s) ↔ ∃ c ∈ book, s%c.m=c.r := by
  constructor
  · rintro ⟨c,h,readingAt⟩
    exact ⟨c,h,(row s c h).mp readingAt⟩
  · rintro ⟨c,h,congruence⟩
    exact ⟨c,h,(row s c h).mpr congruence⟩

theorem selected_original (s : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (coefficient : Selected (buyer s))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) :
    ThreeLowPairRank.Q P (buyer s) :=
  Row314RunOneEarlyInterior.original s ((support s).mp coefficient) inv prior

#print axioms support
#print axioms selected_original
end CollatzConjecture.Row314RunOneEarlyInteriorCharge
