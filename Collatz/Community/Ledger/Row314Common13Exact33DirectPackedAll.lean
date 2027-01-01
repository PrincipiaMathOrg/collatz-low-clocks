import Collatz.Community.Ledger.Row314Common13Exact33DirectA
import Collatz.Community.Ledger.Row314Common13Exact33DirectB
import Collatz.Community.Ledger.Row314Common13Exact33DirectC

namespace CollatzConjecture.Row314Common13Exact33Direct
open Row314Common13Original (rows SignedRow issuer)
open Row314Common13Phases (rawBuyer modulus)

theorem complete : Span 30 81 := trits (trits Part30.original Part273.original Part516.original) (trits Part111.original Part354.original Part597.original) (trits Part192.original Part435.original Part678.original)
abbrev row : SignedRow := ⟨33,14728968779,34359738368,930349348,25,32⟩
private theorem only30 (t : Fin 81) (h : (25+32*t.val)%81=13) : t.val=30 :=
  (by decide +kernel : ∀ z:Fin 81, (25+32*z.val)%81=13 → z.val=30) t h
theorem raw (k : ℕ) (sector : k%modulus=row.first → (row.offset+row.stride*(k/modulus))%81=13)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  apply Row314Common13Phases.raw row (by decide +kernel) k _ inv below
  intro marked
  let t := k/modulus
  have reduction : (25+32*(t%81))%81=(25+32*t)%81 := by simp [Nat.add_mod,Nat.mul_mod]
  have phase := only30 ⟨t%81,Nat.mod_lt _ (by decide)⟩ (reduction.trans (sector marked))
  have natural : 30+81*(t/81)=t := by change t%81=30 at phase;rw [←phase];exact Nat.mod_add_div _ _
  have same : issuer (row.offset+row.stride*(k/modulus))=Row314Common13NativePorts.exact33 t := by
    unfold row issuer Row314Common13NativePorts.exact33 t
    dsimp;ring
  rw [same,←natural]
  exact complete _
#print axioms complete
#print axioms raw
end CollatzConjecture.Row314Common13Exact33Direct
