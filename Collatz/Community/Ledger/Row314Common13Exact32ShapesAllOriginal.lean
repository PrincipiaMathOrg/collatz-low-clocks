import Collatz.Community.Ledger.Row314Common13Exact32ShapesSeed
import Collatz.Community.Ledger.Row314Common13Exact32ShapesA
import Collatz.Community.Ledger.Row314Common13Exact32ShapesB
import Collatz.Community.Ledger.Row314Common13Exact32ShapesC
import Collatz.Community.Ledger.Row314Common13Exact32ShapesD

namespace CollatzConjecture.Row314Common13Exact32Shapes
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13NativePorts (exact32)
open Row314Common13Original (rows SignedRow issuer)
open Row314Common13Phases (rawBuyer modulus)
theorem all_case0 : Span 0 21 81 := trits (trits (trits Section21_2187.case0 Section750_2187.case0 Section1479_2187.case0) (trits Section264_2187.case0 Section993_2187.case0 Section1722_2187.case0) (trits Section507_2187.case0 Section1236_2187.case0 Section1965_2187.case0)) (trits (trits Section102_2187.case0 Section831_2187.case0 Section1560_2187.case0) Section345_729.case0 (trits Section588_2187.case0 Section1317_2187.case0 Section2046_2187.case0)) (trits (trits Section183_2187.case0 Section912_2187.case0 Section1641_2187.case0) Section426_729.case0 Section669_729.case0)
theorem all_case1 : Span 1 21 81 := trits (trits (trits Section21_2187.case1 Section750_2187.case1 Section1479_2187.case1) (trits Section264_2187.case1 Section993_2187.case1 Section1722_2187.case1) (trits Section507_2187.case1 Section1236_2187.case1 Section1965_2187.case1)) (trits (trits Section102_2187.case1 Section831_2187.case1 Section1560_2187.case1) Section345_729.case1 (trits Section588_2187.case1 Section1317_2187.case1 Section2046_2187.case1)) (trits (trits Section183_2187.case1 Section912_2187.case1 Section1641_2187.case1) Section426_729.case1 Section669_729.case1)
theorem complete (k : ℕ) : Witness (exact32 (21+81*k)) := both all_case0 all_case1 k

abbrev row : SignedRow := ⟨32,6139034187,17179869184,117306496,1,16⟩
private theorem only21 (t : Fin 81) (h : (1+16*t.val)%81=13) : t.val=21 :=
  (by decide +kernel : ∀ z : Fin 81, (1+16*z.val)%81=13 → z.val=21) t h

theorem raw (k : ℕ) (sector : k%modulus=row.first → (row.offset+row.stride*(k/modulus))%81=13)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  apply Row314Common13Phases.raw row (by decide +kernel) k _ inv below
  intro marked
  let t := k/modulus
  have reduction : (1+16*(t%81))%81=(1+16*t)%81 := by simp [Nat.add_mod,Nat.mul_mod]
  have phase := only21 ⟨t%81,Nat.mod_lt _ (by decide)⟩ (reduction.trans (sector marked))
  have natural : 21+81*(t/81)=t := by change t%81=21 at phase;rw [←phase];exact Nat.mod_add_div _ _
  have same : issuer (row.offset+row.stride*(k/modulus))=exact32 t := by
    unfold row issuer exact32 t
    dsimp;ring
  rw [same,←natural]
  exact complete _
#print axioms complete
#print axioms raw
end CollatzConjecture.Row314Common13Exact32Shapes
