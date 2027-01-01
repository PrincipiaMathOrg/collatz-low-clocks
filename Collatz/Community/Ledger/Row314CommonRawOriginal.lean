import Collatz.Community.Ledger.Row314Common13Phases
import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314CommonRawOriginal

open Row314Common13Original (SignedRow rows sourceIndex)
open Row314Common13Phases (modulus rawBuyer runIndex)
open Row314RegisteredCarryCharts (Chart buyer check)

/-- The original raw buyer at s, including precisely its original predecessor hypothesis. -/
def Paid (s : Nat) : Prop := ∀ ⦃P : Nat → Prop⦄, (∀ n, P n ↔ P (shortcutStep n)) →
  Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s) → ThreeLowPairRank.Q P (buyer s)

/-- Transfer a raw buyer theorem through the original marked index of any of the 37 rows. -/
theorem original (a : SignedRow) (ha : a ∈ rows) (k : Nat)
    (marked : k % modulus = a.first → Paid (sourceIndex (a.offset + a.stride * (k / modulus))))
    {P : Nat → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  by_cases active : runIndex a k % modulus = 321148848
  · have hk := Row314Common13Phases.original_phase a ha k active
    have recover : a.first + modulus * (k / modulus) = k := by
      rw [← hk]
      exact Nat.mod_add_div k modulus
    have same : rawBuyer a k = Row314Common13Original.buyer (a.offset + a.stride * (k / modulus)) := by
      calc
        rawBuyer a k = Row314Common13Original.markedBuyer a (k / modulus) := by
          change 82 + 576 * (a.u0 + a.du * k) =
            82 + 576 * (a.u0 + a.du * (a.first + modulus * (k / modulus)))
          rw [recover]
        _ = _ := Row314Common13Original.address a ha _
    rw [same] at prior ⊢
    exact marked hk inv prior
  · rw [Row314Common13Phases.raw_address a ha k] at prior ⊢
    exact Row314RunOneSourceOriginalClient.off_phase (runIndex a k) active inv prior

/-- Lookup in the same coordinate system as the original charts. -/
def accepts (pages : List (List Chart)) (s : Nat) : Bool :=
  pages.any fun page => page.any fun c => s % c.modulus == c.residue

theorem paid_of_book (pages : List (List Chart))
    (verified : ∀ page ∈ pages, page.all check = true) (s : Nat) (hit : accepts pages s = true) :
    Paid s := by
  obtain ⟨page, hp, found⟩ := List.any_eq_true.mp hit
  obtain ⟨c, hc, hc'⟩ := List.any_eq_true.mp found
  have h : s % c.modulus = c.residue := eq_of_beq hc'
  have addr : s = c.residue + c.modulus * (s / c.modulus) := by
    rw [← h]
    exact (Nat.mod_add_div s c.modulus).symm
  have good := List.all_eq_true.mp (verified page hp) c hc
  apply (congrArg Paid addr).mpr
  intro P inv prior
  exact Row314RegisteredCarryCharts.original c good _ inv prior

/-- A raw congruence on s becomes a numerical progression on the common index v. -/
theorem transport (v r m offset scale : Nat)
    (first : 40296 + 65536 * r = offset + m * scale)
    (on : v % m = r) (grant : ∀ j, Paid (offset + m * j)) : Paid (sourceIndex v) := by
  have decomp : v = r + m * (v / m) := by
    rw [← on]
    exact (Nat.mod_add_div v m).symm
  have scaled : sourceIndex v = offset + m * (scale + 65536 * (v / m)) := by
    calc
      sourceIndex v = 40296 + 65536 * r + m * (65536 * (v / m)) := by
        unfold sourceIndex
        conv_lhs => rw [decomp]
        ring
      _ = _ := by rw [first]; ring
  rw [scaled]
  intro P inv prior
  exact grant (scale + 65536 * (v / m)) inv prior

#print axioms original
#print axioms paid_of_book
#print axioms transport
end CollatzConjecture.Row314CommonRawOriginal
