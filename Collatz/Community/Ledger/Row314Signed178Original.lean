import Collatz.Community.Ledger.Row314Signed155Catalogue
import Collatz.Community.Ledger.Row314Shared32Original
import Collatz.Community.Ledger.Row314Exact30OriginalClient

namespace CollatzConjecture.Row314Signed178Original
open Row314Signed155Catalogue (Original)
open Row314ExactRunAddresses (SignedRow d h)
open Row314SignedOriginalPortfolio (Buyer PaidRay)
open Row314RunOneSourceOriginalClient (Witness)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

/-- Original source contracts for the four tables covering the two additional buyer progressions. -/
structure PriceTablesCore (X30 X32 X33 X34 : Prop) : Prop where
  exact30 : X30
  exact32 : X32
  exact33 : X33
  shared34 : X34

private abbrev pExact30 : Prop := ∀ t, Witness (Row314Exact30OriginalClient.source t)
private abbrev pExact32 : Prop := ∀ t : Nat, Witness (104845689586796338 + 1038800993736720384*t)
private abbrev pExact33 : Prop := ∀ t : Nat, Witness (1663047180191876914 + 2077601987473440768*t)
private abbrev pShared34 : Prop := ∀ t : Nat, Witness (624246186455156530 + 2077601987473440768*t)

abbrev SourceTables : Prop := PriceTablesCore pExact30 pExact32 pExact33 pShared34

namespace SourceTables
abbrev exact30 (self : SourceTables) := @PriceTablesCore.exact30 pExact30 pExact32 pExact33 pShared34 self
abbrev exact32 (self : SourceTables) := @PriceTablesCore.exact32 pExact30 pExact32 pExact33 pShared34 self
abbrev exact33 (self : SourceTables) := @PriceTablesCore.exact33 pExact30 pExact32 pExact33 pShared34 self
abbrev shared34 (self : SourceTables) := @PriceTablesCore.shared34 pExact30 pExact32 pExact33 pShared34 self
@[elab_as_elim] noncomputable abbrev casesOn := @PriceTablesCore.casesOn pExact30 pExact32 pExact33 pShared34
abbrev mk := @PriceTablesCore.mk pExact30 pExact32 pExact33 pShared34
abbrev mk._flat_ctor := @PriceTablesCore.mk pExact30 pExact32 pExact33 pShared34
@[elab_as_elim] noncomputable abbrev «rec» := @PriceTablesCore.rec pExact30 pExact32 pExact33 pShared34
@[elab_as_elim] noncomputable abbrev recOn := @PriceTablesCore.recOn pExact30 pExact32 pExact33 pShared34
end SourceTables

private def extra (books : SourceTables) : List (PaidRay Original) := [
  ⟨6139034187, 8589934592, fun n {_} inv low => by
    have h : Buyer (6139034187+8589934592*n)=3536083691794+4947802324992*n := by unfold Buyer; ring
    rw [h] at low ⊢
    exact Row314Shared32Original.original (Row314Shared32Original.combine books.exact32 books.exact33 books.shared34) inv n low⟩,
  ⟨3991550539, 4294967296, fun n {_} inv low => by
    have h : Buyer (3991550539+4294967296*n)=Row314Exact30OriginalClient.buyer n := by
      unfold Buyer Row314Exact30OriginalClient.buyer
      ring
    rw [h] at low ⊢
    exact Row314Exact30OriginalClient.consume books.exact30 inv n low⟩]

private def added (r : SignedRow) : Bool :=
  decide (r.start % 8589934592 = 6139034187 ∧ r.step % 8589934592 = 0) ||
    (decide (r.start % 4294967296 = 3991550539 ∧ r.step % 4294967296 = 0) || false)

def rows : List SignedRow :=
  Row314ExactRunCatalogue.rows.filter fun r => Row314Signed155Catalogue.listed r || added r

theorem count : rows.length = 178 := by decide +kernel

theorem original (earlier : Row314Signed155Catalogue.Buyers) (books : SourceTables)
    (r : SignedRow) (mem : r ∈ rows) (n : Nat) : Original (Buyer (r.start + r.step*n)) := by
  obtain ⟨catalog, ok⟩ := List.mem_filter.mp mem
  by_cases old : Row314Signed155Catalogue.listed r = true
  · exact Row314Signed155Catalogue.original earlier r (List.mem_filter.mpr ⟨catalog, old⟩) n
  · have hf : Row314Signed155Catalogue.listed r = false := by
      cases hh : Row314Signed155Catalogue.listed r <;> simp_all
    have newer : added r=true := by simpa [hf] using ok
    apply Row314SignedOriginalPortfolio.original (extra books) r _ n
    exact List.mem_filter.mpr ⟨catalog, newer⟩

theorem physical (earlier : Row314Signed155Catalogue.Buyers) (books : SourceTables)
    (r : SignedRow) (mem : r ∈ rows) {u a b : Nat}
    (first : 107+729*u=d r*a) (odd : a%2=1) (second : 1+a=h r*(2*b+1)) : Original (Buyer u) :=
  Row314ExactRunCatalogue.apply_paid (C := Original) (List.mem_filter.mp mem).1
    (original earlier books r mem) first odd second

#print axioms count
#print axioms original
#print axioms physical
end CollatzConjecture.Row314Signed178Original
