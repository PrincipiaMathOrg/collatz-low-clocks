import Collatz.Community.Ledger.WalletLeastCommonMarks
import Collatz.Community.Ledger.WalletFirstTwoOwners
namespace CollatzConjecture.WalletFirstTwoTickets
open WalletOwnerSearchWindow (Eligible)
open WalletLeastCommonMarks (test)
open WalletFirstTwoOwners (first second)
theorem low : Eligible 19293202 23 :=by
  refine ⟨by decide,first.1,by decide,by decide,?_,?_⟩
  · rintro ⟨t,p⟩;rcases p with e|e|e|e|e|e <;> omega
  · exact WalletExplicitMarks.terminal_of (i:=1085) (u:=0) (f:=440696854790083126537346527)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem high : Eligible 123658642 53671 :=by
  refine ⟨by decide,second.1,by decide,by decide,?_,?_⟩
  · rintro ⟨t,p⟩;rcases p with e|e|e|e|e|e <;> omega
  · exact WalletExplicitMarks.terminal_of (i:=37) (u:=10) (f:=103564)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem marked : test 188505 15457330 19293202 ∧ test 188505 15457330 123658642 :=
  ⟨WalletLeastCommonMarks.witness (by decide) low first.2.2.2.1 (by decide +kernel),
   WalletLeastCommonMarks.witness (by decide) high second.2.2.2.1 (by decide +kernel)⟩
#print axioms low
#print axioms high
#print axioms marked
end CollatzConjecture.WalletFirstTwoTickets
