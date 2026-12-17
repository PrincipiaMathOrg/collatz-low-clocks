import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314M331ReturnLicence

open Row314FootRank Row314IndependentOwnOne

abbrev donor (k : ℕ) := 12314864898621586+15407021574586368*k
abbrev caller (k : ℕ) := 2375552642482+2972033482752*k
abbrev param (k : ℕ) := 26190+32768*k

/-- The linked SixDonor and Carry witnesses use the same natural parameter. -/
theorem shield (k : ℕ) : Row314TwoFamilyIndependentFootprints.Shield (donor k) := by
  have six : Row314TwoFamilyIndependentOne.SixDonor (caller k) := by
    refine ⟨by dsimp [caller]; omega, replace243_119, .breplace243_119,
      replace243_119[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
      1790026+2239488*k, ?_⟩
    change caller k = 1977778+1327104*(1790026+2239488*k)
    dsimp [caller]; omega
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨by dsimp [donor]; omega,b19683_10464,.of19683_10464,by decide +kernel,
      b19683_10464[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change donor k % 470184984576 = 720152576146 % 470184984576
    dsimp [donor]; omega
  · refine Or.inr ⟨caller k, Or.inl six, _,_,Row314CarrySix.Book.b19683_10464,
      b19683_10464[2]'(by decide +kernel),List.getElem_mem (by decide +kernel),param k,?_,?_⟩
    · change caller k = 138918322+90699264*param k
      dsimp [caller,param]; omega
    · change donor k = 720152576146+470184984576*param k
      dsimp [donor,param]; omega

end CollatzConjecture.Row314M331ReturnLicence
