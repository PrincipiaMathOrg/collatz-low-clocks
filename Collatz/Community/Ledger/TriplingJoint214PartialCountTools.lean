import Collatz.Community.Ledger.TriplingJoint214PartialRank

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def allBases : Cert → ℕ → ℕ → Bool
  | .leaf l w v, a, s => baseOK ⟨l,a,s,w,v⟩
  | .two x y, a, s => allBases x a (2*s) && allBases y (a+s) (2*s)
  | .three x y z, a, s => allBases x a (3*s) && allBases y (a+s) (3*s) && allBases z (a+2*s) (3*s)

def eligibleCount : Cert → ℕ → ℕ → ℕ
  | .leaf l w v, a, s => if eligible ⟨l,a,s,w,v⟩ then 1 else 0
  | .two x y, a, s => eligibleCount x a (2*s) + eligibleCount y (a+s) (2*s)
  | .three x y z, a, s => eligibleCount x a (3*s) + eligibleCount y (a+s) (3*s) + eligibleCount z (a+2*s) (3*s)

theorem at_base (c : Cert) (a s k : ℕ) (hb : allBases c a s=true) : baseOK (atRow c a s k)=true := by
  induction c generalizing a s with
  | leaf l w v => exact hb
  | two x y ihx ihy =>
    simp only [allBases,Bool.and_eq_true] at hb
    simp only [atRow]; split_ifs
    · exact ihx _ _ hb.1
    · exact ihy _ _ hb.2
  | three x y z ihx ihy ihz =>
    simp only [allBases,Bool.and_eq_true] at hb
    simp only [atRow]; split_ifs
    · exact ihx _ _ hb.1.1
    · exact ihy _ _ hb.1.2
    · exact ihz _ _ hb.2


abbrev Tally (c : Cert) (a s n : ℕ) : Prop :=
  allBases c a s=true ∧ eligibleCount c a s=n

theorem tally_two {x y : Cert} {a s n m : ℕ}
    (hx : Tally x a (2*s) n) (hy : Tally y (a+s) (2*s) m) :
    Tally (.two x y) a s (n+m) :=
  ⟨by simp only [allBases,hx.1,hy.1,Bool.and_self],
   by simp only [eligibleCount,hx.2,hy.2]⟩

theorem tally_three {x y z : Cert} {a s n m p : ℕ}
    (hx : Tally x a (3*s) n) (hy : Tally y (a+s) (3*s) m)
    (hz : Tally z (a+2*s) (3*s) p) : Tally (.three x y z) a s (n+m+p) :=
  ⟨by simp only [allBases,hx.1,hy.1,hz.1,Bool.and_self],
   by simp only [eligibleCount,hx.2,hy.2,hz.2]⟩

end CollatzConjecture.TriplingJoint214PartialCountBinder
