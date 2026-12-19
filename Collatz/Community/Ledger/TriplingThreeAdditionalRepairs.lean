import Collatz.Community.Ledger.TriplingClockThreeJointFourthTree

namespace CollatzConjecture.TriplingThreeAdditionalClasses
open TriplingLowClockTree (NCover)
open TriplingChargedClassRank (gSafe)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Three new charges inside the parent progression B = 10 mod 144. -/
def extra : List (ℕ × ℕ) := [(20736,442),(20736,9514),(1990656,1551322)]
abbrev mask := TriplingClockThreeJointFourthTree.banned ++ extra
abbrev rank := TriplingChargedClassRank.rank mask
abbrev Free := TriplingChargedClassRank.Free mask
private def word0 : List ℕ := [2,2,1,2,2,2,2,1,2,2,2,1,1,3]
private def word1 : List ℕ := []
private def word2 : List ℕ := [2,0,0,3,0,3,0,5,2,2,1,2,1,1,1]
private def word3 : List ℕ := [2,0,4,2,1,2,1,2,2,2,1,1,1,1,1]
private def word4 : List ℕ := [2,2,0,0,0,0,3,0,3,3,0,3,3,3,0,0,3,5,1,2,5,1]
private def word5 : List ℕ := [2,0,4,2,1,2,1,2,2,2,1,1,1,1,1,1]
private def word6 : List ℕ := [2,0,4,2,1,1,1,2,2,0,0,0,0,3,0,3,0,3,5,1,2,1,2,2,1,1,1,1,3]
private def word7 : List ℕ := [2,2,2,2,1,2,2,1,2,2,2,3,3,3,0,0,0,0,0,0,0,3,0,0,3,0,3,3,3,0,3,3,5,1,1,2,2,2,2,2,1,1,1,2,1,2,1,1,1,1,2,2,2,1,0,3,3]
private def word8 : List ℕ := [2,0,0,3,0,0,0,3,3,3,3,3,0,4,2,1,1,2,1,2,1,2,1,2,1,1,1,1,3]
private def word9 : List ℕ := [2,2,2,2,2,2,2,1,2,1,1]
private def word10 : List ℕ := [3,0,3,0,0,0,3,3,0,3,0,0,3,3,3,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,1,1,1,2,1,1,2,1,1,1,2,1,1]
private def word11 : List ℕ := [0,0,3,3,0,3,0,3,0,3,0,3,0,3,0,5,2,2,1,2,1,2,1,2,1,2,1,2,2,2,1,2,0,0,3,3,5,1]
private def word12 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,2,1,1,1,1,3]
private def word13 : List ℕ := [2,2,2,2,2,2,2,1,2,0,0,3,3,3,3,3,3,3,0,0,3,3,0,0,4,2,2,1,2,1,2,1,2,2,1,2,1,1,2,5,1,2,1,1,3,0,3,0,0,0,3,3,0,3,0,0,3,3,5,1]
private def word14 : List ℕ := [2,0,4,2,1,1,3,0,3,3,4,1,2,1,2,2,2,2,1,1,1,1,2,1,1,3,0,3,0,0,0,3,0,0,3,0,0,0,3,3,0,3,0,5,2,2,1,2,0,0,3,5,1,2,2,2,1,1,2,1,2,2,1,1,1,2,1,2,1]
private def word15 : List ℕ := [2,0,4,2,1,1,2,1,2,2,2,1,2,1,4,2,1,1,3,0,3,3,0,0,0,3,0,0,3,3,3,5,1,1,1,3,3]
private def word16 : List ℕ := [2,0,0,0,0,3,3,0,0,3,3,3,5,1]
private def word17 : List ℕ := [2,2,2,2,2,2,2,1,2,2,1,2,2,3,3,0,3,3,0,3,3,3,3,0,0,0,4,2,2,2,1,1,2,2,2,1,1,1,2,1,0,3,0,0,0,3,3,3,3,0,3,3,3,3,0,0,0,3,5,1,2,2,1,2,2,1,2,2,1,2,2,2,2,1,2,2,2,3,3,3,0,3,3,3,3,0,3,3,0,3,0,0,3,3,3,3,0,3,3,5,1,1,2,2,2,2,1,2,2,2,1,1,1,2,1,2,2,2,2,1,1,1]
private def word18 : List ℕ := [2,2,2,2,2,2,2,1,2,2,1,1,2,3,0,0,3,3,0,3,3,3,3,0,0,0,4,2,2,2,1,1,2,2,2,1,1,1,1,1,0,0,0,0,0,3,3,3,3,0,3,3,3,3,0,0,0,3,5,1,2,2,1,2,2,1,2,2,1,2,2,2,2,1,2,1,2,3,0,3,0,3,3,3,3,0,3,3,0,3,0,0,3,3,3,3,0,3,3,5,1,1,2,2,2,2,1,2,2,2,1,1,1,2,1,2,2,2,2,1,2,2,3,3,0,3,3]
private def word19 : List ℕ := [2,2,2,2,2,2,2,1,2,2,1,1,1,0,0,0,3,3,0,3,3,3,3,0,0,0,4,2,2,2,1,1,2,2,2,1,1,1,1,2,3,0,0,0,0,3,3,3,3,0,3,3,3,3,0,0,0,3,5,1,2,2,1,2,2,1,2,2,1,2,2,2,2,1,2,1,1,0,0,3,0,3,3,3,3,0,3,3,0,3,0,0,3,3,3,3,0,3,3,5,1,1]
private def word20 : List ℕ := [2,2,2,2,2,2,2,1,2,2,2,1,2,3,0,3,3,3,0,3,3,3,3,0,0,0,4,2,2,2,1,1,2,2,2,1,1,2,1,1,0,0,3,0,0,3,3,3,3,0,3,3,3,3,0,0,0,3,5,1,2,2,1,2,2,1,2,2,1,2,2,2,2,1,1,1,1,0,0,0,0,3,3,3,3,0,3,3,0,3,0,0,3,3,3,3,0,3,3,5,1,1,2,2,2,2,1,2,2,2,1,1,1,2,1,2,2,2,2,2,2,1,0,3,3,3,3]
private def word21 : List ℕ := [2,2,2,0,0,0,4,2,2,2,1,1,3,0,3,3,3,3,0,0,0,3,5,1,2,2,1,2,0,0,3,3,3,0,0,3,3,3,5,1,1,1]
private def word22 : List ℕ := [2,2,2,2,2,1,2,1,4,3,0,0,3,0,3,3,0,3,0,0,3,3,3,5,1,1,1]
private def word23 : List ℕ := [0,0,0,3,0,0,4,2,2,1,1,2,1,1,2,1,1,1,2,2,1,2,0,0,3,5,1,2,5]
private def word24 : List ℕ := [2,2,2,2,2,1,2,1,2,2,1,2,0,0,3,5,1]
private def word25 : List ℕ := [2,0,0,3,3,0,3,0,0,4,2,2,1,1,1,2,1,1,2,2,1,1,1,1,1]
private def word26 : List ℕ := [2,0,0,3,3,0,3,0,0,4,2,2,1,1,1,2,1,1,2,2,1,1,1,1,2,5]
private def word27 : List ℕ := [0,0,0,3,0,3,0,5,2,2,1,2,1,1,3]
private def word28 : List ℕ := [2,0,0,3,3,0,3,0,0,4,2,2,1,1,1,2,1,1,2,2,1,1,1,1,2,2,1,1,3]
private def word29 : List ℕ := [2,2,2,2,2,1,2,1,2,2,1,2,1,1,3]
private def word30 : List ℕ := [2,2,2,2,2,1,2,1,2,2,1,1,1]
private def word31 : List ℕ := [2,0,0,3,3,0,3,0,0,4,2,2,1,1,1,2,1,1,2,2,1,1,1,1,2,2,1,2,1,1]
private def word32 : List ℕ := [2,2,0,0,0,4,2,2,2,1,1,3,0,3,3,3,3,0,3,0,3,0,3,0,0,3,3,3,5,1,1,1,3]
private def word33 : List ℕ := [2,0,4,2,1,1,3,0,3,3,0,0,0,3,3,3,5,1,1]
private def word34 : List ℕ := [2,0,0,3,3,0,3,0,0,4,2,2,1,1,1,2,1,1,2,2,1,1,3,0,3,3,0,3,0,4,2,1,2,1,2,1,2,1,1,2,2,1,1,3,0,3,3,0,3,3,0,0,3,5,1]
private def word35 : List ℕ := [2,2,2,2,2,2,1,2,2,2,2,1,0,3,3,3,0,0,3,3,3,3,3,3,0,4,2,1,1,2,1,2,2,2,2,1,1,2,2,3,3,0,0,3,3,3,3,0,3,3,0,3,3,0,3,0,3,3,0,3,0,3,5,1,2,1,2,2,2,1,2,2,2,2,1,1,1,2,1]
private def word36 : List ℕ := [2,0,0,3,0,4,2,1,2,2,2,1,1,1,1,1,1,5]
private def repair0 : NCover := (.fork word0 word1 word2)
private def repair1 : NCover := (.two (.fork word3 word1 word4) (.word word5))
private def repair2 : NCover := (.word word6)
private def repair3 : NCover := (.three (.word word7) (.word word8) (.word word7))
private def repair4 : NCover := (.two (.three (.three (.fork word9 word10 word11) (.fork word9 word10 word11) (.three (.three (.fork word9 word10 word11) (.fork word9 word10 word11) (.three (.three (.three (.fork word9 word10 word11) (.three (.fork word9 word10 word11) (.fork word9 word10 word11) (.three (.fork word9 word10 word11) (.fork word9 word10 word11) (.two (.word word12) (.word word13)))) (.fork word9 word10 word11)) (.fork word9 word10 word11) (.fork word9 word10 word11)) (.fork word9 word10 word11) (.fork word9 word10 word11))) (.fork word9 word10 word11) (.fork word9 word10 word11))) (.fork word9 word10 word11) (.fork word9 word10 word11)) (.three (.word word14) (.three (.three (.word word14) (.word word14) (.three (.three (.word word14) (.word word14) (.three (.word word14) (.three (.word word14) (.word word14) (.three (.three (.word word14) (.three (.two (.two (.word word15) (.word word13)) (.word word13)) (.word word14) (.word word14)) (.word word14)) (.word word14) (.word word14))) (.word word14))) (.word word14) (.word word14))) (.word word14) (.word word14)) (.three (.word word14) (.word word14) (.three (.word word14) (.three (.word word14) (.word word14) (.three (.word word16) (.word word14) (.word word14))) (.word word14)))))
private def repair5 : NCover := (.word word17)
private def repair6 : NCover := (.word word18)
private def repair7 : NCover := (.word word19)
private def repair8 : NCover := (.word word20)
private def repair9 : NCover := (.two (.fork word9 word10 word11) (.word word14))
private def repair10 : NCover := (.two (.word word14) (.three (.fork word9 word10 word11) (.three (.fork word9 word10 word11) (.fork word9 word10 word11) (.three (.word word21) (.fork word9 word10 word11) (.fork word9 word10 word11))) (.fork word9 word10 word11)))
private def repair11 : NCover := (.word word22)
private def repair12 : NCover := (.word word22)
private def repair13 : NCover := (.word word22)
private def repair14 : NCover := (.word word22)
private def repair15 : NCover := (.two (.word word23) (.two (.word word24) (.word word23)))
private def repair16 : NCover := (.word word25)
private def repair17 : NCover := (.word word25)
private def repair18 : NCover := (.word word25)
private def repair19 : NCover := (.word word25)
private def repair20 : NCover := (.word word25)
private def repair21 : NCover := (.word word25)
private def repair22 : NCover := (.word word25)
private def repair23 : NCover := (.two (.word word26) (.two (.word word26) (.word word24)))
private def repair24 : NCover := (.three (.three (.word word27) (.word word27) (.three (.three (.word word27) (.three (.word word27) (.word word27) (.three (.word word27) (.three (.word word27) (.word word27) (.three (.three (.word word27) (.three (.word word27) (.word word27) (.three (.word word27) (.word word27) (.three (.two (.word word28) (.two (.two (.word word24) (.two (.word word24) (.word word29))) (.two (.word word30) (.word word31)))) (.word word27) (.word word27)))) (.word word27)) (.word word27) (.word word27))) (.word word27))) (.word word27)) (.word word27) (.word word27))) (.word word27) (.three (.three (.three (.word word27) (.word word27) (.three (.word word27) (.word word27) (.three (.word word27) (.word word27) (.three (.word word27) (.word word27) (.three (.three (.word word27) (.word word27) (.three (.word word27) (.word word27) (.three (.three (.word word27) (.word word27) (.two (.two (.two (.word word31) (.word word30)) (.two (.word word24) (.two (.word word24) (.word word29)))) (.word word28))) (.word word27) (.word word27)))) (.word word27) (.word word27)))))) (.word word27) (.word word27)) (.word word27) (.word word27)))
private def repair25 : NCover := (.two (.word word28) (.two (.two (.two (.word word29) (.word word24)) (.word word24)) (.two (.word word30) (.word word31))))
private def repair26 : NCover := (.two (.two (.two (.word word30) (.word word31)) (.two (.word word24) (.two (.word word29) (.word word24)))) (.word word28))
private def repair27 : NCover := (.two (.word word28) (.two (.two (.two (.word word24) (.word word29)) (.word word24)) (.two (.word word31) (.word word30))))
private def repair28 : NCover := (.three (.word word32) (.word word32) (.three (.word word32) (.three (.word word32) (.word word32) (.three (.three (.word word32) (.word word32) (.three (.three (.word word32) (.three (.word word32) (.three (.three (.three (.word word32) (.two (.two (.two (.word word24) (.two (.word word24) (.word word29))) (.two (.word word30) (.word word31))) (.word word28)) (.word word32)) (.word word32) (.word word32)) (.word word32) (.word word32)) (.word word32)) (.word word32)) (.word word32) (.word word32))) (.word word32) (.word word32))) (.word word32)))
private def repair29 : NCover := (.three (.three (.word word32) (.three (.word word32) (.three (.word word32) (.three (.three (.word word32) (.word word32) (.three (.word word32) (.three (.word word32) (.word word32) (.three (.word word32) (.word word32) (.three (.word word32) (.word word32) (.three (.two (.word word28) (.two (.two (.two (.word word29) (.word word24)) (.word word24)) (.two (.word word31) (.word word30)))) (.word word32) (.word word32))))) (.word word32))) (.word word32) (.word word32)) (.word word32)) (.word word32)) (.word word32)) (.word word32) (.word word32))
private def repair30 : NCover := (.two (.word word28) (.two (.two (.word word30) (.word word31)) (.two (.two (.word word29) (.word word24)) (.word word24))))
private def repair31 : NCover := (.three (.fork word1 word1 word33) (.three (.fork word1 word1 word33) (.three (.fork word1 word1 word33) (.fork word1 word1 word33) (.three (.fork word1 word1 word33) (.fork word1 word1 word33) (.three (.three (.fork word1 word1 word33) (.three (.three (.fork word1 word1 word33) (.three (.fork word1 word1 word33) (.three (.fork word1 word1 word33) (.three (.two (.two (.two (.word word31) (.word word30)) (.two (.word word24) (.two (.word word24) (.word word29)))) (.word word28)) (.fork word1 word1 word33) (.fork word1 word1 word33)) (.fork word1 word1 word33)) (.fork word1 word1 word33)) (.fork word1 word1 word33)) (.fork word1 word1 word33) (.fork word1 word1 word33)) (.fork word1 word1 word33)) (.fork word1 word1 word33) (.fork word1 word1 word33)))) (.fork word1 word1 word33)) (.fork word1 word1 word33))
private def repair32 : NCover := (.fork word1 word1 word33)
private def repair33 : NCover := (.fork word1 word1 word33)
private def repair34 : NCover := (.fork word1 word1 word33)
private def repair35 : NCover := (.fork word1 word1 word33)
private def repair36 : NCover := (.fork word1 word1 word33)
private def repair37 : NCover := (.word word34)
private def repair38 : NCover := (.word word34)
private def repair39 : NCover := (.word word34)
private def repair40 : NCover := (.word word34)
private def repair41 : NCover := (.word word34)
private def repair42 : NCover := (.word word34)
private def repair43 : NCover := (.word word34)
private def repair44 : NCover := (.word word35)
private def repair45 : NCover := (.two (.word word36) (.two (.word word24) (.word word36)))
private def repair46 : NCover := (.two (.word word36) (.two (.word word36) (.word word24)))

/-- The 47 replacements from n-fe4e8b47c9, keyed by the original input and stride. -/
def lookup (a s : ℕ) : Option NCover :=
  if a < 1920031 then (if a < 520351 then (if a < 245791 then (if a < 84895 then (if a < 24607 then (if a = 39 ∧ s = 5184 then some repair2 else none) else (if a = 24607 ∧ s = 331776 then some repair46 else none)) else (if a < 147103 then (if a = 84895 ∧ s = 186624 then some repair16 else none) else (if a < 178207 then (if a = 147103 ∧ s = 559872 then some repair17 else none) else (if a = 178207 ∧ s = 746496 then some repair24 else none)))) else (if a < 344095 then (if a < 247935 then (if a = 245791 ∧ s = 331776 then some repair45 else none) else (if a < 333727 then (if a = 247935 ∧ s = 331776 then some repair4 else none) else (if a = 333727 ∧ s = 559872 then some repair18 else none))) else (if a < 427039 then (if a = 344095 ∧ s = 995328 then some repair23 else none) else (if a < 469119 then (if a = 427039 ∧ s = 2239488 then some repair25 else none) else (if a = 469119 ∧ s = 995328 then some repair9 else none))))) else (if a < 1080223 then (if a < 800895 then (if a < 675871 then (if a = 520351 ∧ s = 1679616 then some repair19 else none) else (if a < 800287 then (if a = 675871 ∧ s = 2239488 then some repair31 else none) else (if a = 800287 ∧ s = 40310784 then some repair37 else none))) else (if a < 860191 then (if a = 800895 ∧ s = 995328 then some repair10 else none) else (if a < 970783 then (if a = 860191 ∧ s = 995328 then some repair15 else none) else (if a = 970783 ∧ s = 995328 then some repair14 else none)))) else (if a < 1302559 then (if a < 1173535 then (if a = 1080223 ∧ s = 1679616 then some repair20 else none) else (if a < 1297951 then (if a = 1173535 ∧ s = 2239488 then some repair26 else none) else (if a = 1297951 ∧ s = 1492992 then some repair43 else none))) else (if a < 1422367 then (if a = 1302559 ∧ s = 2985984 then some repair13 else none) else (if a < 1640095 then (if a = 1422367 ∧ s = 2239488 then some repair32 else none) else (if a = 1640095 ∧ s = 5038848 then some repair21 else none)))))) else (if a < 10877983 then (if a < 4159519 then (if a < 2293279 then (if a < 2015343 then (if a = 1920031 ∧ s = 6718464 then some repair27 else none) else (if a < 2168863 then (if a = 2015343 ∧ s = 4478976 then some repair3 else none) else (if a = 2168863 ∧ s = 6718464 then some repair33 else none))) else (if a < 3319711 then (if a = 2293279 ∧ s = 4478976 then some repair41 else none) else (if a < 3786271 then (if a = 3319711 ∧ s = 5038848 then some repair22 else none) else (if a = 3786271 ∧ s = 4478976 then some repair42 else none)))) else (if a < 6399007 then (if a < 4408351 then (if a = 4159519 ∧ s = 20155392 then some repair28 else none) else (if a < 5279263 then (if a = 4408351 ∧ s = 20155392 then some repair34 else none) else (if a = 5279263 ∧ s = 13436928 then some repair39 else none))) else (if a < 6647839 then (if a = 6399007 ∧ s = 6718464 then some repair30 else none) else (if a < 9758239 then (if a = 6647839 ∧ s = 6718464 then some repair36 else none) else (if a = 9758239 ∧ s = 13436928 then some repair40 else none))))) else (if a < 38390427 then (if a < 16352895 then (if a < 11255839 then (if a = 10877983 ∧ s = 20155392 then some repair29 else none) else (if a < 14237215 then (if a = 11255839 ∧ s = 725594112 then some repair11 else none) else (if a = 14237215 ∧ s = 40310784 then some repair38 else none))) else (if a < 17845279 then (if a = 16352895 ∧ s = 161243136 then some repair8 else none) else (if a < 24953499 then (if a = 17845279 ∧ s = 20155392 then some repair35 else none) else (if a = 24953499 ∧ s = 26873856 then some repair1 else none)))) else (if a < 157440639 then (if a < 76819071 then (if a = 38390427 ∧ s = 53747712 then some repair0 else none) else (if a < 117129855 then (if a = 76819071 ∧ s = 161243136 then some repair6 else none) else (if a = 117129855 ∧ s = 161243136 then some repair5 else none))) else (if a < 157569055 then (if a = 157440639 ∧ s = 161243136 then some repair7 else none) else (if a < 997608895 then (if a = 157569055 ∧ s = 241864704 then some repair12 else none) else (if a = 997608895 ∧ s = 2902376448 then some repair44 else none))))))

abbrev prior (t : NCover) (a s : ℕ) :=
  TriplingCombinedGateClasses.amend TriplingClockThreeJointFourthTree.lookup
    (TriplingClockThreeJointFourthTree.priorPart t a s) a s

abbrev Checked (t : NCover) (a s : ℕ) :=
  TriplingCombinedGateClasses.checkAmend TriplingClockThreeJointFourthTree.banned extra lookup
    38 38 (prior t a s) a s = true

theorem pair {l r : NCover} {a s : ℕ} (hl : Checked l a (2*s))
    (hr : Checked r (a+s) (2*s)) : Checked (.two l r) a s :=
  Bool.and_eq_true_iff.mpr ⟨hl, hr⟩
theorem triple {l m r : NCover} {a s : ℕ} (hl : Checked l a (3*s))
    (hm : Checked m (a+s) (3*s)) (hr : Checked r (a+2*s) (3*s)) : Checked (.three l m r) a s :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hl,hm⟩,hr⟩
theorem h2 : Checked TriplingClockThreeTree.p2 2 2 := by decide +kernel
theorem h49 : Checked TriplingClockThreeTree.p49 39 48 := by decide +kernel
end CollatzConjecture.TriplingThreeAdditionalClasses
