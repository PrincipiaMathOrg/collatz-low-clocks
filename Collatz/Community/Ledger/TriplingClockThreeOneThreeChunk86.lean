import Collatz.Community.Ledger.TriplingClockThreeJointFourthTree
import Collatz.Community.Ledger.TriplingGateClassSublist

/-! Charge the profile (2;1,3): parents 46 mod 144. Replacement subtrees for the leaves of the
landed 36-class cover that buy a gate in that class; every other leaf is rechecked only against
the new class. All budgets are those of the original input progression. -/
namespace CollatzConjecture.TriplingClockThreeOneThreeChunk86
open TriplingClockThreeSixthsTree (refresh)
open TriplingChargedClassRank (gSafe)
open TriplingLowClockTree (NCover)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev extra : List (ℕ×ℕ) := [(144,46)]
abbrev banned := extra ++ TriplingClockThreeJointFourthTree.banned
abbrev Free := TriplingChargedClassRank.Free banned
abbrev rank := TriplingChargedClassRank.rank banned

def words : Array ℕ := #[
0x1eb628affb6bcadd6c8b93248f8e26,0x8aaf764660ced3cc628ff5b76065baf794a938e26,0x45432efb0b178fce24a3754c03465baf794a938e26,0x1a5ee6dadfa6d34ec404a4a712be9aa97085d982194a938e26,
0x25b2dedf0dcc00b79a04644c8e26,0xa0b7923ce41e297ea0414f93248f8e26,0x903f12e714e0274d414f93248f8e26,0x10768e03beb32448bd7c761f3f337abfdeb93248f8e26,
0xaad4c3e20d165d9c3593248f8e26,0x51e60ed86849299dd8cb94a938e26,0x25cfbff448a036d0e,0x889dcfa0e223ad1e003f352db94a938e26,
0x401b8a12043adb83a12796803a226,0x102b4d705a61932f5fe644c8e26,0x4011b2bbe69b78f267e8bd0892a26,0x181dc101eb745179c8c5394a938e26,
0x1f3e420931a7eae0f089ed3d205857d1d248f5394a938e26,0x2334dc772d28e56,0x54d275670fcbf43e008d9110ff066,0x8db3dfced866,
0x1875e5ad9866,0x692fe662d6767866,0xbed98827e38ae58b813ebc315fa266,0x6936942311edde66,
0x1ad697259bff88479e2cd3b9b43dce66,0x3c62d4149efef2a123e4dcdade972d666,0xecbacdb7c9b933666,0x87de5d2e65bda1ea90c2f119d838b10666,
0x214a44f04da65734666,0x48119270fea23dfbbf95731c7148122
]

def overrides : Array (ℕ × ℕ × ℕ) := #[
(27135,3981312,0x40047),(68607,995328,0x4005b),(125631,2985984,0x4000f),
(193023,15925248,0x4004b),(208575,995328,0x4000b),(312255,11943936,0x40023),
(317439,497664,0x55001dd001cc006f4006b0019d0018c005f),(332991,497664,0x40003),(400383,995328,0x40047),
(457407,497664,0x4001f),(498879,1492992,0x40003),(524799,3981312,0x40047),
(644031,1990656,0x40023),(690687,15925248,0x4004b),(732159,2985984,0x4005b),
(872127,2985984,0x4000b),(1022463,1990656,0x40047),(1141695,1990656,0x40023),
(1188351,3981312,0x4004b),(1520127,7962624,0x40053),(1618623,5971968,0x4001b),
(1639359,3981312,0x40023),(1686015,1990656,0x4004b),(1701567,1990656,0x40007),
(1727487,2985984,0x40047),(1805247,5971968,0x40023),(2017791,31850496,0x40047),
(2137023,3981312,0x40037),(2365119,5971968,0x40007),(2515455,3981312,0x40047),
(2681343,3981312,0x4004b),(2883519,3981312,0x40023),(3179007,3981312,0x4004b),
(3298239,5971968,0x40023),(3381183,3981312,0x40027),(3510783,15925248,0x40047),
(3630015,15925248,0x40023),(3966975,5971968,0x40047),(4127679,7962624,0x40023),
(4174335,7962624,0x40053),(4464639,23887872,0x4006f),(4604607,23887872,0x40017),
(4671999,15925248,0x4004b),(4791231,11943936,0x40037),(4874175,31850496,0x4002b),
(5371839,7962624,0x40023),(5501439,15925248,0x40047),(5537727,11943936,0x40023),
(5957631,5971968,0x40063),(5999103,15925248,0x40047),(6164991,15925248,0x4004b),
(6284223,47775744,0x40023),(7450623,11943936,0x40067),(7492095,63700992,0x40057),
(7611327,15925248,0x4003f),(8155647,31850496,0x4004f),(8653311,15925248,0x4004b),
(9980415,15925248,0x40047),(10016703,11943936,0x40027),(10146303,15925248,0x4004b),
(10576575,11943936,0x40017),(11431935,11943936,0x40047),(11473407,15925248,0x40047),
(11592639,15925248,0x40023),(12634623,31850496,0x4004b),(12836799,15925248,0x40023),
(13464063,31850496,0x40047),(13961727,15925248,0x40047),(14127615,15925248,0x4004b),
(15454719,15925248,0x40047),(15573951,15925248,0x40023),(15988671,23887872,0x40023),
(16548543,23887872,0x40013),(17943039,31850496,0x40047),(18108927,63700992,0x4004b),
(18228159,47775744,0x4003b),(20389887,23887872,0x40047),(20799423,63700992,0x40023),
(22707135,23887872,0x40033),(23453631,47775744,0x40023),(24080895,31850496,0x4004b),
(28559871,31850496,0x4004b),(29389311,31850496,0x4004f),(30172095,47775744,0x40023),
(34034175,63700992,0x4004b),(39342591,63700992,0x40047),(42116031,47775744,0x40043),
(47341503,95551488,0x4002b),(49959423,63700992,0x40057),(52649919,63700992,0x4002f),
(55267839,63700992,0x40047),(95117247,191102976,0x4002f),(190668735,191102976,0x40023)
]

private def locate (a s : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,_,_ => none
  | f+1,lo,hi => if lo<hi then
      let mid := (lo+hi)/2
      let entry := overrides[mid]!
      if a<entry.1 ∨ (a=entry.1 ∧ s<entry.2.1) then locate a s f lo mid
      else if entry.1<a ∨ (a=entry.1 ∧ entry.2.1<s) then locate a s f (mid+1) hi
      else some entry.2.2
    else none

def lookup (a s : ℕ) : Option NCover :=
  (locate a s 9 0 overrides.size).map
    (TriplingChargedClassRank.tree (fun i => TriplingLowClockTree.unpack 400 words[i]!) 65536)

abbrev priorPart (t : NCover) (a s : ℕ) :=
  TriplingCombinedGateClasses.amend TriplingClockThreeJointFourthTree.lookup
    (TriplingClockThreeJointFourthTree.priorPart t a s) a s

abbrev Checked (t : NCover) (a s : ℕ) :=
  TriplingCombinedGateClasses.checkAmend TriplingClockThreeJointFourthTree.banned extra lookup 38 38
    (priorPart t a s) a s=true

theorem pair {l r : NCover} {a s : ℕ} (hl : Checked l a (2*s))
    (hr : Checked r (a+s) (2*s)) : Checked (.two l r) a s := by
  change (_ && _) = true
  simp only [Bool.and_eq_true]
  exact ⟨hl,hr⟩
theorem triple {l m r : NCover} {a s : ℕ} (hl : Checked l a (3*s))
    (hm : Checked m (a+s) (3*s)) (hr : Checked r (a+2*s) (3*s)) : Checked (.three l m r) a s :=
  by
    change ((_ && _) && _) = true
    simp only [Bool.and_eq_true]
    exact ⟨⟨hl,hm⟩,hr⟩

theorem h86 : Checked TriplingClockThreeTree.p86 1215 5184 := by decide +kernel

theorem override_count : overrides.size=93 := by decide +kernel

#print axioms h86
end CollatzConjecture.TriplingClockThreeOneThreeChunk86
