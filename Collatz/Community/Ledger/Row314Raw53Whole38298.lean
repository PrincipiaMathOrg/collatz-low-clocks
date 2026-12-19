import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53Whole38298
open Row314DirectAffineCoupons (stock val)
open Row314Shared54Coupons (priced)
open Row314RegisteredCarryCharts (buyer)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem wallet38298 (k : ℕ) : stock (7399608742090911728859855703858 + 11408855402054064613470328848384 * k) = (7399608742090911728859855703858 + 11408855402054064613470328848384 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_37042,.b41472_37042Path,Row314JointInterior.b41472_37042[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (7399608742090911728859855703858 + 11408855402054064613470328848384 * k) % 301989888 = 571723570 % 301989888
  omega


theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (38298+59049*k))) :
    ThreeLowPairRank.Q P (buyer (38298+59049*k)) :=
  Row314SignedFloorBuyer.original 38298 59049 (7399608742090911728859855703858,11408855402054064613470328848384) 100 true .zero
    wallet38298 (by decide +kernel) k True.intro inv prior

def first : ℕ → ℕ
  | 13 => 48673
  | 14 => 9574
  | 15 => 19549
  | 16 => 24537
  | 17 => 27030
  | 18 => 57802
  | 19 => 43663
  | 20 => 36593
  | 21 => 33059
  | 22 => 31291
  | 23 => 30408
  | 24 => 29966
  | 25 => 29745
  | 26 => 29634
  | 27 => 29579
  | 28 => 29552
  | 29 => 29538
  | 30 => 6
  | 31 => 14765
  | 32 => 22145
  | 33 => 25834
  | 34 => 57204
  | 35 => 43364
  | 36 => 36444
  | 37 => 3459
  | 38 => 46016
  | 39 => 8246
  | 40 => 18885
  | 41 => 24204
  | 42 => 56389
  | 43 => 13432
  | 44 => 21478
  | 45 => 25501
  | 46 => 27512
  | 47 => 58043
  | 48 => 14259
  | 49 => 21891
  | 50 => 55232
  | 51 => 42378
  | 52 => 6427
  | 53 => 17975
  | 54 => 53274
  | 55 => 11875
  | 56 => 50224
  | 57 => 10349
  | 58 => 19937
  | 59 => 54255
  | 60 => 41889
  | 61 => 6182
  | 62 => 17853
  | 63 => 53213
  | 64 => 11844
  | 65 => 50209
  | _ => 0

private def inClass (g : Guard) : Bool :=
  decide (first g.nativeRow.1 < 59049 ∧ raw g.nativeRow (first g.nativeRow.1) % 59049 = 38298)

private theorem table : guards.all inClass = true := by decide +kernel

theorem first_spec (g : Guard) (hg : g ∈ guards) :
    first g.nativeRow.1 < 59049 ∧ raw g.nativeRow (first g.nativeRow.1) % 59049 = 38298 :=
  of_decide_eq_true (List.all_eq_true.mp table g hg)

theorem signed_original (g : Guard) (hg : g ∈ guards) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (signedBuyer g (first g.nativeRow.1 + 59049*j))) :
    ThreeLowPairRank.Q P (signedBuyer g (first g.nativeRow.1 + 59049*j)) := by
  rw [same_buyer g hg] at prior ⊢
  let x := raw g.nativeRow (first g.nativeRow.1)
  have eqn : x = 38298 + 59049*(x/59049) := by
    have hz : x%59049=38298 := (first_spec g hg).2
    omega
  have addr : raw g.nativeRow (first g.nativeRow.1 + 59049*j) =
      38298 + 59049*(x/59049 + g.nativeRow.2.2*j) := by
    calc
      _ = x + 59049*(g.nativeRow.2.2*j) := by unfold x raw val; ring
      _ = _ := by rw [Nat.mul_add]; omega
  rw [addr] at prior ⊢
  exact original _ inv prior

#print axioms wallet38298
#print axioms original
#print axioms first_spec
#print axioms signed_original
end CollatzConjecture.Row314Raw53Whole38298
