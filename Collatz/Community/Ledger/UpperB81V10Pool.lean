import Collatz.Community.Ledger.UpperB81V10PoolA
import Collatz.Community.Ledger.UpperB81V10PoolB
import Collatz.Community.Ledger.UpperB81V10PoolC
import Collatz.Community.Ledger.UpperB81V10PoolD
import Collatz.Community.Ledger.UpperB81V10PoolE

/-! Pool, eligibility, and `Supported` / transfer for the v = 10 mod 16 buyer, conditional on one
Bool forest test (part lean-291b42dbb243). -/

namespace CollatzConjecture.UpperB81V10
open NativeProfileFlow (Ready ordinary)
open NativeUpperPathAPI (Tree upper value Wallet)
open Row314BinaryJoin (Result)
set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

/-- The helper pool (4675 helpers, grouped by receipt). -/
def fs : List NF := g0.map FRow.f ++ (g1.map FRow.f ++ (g2.map FRow.f ++ (g3.map FRow.f ++ (g4.map FRow.f ++ (g5.map IRow.f ++ (g6.map IRow.f ++ (g7.map IRow.f ++ (g8.map IRow.f ++ (g9.map IRow.f ++ (g10.map IRow.f ++ (g11.map IRow.f ++ (g12.map IRow.f ++ (g13.map IRow.f ++ (g14.map IRow.f ++ (g15.map IRow.f ++ (g16.map IRow.f ++ (g17.map IRow.f ++ (g18.map IRow.f ++ (g19.map IRow.f ++ (g20.map IRow.f ++ (g21.map IRow.f ++ (g22.map IRow.f ++ (g23.map IRow.f ++ (g24.map IRow.f ++ (g25.map IRow.f ++ (g26.map IRow.f ++ (g27.map IRow.f ++ (g28.map IRow.f ++ (g29.map IRow.f ++ (g30.map IRow.f ++ (g31.map IRow.f ++ (g32.map IRow.f ++ (g33.map IRow.f ++ (g34.map IRow.f ++ (g35.map IRow.f ++ (g36.map IRow.f ++ (g37.map IRow.f ++ (g38.map IRow.f ++ (g39.map IRow.f ++ (g40.map IRow.f ++ (g41.map IRow.f ++ (g42.map IRow.f ++ (g43.map IRow.f ++ (g44.map IRow.f ++ (g45.map IRow.f ++ (g46.map IRow.f ++ (g47.map IRow.f ++ (g48.map IRow.f ++ (g49.map PRow.f ++ (g50.map PRow.f ++ (g51.map PRow.f ++ (g52.map PRow.f ++ (g53.map PRow.f ++ (g54.map PRow.f ++ (g55.map PRow.f ++ (g56.map PRow.f ++ (g57.map PRow.f ++ (g58.map PRow.f ++ (g59.map PRow.f ++ (g60.map PRow.f ++ (g61.map PRow.f ++ (g62.map PRow.f ++ (g63.map PRow.f ++ (g64.map PRow.f ++ (g65.map PRow.f ++ (g66.map PRow.f ++ (g67.map PRow.f ++ (g68.map PRow.f ++ (g69.map PRow.f ++ (g70.map PRow.f ++ (g71.map PRow.f ++ (g72.map PRow.f ++ (g73.map PRow.f ++ (g74.map PRow.f ++ (g75.map PRow.f ++ (g76.map PRow.f ++ (g77.map PRow.f ++ (g78.map PRow.f ++ (g79.map PRow.f ++ (g80.map PRow.f ++ (g81.map PRow.f ++ (g82.map PRow.f ++ (g83.map PRow.f ++ (g84.map PRow.f ++ (g85.map PRow.f ++ (g86.map PRow.f ++ (g87.map PRow.f ++ (g88.map PRow.f ++ (g89.map PRow.f ++ (g90.map PRow.f ++ (g91.map PRow.f ++ (g92.map PRow.f ++ (g93.map PRow.f ++ (g94.map PRow.f ++ (g95.map PRow.f ++ (g96.map PRow.f ++ (g97.map PRow.f ++ (g98.map PRow.f ++ (g99.map PRow.f ++ (g100.map PRow.f ++ (g101.map PRow.f ++ (g102.map PRow.f ++ (g103.map PRow.f ++ (g104.map PRow.f ++ (g105.map PRow.f ++ (g106.map PRow.f ++ (g107.map PRow.f ++ (g108.map PRow.f ++ (g109.map PRow.f ++ (g110.map PRow.f ++ (g111.map PRow.f ++ (g112.map PRow.f ++ (g113.map PRow.f ++ (g114.map PRow.f ++ (g115.map PRow.f ++ (g116.map PRow.f ++ (g117.map PRow.f ++ [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem eligible_all : ∀ f ∈ fs, RB f := by
  unfold fs
  exact all_append (p := RB) g0_ready (all_append (p := RB) g1_ready (all_append (p := RB) g2_ready (all_append (p := RB) g3_ready (all_append (p := RB) g4_ready (all_append (p := RB) g5_ready (all_append (p := RB) g6_ready (all_append (p := RB) g7_ready (all_append (p := RB) g8_ready (all_append (p := RB) g9_ready (all_append (p := RB) g10_ready (all_append (p := RB) g11_ready (all_append (p := RB) g12_ready (all_append (p := RB) g13_ready (all_append (p := RB) g14_ready (all_append (p := RB) g15_ready (all_append (p := RB) g16_ready (all_append (p := RB) g17_ready (all_append (p := RB) g18_ready (all_append (p := RB) g19_ready (all_append (p := RB) g20_ready (all_append (p := RB) g21_ready (all_append (p := RB) g22_ready (all_append (p := RB) g23_ready (all_append (p := RB) g24_ready (all_append (p := RB) g25_ready (all_append (p := RB) g26_ready (all_append (p := RB) g27_ready (all_append (p := RB) g28_ready (all_append (p := RB) g29_ready (all_append (p := RB) g30_ready (all_append (p := RB) g31_ready (all_append (p := RB) g32_ready (all_append (p := RB) g33_ready (all_append (p := RB) g34_ready (all_append (p := RB) g35_ready (all_append (p := RB) g36_ready (all_append (p := RB) g37_ready (all_append (p := RB) g38_ready (all_append (p := RB) g39_ready (all_append (p := RB) g40_ready (all_append (p := RB) g41_ready (all_append (p := RB) g42_ready (all_append (p := RB) g43_ready (all_append (p := RB) g44_ready (all_append (p := RB) g45_ready (all_append (p := RB) g46_ready (all_append (p := RB) g47_ready (all_append (p := RB) g48_ready (all_append (p := RB) g49_ready (all_append (p := RB) g50_ready (all_append (p := RB) g51_ready (all_append (p := RB) g52_ready (all_append (p := RB) g53_ready (all_append (p := RB) g54_ready (all_append (p := RB) g55_ready (all_append (p := RB) g56_ready (all_append (p := RB) g57_ready (all_append (p := RB) g58_ready (all_append (p := RB) g59_ready (all_append (p := RB) g60_ready (all_append (p := RB) g61_ready (all_append (p := RB) g62_ready (all_append (p := RB) g63_ready (all_append (p := RB) g64_ready (all_append (p := RB) g65_ready (all_append (p := RB) g66_ready (all_append (p := RB) g67_ready (all_append (p := RB) g68_ready (all_append (p := RB) g69_ready (all_append (p := RB) g70_ready (all_append (p := RB) g71_ready (all_append (p := RB) g72_ready (all_append (p := RB) g73_ready (all_append (p := RB) g74_ready (all_append (p := RB) g75_ready (all_append (p := RB) g76_ready (all_append (p := RB) g77_ready (all_append (p := RB) g78_ready (all_append (p := RB) g79_ready (all_append (p := RB) g80_ready (all_append (p := RB) g81_ready (all_append (p := RB) g82_ready (all_append (p := RB) g83_ready (all_append (p := RB) g84_ready (all_append (p := RB) g85_ready (all_append (p := RB) g86_ready (all_append (p := RB) g87_ready (all_append (p := RB) g88_ready (all_append (p := RB) g89_ready (all_append (p := RB) g90_ready (all_append (p := RB) g91_ready (all_append (p := RB) g92_ready (all_append (p := RB) g93_ready (all_append (p := RB) g94_ready (all_append (p := RB) g95_ready (all_append (p := RB) g96_ready (all_append (p := RB) g97_ready (all_append (p := RB) g98_ready (all_append (p := RB) g99_ready (all_append (p := RB) g100_ready (all_append (p := RB) g101_ready (all_append (p := RB) g102_ready (all_append (p := RB) g103_ready (all_append (p := RB) g104_ready (all_append (p := RB) g105_ready (all_append (p := RB) g106_ready (all_append (p := RB) g107_ready (all_append (p := RB) g108_ready (all_append (p := RB) g109_ready (all_append (p := RB) g110_ready (all_append (p := RB) g111_ready (all_append (p := RB) g112_ready (all_append (p := RB) g113_ready (all_append (p := RB) g114_ready (all_append (p := RB) g115_ready (all_append (p := RB) g116_ready (all_append (p := RB) g117_ready (all_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The remaining finite test: a dyadic forest over this pool that `NativeUpperPathAPI.verify` accepts. -/
abbrev ForestTest (t : Tree) : Prop := NativeUpperPathAPI.verify fs.toArray b (upper b) 0 0 t = true

theorem graph_of {t : Tree} (ht : ForestTest t) {P H : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fund : ∀ x, H x → Wallet fs.toArray P x) :
    Result H (fun z => P (value b z)) (fun z => P (value (upper b) z)) 0 1 := by
  have h := NativeUpperPathAPI.sound inv fund ht
  first | exact h | simpa only [pow_zero] using h

/-- `Supported` on the whole v = 10 mod 16 progression, given any forest passing the test. -/
theorem supported_of_forest {t : Tree} (ht : ForestTest t) (z : ℕ) :
    NativeProfileFlow.Supported (52011430118989138 + 77998046721343488 * z) := by
  have e : 52011430118989138 + 77998046721343488 * z = value b z := by
    first | (unfold value b; ring) | (unfold value b; omega) | (simp only [value, b]; ring)
  rw [e]
  exact NativeProfileFlow.assemble (fs := fs) (b := b)
    (by first | decide | (unfold b; decide) | (simp only [b]; norm_num))
    (fun hf => eligible_all _ hf) (fun inv fund => graph_of ht inv fund) z

open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion in
/-- The original-buyer transfer, given any forest passing the test. -/
theorem transfer_of_forest {t : Tree} (ht : ForestTest t) {h z : ℕ} (cb : Callback h)
    (deep : 65536 ∣ NativeUpperProfileSieve.E (Row314CommonRank.parent h))
    (hp : Row314CommonRank.parent h = 52011430118989138 + 77998046721343488 * z) :
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (Row314CommonRank.parent h) →
      ThreeLowPairRank.Q P (Row314CommonRank.parent h) :=
  NativeUpperProfileSpend.support cb deep (by rw [hp]; exact supported_of_forest ht z)

end CollatzConjecture.UpperB81V10

#print axioms CollatzConjecture.UpperB81V10.eligible_all
#print axioms CollatzConjecture.UpperB81V10.supported_of_forest
#print axioms CollatzConjecture.UpperB81V10.transfer_of_forest
