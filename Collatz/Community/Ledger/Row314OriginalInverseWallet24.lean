import Collatz.Community.Ledger.Row314Shared54Floor001
import Collatz.Community.Ledger.Row314OriginalUniversalFloor
import Collatz.Ledger.SignedSeventeenCommonContrast

/-! The first grant from the 156 original inverse-wallet returns. -/
namespace CollatzConjecture.Row314OriginalInverseWallet24
open Function
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314CostedPointed (K)
open Row314DirectAffineCoupons (Form val upper stock)
open private val_upper from Collatz.Community.Ledger.Row314DirectAffineCoupons
open private signedContrast_oddRun from Collatz.Ledger.SignedSeventeenCommonContrast
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 4096

abbrev buyerFirst : ℕ := 260592247699143178786690166475685675746358108263892349617993759300003371766109171313641547277844011025883619780852126531528210286305781276454897226173311407710853238961929671067369615581796913036226825582977077640759824490611141516065467389353809089637254640423384732559542778764428739007731052
abbrev donorFirst : ℕ := 829064532301604184779756907154979837843226346460876589826071943026849811308472213407292524267780663721047526693991350095999810800064368168405245600113070387020536369730434051459975807979736882
abbrev donorStride : ℕ := 2566372847412484810485659028206413870252441035327314960950795791318342281554881029909575956366021412375486299135146854112262396405773683874017121992343745480891747004327649034421616733138714624
abbrev walletFirst : ℕ := 2745338719095137996076732566472490091599445695548840992404593173089457257947895968646779736769797615611048296736317707750531735685349729883688177003175253295304167170426693397958993275
abbrev walletStride : ℕ := 8498207885068273579033411304839498037273489883632510771191106211206456957773635883826600036243668570702229271779944016245545269402443315830552319660265397631101300333366291504507650048
abbrev buyer (t : ℕ) : ℕ := buyerFirst + 3^616*t
abbrev donor (t : ℕ) : ℕ := donorFirst + donorStride*t
private abbrev B : Form := (buyerFirst, 3^616)
private abbrev D : Form := (donorFirst, donorStride)

theorem registration (t : ℕ) :
    donor t = 269733682 + 301989888*(walletFirst+walletStride*t) := by
  have a : 269733682+301989888*walletFirst=donorFirst := by decide +kernel
  have e : 301989888*walletStride=donorStride := by decide +kernel
  simp only [donor,Nat.mul_add,← Nat.mul_assoc,← Nat.add_assoc,a,e]

theorem stock_at (t : ℕ) : stock (donor t) = donor t := by
  rw [registration]
  exact Row314Shared54Coupons.wallet24 _

private def center (p : ℕ) (q : Form) : Form := (p*q.1-1,p*q.2)
private theorem centered (p : ℕ) (q : Form) (pp : 0 < p) (qp : 0 < q.1) (n : ℕ) :
    val (center p q) n = p*val q n-1 := by
  have pos := Nat.mul_pos pp qp
  change p*q.1-1+p*q.2*n = p*(q.1+q.2*n)-1
  rw [Nat.mul_add,Nat.mul_assoc p q.2 n]
  omega

private theorem rail (s q y : Form) (qp : 0 < q.1)
    (first : Row314AffineWordReplay.run 25 s.1 s.2 = some (center (2^600) q))
    (last : Row314AffineWordReplay.run 11 (center (3^600) q).1 (center (3^600) q).2 = some y)
    (t : ℕ) : shortcutStep^[636] (val s t) = val y t := by
  have l : shortcutStep^[25] (val s t) = val (center (2^600) q) t :=
    Row314AffineWordReplay.sound 25 _ _ _ _ first t
  have r : shortcutStep^[11] (val (center (3^600) q) t) = val y t :=
    Row314AffineWordReplay.sound 11 _ _ _ _ last t
  have qp' : 0 < val q t := Nat.add_pos_left qp _
  have mid : shortcutStep^[600] (val (center (2^600) q) t) = val (center (3^600) q) t := by
    rw [centered (2^600) q (Nat.two_pow_pos _) qp t,centered (3^600) q (by positivity) qp t]
    exact signedContrast_oddRun 600 _ qp'
  change shortcutStep^[11+(600+25)] (val s t) = val y t
  rw [iterate_add_apply shortcutStep 11 (600+25),iterate_add_apply shortcutStep 600 25,l,mid,r]

/-- Both genuine ordinary paths from wallet 24 end at the original buyer's two ports. -/
theorem paths (t : ℕ) :
    shortcutStep^[636] (donor t) = buyer t ∧
    shortcutStep^[636] (9*donor t-1) = 9*buyer t-1 := by
  have l := rail D (3164434443,9795520512) B (by decide)
    (by decide +kernel) (by decide +kernel) t
  have r := rail (upper D) (1054811481,3265173504) (upper B) (by decide)
    (by decide +kernel) (by decide +kernel) t
  rw [val_upper D (by decide +kernel),val_upper B (by decide +kernel)] at r
  exact ⟨l,r⟩

theorem wallet_price (t : ℕ) : K * stock (donor t) < buyer t ∧
    buyer t ≤ old (buyer t) ∧ old (donor t) < old (buyer t) := by
  classical
  have a : K*donorFirst < buyerFirst := by decide +kernel
  have e : K*donorStride ≤ 3^616 := by decide +kernel
  have price : K*stock (donor t) < buyer t := by
    rw [stock_at]
    change K*(donorFirst+donorStride*t) < buyerFirst+3^616*t
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right t e)
  have floorB := Row314OriginalUniversalFloor.original_floor (buyer t)
  have capD : old (donor t) ≤ K*stock (donor t) := by
    by_cases discounted : Discounted (donor t)
    · have eqn : old (donor t)=donor t := Row314CostlyTerminalLift.at_discount discounted
      rw [eqn,stock_at]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · exact (Row314CostlyTerminalLift.at_retained discounted :
        old (donor t) = K*stock (donor t)).le
  exact ⟨price,floorB,(capD.trans_lt price).trans_le floorB⟩

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

/-- All natural lifts of one ternary cylinder, at the discounted or undiscounted original buyer. -/
theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (below : Below old P (buyer t)) : Q P (buyer t) := by
  have valid (k : ℕ) : 0 < 269733682+301989888*k ∧ (269733682+301989888*k)%9=1 := by constructor <;> omega
  have ok : 0 < donor t ∧ donor t % 9 = 1 := by rw [registration]; exact valid _
  have paid := below (donor t) ok.1 ok.2 (wallet_price t).2.2
  obtain ⟨l,r⟩ := paths t
  have left := along inv 636 (donor t)
  have right := along inv 636 (9*donor t-1)
  rw [l] at left
  rw [r] at right
  exact left.symm.trans (paid.trans right)

#print axioms registration
#print axioms stock_at
#print axioms paths
#print axioms wallet_price
#print axioms original
end CollatzConjecture.Row314OriginalInverseWallet24
