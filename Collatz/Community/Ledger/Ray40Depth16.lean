import Collatz.Community.Ledger.Ray40OddAbsoluteBudget
import Collatz.Community.Ledger.DirectInteriorWalletPrice
import Collatz.Community.Ledger.Ray40SourceAudit

/- n-9e730697c7. Two translated comparisons at the original wallet.
The affine centers use @anton's method (n-7231113cbf). The last step is
the existing Source wall of Ray40SourceAudit, as in n-1e79faedf1. -/
namespace CollatzConjecture.Ray40Depth16
open Function
open Ray40IntervalGeometry (buyer terminal deep_endpoints)
open Ray40IntervalCorePrice (old buyer_fee)
open Row314CostedPointed (K)
open Row314CertifiedBudgetRank (Supports)
open Row314ResidualBuyerRank (Live)
open Row314JointInterior
open Row314JointCheap (book729_170)
open Row314FootRank (b243_23)
open FifthBatchPhysical (stock)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private labels_of_meet buyer_chart_eq buyer_size_lt from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private caller_equation from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option maxRecDepth 40000
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 30000

private theorem cost {d : ℕ} (five : d%2304=2098)
    (nr : ¬Row314OwnThreeFourFive.Raised d) (donor : Row314LocalizedFootprints.LowDonors d) : old d≤K*d := by
  classical
  have st := DirectInteriorWalletPrice.floor_stock five nr (.inl donor)
  by_cases mark : DirectInteriorWalletPrice.Mark Extra d
  · rw [show old d=d from Row314CostlyTerminalLift.at_discount mark]
    exact Nat.le_mul_of_pos_left d (Nat.succ_pos _)
  · rw [show old d=K*stock d from Row314CostlyTerminalLift.at_retained mark,st]

theorem exclude {v : ℕ} (paid : Supports old (buyer v) (old (buyer v))) : ¬Live (buyer v) := by
  rw [←caller_equation] at paid ⊢
  exact Ray40SourceAudit.wall _ paid

theorem original_fee (v : ℕ) : old (buyer v)=K*(2^30*buyer v) := by
  rw [buyer_chart_eq,buyer_fee]

-- Break long numerical orbits into short separately checked blocks.
-- The kernel only evaluates individual short segments.
private def Block (n x y g : ℕ) : Prop :=
  shortcutStep^[n] x = y ∧ shortcutSlope n x = 3^g

private theorem joinSlope (m n x : ℕ) :
    shortcutSlope (m+n) x = shortcutSlope m x * shortcutSlope n (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => simp [shortcutSlope]
  | succ m ih =>
    rw [Nat.succ_add,shortcutSlope,shortcutSlope,iterate_succ_apply,ih,Nat.mul_assoc]

private theorem joinBlock {m n x y z g h : ℕ}
    (p : Block m x y g) (q : Block n y z h) : Block (m+n) x z (g+h) := by
  constructor
  · rw [Nat.add_comm m n,iterate_add_apply,p.1,q.1]
  · rw [joinSlope,p.1,p.2,q.2,pow_add]

private theorem affine {n x y g : ℕ} (p : Block n x y g) (u : ℕ) :
    shortcutStep^[n] (x+2^n*u) = y + 3^g*u := by
  rw [shortcutIterate_add_pow,p.1,p.2]

abbrev W (u : ℕ) := 18991289421+31381059609*u
abbrev Mid (u : ℕ) := 2452538211408119123+3^39*u
abbrev D (u : ℕ) := 29630673622970278811587378+2^79*(3^4*u)
abbrev E (u : ℕ) := 79015129661254076807811634+2^82*(3^3*u)

theorem chart {v w : ℕ} (addr : terminal v=1+4^8*w) : ∃ u, w=W u := by
  refine ⟨w/31381059609,?_⟩
  unfold terminal at addr
  have eq : w+31381059609*(7127*w) = 18991289421+31381059609*(972039248+3412671079*v) := by
    have aux := congrArg (fun x : ℕ => 3412671079*x) addr
    change 3412671079*(8938342108+31381059609*v)=3412671079*(1+4^8*w) at aux
    omega
  have red := congrArg (fun x : ℕ => x%31381059609) eq
  simp only [Nat.add_mul_mod_self_left] at red
  clear addr eq
  unfold W
  omega

private theorem lowD : Block 79 29630673622970278811587378 124601849891182 26 := by
  have s0 : Block 23 29630673622970278811587378 208575921864840029900722 10 := ⟨by decide +kernel, by decide +kernel⟩
  have s1 : Block 23 208575921864840029900722 54377977981377261328 7 := ⟨by decide +kernel, by decide +kernel⟩
  have s2 : Block 23 54377977981377261328 525071169911809 4 := ⟨by decide +kernel, by decide +kernel⟩
  have s3 : Block 10 525071169911809 124601849891182 5 := ⟨by decide +kernel, by decide +kernel⟩
  have total := (joinBlock s0 (joinBlock s1 (joinBlock s2 s3)))
  exact total

private theorem upD : Block 79 266676062606732509304286401 2452538211408119123 33 := by
  have s0 : Block 23 266676062606732509304286401 5631549890350680807319457 11 := ⟨by decide +kernel, by decide +kernel⟩
  have s1 : Block 23 5631549890350680807319457 39641545948424023508003 10 := ⟨by decide +kernel, by decide +kernel⟩
  have s2 : Block 23 39641545948424023508003 31004927512122394829 8 := ⟨by decide +kernel, by decide +kernel⟩
  have s3 : Block 10 31004927512122394829 2452538211408119123 4 := ⟨by decide +kernel, by decide +kernel⟩
  have total := (joinBlock s0 (joinBlock s1 (joinBlock s2 s3)))
  exact total

theorem receiptD (u : ℕ) : (D u)%9=1 ∧ old (D u)≤K*D u := by
  refine ⟨by unfold D; omega, cost ?_ ?_ ?_⟩
  · unfold D; omega
  · unfold Row314OwnThreeFourFive.Raised D; omega
  · let t := 1046593052297884580+1729382256910270464*u
    apply Or.inl
    refine ⟨⟨517906,419904⟩,book729_170,.of729_170,book729_170[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,?_,?_⟩
    · refine ⟨b243_23,.of243_23,b243_23[0]'(by decide +kernel),
        List.getElem_mem (by decide +kernel),?_⟩
      change (517906+419904*t)%2359296=2584594%2359296
      dsimp only [t]
      omega
    · change D u=34919218+28311552*t
      dsimp only [t,D]
      ring

theorem contactsD (u : ℕ) :
    shortcutStep^[79] (D u)=1+3^8*W u ∧
    shortcutStep^[79] (9*D u-1)=Mid u := by
  constructor
  · unfold D
    rw [affine lowD]
    unfold W
    ring
  · rw [show 9*D u-1=266676062606732509304286401+2^79*(3^6*u) by unfold D; omega,
      affine upD]
    unfold Mid
    ring

private theorem lowE : Block 82 79015129661254076807811634 373805549673545 28 := by
  have s0 : Block 23 79015129661254076807811634 185400819435413359857578 9 := ⟨by decide +kernel, by decide +kernel⟩
  have s1 : Block 23 185400819435413359857578 48335980427890898944 7 := ⟨by decide +kernel, by decide +kernel⟩
  have s2 : Block 23 48335980427890898944 12601708077883412 7 := ⟨by decide +kernel, by decide +kernel⟩
  have s3 : Block 13 12601708077883412 373805549673545 5 := ⟨by decide +kernel, by decide +kernel⟩
  have total := (joinBlock s0 (joinBlock s1 (joinBlock s2 s3)))
  exact total

private theorem upE : Block 82 711136166951286691270304705 2452538211408119123 34 := by
  have s0 : Block 23 711136166951286691270304705 5005822124756160716154602 10 := ⟨by decide +kernel, by decide +kernel⟩
  have s1 : Block 23 5005822124756160716154602 35236929731932465330150 10 := ⟨by decide +kernel, by decide +kernel⟩
  have s2 : Block 23 35236929731932465330150 27559935566331017618 8 := ⟨by decide +kernel, by decide +kernel⟩
  have s3 : Block 13 27559935566331017618 2452538211408119123 6 := ⟨by decide +kernel, by decide +kernel⟩
  have total := (joinBlock s0 (joinBlock s1 (joinBlock s2 s3)))
  exact total

theorem receiptE (u : ℕ) : (E u)%9=1 ∧ old (E u)≤K*E u := by
  refine ⟨by unfold E; omega, cost ?_ ?_ ?_⟩
  · unfold E; omega
  · unfold Row314OwnThreeFourFive.Raised E; omega
  · apply Or.inr
    apply Or.inl
    refine ⟨b41472_12772,.b41472_12772Path,b41472_12772[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change E u%1207959552=1579979314%1207959552
    unfold E
    omega

theorem contactsE (u : ℕ) :
    shortcutStep^[82] (E u)=2+3^9*W u ∧
    shortcutStep^[82] (9*E u-1)=Mid u := by
  constructor
  · unfold E
    rw [affine lowE]
    unfold W
    ring
  · rw [show 9*E u-1=711136166951286691270304705+2^82*(3^5*u) by unfold E; omega,
      affine upE]
    unfold Mid
    ring

theorem margins {v u : ℕ} (addr : terminal v=1+4^8*W u) :
    D u<2^30*buyer v ∧ E u<2^30*buyer v := by
  have size := buyer_size_lt addr
  unfold W at size
  unfold D E
  omega

theorem support {v w : ℕ} (addr : terminal v=1+4^8*w) :
    Supports old (buyer v) (old (buyer v)) := by
  obtain ⟨u,rfl⟩ := chart addr
  obtain ⟨smallD,smallE⟩ := margins addr
  obtain ⟨l,r⟩ := deep_endpoints (by decide : 0<8) addr
  intro P inv below
  have pathD : P (buyer v) ↔ P (Mid u) := by
    obtain ⟨unit,fee⟩ := receiptD u
    have paid : old (D u)<old (buyer v) := by
      rw [original_fee]
      exact fee.trans_lt (Nat.mul_lt_mul_of_pos_left smallD (Nat.succ_pos _))
    have link := below _ (by unfold D; omega) unit paid
    obtain ⟨lo,hi⟩ := contactsD u
    have a : P (buyer v) ↔ P (D u) := labels_of_meet inv (l.trans lo.symm)
    have b : P (9*D u-1) ↔ P (Mid u) := labels_of_meet inv (j:=0) hi
    exact a.trans (link.trans b)
  have pathE : P (9*buyer v-1) ↔ P (Mid u) := by
    obtain ⟨unit,fee⟩ := receiptE u
    have paid : old (E u)<old (buyer v) := by
      rw [original_fee]
      exact fee.trans_lt (Nat.mul_lt_mul_of_pos_left smallE (Nat.succ_pos _))
    have link := below _ (by unfold E; omega) unit paid
    obtain ⟨lo,hi⟩ := contactsE u
    have a : P (9*buyer v-1) ↔ P (E u) := labels_of_meet inv (r.trans lo.symm)
    have b : P (9*E u-1) ↔ P (Mid u) := labels_of_meet inv (j:=0) hi
    exact a.trans (link.trans b)
  exact pathD.trans pathE.symm

theorem depth_excluded {k v w : ℕ} (hk : 8≤k) (addr : terminal v=1+4^k*w) :
    ¬Live (buyer v) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add (4:ℕ) 8 j,Nat.mul_assoc] at addr
  exact exclude (support addr)

#print axioms chart
#print axioms receiptD
#print axioms contactsD
#print axioms receiptE
#print axioms contactsE
#print axioms margins
#print axioms support
#print axioms depth_excluded
end CollatzConjecture.Ray40Depth16
