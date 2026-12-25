import Collatz.Community.Ledger.RayEighthClass3889
/-! A price path at the unchanged buyer. This covers every physical negative
prefix of length at least four, with no choice of suffix digits. -/
namespace CollatzConjecture.RayGapWallet
open ThreeLowPairRank (Q)
open Row314CommonRank (Below)
open Row314BinaryJoin (matchLabels)
open Original54HeightOneBook (pair)
open RayEighthTicket (Ready interior)
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 4096

abbrev B (z : ℕ) := 247744033201614610+5540271966595842048*z
abbrev A (z : ℕ) := 712698072313896313138+15937986879685052596224*z
abbrev D (z : ℕ) := 136838029884267500554546+3060093480899530098475008*z

theorem chart {v : ℕ} (h : 32768 ∣ 27*(8938342108+31381059609*v)+2049) :
    ∃ z : ℕ, v=1465+32768*z ∧ 48158230212370+169075682574336*v=B z := by
  obtain ⟨q,hq⟩:=h
  have e : v+32768*(589414790413*v+167884422980)=1465+32768*(22795*q) := by
    calc
      _ = 1465+22795*(27*(8938342108+31381059609*v)+2049) := by ring
      _ = _ := by rw [hq];ring
  exact ⟨22795*q-(589414790413*v+167884422980),by omega,by unfold B;omega⟩

theorem smallA : Ready 712698072313896313138 15937986879685052596224 :=
  interior .b124416_106674Path 4 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)

theorem smallD : Ready 136838029884267500554546 3060093480899530098475008 :=
  interior .b41472_31204Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)

theorem path {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (left : Q P (A z)) (right : Q P (D z)) : Q P (B z) := by
  have x : P (B z) ↔ P (A z) :=
    matchLabels inv (i:=48) (j:=69) (by decide +kernel) z
  have y : P (9*A z-1) ↔ P (9*D z-1) := by
    rw [show 9*A z-1=6414282650825066818241+143441881917165473366016*z by unfold A;omega,
      show 9*D z-1=1231542268958407504990913+27540841328095770886275072*z by unfold D;omega]
    exact matchLabels inv (i:=69) (j:=75) (by decide +kernel) z
  have w : P (D z) ↔ P (9*B z-1) := by
    rw [show 9*B z-1=2229696298814531489+49862447699362578432*z by unfold B;omega]
    exact matchLabels inv (i:=75) (j:=48) (by decide +kernel) z
  exact x.trans (left.trans (y.trans (right.symm.trans w)))

#print axioms chart
#print axioms smallA
#print axioms smallD
#print axioms path

open RayEighthClass3889 (cost Mark)
open RayFortyClass1841 (stock)
open Row314TwoFamilyIndependentFootprints (Shield)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem buyer (extra : ℕ → Prop) (z : ℕ) :
    cost extra (B z)=Row314CostedPointed.K*(2^30*B z) := by
  classical
  have clear : ¬Mark extra (B z) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold B;omega)
  have sh : Shield (B z) := by
    rw [show B z=27023769890578+21134460321792*(11721+262144*z) by unfold B;ring]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 _)
  have sc : stock (B z)=2^30*B z := shield_stock (by unfold B;omega) sh
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

theorem all_extra {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (z : ℕ) (below : Below (cost extra) P (B z)) : Q P (B z) := by
  have le : cost extra (RayEighthLabelGraph.B z) ≤ cost extra (B z) := by
    rw [RayEighthClass3889.buyer,buyer]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold RayEighthLabelGraph.B B;omega))
  have pay {d : ℕ} (h : RayEighthGraphBook.Valid z d) : Q P d := by
    obtain ⟨pos,unit,lt⟩:=RayEighthClass3889.wallet extra h
    exact below d pos unit (lt.trans_le le)
  exact path inv z (pay (smallA z)) (pay (smallD z))

theorem support (z : ℕ) : ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (B z) → Q P (B z) :=
  fun _ inv => all_extra inv Extra z

private theorem phase_dvd {x t : ℕ} (eq : x+1=2048*t) (h : 16 ∣ t+1) : 32768 ∣ x+2049 := by
  obtain ⟨j,hj⟩:=h
  refine ⟨j,?_⟩
  calc
    _ = (x+1)+2048 := by ring
    _ = 2048*(t+1) := by rw [eq];ring
    _ = _ := by rw [hj];ring

theorem negative_index {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t)
    (h : 16 ∣ t+1) : ∃ z, 48158230212370+169075682574336*v=B z := by
  obtain ⟨z,_,hz⟩:=chart (v:=v) (phase_dvd eq h)
  exact ⟨z,hz⟩

private theorem transport (F : ℕ → Prop) (all : ∀ z, F (B z)) {n : ℕ}
    (hit : ∃ z, n=B z) : F n := by
  obtain ⟨z,rfl⟩:=hit
  exact all z

theorem negative {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t)
    (h : 16 ∣ t+1) (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    let b:=48158230212370+169075682574336*v
    Below Row314CrossedFloorBatchCriterion.weight P b → Q P b :=
  transport (fun b => Below Row314CrossedFloorBatchCriterion.weight P b → Q P b)
    (fun z => support z P inv) (negative_index eq h)

#print axioms negative_index
#print axioms buyer
#print axioms all_extra
#print axioms support
#print axioms negative
end CollatzConjecture.RayGapWallet
