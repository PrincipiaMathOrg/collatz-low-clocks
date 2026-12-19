import Collatz.Community.Ledger.Thin43Transport

/- The predecessor argument follows RayFortySourcePredecessors and
   Ray40SourceAudit. Here the external helper is 3*target x - 2 and
   the two pairs of arms meet at clocks 12 and 17, respectively. -/
namespace CollatzConjecture.Thin43Payments
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source Live Purchased rank)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous External)
open Row314CertifiedBudgetRank (Supports)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

def target (x : ℕ) := 4278610 + 4718592*x

private def mainForm : Form := ⟨4278610,4718592⟩
private def twinForm : Form := ⟨12835828,14155776⟩

theorem twin_contacts (x : ℕ) :
    Meets (target x) (value twinForm x) ∧
    Meets (9*target x-1) (9*value twinForm x-1) := by
  change Meets (value mainForm x) (value twinForm x) ∧
    Meets (9*value mainForm x-1) (9*value twinForm x-1)
  constructor
  · refine ⟨12,12,?_⟩
    rw [endpoint_value mainForm 12 x (by decide +kernel),
      endpoint_value twinForm 12 x (by decide +kernel)]
    rw [show endpoint mainForm 12 = endpoint twinForm 12 by decide +kernel]
  · refine ⟨17,17,?_⟩
    rw [← upper_value mainForm x (by decide +kernel),
      ← upper_value twinForm x (by decide +kernel)]
    rw [endpoint_value (upper mainForm) 17 x (by decide +kernel),
      endpoint_value (upper twinForm) 17 x (by decide +kernel)]
    rw [show endpoint (upper mainForm) 17 = endpoint (upper twinForm) 17 by decide +kernel]

theorem no_previous_support {h x : ℕ} (eq : parent h = target x) (src : Source h) :
    ¬ Supports old (parent h) (previous (parent h)) := by
  intro cert
  have cp : 0 < value twinForm x := by change 0 < 12835828+14155776*x; omega
  have cu : value twinForm x % 9 = 1 := by change (12835828+14155776*x)%9 = 1; omega
  have sourceOne : parent h % 576 = 82 := by
    rw [eq]
    unfold target
    omega
  have extB : ¬ External (parent h) := fun bad => bad sourceOne
  have extC : External (value twinForm x) := by
    unfold External
    rw [show value twinForm x = 12835828 + 14155776*x by rfl]
    omega
  obtain ⟨lo,hi⟩ := twin_contacts x
  rw [← eq] at lo hi
  have labels : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (Q P (parent h) ↔ Q P (value twinForm x)) := by
    intro P inv
    unfold Q
    constructor
    · intro q
      exact (meet_labels inv lo).symm.trans (q.trans (meet_labels inv hi))
    · intro q
      exact (meet_labels inv lo).trans (q.trans (meet_labels inv hi).symm)
  have move : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      Q P (value twinForm x) → Q P (parent h) := fun P inv => (labels P inv).mpr
  by_cases oldFee : old (value twinForm x) < old (parent h)
  · apply src.crossed
    apply Or.inl
    right; right; left
    exact ⟨value twinForm x,cp,cu,oldFee,lo,hi⟩
  by_cases previousFee : previous (value twinForm x) < previous (parent h)
  · exact src.prepaid ⟨value twinForm x,cp,cu,oldFee,previousFee,move⟩
  have certC : Supports old (value twinForm x) (previous (parent h)) :=
    fun P inv below => (labels P inv).mp (cert P inv below)
  have prevC : Supports previous (value twinForm x) (previous (parent h)) :=
    Row314OriginalWallet.supports_iff.mpr certC
  have edge : Row314ExternalBudget.rank (value twinForm x) <
      Row314ExternalBudget.rank (parent h) :=
    (Row314CertifiedBudgetRank.purchase_iff extB extC previousFee).mpr prevC
  exact src.external ⟨value twinForm x,cp,cu,extC,previousFee,edge,move⟩

theorem retains_original {h x : ℕ} (eq : parent h = target x) (src : Source h) :
    previous (parent h) = old (parent h) := by
  classical
  by_contra different
  have hit : parent h ≤ old (parent h) ∧ Row314PrepaidRank.Certificate old (parent h) := by
    by_contra absent
    apply different
    change Row314PrepaidRank.weight old (parent h) = old (parent h)
    simp [Row314PrepaidRank.weight,absent]
  apply no_previous_support eq src
  have paid : previous (parent h) = parent h := Row314PrepaidRank.at_prepaid hit.1 hit.2
  rw [paid]
  exact hit.2

theorem no_original_support {h x : ℕ} (eq : parent h = target x) (src : Source h) :
    ¬ Supports old (parent h) (old (parent h)) := by
  rw [← retains_original eq src]
  exact no_previous_support eq src

theorem no_rank_support {h x : ℕ} (eq : parent h = target x) (src : Source h) :
    ¬ Supports rank (parent h) (rank (parent h)) := by
  intro cert
  have live : Live (parent h) := ⟨h,rfl,src⟩
  have preceding : Supports previous (parent h) (previous (parent h)) :=
    (Row314BudgetRankFusion.budget_iff (W:=previous) (M:=fun c => ¬Live c)
      (b:=parent h) (x:=parent h) (not_not_intro live)).mp cert
  exact no_previous_support eq src (Row314OriginalWallet.supports_iff.mp preceding)

/-- Both usual outer exclusions follow on the entire thin-11 chart.
    This implication does not establish or assume blanket Source membership. -/
theorem automatic_exclusions {h x : ℕ} (eq : parent h = target x) (src : Source h) :
    ¬ Purchased (parent h) ∧
    (∀ t, parent h = value Row314Ray40Expanded.caller t → ¬ Row314Ray40ThreeGates.Funded t) := by
  constructor
  · intro hit
    exact no_rank_support eq src (fun _ inv => Row314ResidualBuyerRank.pay inv hit)
  · intro t ray funds
    apply no_rank_support eq src
    rw [ray]
    exact fun _ inv => Row314Ray40ThreeGates.pay inv funds

theorem no_meeting {h x : ℕ} (eq : parent h = target x) (src : Source h) :
    ¬ Meets (parent h) (9*parent h-1) :=
  fun m => no_original_support eq src (fun _ inv _ => meet_labels inv m)

#print axioms twin_contacts
#print axioms no_previous_support
#print axioms no_original_support
#print axioms no_rank_support
#print axioms automatic_exclusions
#print axioms no_meeting
end CollatzConjecture.Thin43Payments

namespace CollatzConjecture.Thin43Payments
open ThreeHeightSixGateCertificates (value)
open AffineHelperChain (Chain)
open Thin43Transport (Certificate of_chain FloorInput Mark floor_price source_price)
open Row314JointInterior (PathData)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open Row314ResidualBuyerRank (Source)
open Row314CostedPointed (K)

set_option maxHeartbeats 60000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 4096

private theorem flat {s m : ℕ} (zero : s % m = 0) (a t : ℕ) :
    (a + s*t) % m = a % m := by
  rw [Nat.add_mod, Nat.mul_mod, zero]
  simp

private theorem inside {rs : List Row314FootInterior.Receipt} (tag : PathData rs)
    (n : ℕ) (hn : n < rs.length) (a s : ℕ)
    (data : a % (rs[n]'hn).gate.form.slope =
         (rs[n]'hn).gate.form.constant % (rs[n]'hn).gate.form.slope ∧
         s % (rs[n]'hn).gate.form.slope = 0) : ∀ t, Floor LowDonors (a+s*t) := by
  intro t
  apply Or.inl
  apply Or.inr
  apply Or.inl
  exact ⟨rs,tag,rs[n]'hn,List.getElem_mem hn,(flat data.2 a t).trans data.1⟩

private theorem bill (a s b d t : ℕ)
    (floor : ∀ u, Floor LowDonors (b+d*u))
    (ok : b < 2^30*a ∧ d ≤ 2^30*s ∧ 0 < b ∧ b%2304 = 2098 ∧
      d%2304 = 0 ∧ b%9437184 ≠ 6010930 ∧ d%9437184 = 0) :
    FloorInput (b+d*t) ∧ b+d*t < 2^30*(a+s*t) := by
  obtain ⟨small,rate,pos,row,sr,outside,so⟩ := ok
  have h := (flat sr b t).trans row
  have no : (b+d*t)%9437184 ≠ 6010930 := by rw [flat so]; exact outside
  refine ⟨⟨Nat.add_pos_left pos _,h,?_,floor t⟩,?_⟩
  · unfold Row314OwnThreeFourFive.Raised
    omega
  · rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t rate)

private def chainA : Chain :=
  ⟨⟨2233229431969237330,3327916660110655488⟩,33,
   [⟨⟨1401858864601949359628390962,2089023816294079213892272128⟩,false,86,86⟩,
    ⟨⟨332667679783470404673120562,495735143905723875952951296⟩,true,76,76⟩],33⟩

theorem first_valid : chainA.Valid := by decide +kernel

theorem first_receipt (t : ℕ) : Certificate (2233229431969237330+3327916660110655488*t) := by
  refine of_chain chainA t rfl first_valid ?_
  intro g member
  simp only [chainA,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact bill 2233229431969237330 3327916660110655488 1401858864601949359628390962 2089023816294079213892272128 t
      (inside .b41472_23140Path 0 (by decide +kernel) 1401858864601949359628390962 2089023816294079213892272128 (by decide +kernel)) (by decide +kernel)
  · exact bill 2233229431969237330 3327916660110655488 332667679783470404673120562 495735143905723875952951296 t
      (inside .b41472_13490Path 3 (by decide +kernel) 332667679783470404673120562 495735143905723875952951296 (by decide +kernel)) (by decide +kernel)

private def chainB : Chain :=
  ⟨⟨1416687380355172690,1663958330055327744⟩,32,
   [⟨⟨111161650818909758400220978,130563988518379950868267008⟩,true,82,82⟩,
    ⟨⟨296431068850426020021815602,348170636049013202315378688⟩,false,85,85⟩,
    ⟨⟨500227428685093908788318770,587537948332709778907201536⟩,true,81,81⟩,
    ⟨⟨1000454857370187819216260914,1175075896665419557814403072⟩,true,82,82⟩,
    ⟨⟨592862137700852041016709682,696341272098026404630757376⟩,false,86,86⟩],32⟩

theorem second_valid : chainB.Valid := by decide +kernel

theorem second_receipt (t : ℕ) : Certificate (1416687380355172690+1663958330055327744*t) := by
  refine of_chain chainB t rfl second_valid ?_
  intro g member
  simp only [chainB,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact bill 1416687380355172690 1663958330055327744 111161650818909758400220978 130563988518379950868267008 t
      (inside .b41472_37042Path 0 (by decide +kernel) 111161650818909758400220978 130563988518379950868267008 (by decide +kernel)) (by decide +kernel)
  · exact bill 1416687380355172690 1663958330055327744 296431068850426020021815602 348170636049013202315378688 t
      (inside .b41472_10468Path 0 (by decide +kernel) 296431068850426020021815602 348170636049013202315378688 (by decide +kernel)) (by decide +kernel)
  · exact bill 1416687380355172690 1663958330055327744 500227428685093908788318770 587537948332709778907201536 t
      (inside .b41472_12772Path 0 (by decide +kernel) 500227428685093908788318770 587537948332709778907201536 (by decide +kernel)) (by decide +kernel)
  · exact bill 1416687380355172690 1663958330055327744 1000454857370187819216260914 1175075896665419557814403072 t
      (inside .b41472_37042Path 0 (by decide +kernel) 1000454857370187819216260914 1175075896665419557814403072 (by decide +kernel)) (by decide +kernel)
  · exact bill 1416687380355172690 1663958330055327744 592862137700852041016709682 696341272098026404630757376 t
      (inside .b41472_2404Path 0 (by decide +kernel) 592862137700852041016709682 696341272098026404630757376 (by decide +kernel)) (by decide +kernel)

theorem receipt {x : ℕ}
    (hit : x % 705277476864 = 473283011535 ∨ x % 352638738432 = 300235193115) :
    Certificate (target x) := by
  rcases hit with h | h
  · have eq := Nat.mod_add_div x 705277476864
    rw [h] at eq
    rw [← eq,show target (473283011535 + 705277476864*(x/705277476864)) =
       2233229431969237330 + 3327916660110655488*(x/705277476864) by unfold target; ring]
    exact first_receipt _
  · have eq := Nat.mod_add_div x 352638738432
    rw [h] at eq
    rw [← eq,show target (300235193115 + 352638738432*(x/352638738432)) =
       1416687380355172690 + 1663958330055327744*(x/352638738432) by unfold target; ring]
    exact second_receipt _

theorem original_support {h : ℕ} (src : Source h) (off : ¬ Mark (parent h))
    (cert : Certificate (parent h)) : Supports old (parent h) (old (parent h)) := by
  intro P inv below
  apply cert P inv
  intro c ok small
  have row := ok.2.1
  refine below c ok.1 (by omega) ?_
  rw [floor_price ok,(source_price src off).2.2]
  exact Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos _)

/-- The source has an external twin, so a paid support contradicts Source itself. -/
theorem close {h x : ℕ} (eq : parent h = target x) (off : ¬ Mark (parent h))
    (hit : x % 705277476864 = 473283011535 ∨ x % 352638738432 = 300235193115) :
    ¬ Source h := by
  intro src
  apply no_original_support eq src
  apply original_support src off
  rw [eq]
  exact receipt hit

#print axioms first_valid
#print axioms second_valid
#print axioms receipt
#print axioms close
end CollatzConjecture.Thin43Payments
