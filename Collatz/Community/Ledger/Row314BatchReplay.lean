import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.Row314BatchReplay
open Row314CommonRank (parent Guard Below Paid)
open Row314TwoFamilyIndependentFootprints (Checked)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314BatchSeedCriterion (Covered)
open Row314SeedLapDescent (buyer helper)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open Row314LocalizedFootprints (LowDonors)
open private loop_of_cycle live_shift from Collatz.Community.Ledger.Row314PositiveSeedNeighborhoods
open private forms from Collatz.Community.Ledger.Row314SeedLapDescent
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option exponentiation.threshold 10000
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

/-- Only these lower and upper prices enter the centre, 191-chain
and floor-eight proofs. The prices elsewhere can change. -/
structure Prices (fee : ℕ → ℕ) : Prop where
  protectedFee : Row314TariffBottom.Protected Row314FootRank.high fee
  pos : ∀ b, 0 < fee b
  one : ∀ b, b%576=82 → 2^30 ≤ fee b
  floor : ∀ b, b%2304=2098 → ¬Row314OwnThreeFourFive.Raised b → LowDonors b → fee b = 1

noncomputable abbrev stock (fee : ℕ → ℕ) :=
  Row314TariffBottom.weight Row314FootRank.high fee scale

variable {fee : ℕ → ℕ} {F : ℕ → Prop}

theorem centre (pr : Prices fee) : Row314CentreZeroConcrete.Compatible (stock fee) := by
  constructor
  · intro h even
    rw [stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314
      (Row314OwnOneTwinVariableClock.own1_live even) (by unfold parent; omega)]
    exact Nat.mul_le_mul_right _ (pr.one _ (by unfold parent; omega))
  intro c donor five good live
  rw [stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314 live (by omega),
    pr.floor _ five good (.inr (.inl donor)),Nat.one_mul]

section Batch
open ThreeHeightSixGateCertificates (value)
open AffineHelperChain (Chain)
open private live_five donor from Collatz.Community.Ledger.Row314DirectChainPrices

theorem direct_price (pr : Prices fee) {b : ℕ} (hit : Row314DirectSupport.Donors b) :
    stock fee b = b := by
  have addr : b%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised b := by
    cases hit <;> unfold Row314OwnThreeFourFive.Raised <;> constructor <;> omega
  rw [stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314 (live_five addr.1) (by omega),
    pr.floor b addr.1 addr.2 (.inr (.inr (.inl hit))),Nat.one_mul]

theorem chains (pr : Prices fee) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h : ℕ} (hit : Row314BatchPointed.BatchCovered h)
    (below : Below (stock fee) P (parent h)) : ThreeLowPairRank.Q P (parent h) := by
  obtain ⟨C,member,z,eq⟩ := hit
  have geometry : C.Valid := of_decide_eq_true
    (List.all_eq_true.mp Row314DirectChainPayments.checked C member)
  obtain ⟨funded,smallb⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp Row314DirectChainPriceTable.price_checks C member)
  have small : C.Small := of_decide_eq_true smallb
  obtain ⟨head,all⟩ := Bool.and_eq_true_iff.mp funded
  obtain ⟨c0,cstep⟩ := of_decide_eq_true head
  have phase : value C.caller z % 2304 = 2098 := by
    obtain ⟨s,hs⟩ := Nat.dvd_of_mod_eq_zero cstep
    unfold value
    rw [hs,Nat.mul_assoc,Nat.add_mul_mod_self_left,c0]
  have floor : value C.caller z ≤ stock fee (value C.caller z) := by
    rw [stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314 (live_five phase) (by omega)]
    exact Nat.le_mul_of_pos_left _ (pr.pos _)
  rw [eq] at below ⊢
  apply Chain.pay_small inv geometry small z _ below
  intro hop mem
  obtain ⟨g,_,fit⟩ := List.any_eq_true.mp (List.all_eq_true.mp all hop mem)
  rw [direct_price pr (donor fit z)]
  exact (Chain.small_values small z hop mem).2.1.trans_le floor

end Batch

section Anchor
open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards
  Q value endpoint upper connects Gate.entry Gate.exit selected_gate_iff meeting_label
  selected sideGates
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
open private focus before after others parameter donor checkFee fees_checked smaller
  child_agreement Avoids congruent_at avoids_at five_live
  from Collatz.Community.Ledger.Row314MiddleFloorEightAnchor

private theorem fee_one (pr : Prices fee) {b : ℕ} (five : b%2304=2098)
    (exception : b%9437184≠6010930) (hit : Row314JointInterior.Donors b) : stock fee b=b := by
  have good : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
  rw [stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314 (five_live five) (by omega),
    pr.floor b five good (.inr (.inl hit)),Nat.one_mul]

private theorem side_fee (pr : Prices fee) {d : Gate} (mem : d∈sideGates) (l : ℕ) :
    stock fee (value (Gate.form d) (parameter l))=value (Gate.form d) (parameter l) := by
  have cert := of_decide_eq_true (List.all_eq_true.mp fees_checked d mem)
  change (_%2304=2098 ∧ _%2304=0 ∧ Avoids _ _ _ _) at cert
  have eq : value (Gate.form d) (parameter l)=
      ((Form.constant (Gate.form d))+(Form.slope (Gate.form d))*2851)+((Form.slope (Gate.form d))*131072)*l := by
    unfold value parameter
    ring
  apply fee_one pr
  · rw [eq]
    exact congruent_at cert.1 cert.2.1 l
  · rw [eq]
    exact avoids_at cert.2.2 l
  · exact donor mem _

theorem anchor (pr : Prices fee) {P : ℕ → Prop}
    (inv : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (j : ℕ) :
    let l := 29990 + 131072 * j
    let g := 8683214126995215154 + 398899581594900627456 * l
    TriplingAgreementBelowWith (stock fee) P g →
      (P g ↔ P (9 * g - 1)) := by
  dsimp only
  intro below
  let l := 29990+131072*j
  let t := parameter l
  have geq : value (Gate.form focus) t=8683214126995215154+398899581594900627456*l := by
    dsimp [t,parameter,value,focus]
    ring
  change Q P (8683214126995215154+398899581594900627456*l)
  rw [←geq] at below ⊢
  have focus_mem : focus∈sideGates := by simp [sideGates,focus]
  have fw : stock fee (value (Gate.form focus) (parameter l))=value (Gate.form focus) (parameter l) := side_fee pr focus_mem l
  change stock fee (value (Gate.form focus) t)=value (Gate.form focus) t at fw
  have buy (d : Gate) (mem : d∈others) : Q P (value (Gate.form d) t) := by
    have sm := smaller mem t
    have ds : d∈sideGates := by
      rcases List.mem_append.mp mem with left | right
      · exact List.mem_of_mem_take left
      · exact List.mem_of_mem_drop right
    have dw : stock fee (value (Gate.form d) (parameter l))=value (Gate.form d) (parameter l) := side_fee pr ds l
    change stock fee (value (Gate.form d) t)=value (Gate.form d) t at dw
    exact below _ sm.1 sm.2.1 (by rw [dw,fw]; exact sm.2.2)
  have anchor : Q P (value (Gate.form selected) t) := by
    have eq : value (Gate.form selected) t=19168884946+880602513408*(29990+131072*j) := by
      dsimp [value,selected,t,parameter,l]
      ring
    rw [eq]
    exact child_agreement inv j
  have split := selected_gate_iff inv (f:=Form.mk 25856146 11943936)
    (clock:=14) (before:=before) (after:=after) (selected:=focus)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t
    (fun d mem => by
      rcases List.mem_cons.mp mem with eq | rest
      · subst d; exact anchor
      · exact buy d (List.mem_append_left _ rest))
    (fun d mem => buy d (List.mem_append_right _ mem))
  apply split.mp
  have src : value (Form.mk 25856146 11943936 : Form) t=
      14750664850+19327352832*(1+81*l) := by
    dsimp [value,t,parameter]
    ring
  rw [src]
  exact meeting_label inv 31 _ _ (Row314DirectQuarterMeetings.ray4_subfamily_meet (1+81*l))

end Anchor

open ThreeLowPairRank (Q)

def H (h : ℕ) : Prop :=
  ∃ j : ℕ, parent h = 8683214126995215154 + 398899581594900627456 * (29990 + 131072*j)

def Extra (fee : ℕ → ℕ) (h : ℕ) : Prop :=
  Row314BatchPointed.Extra h ∨ H h ∨ Row314PaidCrossed.Crossed (stock fee) h

abbrev Residual (F : ℕ → Prop) (fee : ℕ → ℕ) :=
  Row314CostedPointed.Residual Row314FootRank.high fee F Keep (Extra fee)
noncomputable abbrev Discounted (F : ℕ → Prop) (fee : ℕ → ℕ) :=
  Row314CostedPointed.Discounted Row314FootRank.high fee F Keep (Extra fee)
abbrev Callback (F : ℕ → Prop) (fee : ℕ → ℕ) :=
  Row314CostlyTerminalLift.Callback (Residual F fee) (Discounted F fee)
noncomputable abbrev weight (F : ℕ → Prop) (fee : ℕ → ℕ) :=
  Row314CostedPointed.weight Row314FootRank.high fee F Keep (Extra fee)

theorem purchases (pr : Prices fee) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (basic : Row314TariffBottom.Purchases (stock fee) F Keep Checked P) :
    Row314TariffBottom.Purchases (stock fee) F Keep (Extra fee) P := by
  refine ⟨basic.six,basic.one,basic.five,basic.legacy,?_⟩
  intro h hit live below
  rcases hit with (checked|zero|batch)|⟨j,eq⟩|swapped
  · exact basic.extra h checked live below
  · exact Row314CentreZeroConcrete.pay_of_compatible (centre pr) inv zero below
  · exact chains pr inv batch below
  · change Below (stock fee) P (parent h) at below
    change Q P (parent h)
    rw [eq] at below ⊢
    exact anchor pr inv j below
  exact Row314PaidCrossed.pay_crossed inv swapped below

noncomputable local instance : DecidablePred (Discounted F fee) := fun c => Classical.propDecidable (Discounted F fee c)
noncomputable abbrev rate (F : ℕ → Prop) (fee : ℕ → ℕ) :=
  Row314OwnTwoLift.subsetFee (Discounted F fee) fee Row314CostedPointed.K

theorem bounds (pr : Prices fee) (F : ℕ → Prop) (x : ℕ) : 0<rate F fee x ∧ rate F fee x≤2^1137 := by
  have cap : fee x≤2^807 := (pr.protectedFee.bounded x).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807)
  have Kpos : 0<Row314CostedPointed.K := Nat.succ_pos _
  have Kcap : Row314CostedPointed.K≤2^330 := by decide +kernel
  unfold rate Row314OwnTwoLift.subsetFee
  split
  · exact ⟨by decide, by decide +kernel⟩
  · exact ⟨Nat.mul_pos Kpos (pr.pos x),(Nat.mul_le_mul Kcap cap :
      Row314CostedPointed.K*fee x ≤ 2^330*2^807)⟩

theorem actual (F : ℕ → Prop) (fee : ℕ → ℕ) {h : ℕ} (live : Live (parent h)) :
    weight F fee (parent h) = rate F fee (parent h)*parent h := by
  change ThreeRow314Price.weight _ (rate F fee) _ _ = _
  exact ThreeRow314Price.at_open314 live (by unfold parent; omega)

/-- Seed comparisons survive the change in which height-one donors are discounted. -/
theorem cover (pr : Prices fee) {h : ℕ} (hit : Covered h) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (below : Below (weight F fee) P (parent h)) : Q P (parent h) := by
  obtain ⟨a,j,t,fam,hj,size,ready,rfl⟩ := hit
  rcases Nat.eq_zero_or_pos t with z|ht
  · simpa [z] using Row314PositiveSeedNeighborhoods.centre ready inv
  apply Row314CommonRank.pay inv _ below
  let r : ℕ := 2740
  change Paid (weight F fee) (buyer a j r t)
  apply Row314SeedLapDescent.paid (loop_of_cycle ready.1) (loop_of_cycle ready.2)
  have clive : Live (parent (helper a j r t)) := live_shift fam hj _
  have blive : Live (parent (buyer a j r t)) := live_shift fam (by omega : 3≤j+2*r) _
  rw [actual F fee clive,actual F fee blive]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (bounds pr F _).2)
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (bounds pr F _).1)
  rw [(forms a j r t).1,(forms a j r t).2]
  let D := 288*2^j*t
  have head : parent a ≤ D := size.trans (Nat.le_mul_of_pos_right _ ht)
  have gap : 2^1137*(1+3^r) ≤ 4^r := by decide +kernel
  have base : 0<parent a := by unfold parent; omega
  change 2^1137*(parent a+3^r*D) < parent a+4^r*D
  calc
    2^1137*(parent a+3^r*D) ≤ 2^1137*(D+3^r*D) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right head _)
    _ = (2^1137*(1+3^r))*D := by rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
    _ ≤ 4^r*D := Nat.mul_le_mul_right _ gap
    _ < parent a+4^r*D := by omega


def Remaining (F : ℕ → Prop) (fee : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Callback F fee h → ¬Row314PaidCrossed.PaidCrossed (weight F fee) h →
    ¬Covered h → Below (weight F fee) P (parent h) → Q P (parent h)

theorem remaining_iff (pr : Prices fee) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314CostedPointed.Remaining Row314FootRank.high fee F Keep (Extra fee) P ↔ Remaining F fee P := by
  constructor
  · intro all h safe callback unpaid _ below
    exact all h safe callback (fun paid => unpaid (Or.inl paid)) below
  intro rest h safe callback unpaid below
  by_cases hit : Covered h
  · exact cover pr hit inv below
  by_cases crossed : Row314PaidCrossed.Crossed (weight F fee) h
  · exact Row314PaidCrossed.pay_crossed inv crossed below
  exact rest h safe callback (fun paid => paid.elim unpaid crossed) hit below

theorem open_steps_iff (pr : Prices fee)
    (basic : Row314TariffBottom.Purchases (stock fee) F Keep Checked ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining F fee ReachesOne :=
  (Row314CostedPointed.open_steps_iff pr.protectedFee pr.pos (purchases pr invariant basic)).trans
    (remaining_iff pr invariant)

#print axioms centre
#print axioms chains
#print axioms anchor
#print axioms purchases
#print axioms cover
#print axioms open_steps_iff
end CollatzConjecture.Row314BatchReplay
