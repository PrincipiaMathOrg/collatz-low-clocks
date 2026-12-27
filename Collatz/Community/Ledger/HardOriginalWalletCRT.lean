import Collatz.Community.Ledger.HardSquareReceiptFamily
import Collatz.Community.Ledger.TriplingResistantTwoBlockNative

/-! A dyadic tail on the lower arm and a reverse odd run to an upper-arm mate
    put both representatives inside the original wallet at their common parent. -/
namespace CollatzConjecture.HardOriginalWalletCRT

open Function FullHorizonOccupancy
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyChainEndToEnd (V StepOnS)
open OneFamilyComponentMinimum (Joined joined_label)
open HardSquareReceiptFamily (origin parentAt small cofactor clocks paper_coordinates)

private theorem halve_run (h a : ℕ) : shortcutStep^[h] (2^h*a)=a := by
  induction h with
  | zero => simp
  | succ h ih =>
    have evenStep (x : ℕ) : shortcutStep (2*x)=x := by
      simp only [shortcutStep,even_two_mul,ite_true]
      omega
    rw [iterate_succ_apply,pow_succ,show 2^h*2*a=2*(2^h*a) by ring,evenStep,ih]

/-- The two-step ramp followed by l halvings gives the lower representative. -/
theorem lower_receipt {s l a : ℕ} (depth : 18≤ l)
    (lift : 3*parentAt s+2=4*(2^l*a)) :
    0<a ∧ 196609*a≤ parentAt s ∧ shortcutStep^[l+2] (parentAt s)=a := by
  have start : shortcutStep^[2] (parentAt s)=54116+26244*s := by
    unfold parentAt
    rw [ForwardSourceReduction.iterate_on_ray (by decide : 2^2∣34992)]
    rfl
  have land : 54116+26244*s=2^l*a := by unfold parentAt at lift; omega
  have pow : 262144≤2^l := Nat.pow_le_pow_right (by decide : 0<2) depth
  have bound : 262144*a≤2^l*a := Nat.mul_le_mul_right a pow
  have pos : 0<a := by
    by_contra! az
    have : a=0 := by omega
    rw [this,Nat.mul_zero] at lift
    omega
  refine ⟨pos,by omega,?_⟩
  rw [iterate_add_apply,start,land,halve_run]

private theorem ternary_price {k : ℕ} (depth : 34≤ k) : 786436*2^k≤3^k := by
  induction k,depth using Nat.le_induction with
  | base => decide +kernel
  | succ k _ ih =>
    calc
      786436*2^(k+1) = 2*(786436*2^k) := by rw [pow_succ]; ring
      _ ≤ 2*(3^k) := Nat.mul_le_mul_left _ ih
      _ ≤ 3^(k+1) := by rw [pow_succ]; omega

/-- The old upper-arm mate supplies the endpoint of an arbitrarily long reverse odd run. -/
theorem upper_receipt {s k w : ℕ} (depth : 34≤ k) (lift : small s+1=3^k*w) :
    let z := 2^k*w-1
    0<z ∧ 196609*z≤ parentAt s ∧
      shortcutStep^[3] (9*parentAt s-1)=shortcutStep^[16+k] z := by
  dsimp only
  have pw : 0<w := by
    by_contra! wz
    have : w=0 := by omega
    rw [this,Nat.mul_zero] at lift
    omega
  have power : 2≤2^k :=
    Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤ k)
  have double : 2≤2^k*w := calc
    2 ≤ 2^k := power
    _ ≤ 2^k*w := Nat.le_mul_of_pos_right _ pw
  have sized : small s+1≤4*parentAt s := by unfold small parentAt; omega
  have tariff := Nat.mul_le_mul_right w (ternary_price depth)
  have fee : 4*(196609*(2^k*w))≤4*parentAt s := calc
    _ = (786436*2^k)*w := by ring
    _ ≤ 3^k*w := tariff
    _ = small s+1 := lift.symm
    _ ≤ _ := sized
  have low : 196609*(2^k*w-1)≤ parentAt s := by omega
  refine ⟨by omega,low,?_⟩
  have run := (ResistantTwoBlockNative.Price.odd_run_exact k w pw).2
  change shortcutStep^[k] (2^k*w-1)=3^k*w-1 at run
  rw [←lift,Nat.add_sub_cancel] at run
  rw [iterate_add_apply,run]
  exact (clocks s).1.trans (clocks s).2.1.symm

/-- A physical parent determines both independent divisibility tests. -/
def eligible (C : ℕ) : Bool :=
  let s := (C-72154)/34992
  decide (C=parentAt s ∧ 2^20∣3*C+2 ∧ 3^34∣small s+1)

theorem eligible_iff (C : ℕ) : eligible C=true ↔
    ∃ s, C=parentAt s ∧ 2^20∣3*C+2 ∧ 3^34∣small s+1 := by
  unfold eligible
  rw [decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨s,rfl,lo,hi⟩
    have recover : (parentAt s-72154)/34992=s := by unfold parentAt; omega
    rw [recover]
    exact ⟨rfl,lo,hi⟩

/-- These are literal original-wallet ordinary meetings at the given parent. -/
theorem original_receipts {C : ℕ} (selected : eligible C=true) :
    ∃ a z, 0<a ∧ 196609*a≤ C ∧ 0<z ∧ 196609*z≤ C ∧
      shortcutStep^[20] C=a ∧ shortcutStep^[3] (9*C-1)=shortcutStep^[50] z := by
  obtain ⟨s,rfl,⟨a,ha⟩,⟨w,hw⟩⟩ := (eligible_iff C).mp selected
  have low := lower_receipt (s:=s) (l:=18) (a:=a) (by decide) (by
    simpa only [show (2:ℕ)^20=4*2^18 by decide,Nat.mul_assoc] using ha)
  have high := upper_receipt (s:=s) (k:=34) (w:=w) (by decide) hw
  exact ⟨_,_,low.1,low.2.1,high.1,high.2.1,low.2.2,high.2.2⟩

/-- Both labels are bought using the same published physical V and Below. -/
theorem callback {C : ℕ} (active : S C) (selected : eligible C=true)
    {P : ℕ→Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P C) : Q P C := by
  obtain ⟨a,z,pa,fa,pz,fz,lo,hi⟩ := original_receipts selected
  have r : V C=C := rank_at_sparse active
  have wallet (v : ℕ) (pv : 0<v) (fv : 196609*v≤ C) : P v ↔ P 1 :=
    interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pv (show 196609*v≤ V C from r.symm ▸ fv)
  have low := (joined_label hp (show OneFamilyComponentMinimum.Joined C a from ⟨20,0,lo⟩)).trans (wallet a pa fa)
  have high := (joined_label hp (show OneFamilyComponentMinimum.Joined (9*C-1) z from ⟨3,50,hi⟩)).trans (wallet z pz fz)
  exact low.trans high.symm

/-- The remaining original callback is restricted to a computable complement. -/
theorem step_iff : StepOnS ↔ OneFamilyResidual.StepOn (fun C => eligible C=false) := by
  constructor
  · exact fun step P hp C pos active _ below => step P hp C pos active below
  · intro rem P hp C pos active below
    cases e : eligible C with
    | false => exact rem P hp C pos active e below
    | true => exact callback active e hp below

/-- Combined residue of the independent dyadic and ternary tests in the paper cofactor s. -/
abbrev offset : ℕ := 195858442368754417607
abbrev period : ℕ := 1092955779869348265984
abbrev sourceBase : ℕ := 27413914461469818323905191
abbrev sourceStride : ℕ := 152978834596752938093248512
abbrev physicalBase : ℕ := 6853478615367454580976298
abbrev physicalStride : ℕ := 38244708649188234523312128

theorem coordinates (t : ℕ) :
    origin (offset+period*t)=sourceBase+sourceStride*t ∧
    parentAt (offset+period*t)=physicalBase+physicalStride*t := by
  unfold offset period origin parentAt sourceBase sourceStride physicalBase physicalStride
  constructor <;> ring

theorem eligible_at (t : ℕ) : eligible (physicalBase+physicalStride*t)=true := by
  rw [←(coordinates t).2,eligible_iff]
  refine ⟨offset+period*t,rfl,⟨19607959600546230071+109418989131512359209*t,?_⟩,
    ⟨1539322304+8589934592*t,?_⟩⟩
  all_goals simp only [offset,period,parentAt,small]; ring

private theorem occurrence {s : ℕ} (alive : Live (origin s)) : S (parentAt s) := by
  obtain ⟨src,par,_⟩ := paper_coordinates s
  have sz : (origin s).size=(origin s).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le alive.1.ne'))
  apply (MarkedBandSources.sparse_iff_live_source _).mpr
  refine ⟨origin s,TiedPaperSourceResidue.rowZero,TiedPaperSourceResidue.row_zero_paper,
    cofactor s,src,par,?_⟩
  rw [sz]
  exact (live_iff_drops alive.1).mp alive

/-- Only full-horizon live paper sources enter this relative count. -/
theorem live_eligible (t : ℕ) (alive : Live (sourceBase+sourceStride*t)) :
    S (physicalBase+physicalStride*t) ∧ eligible (physicalBase+physicalStride*t)=true := by
  have h := coordinates t
  exact ⟨h.2 ▸ occurrence (h.1 ▸ alive),eligible_at t⟩

theorem bounds : AffinePhysicalShare.Bounds sourceBase 22 36472996377170786403 67 114
    physicalBase physicalStride 201 := by
  refine ⟨⟨18236498188585393201,by decide⟩,?_,by decide,by decide,by decide,by decide⟩
  have cells : ∀ i : Fin 23, 2^i.val≤ shortcutSlope i.val sourceBase := by decide +kernel
  exact fun i hi => cells ⟨i,by omega⟩

noncomputable abbrev membersUpTo (X : ℕ) :=
  AffinePhysicalShare.upTo (fun C => AffinePhysicalShare.LiveParent sourceBase sourceStride
    physicalBase physicalStride C ∧ S C ∧ eligible C=true) X

/-- Membership identifies the paper source, parent, full binary horizon and original-wallet test. -/
theorem mem_membersUpTo {C X : ℕ} : C∈membersUpTo X ↔
    0<C ∧ C≤ X ∧ ∃ t,C=physicalBase+physicalStride*t ∧ Live (sourceBase+sourceStride*t) := by
  classical
  unfold membersUpTo AffinePhysicalShare.upTo
  simp only [Finset.mem_filter,Finset.mem_Icc]
  constructor
  · exact fun ⟨⟨pos,cap⟩,occ,_,_⟩ => ⟨pos,cap,occ⟩
  · rintro ⟨pos,cap,t,rfl,alive⟩
    exact ⟨⟨pos,cap⟩,⟨t,rfl,alive⟩,live_eligible t alive⟩

/-- The denominator contains all original sparse physical parents up to X.
    The numerator counts only live parents from this explicit CRT progression. -/
theorem positive_share (X : ℕ) (large : 2^201≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822*24*2^206*(membersUpTo X).card :=
  AffinePhysicalShare.sparse_family_share bounds _ live_eligible large
    ((by decide : 51208120046≤2^201).trans large)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The first live cofactor in this class is t=4. -/
theorem strict_witness : S 159832313212120392674224810 ∧ eligible 159832313212120392674224810=true := by
  apply live_eligible 4
  exact (live_iff_drops (by decide)).mpr (by decide +kernel)

#print axioms original_receipts
#print axioms callback
#print axioms step_iff
#print axioms positive_share
#print axioms strict_witness
end CollatzConjecture.HardOriginalWalletCRT

set_option Elab.async false

namespace CollatzConjecture.HardOriginalWalletCRT
open HardSquareReceiptFamily (parentAt small)

set_option maxHeartbeats 800000 in
/-- The independent valuations select one physical residue, including every offset. -/
theorem eligible_at_iff (C : ℕ) :
    eligible C=true ↔ ∃ t,C=physicalBase+physicalStride*t := by
  constructor
  · intro e
    obtain ⟨s,rfl,⟨a,ha⟩,⟨w,hw⟩⟩ := (eligible_iff C).mp e
    have low : 65536∣6561*s+13529 := by
      refine ⟨a,?_⟩
      change 3*(72154+34992*s)+2=1048576*a at ha
      omega
    have high : 16677181699666569∣131072*s+270272 := by
      refine ⟨w,?_⟩
      calc
        131072*s+270272 = small s+1 := by unfold small; omega
        _ = (3:ℕ)^34*w := hw
        _ = _ := by rw [show (3:ℕ)^34=16677181699666569 by decide +kernel]
    have lowOffset : 65536∣6561*offset+13529 := ⟨19607959600546230071,by decide +kernel⟩
    have highOffset : 16677181699666569∣131072*offset+270272 := ⟨1539322304,by decide +kernel⟩
    have lo : Nat.ModEq 65536 s offset :=
      Nat.ModEq.cancel_left_of_coprime (c:=6561) (by decide)
        (Nat.ModEq.add_right_cancel' 13529 (low.modEq_zero_nat.trans lowOffset.zero_modEq_nat))
    have hi : Nat.ModEq 16677181699666569 s offset :=
      Nat.ModEq.cancel_left_of_coprime (c:=131072) (by decide)
        (Nat.ModEq.add_right_cancel' 270272 (high.modEq_zero_nat.trans highOffset.zero_modEq_nat))
    have both : Nat.ModEq period s offset :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 65536 16677181699666569)).mp ⟨lo,hi⟩
    have rem : s%period=offset := (show s%period=offset%period from both).trans (by decide +kernel)
    have shape : s=offset+period*(s/period) := by
      rw [←rem]
      exact (Nat.mod_add_div s period).symm
    refine ⟨s/period,?_⟩
    calc
      parentAt s = parentAt (offset+period*(s/period)) := congrArg parentAt shape
      _ = _ := (coordinates _).2
  · rintro ⟨t,rfl⟩
    exact eligible_at t

/-- The entire original-wallet physical class is recognized with one remainder. -/
theorem eligible_mod (C : ℕ) : eligible C=true ↔ C%physicalStride=physicalBase := by
  rw [eligible_at_iff]
  constructor
  · rintro ⟨t,rfl⟩
    rw [Nat.add_mul_mod_self_left]
    decide
  · intro rem
    exact ⟨C/physicalStride,by rw [←rem]; exact (Nat.mod_add_div C physicalStride).symm⟩

end CollatzConjecture.HardOriginalWalletCRT
