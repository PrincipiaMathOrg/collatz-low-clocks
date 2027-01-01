import Collatz.Community.Ledger.ExactEvenGateCriterion
import Collatz.Community.Ledger.Row224LowerTwoRun
import Collatz.Community.Ledger.Row224HeightTenRoutes
import Collatz.Community.Ledger.TowerDescentPlacement
import Collatz.Community.Ledger.CommonRankNegativeCentre

namespace CollatzConjecture.Row224HeightTenTernaryWallet

open Function TriplingNineStackedThree
open Row224HeightTenNormal (parent index lower upper coordinates callback_iff)
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction

noncomputable abbrev W := ThreeLow224RankWindow.W 1

set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000

private theorem cleanWallet {b : ℕ} (special : ¬(b%288=244 ∧ 2^39∣56+72*(b/288))) :
    W b=1000*ThreeExtendedSkipRank.W b := by
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right special]
  split <;> simp

private theorem sourcePrice (t : ℕ) :
    W (parent t)=(if t%3=2 then 128000 else 81000)*parent t := by
  obtain ⟨form,height,odd⟩ := coordinates t
  have no11 : ¬((2:ℕ)^11∣56+72*index t) := by rintro ⟨w,e⟩; omega
  have no19 := fun h => no11 ((by decide : (2:ℕ)^11∣2^19).trans h)
  have no39 := fun h => no19 ((by decide : (2:ℕ)^19∣2^39).trans h)
  unfold W
  rw [form,scaled224 1 _ no39,low224 _ no19,residueRank_224]
  have iffPhase : index t%12=9 ↔ t%3=2 := by unfold index; omega
  by_cases yes : t%3=2
  · rw [ite_eq_left yes, ite_eq_left (iffPhase.mpr yes)]
    ring
  · rw [ite_eq_right yes, ite_eq_right (fun old => yes (iffPhase.mp old))]
    ring

private theorem donor303 (i : ℕ) (low : ¬2^23∣272+432*i) (phase : i%8≠5) :
    W (91+144*i)=81000*(91+144*i) := by
  let b := 91+144*i
  have form : 3*b-1=272+432*i := by dsimp only [b]; omega
  have row : b%144=91 := by dsimp only [b]; omega
  have off224 : b%288≠244 := by dsimp only [b]; omega
  have off314 : b%288≠82 := by dsimp only [b]; omega
  have high : ¬((¬Bottom b) ∨
      (b%288=244 ∧ 2^19∣56+72*(b/288) ∧ ¬2^27∣56+72*(b/288)) ∨
      (b%144=91 ∧ 2^23∣3*b-1) ∨ (b%288=82 ∧ 2^22∣46+162*(b/288))) := by
    rintro (h|h|h|h)
    · exact h (.inr (.inl row))
    · exact off224 h.1
    · exact low (form ▸ h.2)
    · exact off314 h.1
  change W b=81000*b
  rw [cleanWallet (fun h => off224 h.1), ThreeExtendedSkipRank.W, ite_eq_right high,
    ite_eq_right (fun h => off314 h.1), show b=91+144*i from rfl,
    residueRank_303, ite_eq_right phase]
  ring

private theorem donor314 (i : ℕ) (low : ¬2^22∣46+162*i) (eight : 8∣46+162*i)
    (phase : i%4≠3) : W (82+288*i)=243000*(82+288*i) := by
  let b := 82+288*i
  have idx : b/288=i := by dsimp only [b]; omega
  have row : b%288=82 := by dsimp only [b]; omega
  have off224 : b%288≠244 := by dsimp only [b]; omega
  have off303 : b%144≠91 := by dsimp only [b]; omega
  have high : ¬((¬Bottom b) ∨
      (b%288=244 ∧ 2^19∣56+72*(b/288) ∧ ¬2^27∣56+72*(b/288)) ∨
      (b%144=91 ∧ 2^23∣3*b-1) ∨ (b%288=82 ∧ 2^22∣46+162*(b/288))) := by
    rintro (h|h|h|h)
    · exact h (.inr (.inr row))
    · exact off224 h.1
    · exact off303 h.1
    · exact low (idx ▸ h.2)
  have middle : ¬(b%288=82 ∧ 4∣46+162*(b/288) ∧ ¬8∣46+162*(b/288)) :=
    fun h => h.2.2 (idx.symm ▸ eight)
  change W b=243000*b
  rw [cleanWallet (fun h => off224 h.1), ThreeExtendedSkipRank.W, ite_eq_right high,
    ite_eq_right middle, show b=82+288*i from rfl, residueRank_314, ite_eq_right phase]
  ring

structure Lane where
  modulus : ℕ
  residue : ℕ
  is314 : Bool
  donorIndex : ℕ
  donorStride : ℕ
  clock : ℕ

def Lane.donor (l : Lane) (q : ℕ) : ℕ :=
  if l.is314 then 82+288*(l.donorIndex+l.donorStride*q)
  else 91+144*(l.donorIndex+l.donorStride*q)

def Lane.step (l : Lane) : ℕ := (if l.is314 then 288 else 144)*l.donorStride
def Lane.fee (l : Lane) : ℕ := if l.is314 then 243000 else 81000
def Lane.sourceFee (l : Lane) : ℕ := if l.residue%3=2 then 128000 else 81000

def Lane.donorOK (l : Lane) : Prop :=
  if l.is314 then
    128∣l.donorStride ∧ (46+162*l.donorIndex)%256≠0 ∧ 8∣46+162*l.donorIndex ∧ l.donorIndex%4≠3
  else 16∣l.donorStride ∧ (272+432*l.donorIndex)%256≠0 ∧ l.donorIndex%8≠5

instance (l : Lane) : Decidable l.donorOK := by unfold Lane.donorOK; infer_instance

private theorem period_add {a s q p : ℕ} (h : p∣s) : (a+s*q)%p=a%p := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h q),Nat.add_zero,Nat.mod_mod]

private theorem price (l : Lane) (ok : l.donorOK) (q : ℕ) :
    W (l.donor q)=l.fee*l.donor q := by
  by_cases h : l.is314=true
  · simp only [Lane.donorOK,Lane.donor,Lane.fee,h,ite_true] at ok ⊢
    obtain ⟨stride, nonzero, eight, phase⟩ := ok
    obtain ⟨d, step⟩ := stride
    have stride256 : 256∣162*l.donorStride := by
      rw [step,←Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (by decide) _
    have expn : 46+162*(l.donorIndex+l.donorStride*q)=
        (46+162*l.donorIndex)+(162*l.donorStride)*q := by ring
    apply donor314
    · intro bad
      have z := Nat.mod_eq_zero_of_dvd ((by decide : (256:ℕ)∣2^22).trans bad)
      rw [expn,period_add stride256] at z
      exact nonzero z
    · rw [expn]
      exact dvd_add eight ((by decide : (8:ℕ)∣256).trans (dvd_mul_of_dvd_left stride256 q))
    · rw [period_add ((by decide : (4:ℕ)∣128).trans ⟨d,step⟩)]
      exact phase
  · simp only [Lane.donorOK,Lane.donor,Lane.fee,h] at ok ⊢
    obtain ⟨stride, nonzero, phase⟩ := ok
    obtain ⟨d, step⟩ := stride
    have stride256 : 256∣432*l.donorStride := by
      rw [step,←Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (by decide) _
    have expn : 272+432*(l.donorIndex+l.donorStride*q)=
        (272+432*l.donorIndex)+(432*l.donorStride)*q := by ring
    apply donor303
    · intro bad
      have z := Nat.mod_eq_zero_of_dvd ((by decide : (256:ℕ)∣2^23).trans bad)
      rw [expn,period_add stride256] at z
      exact nonzero z
    · rw [period_add ((by decide : (8:ℕ)∣16).trans ⟨d,step⟩)]
      exact phase

def Lane.Valid (l : Lane) : Prop :=
  let b := l.donor 0
  let s := l.step/2^l.clock
  l.donorOK ∧ (3∣l.modulus) ∧ (2^l.clock∣l.step) ∧
    l.fee*b < l.sourceFee*parent l.residue ∧
    l.fee*l.step ≤ l.sourceFee*(73728*l.modulus) ∧
    shortcutStep^[l.clock] b=lower l.residue ∧
    shortcutStep^[l.clock] (9*b-1)=upper l.residue ∧
    shortcutSlope l.clock b*s=729*l.modulus ∧
    shortcutSlope l.clock (9*b-1)*(9*s)=27*(729*l.modulus)

instance (l : Lane) : Decidable l.Valid := by unfold Lane.Valid; infer_instance

theorem Lane.pay {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x))
    (l : Lane) (ok : l.Valid) (q : ℕ)
    (below : TriplingAgreementBelowWith W P (parent (l.residue+l.modulus*q))) :
    P (parent (l.residue+l.modulus*q)) ↔ P (9*parent (l.residue+l.modulus*q)-1) := by
  let t := l.residue+l.modulus*q
  let d := l.donor 0
  let z := l.step/2^l.clock
  obtain ⟨good,three,dyadic,feeb,fees,lo,hi,sl,su⟩ := ok
  have doform : l.donor q=d+l.step*q := by
    cases h : l.is314 <;> simp [d,Lane.donor,Lane.step,h] <;> ring
  have pos : 0<l.donor q := by unfold Lane.donor; split <;> omega
  have ad : l.donor q%9=1 := by
    unfold Lane.donor
    split
    · rw [period_add (by decide : 9∣288)]
    · rw [period_add (by decide : 9∣144)]
  have tf : parent t=parent l.residue+(73728*l.modulus)*q := by dsimp only [t,parent]; ring
  have priceB : W (parent t)=l.sourceFee*parent t := by
    rw [sourcePrice]
    unfold Lane.sourceFee
    rw [show t%3=l.residue%3 from period_add three]
  have fee : W (l.donor q)<W (parent t) := by
    rw [price l good,priceB,doform,tf,Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le feeb (Nat.mul_le_mul_right _ fees)
  have lstep : 2^l.clock*z=l.step :=
    Nat.mul_div_cancel' dyadic
  have lowerForm : l.donor q=d+2^l.clock*(z*q) := by rw [doform,←Nat.mul_assoc,lstep]
  have upperForm : 9*l.donor q-1=(9*d-1)+2^l.clock*(9*z*q) := by
    have dp : 1≤d := by unfold d Lane.donor; split <;> omega
    rw [doform,ThreeRow224Height10Ternary.nine d l.step (9*d-1) (9*l.step) q dp rfl rfl,
      ← lstep]
    ring
  have lowerRun : shortcutStep^[l.clock] (l.donor q)=lower t := by
    rw [lowerForm,shortcutIterate_add_pow,lo,←Nat.mul_assoc,sl]
    dsimp only [t,lower]
    ring
  have upperRun : shortcutStep^[l.clock] (9*l.donor q-1)=upper t := by
    rw [upperForm,shortcutIterate_add_pow,hi,←Nat.mul_assoc,su]
    dsimp only [t,upper,lower]
    have e : 27*(689+729*(l.residue+l.modulus*q))=
        27*(689+729*l.residue)+27*(729*l.modulus)*q := by ring
    rw [e]
    omega
  apply (callback_iff hp t).mpr
  exact (of_meet hp ⟨0,l.clock,lowerRun.symm⟩).trans
    ((below (l.donor q) pos ad fee).trans (of_meet hp ⟨l.clock,0,upperRun⟩))

def lanes : List Lane :=
  [⟨27,0,false,286,8192,17⟩, ⟨81,80,false,32745,32768,19⟩,
   ⟨243,224,true,30333,32768,20⟩, ⟨729,510,false,183732,262144,22⟩,
   ⟨2187,213,false,102577,1048576,24⟩, ⟨2187,1551,false,372046,524288,23⟩,
   ⟨2187,503,false,241620,1048576,24⟩, ⟨2187,1083,false,519706,1048576,24⟩]

theorem checked : lanes.all (fun l => decide l.Valid)=true := by decide +kernel

def Selected (t : ℕ) : Prop := ∃ l ∈ lanes, t%l.modulus=l.residue

instance (t : ℕ) : Decidable (Selected t) := by unfold Selected; infer_instance

theorem selected_period (t : ℕ) : Selected (t%2187) ↔ Selected t := by
  have all : lanes.all (fun l => decide (l.modulus∣2187))=true := by decide
  constructor <;> rintro ⟨l,mem,hit⟩ <;> refine ⟨l,mem,?_⟩
  · rwa [Nat.mod_mod_of_dvd t (of_decide_eq_true (List.all_eq_true.mp all l mem))] at hit
  · rwa [Nat.mod_mod_of_dvd t (of_decide_eq_true (List.all_eq_true.mp all l mem))]

theorem callback {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x)) (t : ℕ)
    (hit : Selected t) (below : TriplingAgreementBelowWith W P (parent t)) :
    P (parent t) ↔ P (9*parent t-1) := by
  obtain ⟨l,mem,phase⟩ := hit
  have form : t=l.residue+l.modulus*(t/l.modulus) := by
    simpa only [phase] using (Nat.mod_add_div t l.modulus).symm
  let q := t/l.modulus
  change t=l.residue+l.modulus*q at form
  rw [form] at below ⊢
  exact l.pay hp (of_decide_eq_true (List.all_eq_true.mp checked l mem)) q below

def SelectedIndex (k : ℕ) : Prop := k%256=241 ∧ Selected (k/256)

instance (k : ℕ) : Decidable (SelectedIndex k) := by unfold SelectedIndex; infer_instance

theorem callback_index {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x)) (k : ℕ)
    (hit : SelectedIndex k) (below : TriplingAgreementBelowWith W P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  have shape : k=index (k/256) := by
    simpa only [index,hit.1] using (Nat.mod_add_div k 256).symm
  have form : 244+288*k=parent (k/256) :=
    (congrArg (fun i => 244+288*i) shape).trans (coordinates _).1.symm
  rw [form] at below ⊢
  exact callback hp (k/256) hit.2 below

theorem raw_count : ((List.range 2187).filter (fun t => decide (Selected t))).length=124 := by
  decide +kernel

#print axioms checked
#print axioms callback
#print axioms callback_index
#print axioms selected_period
#print axioms raw_count

end CollatzConjecture.Row224HeightTenTernaryWallet

namespace CollatzConjecture.Row224HeightTenExactResidual

open Function TriplingNineStackedThree EvenCoverActualParent
open ExactEvenGatePrice (rate last)
open ExactEvenGateCriterion (accepts)
open Row224LowerTwoRun (Test)
open Row224Height10SingleGate (shallow shallow_checked)
open private scan not_accepted from Collatz.Community.Ledger.Row224LowerTwoRun
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option exponentiation.threshold 1024
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

/-- The physical height-ten class B = 69652 + 73728*t with t = 19 mod 72. -/
def Gate (k : ℕ) : Prop := k%18432=5105

instance (k : ℕ) : Decidable (Gate k) := by unfold Gate; infer_instance

theorem gate_form (k : ℕ) : Gate k ↔ ∃ v, k=241+256*(19+72*v) := by
  unfold Gate
  constructor
  · intro rem
    exact ⟨k/18432, by omega⟩
  · rintro ⟨v,rfl⟩
    omega

theorem gate_no_old_donors {k : ℕ} (gate : Gate k) : ¬Test (244+288*k) := by
  obtain ⟨v,rfl⟩ := (gate_form k).mp gate
  intro hit
  have phase := Row224InverseTerminal.test_phase hit.1
  omega

/-- The finite union of verified single-gate progressions at height ten. -/
def SingleGate (k : ℕ) : Bool :=
  if k%256=241 then
    let t := (k-241)/256
    shallow.any fun p => decide (t%(9*2^p.1)=1+9*p.2)
  else false

theorem single_gate_pay {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {k : ℕ} (hit : SingleGate k=true)
    (below : TriplingAgreementBelowWith W P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  unfold SingleGate at hit
  split at hit
  · rename_i phase
    obtain ⟨p, mem, yes⟩ := List.any_eq_true.mp hit
    let t := (k-241)/256
    have repr : k=241+256*t := by dsimp [t]; omega
    have caller : Row224Height10SingleGate.B t=244+288*k := by
      unfold Row224Height10SingleGate.B
      omega
    rw [← caller] at below ⊢
    exact Row224Height10SingleGate.callback inv p.1 p.2 t (of_decide_eq_true yes)
      ((List.all_eq_true.mp shallow_checked) p mem) below
  · contradiction

theorem gate_in_single {k : ℕ} (hit : Gate k) : SingleGate k=true := by
  obtain ⟨v,rfl⟩ := (gate_form k).mp hit
  unfold SingleGate
  have phase : (241+256*(19+72*v))%256=241 := by omega
  rw [ite_eq_left phase]
  apply List.any_eq_true.mpr
  refine ⟨(3,2),by decide,?_⟩
  apply decide_eq_true
  change ((241+256*(19+72*v)-241)/256)%72=19
  omega

/-- The exact even-gate criterion retains its previous predicates, and
uses the two-run test and the new height-ten gate only on row 224. -/
def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) → ¬Test (244+288*k) → ¬SingleGate k →
    TriplingAgreementBelowWith W P (244+288*k) → (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
    ¬accepts (82+288*h) → TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))

theorem criterion {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ n, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  rw [ExactEvenGateCriterion.criterion inv]
  constructor
  · rintro ⟨lo,mid,hi⟩
    exact ⟨fun k live old _ _ => lo k live old,mid,hi⟩
  · rintro ⟨lo,mid,hi⟩
    refine ⟨?_,mid,hi⟩
    intro k live old below
    by_cases hit : SingleGate k=true
    · exact single_gate_pay inv hit below
    by_cases donor : Test (244+288*k)
    · exact Row224LowerTwoRun.pay_test live donor inv below
    · exact lo k live old donor hit below

private def scanExact (wallet : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, x => decide (wallet≤rate*last x) && scanExact wallet n (shortcutStep x)

private theorem scan_floor {wallet n x : ℕ} (ok : scanExact wallet n x=true) :
    ∀ j<n, wallet≤rate*last (shortcutStep^[j] x) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    simp only [scanExact, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro j hj
    cases j with
    | zero => exact ok.1
    | succ j => simpa only [iterate_succ_apply] using ih ok.2 j (by omega)

theorem not_exact_of_floor {B : ℕ} (bot : Bottom B)
    (nocontact : ∀ t ≤ max 768 B.log2, EvenCoverParentDensity.contact B t=false)
    (floor : ∀ t ≤ max 768 B.log2, W B≤rate*last (shortcutStep^[t] (9*B-1))) :
    accepts B=false ∧ SeparateWalletCriterion.passes B=false := by
  have miss : accepts B=false := by
    cases hit : accepts B
    · rfl
    · exfalso
      rcases (ExactEvenGateCriterion.normal bot).mp hit with contact | pair
      · obtain ⟨t, mem, yes⟩ := List.any_eq_true.mp contact
        have bound := List.mem_range.mp mem
        rw [nocontact t (by omega)] at yes
        contradiction
      · obtain ⟨t, ht, _, price⟩ := (ExactEvenGateCriterion.arm_iff _ _).mp pair.2
        exact Nat.not_lt_of_ge (floor t ht) price
  refine ⟨miss, ?_⟩
  cases h : SeparateWalletCriterion.passes B
  · rfl
  · have yes := ExactEvenGateCriterion.before h
    rw [miss] at yes
    contradiction

theorem gate_rank {k : ℕ} (gate : Gate k) : W (244+288*k) = 81000*(244+288*k) := by
  obtain ⟨v,rfl⟩ := (gate_form k).mp gate
  let k := 241+256*(19+72*v)
  have exactHeight : ¬2^11 ∣ 56+72*k := by dsimp [k]; omega
  have no19 : ¬2^19 ∣ 56+72*k :=
    fun d => exactHeight ((by decide : (2:ℕ)^11∣2^19).trans d)
  have no39 : ¬2^39 ∣ 56+72*k :=
    fun d => no19 ((by decide : (2:ℕ)^19∣2^39).trans d)
  have phase : k%12≠9 := by dsimp [k]; omega
  change ThreeLow224RankWindow.W 1 (244+288*k) = _
  rw [scaled224 1 k no39,low224 k no19,residueRank_224,ite_eq_right phase,Nat.mul_one,← Nat.mul_assoc]

def witness : ℕ := 53*2^900-36844
def witnessIndex : ℕ := (witness-244)/288

/-- A genuine live caller in the proposed height-ten gate class. -/
theorem strict_witness :
    let k := witnessIndex
    let B := 244+288*k
    Gate k ∧ 2^10 ∣ 56+72*k ∧ ¬2^11 ∣ 56+72*k ∧
      accepts B=false ∧ SeparateWalletCriterion.passes B=false ∧ ¬Test B ∧
      W B=81000*B ∧ ∀ t ≤ max 768 B.log2, W B≤rate*last (shortcutStep^[t] (9*B-1)) := by
  let k := witnessIndex
  have form : 244+288*k = witness := by decide +kernel
  have gate : Gate k := by decide +kernel
  have rankForm : W witness = 81000*witness := form ▸ gate_rank gate
  have floor : ∀ t ≤ max 768 witness.log2,
      W witness≤rate*last (shortcutStep^[t] (9*witness-1)) := by
    rw [rankForm]
    have ok : scanExact (81000*witness) (max 768 witness.log2+1) (9*witness-1)=true := by decide +kernel
    exact fun t ht => scan_floor ok t (by omega)
  have oldMiss : EvenCoverParentDensity.Accepted witness=false := not_accepted (by decide +kernel)
  have nocontact : ∀ t ≤ max 768 witness.log2,
      EvenCoverParentDensity.contact witness t=false := by
    intro t ht
    cases h : EvenCoverParentDensity.contact witness t
    · rfl
    · have yes : EvenCoverParentDensity.Accepted witness=true :=
        Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
          ⟨t,List.mem_range.mpr (by omega),h⟩))
      rw [oldMiss] at yes
      contradiction
  obtain ⟨miss,old⟩ := not_exact_of_floor (B:=witness) (by rw [← form]; exact Or.inl (by omega))
    nocontact floor
  exact ⟨gate,by decide +kernel,by decide +kernel,form.symm ▸ miss,form.symm ▸ old,
    gate_no_old_donors gate,form.symm ▸ rankForm,form.symm ▸ floor⟩

theorem strict_gain :
    ∃ k, ¬2^19 ∣ 56+72*k ∧ accepts (244+288*k)=false ∧
      ¬Test (244+288*k) ∧ SingleGate k=true := by
  obtain ⟨gate,_,h11,miss,_,noDonor,_⟩ := strict_witness
  exact ⟨witnessIndex, fun d => h11 ((by decide : (2:ℕ)^11∣2^19).trans d),
    miss,noDonor,gate_in_single gate⟩

#print axioms strict_gain
#print axioms criterion
#print axioms strict_witness

end CollatzConjecture.Row224HeightTenExactResidual

namespace CollatzConjecture.Row224HeightTenExactResidual

open Function TriplingNineStackedThree EvenCoverActualParent
open ExactEvenGateCriterion (accepts)
open ExactEvenGatePrice (rate last)
open Row224LowerTwoRun (Test)

/-- The signed-centre orbit family yields arbitrarily large gains beyond
the exact even-gate filter and the earlier variable-height donor test. -/
theorem cofinal_gain (M : ℕ) :
    ∃ k, M<244+288*k ∧ Gate k ∧ ¬2^19 ∣ 56+72*k ∧
      accepts (244+288*k)=false ∧ ¬Test (244+288*k) ∧ SingleGate k=true := by
  obtain ⟨s, large⟩ := Row224HeightTenCofinalOrbit.cofinal M
  obtain ⟨v, shape⟩ := Row224HeightTenCofinalOrbit.progression s
  let k := 241+256*(19+72*v)
  let B := 244+288*k
  have form : Row224HeightTenCofinalOrbit.parent s=B := by dsimp [B,k]; omega
  have gate : Gate k := (gate_form k).mpr ⟨v,rfl⟩
  have lo : ¬2^19 ∣ 56+72*k := by dsimp [k]; omega
  have nc : ∀ t ≤ max 768 B.log2, EvenCoverParentDensity.contact B t=false := by
    intro t ht
    have bound := Row224HeightTenCofinalOrbit.bounds s t (form.symm ▸ ht)
    rw [form] at bound
    obtain ⟨largeUpper, _, distinct⟩ := bound
    unfold EvenCoverParentDensity.contact
    rw [decide_eq_false_iff_not]
    exact fun h => h.elim distinct (fun h => h.elim
      (fun e => (Nat.not_lt_of_ge e.2.le) largeUpper)
      (fun e => (Nat.not_lt_of_ge (e.2.le.trans (by decide))) largeUpper))
  have floor : ∀ t ≤ max 768 B.log2, W B≤rate*last (shortcutStep^[t] (9*B-1)) := by
    intro t ht
    have bound := Row224HeightTenCofinalOrbit.bounds s t (form.symm ▸ ht)
    rw [form] at bound
    obtain ⟨pos, largeUpper, _⟩ := bound
    let y := shortcutStep^[t] (9*B-1)
    have endpoint : y≤last y := by
      unfold last
      change 2<y at pos
      omega
    change W (244+288*k)≤rate*last y
    rw [gate_rank gate]
    change 81000*B≤rate*last y
    calc
      81000*B ≤ 81000*(2^64*y) := Nat.mul_le_mul_left _ largeUpper
      _ = (81000*2^64)*y := by rw [Nat.mul_assoc]
      _ ≤ rate*y := Nat.mul_le_mul_right _ (by decide +kernel)
      _ ≤ rate*last y := Nat.mul_le_mul_left _ endpoint
  have reject := not_exact_of_floor (B:=B) (Or.inl (by dsimp [B]; omega)) nc floor
  have big : M<B := form ▸ large
  exact ⟨k, big,gate,lo,reject.1,gate_no_old_donors gate,gate_in_single gate⟩

#print axioms cofinal_gain

end CollatzConjecture.Row224HeightTenExactResidual

namespace CollatzConjecture.Row224HeightTenExactResidual

open Function TriplingNineStackedThree EvenCoverActualParent
open ExactEvenGateCriterion (accepts)
open ExactEvenGatePrice (rate last)
open Row224LowerTwoRun (Test)
open private scan not_accepted from Collatz.Community.Ledger.Row224LowerTwoRun
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def survivor : ℕ := 2^835-12268
def survivorIndex : ℕ := (survivor-244)/288
def survivorParameter : ℕ := (survivor-69652)/73728

private theorem survivor_rank : W survivor=81000*survivor := by
  let k := survivorIndex
  have form : survivor=244+288*k := by decide +kernel
  have no19 : ¬2^19 ∣ 56+72*k := by decide +kernel
  have no39 : ¬2^39 ∣ 56+72*k := by decide +kernel
  rw [form]
  change ThreeLow224RankWindow.W 1 (244+288*k) = _
  rw [scaled224 1 k no39,low224 k no19,residueRank_224,
    ite_eq_right (by decide : k%12≠9),Nat.mul_one,← Nat.mul_assoc]

/-- A height-ten caller outside the exact wallet, earlier donor and
single-gate filters, and the listed dyadic and return addresses. -/
theorem survivor_facts :
    survivor=244+288*survivorIndex ∧ survivor=69652+73728*survivorParameter ∧
    2^10 ∣ 56+72*survivorIndex ∧ ¬2^11 ∣ 56+72*survivorIndex ∧
    W survivor=81000*survivor ∧ accepts survivor=false ∧
    SeparateWalletCriterion.passes survivor=false ∧ ¬Test survivor ∧
    SingleGate survivorIndex=false ∧ survivorIndex%2304≠497 ∧
    survivorIndex%1048576≠426481 ∧ survivorIndex%16777216≠15733489 ∧
    survivorParameter%2187=1399 ∧ survivorParameter%27=22 ∧ survivorParameter%9=4 := by
  have form : survivor=244+288*survivorIndex := by decide +kernel
  have floor : ∀ t ≤ max 768 survivor.log2,
      W survivor≤rate*last (shortcutStep^[t] (9*survivor-1)) := by
    rw [survivor_rank]
    have ok : scanExact (81000*survivor) (max 768 survivor.log2+1)
        (9*survivor-1)=true := by decide +kernel
    exact fun t ht => scan_floor ok t (by omega)
  have oldMiss : EvenCoverParentDensity.Accepted survivor=false :=
    not_accepted (by decide +kernel)
  have nc : ∀ t ≤ max 768 survivor.log2,
      EvenCoverParentDensity.contact survivor t=false := by
    intro t ht
    cases contact : EvenCoverParentDensity.contact survivor t
    · rfl
    · have yes : EvenCoverParentDensity.Accepted survivor=true :=
        Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
          ⟨t,List.mem_range.mpr (by omega),contact⟩))
      rw [oldMiss] at yes
      contradiction
  have bot : Bottom survivor := Or.inl (by decide +kernel)
  obtain ⟨exactMiss, sepMiss⟩ := not_exact_of_floor bot nc floor
  have noDonor : ¬Test survivor := by
    intro hit
    have h := Row224InverseTerminal.test_phase hit.1
    have n : survivor%729 ≠ 514 := by decide +kernel
    exact n h
  exact ⟨form,by decide +kernel,by decide +kernel,by decide +kernel,
    survivor_rank,exactMiss,sepMiss,noDonor,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms survivor_facts

end CollatzConjecture.Row224HeightTenExactResidual

namespace CollatzConjecture.Row224Height10Adjacent

open Function
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre

private theorem evenRun (j u : ℕ) : shortcutStep^[j] (2^j*u)=u := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, show (2:ℕ)^j*2*u=2*(2^j*u) by ring, iterate_succ_apply]
    have ev : Even (2*(2^j*u)) := ⟨2^j*u,by ring⟩
    simpa [shortcutStep,ev] using ih u

/-- No bounded bank of clocks can merge the entire translated
adjacent ray. The parameter can force an odd block against an even block. -/
theorem bounded_clocks_miss (n : ℕ) :
    ∃ v : ℕ, ∀ i≤n, ∀ j≤n,
      shortcutStep^[i] (A v) ≠ shortcutStep^[j] (A v+1) := by
  let p := 2^n
  have pp : 0<p := Nat.two_pow_pos _
  have cop : Nat.Coprime p 177147 := (by decide : Nat.Coprime 2 177147).pow_left _
  obtain ⟨r,_,pick⟩ := linear_class (a:=177147) (b:=38279) (t:=0) pp cop
  let v := r+p
  have address : v ≡ r [MOD p] := by show (r+p)%p=r%p; simp
  have hit : A v+1 ≡ 0 [MOD p] := by
    rw [show A v+1=38279+177147*v by unfold A; omega]
    exact (pick v).mpr address
  obtain ⟨u,eq⟩ := Nat.modEq_zero_iff_dvd.mp hit
  have lower : 2*p≤A v+1 := by dsimp [A,v]; omega
  have up : 1<u := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have split (k : ℕ) (hk : k≤n) : A v+1=2^k*(2^(n-k)*u) := by
    rw [eq]
    dsimp only [p]
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hk]
  refine ⟨v,?_⟩
  intro i ei j ej
  have lo : A v=2^i*(2^(n-i)*u)-1 := by
    have := split i ei
    omega
  have pu : 0<2^(n-i)*u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  rw [split j ej,evenRun,lo,run _ _ pu]
  intro e
  have pos : 1≤3^i*(2^(n-i)*u) := Nat.mul_pos (by positivity) pu
  have product : 3^i*(2^(n-i)*u)=2^(n-j)*u+1 :=
    (Nat.sub_add_cancel pos).symm.trans (congrArg (·+1) e)
  have em := congrArg (fun x : ℕ => x%u) product
  have one : 1%u=1 := Nat.mod_eq_of_lt up
  simp [← Nat.mul_assoc,Nat.add_mod,one] at em

theorem fixed_clocks_miss (i j : ℕ) :
    ∃ v : ℕ, shortcutStep^[i] (A v) ≠ shortcutStep^[j] (A v+1) := by
  obtain ⟨v,avoid⟩ := bounded_clocks_miss (max i j)
  exact ⟨v,avoid i (le_max_left i j) j (le_max_right i j)⟩

#print axioms bounded_clocks_miss

end CollatzConjecture.Row224Height10Adjacent

namespace CollatzConjecture.Row224HeightTenCriterion

open Function EvenCoverActualParent
open ExactEvenGateCriterion (accepts)
open Row224LowerTwoRun (Test)
open Row224HeightTenExactResidual (SingleGate survivor survivorIndex survivorParameter)

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

/-- Additional verified height-ten payments at the common rank. -/
def Extra (d k : ℕ) : Prop :=
  Row224HeightTenTernaryWallet.SelectedIndex k ∨ Row224HeightTenRecurrence.Selected k ∨
    Row224Height10Adjacent.Dyadic d k

instance (d k : ℕ) : Decidable (Extra d k) := by unfold Extra; infer_instance

/-- Compare the adjacent pair when its donor is admitted, use the
height-ten normal form on the other height-ten callers, and retain the
physical pair elsewhere. -/
def Target (P : ℕ → Prop) (k : ℕ) : Prop :=
  if k%2304=497 then
    let a := Row224Height10Adjacent.A (k/2304)
    P a ↔ P (a+1)
  else if k%256=241 then
    P (Row224HeightTenNormal.lower (k/256)) ↔ P (Row224HeightTenNormal.upper (k/256))
  else P (244+288*k) ↔ P (9*(244+288*k)-1)

theorem target_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ) (below : TriplingAgreementBelowWith W P (244+288*k)) :
    Target P k ↔ (P (244+288*k) ↔ P (9*(244+288*k)-1)) := by
  unfold Target
  split
  · rename_i phase
    have form : 244+288*k = Row224Height10SingleGate.B (1+9*(k/2304)) := by
      unfold Row224Height10SingleGate.B
      omega
    rw [form] at below ⊢
    exact (Row224Height10Adjacent.callback_iff_adjacent hp _ below).symm
  · split
    · rename_i phase
      have form : 244+288*k = Row224HeightTenNormal.parent (k/256) := by
        unfold Row224HeightTenNormal.parent
        omega
      rw [form]
      exact (Row224HeightTenNormal.callback_iff hp _).symm
    · rfl

/-- Exactly the preceding residual, with the three additional certificates
removed and the surviving row-224 callbacks in their applicable normal form. -/
def Remaining (d : ℕ) (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) → ¬Test (244+288*k) →
    ¬SingleGate k → ¬Extra d k → TriplingAgreementBelowWith W P (244+288*k) → Target P k) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
    ¬accepts (82+288*h) → TriplingAgreementBelowWith W P (82+288*h) →
      (P (82+288*h) ↔ P (9*(82+288*h)-1)))

theorem criterion (d : ℕ) {P : ℕ→Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ n, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining d P := by
  rw [Row224HeightTenExactResidual.criterion hp]
  constructor
  · rintro ⟨lo,mid,hi⟩
    refine ⟨?_,mid,hi⟩
    intro k guard wallet donor single _ below
    exact (target_iff hp k below).mpr (lo k guard wallet donor single below)
  · rintro ⟨lo,mid,hi⟩
    refine ⟨?_,mid,hi⟩
    intro k guard wallet donor single below
    by_cases hit : Extra d k
    · rcases hit with ternary | recurrence | dyadic
      · exact Row224HeightTenTernaryWallet.callback_index hp k ternary below
      · exact Row224HeightTenRecurrence.callback_W1 hp k recurrence below
      · exact Row224Height10Adjacent.dyadic_paid hp d k dyadic below
    · exact (target_iff hp k below).mp (lo k guard wallet donor single hit below)

/-- Collatz convergence is equivalent to the remaining comparisons at the
same rank and the chosen dyadic chart depth. -/
theorem collatz_iff_remaining (d : ℕ) :
    (∀ n, 0<n → ReachesOne n) ↔ Remaining d ReachesOne := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  constructor
  · intro global
    apply (criterion d inv).mp
    intro n hn _
    exact iff_of_true (global n hn) (global (9*n-1) (by omega))
  · intro residual n hn
    have agreement := (criterion d inv).mpr residual
    exact TriplingNineStackedThree.collatz_of
      (fun b pos unit _ _ _ => agreement b pos unit) n hn

/-- The same explicit height-ten parent stays in the obligation for
every dyadic search depth. -/
theorem survivor_remaining (d : ℕ) :
    let k := survivorIndex
    let B := 244+288*k
    ¬2^19 ∣ 56+72*k ∧ accepts B=false ∧ ¬Test B ∧ SingleGate k=false ∧ ¬Extra d k := by
  obtain ⟨form, _, _, exactHeight, _, wallet, _, donor, single, noAdjacent,
    noReturn12, noReturn16, _, _, _⟩ := Row224HeightTenExactResidual.survivor_facts
  have low : ¬2^19 ∣ 56+72*survivorIndex := fun h =>
    exactHeight ((by decide : (2:ℕ)^11∣2^19).trans h)
  have noTernary : ¬Row224HeightTenTernaryWallet.SelectedIndex survivorIndex := by decide +kernel
  have noExtra : ¬Extra d survivorIndex := by
    rintro (ternary | recurrence | dyadic)
    · exact noTernary ternary
    · exact recurrence.elim noReturn12 noReturn16
    · exact noAdjacent dyadic.1
  exact ⟨low,form ▸ wallet,form ▸ donor,single,noExtra⟩

#print axioms criterion
#print axioms collatz_iff_remaining
#print axioms survivor_remaining

end CollatzConjecture.Row224HeightTenCriterion
