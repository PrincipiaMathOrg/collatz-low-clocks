import Collatz.Community.Ledger.Row314ExceptionalBatchFloor
import Collatz.Community.Ledger.Row314ExceptionalMenuShieldFree
import Collatz.Community.Ledger.Row314ExceptionalMenuShieldClosure
import Collatz.Community.Ledger.Row314P2ShieldFree
import Collatz.Community.Ledger.Row314H17ShieldFree
import Collatz.Community.Ledger.Row314GraphModularAvoid

/-! The 23 literal helper lines of n-0e5ce419b2. Check both meetings, with
the direction recorded in each row, and the stock comparison on any
legal 1 mod 9 helper. This file concerns the list, not completeness of a
search for meetings. -/
namespace CollatzConjecture.Row314ExceptionalMenuTerms
open Row314GraphModularAvoid (Ray)
open Row314BatchPointed (Discounted weight)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (fee)
open Row314OwnOneFullGradeTable (grade)
open Row314CommonRank (parent)
open ThreeRow224Price (Live)
open private join_eq from Collatz.Community.Ledger.Row314PublicPairedContacts
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine
open private ordinary_price shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
set_option maxRecDepth 60000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 4096

def B : TriplingLowerAffineForm := ⟨16126576134864274,16231265527136256⟩

structure Entry where
  line : Ray
  crossed : Bool
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ

def entries : List Entry := [
  ⟨(3583683585525394,3606947894919168),true,36,37,30,31⟩,
  ⟨(6370993040934034,6412351813189632),true,8,13,30,35⟩,
  ⟨(611615331929666962,615585774066204672),true,34,44,15,25⟩,
  ⟨(15101613134065810,15199648742375424),true,17,28,15,26⟩,
  ⟨(1449754860870319762,1459166279268040704),false,34,50,17,33⟩,
  ⟨(161083873430035858,162129586585337856),false,36,52,30,46⟩,
  ⟨(23196077773925153554,23346660468288651264),true,34,54,30,50⟩,
  ⟨(3436455966507434194,3458764513820540928),false,36,58,30,52⟩,
  ⟨(92784311095700590354,93386641873154605056),true,34,56,15,37⟩,
  ⟨(61856207397133679314,62257761248769736704),true,34,57,15,38⟩,
  ⟨(54983295464118894226,55340232221128654848),false,8,34,11,37⟩,
  ⟨(109966590928237735570,110680464442257309696),true,34,61,15,42⟩,
  ⟨(1319599091138854691026,1328165573307087716352),true,36,65,30,59⟩,
  ⟨(3958797273416558492050,3984496719921263149056),false,34,63,15,44⟩,
  ⟨(7917594546833117070994,7968993439842526298112),true,34,64,15,45⟩,
  ⟨(879732727425901884562,885443715538058477568),true,34,64,15,45⟩,
  ⟨(879732727425902117266,885443715538058477568),true,34,64,30,60⟩,
  ⟨(3518930909703607540114,3541774862152233910272),true,34,66,15,47⟩,
  ⟨(3518930909703608469970,3541774862152233910272),true,34,66,30,62⟩,
  ⟨(7037861819407215073234,7083549724304467820544),false,34,67,15,48⟩,
  ⟨(7037861819407215079954,7083549724304467820544),true,34,67,15,48⟩,
  ⟨(7037861819407215164818,7083549724304467820544),true,34,67,15,48⟩,
  ⟨(7037861819407215174034,7083549724304467820544),true,34,67,15,48⟩]

def forms : List Ray := entries.map Entry.line
def atW (r : Ray) (w : ℕ) := r.1+r.2*w
def Entry.form (e : Entry) : TriplingLowerAffineForm := ⟨e.line.1,e.line.2⟩

theorem count : forms.length = 23 ∧ forms.Nodup := by decide +kernel

def Meets (e : Entry) : Prop :=
  e.i ≤ 68 ∧ e.j ≤ 68 ∧ e.k ≤ 68 ∧ e.l ≤ 68 ∧
  0 < e.line.1 ∧ 0 < e.line.2 ∧ 3 ∣ e.line.2 ∧
  e.line.1 ≤ 2^30 * 16126576134864274 ∧ e.line.2 ≤ 2^30 * 16231265527136256 ∧
  B.Joins (if e.crossed then e.form.upper else e.form) e.i e.j ∧
  B.upper.Joins (if e.crossed then e.form else e.form.upper) e.k e.l
instance (e : Entry) : Decidable (Meets e) := by unfold Meets; infer_instance

private theorem contactCheck : entries.all (fun e => decide (Meets e)) = true := by
  decide +kernel

theorem checked {e : Entry} (mem : e ∈ entries) : Meets e :=
  of_decide_eq_true (List.all_eq_true.mp contactCheck e mem)

theorem contacts {e : Entry} (mem : e ∈ entries) (w : ℕ) :
    shortcutStep^[e.i] (B.value w) =
      shortcutStep^[e.j] (if e.crossed then 9 * atW e.line w - 1 else atW e.line w) ∧
    shortcutStep^[e.k] (9 * B.value w - 1) =
      shortcutStep^[e.l] (if e.crossed then atW e.line w else 9 * atW e.line w - 1) := by
  obtain ⟨_,_,_,_,pos,_,_,_,_,low,high⟩ := checked mem
  have p : 0 < e.form.seed := pos
  have a := join_eq low w
  have b := join_eq high w
  rw [upper_value (show 0 < B.seed by decide)] at b
  by_cases test : e.crossed = true
  · simp only [if_pos test] at a b ⊢
    rw [upper_value p] at a
    exact ⟨a,b⟩
  · simp only [if_neg test] at a b ⊢
    rw [upper_value p] at b
    exact ⟨a,b⟩

/-- Includes the smaller C and d1 rays (the first two cases), P2 (fourth),
and all the more expensive lines, for every parameter. -/
theorem no_shield {r : Ray} (mem : r ∈ forms) (w : ℕ) : ¬ Shield (atW r w) := by
  simp only [forms,entries,List.map_cons,List.map_nil,List.mem_cons,
    List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Row314ExceptionalMenuShieldFree.not_shield_form0 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form1 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form2 w
  · exact Row314P2ShieldFree.not_shield w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form4 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form5 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form6 w
  · exact Row314ExceptionalMenuShieldClosure.not_shield_form7 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form8 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form9 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form10 w
  · exact Row314H17ShieldFree.not_shield w
  · exact Row314ExceptionalMenuShieldClosure.not_shield_form12 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form13 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form14 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form15 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form16 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form17 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form18 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form19 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form20 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form21 w
  · exact Row314ExceptionalMenuShieldFree.not_shield_form22 w

def Geometry (r : Ray) : Prop :=
  r.1 % 64 = 18 ∧ r.2 % 64 = 0 ∧ 16126576134864274 ≤ 5*r.1 ∧ 16231265527136256 ≤ 5*r.2
instance (r : Ray) : Decidable (Geometry r) := by unfold Geometry; infer_instance

private theorem geometryCheck : forms.all (fun r => decide (Geometry r)) = true := by
  decide +kernel

theorem physical {r : Ray} (mem : r ∈ forms) (w : ℕ)
    (legal : atW r w % 9 = 1) : atW r w % 576 = 82 ∧ B.value w ≤ 5 * atW r w := by
  obtain ⟨base,step,small,rate⟩ : Geometry r :=
    of_decide_eq_true (List.all_eq_true.mp geometryCheck r mem)
  have rem : atW r w % 64 = 18 := by
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero step
    unfold atW
    rw [hq,Nat.mul_assoc,Nat.add_mul_mod_self_left,base]
  constructor
  · have decomp := Nat.mod_add_div (atW r w) 64
    have k : atW r w / 64 % 9 = 1 := by omega
    omega
  · change 16126576134864274 + 16231265527136256*w ≤ 5*(r.1+r.2*w)
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_le_add small (Nat.mul_le_mul_right _ rate)

theorem buyer_price (w : ℕ) :
    weight (B.value w) = Row314CostedPointed.K * (2^30 * B.value w) := by
  have link : B.value w = Row314BatchCrossedShield.buyer (Row314ExceptionalBatchFloor.u w) :=
    Row314ExceptionalBatchFloor.source_eq w
  rw [link,ordinary_price (Row314WideBatchFrontier.unmarked _),
    shield_stock (by change (1069882424722+5566277615616*Row314ExceptionalBatchFloor.u w)%576=82; omega)
      (Row314ExceptionalBatchFloor.caller_shield w)]

theorem unshielded_price {x : ℕ} (phase : x%576=82)
    (ordinary : ¬ Discounted x) (free : ¬ Shield x) :
    Row314CostedPointed.K*(2^96*x) ≤ weight x := by
  have addr : x=parent (2*(x/576)) := by unfold parent; omega
  have live : Live x := by
    rw [addr]
    exact Row314OwnOneTwinVariableClock.own1_live (by omega)
  have rate : 2^96 ≤ fee x := by
    unfold fee
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_grade grade phase free]
    unfold Row314FootRank.factor
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [ordinary_price ordinary]
  change _ ≤ Row314CostedPointed.K * ThreeRow314Price.weight ThreeRow224Closed.scale fee
    (Row314TariffBottom.ceiling Row314FootRank.high) x
  rw [ThreeRow314Price.at_open314 live (by omega)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ rate)

theorem too_costly {r : Ray} (mem : r ∈ forms) (w : ℕ)
    (legal : atW r w % 9 = 1) (ordinary : ¬ Discounted (atW r w)) :
    weight (B.value w) < weight (atW r w) := by
  obtain ⟨phase,size⟩ := physical mem w legal
  have pos : 0 < atW r w := by omega
  have lt : 2^30 * B.value w < 2^96 * atW r w := by omega
  rw [buyer_price]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _))
    (unshielded_price phase ordinary (no_shield mem w))

#print axioms count
#print axioms contacts
#print axioms no_shield
#print axioms too_costly
end CollatzConjecture.Row314ExceptionalMenuTerms
