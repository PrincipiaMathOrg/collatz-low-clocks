import Collatz.Ledger.PowerOwnerShift

/-!
# The largest set of terminals supported by the ordinary price rule

A restored terminal has to satisfy a stock payment certificate and
remain strictly cheaper at every physical height-five owner. The second
test has a precise geometric complement with just two thresholds.
-/
namespace CollatzConjecture.PowerOwnerRelease
open PowerOwnerTariff (Affordable Covered Changed weight)
open PowerTariffPaths (Funded)
open Row314CommonRank (Guard Below parent)
open Row314CostedPointed (terminal K)
open Row314OwnerFloorDiscount (Floor)
open Row314NestedSiblingRule (Base)
open Row314BatchRetainedShield (stock)
open Row314CriticalOriginal (old L original_distinct)
open Row314CriticalTransfer (Active Link Valid)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314ResidualBuyerRank (Source)
open PowerThreadPair (Marked)
open ThreeLowPairRank (Q)
open private stock_floor from Collatz.Ledger.Row314BatchFloorDoubling
open private oneLower from Collatz.Ledger.Row314BatchSiblingCircuits
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 36000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 8192

variable {h b d : ℕ} {X : ℕ → Prop}

def Fits (b : ℕ) : Prop :=
  ∀ h, Guard h → Base Extra h → h%8=7 → terminal h b → 2^30*b<stock (parent h)

def Obstruction (b : ℕ) : Prop :=
  ∃ h, Guard h ∧ Base Extra h ∧ h%8=7 ∧ terminal h b ∧
    ((Floor (parent h) ∧ parent h≤2^30*b) ∨
      (¬Floor (parent h) ∧ 2^35*parent h≤b))

theorem floor_price (base : Base Extra h) (five : h%8=7) (low : Floor (parent h)) :
    stock (parent h)=parent h := by
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := base.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  exact stock_floor (by unfold parent;omega) nr low

theorem obstruction_iff (b : ℕ) : Obstruction b ↔ ¬Fits b := by
  constructor
  · rintro ⟨h,gd,base,five,term,alt⟩ ok
    have price:=ok h gd base five term
    rcases alt with ⟨low,size⟩|⟨high,size⟩
    · rw [floor_price base five low] at price
      exact (not_lt_of_ge size) price
    rw [PowerDepth13Both.owner_stock gd base five high] at price
    omega
  intro off
  by_contra none
  apply off
  intro h gd base five term
  by_contra! lim
  apply none
  refine ⟨h,gd,base,five,term,?_⟩
  by_cases low : Floor (parent h)
  · rw [floor_price base five low] at lim
    exact .inl ⟨low,lim⟩
  rw [PowerDepth13Both.owner_stock gd base five low] at lim
  exact .inr ⟨low,by omega⟩

def AtStock (b : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Row314CriticalTransfer.Inv P →
    (∀ d, 0<d → d%9=1 → stock d < 2^30*b → Q P d) → Q P b

theorem sufficient (p : AtStock b) : Funded b := by
  intro W lim large P inv low
  apply p P inv
  intro c cp cu lt
  apply low c cp cu
  apply lt_of_lt_of_le _ large
  apply lt_of_le_of_lt (lim c)
  rw [L,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _)

theorem exact_budget (one : b%576=82) : Funded b ↔ AtStock b := by
  refine ⟨?_,sufficient⟩
  intro f P inv low
  let W := fun c => K*min (stock c) (2^30*b)
  have bound : ∀ d, W d≤K*stock d :=
    fun d => Nat.mul_le_mul_left K (min_le_left _ _)
  have eq : W b=L*b := by
    unfold W
    rw [min_eq_right (oneLower _ one),L,Nat.mul_assoc]
  apply f W bound eq.ge P inv
  intro c cp cu lt
  apply low c cp cu
  by_contra! costly
  unfold W at lt
  rw [min_eq_right (oneLower _ one),min_eq_right costly] at lt
  exact (lt_irrefl _ lt)

def Eligible (b : ℕ) := Fits b ∧ Funded b
noncomputable abbrev price := weight Eligible

theorem affordable : Affordable Eligible := fun h _ gd base five term ok =>
  ok.1 h gd base five term

theorem covered : Covered Eligible := fun _ ok _ => ok.2

theorem largest (a : Affordable X) (c : Covered X) (m : Marked b) (x : X b) :
    Eligible b := ⟨fun h gd base five term => a h b gd base five term x,c b x m⟩

theorem distinct : Row314CriticalTransfer.Distinct price :=
  PowerOwnerTariff.distinct affordable

theorem paid (ok : Eligible b) (one : b%576=82) {P : ℕ → Prop}
    (inv : Row314CriticalTransfer.Inv P) : Below price P b → Q P b := by
  have high : L*b≤price b := by
    by_cases m : Marked b
    · exact (PowerOwnerTariff.raised (X:=Eligible) ⟨ok,m⟩).ge
    rw [price,PowerOwnerTariff.unchanged m,L,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (oneLower _ one)
  exact ok.2 price (PowerOwnerTariff.ceiling Eligible) high _ inv

def Stalled (b : ℕ) :=
  (¬AtStock b ∧ (Marked b ∨ Shield b)) ∨
   (Marked b ∧ AtStock b ∧ Obstruction b)

theorem stalls (act : Active price b) : Stalled b := by
  obtain ⟨h,rfl,_,cb⟩:=PowerOwnerTariff.callback affordable act
  have one := (Row314CostedPointed.only_height_one cb).1
  have fund := exact_budget one
  obtain ⟨_,P,inv,low,bad⟩:=act
  by_cases m : Marked (parent h)
  · by_cases hit : AtStock (parent h)
    · refine .inr ⟨m,hit,(obstruction_iff _).mpr ?_⟩
      exact fun fits => bad (paid ⟨fits,fund.mpr hit⟩ one inv low)
    exact .inl ⟨hit,.inl m⟩
  have held : Shield (parent h) := by
    rcases (cb.resolve_right m).1.1 with ⟨_,held⟩|⟨five,_⟩
    · exact held
    unfold parent at one
    omega
  have high : L*parent h≤price (parent h) := by
    rw [price,PowerOwnerTariff.kept (fun q => m q.2),Row314CriticalOriginal.at_shield one held m]
  exact .inl ⟨fun hit => bad ((fund.mpr hit) _ (PowerOwnerTariff.ceiling _) high P inv low),.inr held⟩

#print axioms obstruction_iff
#print axioms sufficient
#print axioms exact_budget
#print axioms largest
#print axioms distinct
#print axioms paid
#print axioms stalls
end CollatzConjecture.PowerOwnerRelease
