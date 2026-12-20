import Collatz.Community.Ledger.TriplingPhysical214UpperCrestDrop
import Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval

/-! Row 13 may reach a funded 8571 receiver after any ordinary prefix extending its two odd steps. -/
namespace CollatzConjecture.TriplingPhysical214Row13Receiver
open Function TriplingOneFamilySourceExcision TriplingOneFamilyWitnessRecord TriplingBinarySurvivalRays
open TriplingPhysical214UpperCrestDrop TriplingOneFamilyMixed214Interval
open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private failure_smaller support_floor from Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval

abbrev parent (k : ℕ) : ℕ := 10+144*k
abbrev coordinate (k : ℕ) : ℕ := 17+243*k

/-- A row-13 source prefix, followed by an odd run and a halving run. -/
structure Route (n B C : ℕ) where
  r : ℕ
  X : ℕ
  d : ℕ
  z : ℕ
  t : ℕ
  source : n=4*B-1
  two : 2≤r
  run : shortcutStep^[r] n=X
  crest : X+1=2^d*z
  landing : 3^d*z-1=2^t*(9*C-1)

private theorem even_run (t x : ℕ) : shortcutStep^[t] (2^t*x)=x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have double (a : ℕ) : shortcutStep (2*a)=a := by
      rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]; omega
    rw [pow_succ',Nat.mul_assoc,iterate_succ_apply,double,ih]

/-- Removing the two initial odd steps gives this exact forward clock between physical uppers. -/
theorem upper_iterate {n B C : ℕ} (v : Route n B C) (bp : 0<B) :
    shortcutStep^[v.r-2+v.d+v.t] (9*B-1)=9*C-1 := by
  have first : shortcutStep^[2] n=9*B-1 := v.source ▸ adaptive_odd_shift 2 B bp
  have tailRun : shortcutStep^[v.r-2] (9*B-1)=v.X := by
    rw [←first,←iterate_add_apply,Nat.sub_add_cancel v.two]; exact v.run
  have cz := v.crest
  have zp : 0<v.z := Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.mul_zero] at cz; exact Nat.succ_ne_zero _ cz)
  have shift : v.X=2^v.d*v.z-1 := by rw [←cz,Nat.add_sub_cancel]
  rw [show v.r-2+v.d+v.t=v.t+(v.d+(v.r-2)) by ac_rfl,iterate_add_apply,iterate_add_apply,
    tailRun,shift,adaptive_odd_shift v.d v.z zp,v.landing,even_run]

/-- At a physical receiver the displayed quotient is exact. -/
theorem receiver_parent {F l : ℕ} (coord : F=coordinate l) : (16*F-2)/27=parent l := by
  rw [coord]; dsimp only [coordinate,parent]; omega

structure SourceExit (P : ℕ → Prop) (n B y : ℕ) : Prop where
  positive : 0<y
  tariff : 196609*y<B
  quotient : y<B/196609
  source_label : P n ↔ P y
  upper_label : P (9*B-1) ↔ P y

private theorem floor_price {l b B : ℕ} (shape : coordinate l=2^83*b)
    (smaller : parent l<B) (bp : 0<b) : 2^64*b-1<B/196609 := by
  have half (x : ℕ) (h : 2*x=coordinate l) : x≤parent l := by
    clear * - h; dsimp only [coordinate,parent] at h ⊢; omega
  have fits : 2^64*b*196609≤B := calc
    2^64*b*196609 ≤ 2^64*b*2^18 := Nat.mul_le_mul_left _ (by decide)
    _ = 2^82*b := by rw [Nat.mul_right_comm,←pow_add]
    _ ≤ parent l := half _ (by rw [shape,←Nat.mul_assoc,show 2*(2:ℕ)^82=2^83 by decide])
    _ ≤ B := smaller.le
  exact (Nat.sub_lt (Nat.mul_pos (by decide : 0<2^64) bp) Nat.zero_lt_one).trans_le
    ((Nat.le_div_iff_mul_le (by decide : 0<196609)).mpr fits)

/-- The concrete affordable endpoint labels both the original source and its first physical upper. -/
theorem source_8571 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {n B l b q : ℕ} (v : Route n B (parent l)) (shape : coordinate l=2^83*b)
    (phase : 3^64*b=8571+2^104*q) (smaller : parent l<B) :
    SourceExit P n B (2^64*b-1) := by
  have bp : 0<B := (show 0<parent l by dsimp only [parent]; positivity).trans smaller
  have pos : 0<b := Nat.pos_of_ne_zero (by rintro rfl; simp [coordinate] at shape)
  have recv := upper8571 hp l 83 b q (by decide) pos shape phase
  have path := (iter_label hp (upper_iterate v bp)).trans recv.2.2
  have entry : shortcutStep^[2] n=9*B-1 := v.source ▸ adaptive_odd_shift 2 B bp
  exact ⟨recv.1,recv.2.1.trans smaller,floor_price shape smaller pos,(iter_label hp entry).trans path,path⟩

theorem SourceExit.smaller {P : ℕ → Prop} {n B y : ℕ} (e : SourceExit P n B y)
    (org : n=4*B-1) : Smaller P n :=
  ⟨y,e.positive,by have h:=e.tariff; clear * - org h; omega,e.source_label⟩

/-- Both physical labels are normalized inside the one original interval at B. -/
theorem original_labels {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {n k l b q : ℕ} (v : Route n (parent k) (parent l)) (lower : 2^83∣coordinate k)
    (shape : coordinate l=2^83*b) (phase : 3^64*b=8571+2^104*q) (smaller : parent l<parent k)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (parent k)) :
    (P (parent k) ↔ P 1) ∧ (P (9*parent k-1) ↔ P 1) ∧ Comparison P (parent k) := by
  have segment (x : ℕ) (positive : 0<x) (price : 196609*x<parent k) : P x ↔ P 1 :=
    initial_interval step (failure_smaller hp) budget (fun _ h => h) below
      (price.le.trans (support_floor _ (parent k))) x positive le_rfl
  obtain ⟨a,scale⟩ := lower
  have low := lower_forty hp scale
  have lowerLabel := low.1.trans (segment _ (Nat.le_add_right 1 _) low.2)
  have upper := source_8571 hp v shape phase smaller
  have upperLabel := upper.upper_label.trans (segment _ upper.positive upper.tariff)
  exact ⟨lowerLabel,upperLabel,lowerLabel.trans upperLabel.symm⟩

#print axioms upper_iterate
#print axioms receiver_parent
#print axioms source_8571
#print axioms SourceExit.smaller
#print axioms original_labels
end CollatzConjecture.TriplingPhysical214Row13Receiver
