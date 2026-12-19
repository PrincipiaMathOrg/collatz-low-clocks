import Collatz.Community.Ledger.PowerThreadOffsets

/-!
# A ternary purchase on height one and a general Floor criterion

A synchronized owner must be evaluated at the exact same gate parameter.
The registered start can be a period higher than its normalized residue.
Here the last three comparisons of an eight-hop path have that owner
evidence, and each price is checked at the outermost caller.
-/
namespace CollatzConjecture.PowerThreadTernary
open Function
open ThreeLowPairRank (Q)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Source rank Purchased)
open ThreeHeightSixGateCertificates (Form Gate value Avoids endpoint upper)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314FootCallerCheap (Paired)
open Row314FootRank (CompanionBook Foot)
open Row314BatchRetainedShield (stock K)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open AffineHelperChain (Hop Chain)
open PowerThreadPair (Marked live)
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 500

variable {P : ℕ → Prop} {b f g w : Form} {n t : ℕ}

/-- Every value of f sits on the congruence class of g. -/
def Aligned (f g : Form) :=
  f.constant%g.slope=g.constant%g.slope ∧ f.slope%g.slope=0
instance (f g : Form) : Decidable (Aligned f g) := by unfold Aligned;infer_instance

theorem align (h : Aligned f g) (t : ℕ) :
    value f t%g.slope=g.constant%g.slope := mod_val _ t _ _ h.1 h.2

def sub (f w : Form) : Form := ⟨value f w.constant,f.slope*w.slope⟩

theorem sub_value (f w : Form) (t : ℕ) :
    value (sub f w) t=value f (value w t) := by unfold value sub;dsimp;unfold value;ring

structure Token where
  hop : Hop
  duty : ∀ t, Floor LowDonors (value hop.form t)

def joint {rs : List Receipt} (p : PathData rs) (i : ℕ) (hi : i< rs.length)
    (f : Form) (back : Bool) (k : ℕ)
    (ok : Aligned f (rs[i]'hi).gate.form) : Token :=
  ⟨⟨f,back,k,k⟩,fun t =>
    .inl (.inr (.inl ⟨rs,p,_,List.getElem_mem ..,align ok t⟩))⟩

theorem foot {gs : List Gate} (book : CompanionBook gs) (i : ℕ) (hi : i< gs.length)
    (ok : Aligned f (gs[i]'hi).form) (t : ℕ) : Foot (value f t) :=
  ⟨gs,book,_,List.getElem_mem ..,align ok t⟩

def paired {gs ys : List Gate} (p : Paired f gs) (i : ℕ) (hi : i< gs.length)
    (w : Form) (book : CompanionBook ys) (j : ℕ) (hj : j< ys.length)
    (back : Bool) (k : ℕ) (ok : Aligned (sub f w) (ys[j]'hj).form) : Token := by
  refine ⟨⟨sub (gs[i]'hi).form w,back,k,k⟩,?_⟩
  intro t
  have z:=foot book j hj ok t
  rw [sub_value] at z
  refine .inl (.inl ⟨f,gs,p,gs[i]'hi,List.getElem_mem ..,value w t,z,?_⟩)
  exact sub_value _ _ _

theorem floor {c : ℕ} (five : c%2304=2098) (lo : Floor LowDonors c)
    (safe : c%9437184≠6010930) : stock c=c := by
  have good : ¬Row314OwnThreeFourFive.Raised c := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  have low := lo
  have keep : Keep c :=
    (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mpr (.inl low)
  change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ _ = _
  rw [ThreeRow314Price.at_open314 (live five) (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega),
    Row314StratifiedPrice.at_floor _ five good keep low, one_mul]

theorem price {b c : ℕ} (off : ¬Marked b) (one : b%576=82)
    (five : c%2304=2098) (lo : Floor LowDonors c) (safe : c%9437184≠6010930)
    (lim : c<2^30*b) : old c< old b := by
  classical
  have eq : old b=K*stock b := Row314CostlyTerminalLift.at_retained off
  have low:=oneLower b one
  have fine : stock c< stock b := by rw [floor five lo safe];exact lim.trans_le low
  rw [eq]
  exact lt_of_le_of_lt (Row314BatchMixedPrice.ceiling Extra _)
    (Nat.mul_lt_mul_of_pos_left fine (Nat.succ_pos _))

def Fits (b : Form) (r : Token) :=
  r.hop.form.constant%2304=2098 ∧ r.hop.form.slope%2304=0 ∧
  Avoids r.hop.form.constant r.hop.form.slope 9437184 6010930 ∧
  r.hop.form.constant<2^30*b.constant ∧ r.hop.form.slope≤2^30*b.slope

instance (b : Form) (r : Token) : Decidable (Fits b r) := by unfold Fits;infer_instance

def path (b : Form) (k l : ℕ) (rs : List Token) : Chain :=
  ⟨b,k,rs.map Token.hop,l⟩

def Route (b : Form) (k l : ℕ) (rs : List Token) :=
  (path b k l rs).Valid ∧ (rs.all fun r => decide (Fits b r))=true

instance (b : Form) (k l : ℕ) (rs : List Token) : Decidable (Route b k l rs) := by
  unfold Route;infer_instance

theorem charge {r : Token} (ok : r.hop.Valid) (fit : Fits b r)
    (one : value b n%576=82) (off : ¬Marked (value b n)) :
    0< value r.hop.form n ∧ value r.hop.form n%9=1 ∧ old (value r.hop.form n)< old (value b n) := by
  obtain ⟨lo,flat,safe,lt,le⟩:=fit
  have five:=mod_val _ n _ _ lo flat
  have small : value r.hop.form n<2^30*value b n := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right n le)
  exact ⟨ok.1.trans_le (Nat.le_add_right ..),by omega,
    price off one five (r.duty n) (avoids_at safe n) small⟩

theorem literal {k l : ℕ} {rs : List Token} (ok : Route b k l rs)
    (one : value b n%576=82) (off : ¬Marked (value b n)) :
    Row314CertifiedBudgetRank.Supports old (value b n) (old (value b n)) := by
  intro P inv hyp
  refine Chain.pay (W:=old) inv ok.1 n ?_ hyp
  intro h hm
  have valid : h.Valid := of_decide_eq_true (List.all_eq_true.mp ok.1.2.2.2.1 h hm)
  change h ∈ rs.map Token.hop at hm
  obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hm
  exact charge valid (of_decide_eq_true (List.all_eq_true.mp ok.2 r hr)) one off

def first : Form := ⟨311652537282330706,554652776685109248⟩

def firstList : List Token := [
  joint .b13824_11442Path 10 (by decide) ⟨14689025573037378597457714,26142282979403407520956416⟩ true 67 (by decide +kernel),
  joint .b13824_11442Path 11 (by decide) ⟨4896341857679126199153202,8714094326467802506985472⟩ false 67 (by decide +kernel),
  joint .b13824_11442Path 12 (by decide) ⟨408028488139927183262770,726174527205650208915456⟩ true 65 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨293449163223465217509951538,522255954073519803473068032⟩ false 84 (by decide +kernel),
  joint .b41472_22194Path 0 (by decide) ⟨24454096935288768122980402,43521329506126650289422336⟩ true 82 (by decide +kernel),
  paired .of729_600 0 (by decide) ⟨2334757737006724457,4155203974946881536⟩
      .of81_28 0 (by decide) true 68 (by decide +kernel),
  paired .of6561_3669 0 (by decide) ⟨5693663129417403,10133099161583616⟩
      .of81_73 0 (by decide) false 82 (by decide +kernel),
  paired .of729_114 0 (by decide) ⟨1295624676560760502,2305843009213693952⟩
      .of81_73 0 (by decide) false 83 (by decide +kernel)]

theorem firstValid : Route first 32 32 firstList := by decide +kernel

def Covered (c : ℕ) :=
  c%576=82 ∧ ¬Marked c ∧ ∃ (b : Form) (n k l : ℕ) (rs : List Token),
    0< b.slope ∧ c=value b n ∧ Route b k l rs

theorem paid {c : ℕ} (p : Covered c) :
    Row314CertifiedBudgetRank.Supports previous c (previous c) := by
  obtain ⟨one,off,b,n,k,l,rs,_,rfl,ok⟩:=p
  exact fun P inv => (Row314PrepaidRank.step_iff inv _).mp (literal ok one off P inv)

theorem use_covered {c : ℕ} (p : Covered c)
    (inv : ∀ z, P z ↔ P (shortcutStep z)) : Below rank P c → Q P c :=
  (Row314CertifiedBudgetRank.step_iff (W:=previous) (M:=fun c => ¬Row314ResidualBuyerRank.Live c)
    inv _).mp (paid p P inv)

theorem first_value (n : ℕ) : value first n=PowerThreadPair.ray (1+3*n) := by
  unfold value first PowerThreadPair.ray
  dsimp
  omega

theorem first_covered (n : ℕ) : Covered (value first n) := by
  refine ⟨by unfold value first;dsimp;omega,?_,first,n,32,32,firstList,by decide,rfl,firstValid⟩
  rw [first_value]
  exact PowerThreadPair.free _

theorem third {v : ℕ} (r : v%3=1) : Covered (PowerThreadPair.ray v) := by
  have e:=first_covered (v/3)
  rwa [first_value,show 1+3*(v/3)=v by omega] at e

theorem wide {n : ℕ} (r : n%27=15) : Covered (value PowerThreadOffsets.B n) := by
  have e:=third (v:=1+3*(n/27)) (by omega)
  rwa [(PowerThreadOffsets.embeds _).1,show 6+9*(1+3*(n/27))=n by omega] at e

theorem overlap (v : ℕ) :
    PowerThreadOffsets.Cut (PowerThreadPair.ray v) ↔ v%16=10 := by
  rw [(PowerThreadOffsets.embeds v).1]
  constructor
  · rintro ⟨t,h⟩
    have m : 6+9*v=16*t :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0< PowerThreadOffsets.B.slope)
        (Nat.add_left_cancel (show PowerThreadOffsets.B.constant+PowerThreadOffsets.B.slope*(6+9*v)=
          PowerThreadOffsets.B.constant+PowerThreadOffsets.B.slope*(16*t) from h))
    omega
  intro q
  exact ⟨6+9*(v/16),by rw [show 6+9*v=16*(6+9*(v/16)) by omega]⟩

def Cut (c : ℕ) := PowerThreadOffsets.Cut c ∨ Covered c

theorem original {v : ℕ} (r : v%16=10 ∨ v%3=1) :
    Cut (PowerThreadPair.ray v) :=
  r.imp (overlap _).mpr third

theorem apply_cut {c : ℕ} (p : Cut c)
    (inv : ∀ z, P z ↔ P (shortcutStep z)) : Below rank P c → Q P c := by
  rcases p with ⟨t,rfl⟩|h
  · exact PowerThreadOffsets.entire t inv
  exact use_covered h inv

open Row314Ray40Expanded (caller)
def Remaining (P : ℕ → Prop) :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h=value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    ¬Cut (parent h) → Below rank P (parent h) → Q P (parent h)

theorem remaining (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    PowerThreadOffsets.Remaining P ↔ Remaining P := by
  constructor
  · intro f h a b c no
    exact f h a b c (fun g => no (.inl g))
  intro f h a b c _
  by_cases hit : Cut (parent h)
  · exact apply_cut hit inv
  exact f h a b c hit

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  PowerThreadOffsets.open_steps_iff.trans (remaining invariant)

#print axioms align
#print axioms sub_value
#print axioms foot
#print axioms floor
#print axioms price
#print axioms charge
#print axioms literal
#print axioms firstValid
#print axioms paid
#print axioms use_covered
#print axioms first_value
#print axioms first_covered
#print axioms third
#print axioms wide
#print axioms overlap
#print axioms original
#print axioms apply_cut
#print axioms remaining
#print axioms open_steps_iff
end CollatzConjecture.PowerThreadTernary
