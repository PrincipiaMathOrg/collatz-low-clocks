import Collatz.Community.Ledger.Ray29SecondPaths
import Collatz.Community.Ledger.Ray29Pinned

/-! Exact root components and first join at each buyer's signed −1 address
on the fixed original-price stock from Ray29SecondPool. -/
namespace CollatzConjecture.Ray29Roots
open NativeUpperPathAPI Ray29SecondPool Ray29SecondFast RayLabelDescent
open Ray29Pinned (point port direct path no_path)
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 50000000
set_option Elab.async false
set_option exponentiation.threshold 4096

def rootLabel (i : ℕ) : Label :=
  let f:=port i
  let x:=point 0 0 f
  (x, point 1 0 f - x)

def adjacent (i j : ℕ) : Prop := direct i j ∨ rootLabel i=rootLabel j
instance (i j : ℕ) : Decidable (adjacent i j) := by unfold adjacent direct;infer_instance

inductive Reach (i : ℕ) : ℕ → Prop
 | root : i<2140 → Reach i i
 | edge {p q : ℕ} : Reach i p → q<2140 → adjacent p q → Reach i q
def xs : List ℕ := [1426592066453,115553957382442,84238834931799938,20470036888427384357]
def ys : List ℕ := [1956916415,12839328593014,346661872011361,1039985616034082,1039985616426686,9359870544306728,252716504696281624]

def color (i : ℕ) : ℕ :=
  let x:=(rootLabel i).1
  if xs.contains x then 0 else if ys.contains x then 1 else 2
def parent (i : ℕ) : ℕ :=
  if i=318 then 0 else
  if i=319 then 318 else
  if i=171 then 319 else
  if i=170 then 171 else
  if i=94 then 170 else
  if i=95 then 94 else
  if i=302 then 1 else
  if i=1171 then 1 else
  if i=303 then 302 else
  if i=1170 then 1171 else
  if i=84 then 303 else
  if i=114 then 303 else
  if i=215 then 303 else
  if i=85 then 84 else
  if i=115 then 114 else
  if i=214 then 215 else
  if i=122 then 115 else
  if i=123 then 122 else
  i
def distance (i : ℕ) : ℕ :=
  if i=318 then 1 else
  if i=319 then 2 else
  if i=171 then 3 else
  if i=170 then 4 else
  if i=94 then 5 else
  if i=95 then 6 else
  if i=302 then 7 else
  if i=1171 then 8 else
  if i=303 then 9 else
  if i=1170 then 10 else
  if i=84 then 11 else
  if i=114 then 12 else
  if i=215 then 13 else
  if i=85 then 14 else
  if i=115 then 15 else
  if i=214 then 16 else
  if i=122 then 17 else
  if i=123 then 18 else
  0
def cover (i : ℕ) : Prop :=
  color i < 2 → i=color i ∨
    (parent i<2140 ∧ color (parent i)=color i ∧ distance (parent i)<distance i ∧
      adjacent (parent i) i)
instance (i : ℕ) : Decidable (cover i) := by unfold cover;infer_instance

theorem rooted : color 0=0 ∧ color 1=1 := by decide +kernel
theorem tree_ok : (List.range 2140).all (fun i => decide (cover i))=true := by decide +kernel
theorem pair_ok : (List.range 1069).all
    (fun j => color (2*j+2)==color (2*j+3))=true := by decide +kernel

theorem same_color {i j : ℕ} (hi : i<2140) (edge : adjacent i j) : color i=color j := by
  rcases edge with ⟨two,eq⟩|same
  · have e := beq_iff_eq.mp (List.all_eq_true.mp pair_ok (i/2-1) (List.mem_range.mpr (by omega)))
    have a : i=2*(i/2-1)+2 ∨ i=2*(i/2-1)+3 := by omega
    have b : j=2*(i/2-1)+2 ∨ j=2*(i/2-1)+3 := by omega
    grind
  · unfold color
    rw [same]

theorem reachable {i j : ℕ} (small : i<2) :
    Reach i j ↔ j<2140 ∧ color j=i := by
  constructor
  · intro r
    induction r with
    | root h =>
      have ci : color i=i := by
        interval_cases i
        · exact rooted.1
        · exact rooted.2
      exact ⟨h,ci⟩
    | edge _ h link ih => exact ⟨h,(same_color ih.1 link).symm.trans ih.2⟩
  · suffices aux : ∀ n t, distance t < n → t<2140 → color t=i → Reach i t from
      fun h => aux _ j (Nat.lt_succ_self _) h.1 h.2
    intro n
    induction n with
    | zero => intro t ht;omega
    | succ n ih =>
      intro t l ht eq
      have c : cover t := of_decide_eq_true (List.all_eq_true.mp tree_ok t (List.mem_range.mpr ht))
      rcases c (by omega) with h|⟨h,e,lt,a⟩
      · rw [h,eq]
        exact Reach.root (by omega)
      · exact Reach.edge (ih _ (by omega) h (e.trans eq)) ht a

def onSide (i : ℕ) := (List.range 2140).filter fun j => color j == i
theorem member {i j : ℕ} (small : i<2) : j ∈ onSide i ↔ Reach i j := by
  simp [onSide,reachable small]


theorem components : onSide 0=[0,94,95,170,171,318,319] ∧
    onSide 1=[1,84,85,114,115,122,123,214,215,302,303,1170,1171] := by decide +kernel

theorem counts : (onSide 0).length=7 ∧ (onSide 1).length=13 ∧
    ((onSide 0).map rootLabel).eraseDups.length=4 ∧
    ((onSide 1).map rootLabel).eraseDups.length=7 := by
  rw [components.1,components.2]
  decide +kernel

theorem multiples : (List.range 20).all (fun i =>
    let f := port i
    decide (2^(f.e+0)*(f.s*2^0/2^(f.e+0))=f.s*2^0))=true := by decide +kernel

theorem evaluate {i : ℕ} (hi : i<20) (z : ℕ) :
    atNat (rootLabel i) z =
      shortcutStep^[((port i).e+0)] (value (port i) (0+2^0*z)) := by
  let f := port i
  let j := f.e+0
  let k := f.s*2^0/2^j
  have eq : 2^j*k=f.s*2^0 :=
    of_decide_eq_true (List.all_eq_true.mp multiples i (List.mem_range.mpr hi))
  have atZ (t : ℕ) :
      point (0+2^0*t) 0 f =
      point 0 0 f + (shortcutSlope j (value f 0)*k)*t := by
    have e : value f (0+2^0*t) = value f 0+2^j*(k*t) := by
      rw [←Nat.mul_assoc,eq]
      unfold value
      ring
    unfold point
    rw [e,run_ok,run_ok]
    change shortcutStep^[j] _ = shortcutStep^[j] _ + _
    rw [shortcutIterate_add_pow,Nat.mul_assoc]
  have atOne := atZ 1
  rw [Nat.mul_one,Nat.mul_one] at atOne
  change point 0 0 f + (point (0+2^0) 0 f - point 0 0 f)*z =
    shortcutStep^[j] _
  rw [atOne,Nat.add_sub_cancel_left,←atZ]
  exact run_ok _ _


def rx : ℕ := 541926636174
def ry : ℕ := 175734208

theorem addresses : rx < 2^40 ∧ ry < 2^28 ∧
    2^40 ∣ 1426592066453+3^25*rx+1 ∧
    2^28 ∣ 1956916415+3^19*ry+1 ∧ Ray29Pinned.pin%2^40=rx := by decide +kernel

theorem firstX : path 1069 rx 40 ∧ ∀ h, h < 40 → ¬path 1069 (rx%2^h) h := by
  rw [←addresses.2.2.2.2]
  refine ⟨Ray29Pinned.at40 (by decide),fun h le => ?_⟩
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show h≤40 by omega))]
  exact Ray29Pinned.limit39 le_rfl le

def mark27 (x : ℕ) := [11281896278582469014,11281896278582469383,101537066507242221113,
  304611199521726663337,2741500795695540077078,8224502387086619910073,24673507161259860107974].contains x
theorem closed27 : (List.range 1069).all (fun i =>
    mark27 (point (ry%2^27) 27 (get i)) ==
    mark27 (point (ry%2^27) 27 (upper (get i)))) = true := by decide +kernel
theorem limit27 {m h : ℕ} (bound : m ≤ 1069) (le : h < 28) :
    ¬path m (ry%2^h) h := by
  apply no_path (R:=ry%2^27) (H:=27) (by omega) mark27
  · decide +kernel
  · exact fun i hi => beq_iff_eq.mp (List.all_eq_true.mp closed27 i (List.mem_range.mpr (by omega)))
  · omega
  · exact Nat.mod_mod_of_dvd ry (pow_dvd_pow 2 (show h ≤ 27 by omega))


def bridge28 : List ℕ := [1772,643,659,12,259,287,1129,518,456,83,301]
theorem firstY : path 1069 ry 28 ∧ ∀ h, h < 28 → ¬path 1069 (ry%2^h) h := by
  refine ⟨⟨bridge28,?_,fast_check Ray29SecondPaths.agree_bank _ _ _ _ _ ?_⟩,
    fun _ h => limit27 le_rfl h⟩
  · have v : bridge28.all (fun i => decide (i/2 < 1069)) = true := by decide +kernel
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp v i hi)
  · decide +kernel

theorem pay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {r h : ℕ}
    (p : path 1069 r h) (z : ℕ)
    (fund : Wallet pool P (r+2^h*z)) : Q P (buyer (r+2^h*z)) := by
  obtain ⟨w,_,proof⟩:=p
  have q:=NativeUpperPathAPI.chain inv proof z fund
  rw [upper_value (show 0<start.a by decide +kernel)] at q
  exact q

#print axioms reachable
#print axioms components
#print axioms counts
#print axioms evaluate
#print axioms addresses
#print axioms firstX
#print axioms firstY
#print axioms pay
end
end CollatzConjecture.Ray29Roots

/-! Original-price payment for the new Y progression. -/
namespace CollatzConjecture.Ray29RootTransfer
open Row314CriticalOriginal (old)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (rank)
open Row314Ray29Transfer (B)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)
open Ray29Roots (ry)
set_option maxRecDepth 65000
set_option maxHeartbeats 9000000

def Hit (t : ℕ) : Prop := t%268435456=175734208

theorem old_payment {P : ℕ → Prop} {t : ℕ} (inv : Inv P) (hit : Hit t)
    (low : Below old P (B t)) : Q P (B t) := by
  have fund : ∀ c, Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors c ∧
      c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧
      c<2^30*Ray29SecondPool.buyer t → NativeUpperPathAPI.Q P c := by
    intro c hc
    obtain ⟨fl,res,nr,lt⟩:=hc
    exact Row314PositiveFloor.cheap (P:=P) (M:=Row314CriticalOriginal.old (B t))
      (x:=B t) (c:=c) low ⟨res,nr,fl⟩ lt (Row314UnitContacts.price29 t).ge
  have pay := Ray29Roots.pay (P:=P) inv Ray29Roots.firstY.1 (t/268435456)
  have id : ry+2^28*(t/268435456)=t := by
    change t%268435456=ry at hit
    rw [←hit]
    exact Nat.mod_add_div t 268435456
  rw [id] at pay
  exact pay (Ray29SecondPool.wallet t fund)

theorem rank_payment {P : ℕ → Prop} {t : ℕ} (inv : Inv P) (hit : Hit t) :
    Below rank P (B t) → Q P (B t) :=
  (Row314CriticalHead.step inv _).mp (old_payment inv hit)

def Remaining (P : ℕ → Prop) :=
  ∀ h, (∃ j c m, Row314FilteredPairs.Filtered h j c m) →
    (∀ t, parent h=B t → ¬Row314Ray29Starts.Covered t ∧
      ¬Row314Ray29Pivots.Covered t ∧ ¬Ray29SecondTransfer.Hit t ∧ ¬Hit t) →
    Below rank P (parent h) → Q P (parent h)

theorem reduce {P : ℕ → Prop} (inv : Inv P) :
    Ray29SecondTransfer.Remaining P ↔ Remaining P := by
  constructor
  · intro prev h g no
    exact prev h g (fun t e => ⟨(no t e).1,(no t e).2.1,(no t e).2.2.1⟩)
  intro rest h g before
  by_cases ex : ∃ t, parent h=B t ∧ Hit t
  · obtain ⟨v,e,a⟩ := ex
    rw [e]
    exact rank_payment inv a
  exact rest h g (fun t e =>
    ⟨(before t e).1,(before t e).2.1,(before t e).2.2,fun a => ex ⟨t,e,a⟩⟩)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Ray29SecondTransfer.open_steps_iff.trans (reduce reachesOne_shortcut_invariant)

#print axioms old_payment
#print axioms rank_payment
#print axioms open_steps_iff
end CollatzConjecture.Ray29RootTransfer
