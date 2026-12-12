import Collatz.Community.Ledger.Row314AsymmetricDirect

namespace CollatzConjecture.Row314DirectBudgetNetwork

open Row314RepriceLower (DirectImages)
open Row314CommonRank (Below)
open Row314BatchPointed (Discounted weight)
open Row314BatchQuarterTransport (stock stock_below)
open ThreeLowPairRank (Q)
open ThreeRow224Closed (scale)
open TriplingRankWall (Uniform)
open TriplingLowerAffineForm (value)
open private upper_value join_labels from Collatz.Ledger.TriplingLowerPositiveAffine
open private addr live_of_phase from Collatz.Community.Ledger.Row314AsymmetricDirect
open private empty_promotion from Collatz.Community.Ledger.Row314BatchPointed

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 10000

abbrev Form := TriplingLowerAffineForm

-- BEGIN literal row table
def row (i : Fin 44) : Form :=
  match i.val with
  | 0 => ⟨169400530,143327232⟩
  | 1 => ⟨217176274,143327232⟩
  | 2 => ⟨301156498,254803968⟩
  | 3 => ⟨386091154,254803968⟩
  | 4 => ⟨5086988434,4831838208⟩
  | 5 => ⟨5144340754,2579890176⟩
  | 6 => ⟨23149533394,11609505792⟩
  | 7 => ⟨41154726034,20639121408⟩
  | 8 => ⟨94931992018,77309411328⟩
  | 9 => ⟨136744552594,77309411328⟩
  | 10 => ⟨154156157074,77309411328⟩
  | 11 => ⟨161728380370,154618822656⟩
  | 12 => ⟨173067324562,97844723712⟩
  | 13 => ⟨200822465746,173946175488⟩
  | 14 => ⟨280554874066,173946175488⟩
  | 15 => ⟨357017716882,309237645312⟩
  | 16 => ⟨498764220562,309237645312⟩
  | 17 => ⟨1112012375698,660451885056⟩
  | 18 => ⟨1387729143442,1174136684544⟩
  | 19 => ⟨1451960903314,1391569403904⟩
  | 20 => ⟨1471344879250,1391569403904⟩
  | 21 => ⟨1625963701906,1391569403904⟩
  | 22 => ⟨1761198548626,1391569403904⟩
  | 23 => ⟨1779108038290,1174136684544⟩
  | 24 => ⟨1779342873490,1391569403904⟩
  | 25 => ⟨2089820169874,1391569403904⟩
  | 26 => ⟨2225055016594,1391569403904⟩
  | 27 => ⟨2379673839250,1391569403904⟩
  | 28 => ⟨2399057815186,1391569403904⟩
  | 29 => ⟨5004055690642,2972033482752⟩
  | 30 => ⟨6005282197906,4696546738176⟩
  | 31 => ⟨6244781145490,5283615080448⟩
  | 32 => ⟨6728384849554,4174708211712⟩
  | 33 => ⟨7346860140178,4174708211712⟩
  | 34 => ⟨7482094986898,4174708211712⟩
  | 35 => ⟨8005986172306,5283615080448⟩
  | 36 => ⟨8100570277522,4174708211712⟩
  | 37 => ⟨8896099005586,5283615080448⟩
  | 38 => ⟨11101833147538,9393093476352⟩
  | 39 => ⟨14232864306322,9393093476352⟩
  | 40 => ⟨27023769890578,21134460321792⟩
  | 41 => ⟨189640977565330,95105071448064⟩
  | 42 => ⟨853384399043986,427972821516288⟩
  | _ => ⟨1517127820522642,760840571584512⟩

theorem row_image (i : Fin 44) (v : ℕ) : DirectImages ((row i).value v) := by
  fin_cases i
  · exact DirectImages.ray0 v
  · exact DirectImages.ray1 v
  · exact DirectImages.ray2 v
  · exact DirectImages.ray3 v
  · exact DirectImages.ray4 v
  · exact DirectImages.ray5 v
  · exact DirectImages.ray6 v
  · exact DirectImages.ray7 v
  · exact DirectImages.ray8 v
  · exact DirectImages.ray9 v
  · exact DirectImages.ray10 v
  · exact DirectImages.ray11 v
  · exact DirectImages.ray12 v
  · exact DirectImages.ray13 v
  · exact DirectImages.ray14 v
  · exact DirectImages.ray15 v
  · exact DirectImages.ray16 v
  · exact DirectImages.ray17 v
  · exact DirectImages.ray18 v
  · exact DirectImages.ray19 v
  · exact DirectImages.ray20 v
  · exact DirectImages.ray21 v
  · exact DirectImages.ray22 v
  · exact DirectImages.ray23 v
  · exact DirectImages.ray24 v
  · exact DirectImages.ray25 v
  · exact DirectImages.ray26 v
  · exact DirectImages.ray27 v
  · exact DirectImages.ray28 v
  · exact DirectImages.ray29 v
  · exact DirectImages.ray30 v
  · exact DirectImages.ray31 v
  · exact DirectImages.ray32 v
  · exact DirectImages.ray33 v
  · exact DirectImages.ray34 v
  · exact DirectImages.ray35 v
  · exact DirectImages.ray36 v
  · exact DirectImages.ray37 v
  · exact DirectImages.ray38 v
  · exact DirectImages.ray39 v
  · exact DirectImages.ray40 v
  · exact DirectImages.ray41 v
  · exact DirectImages.ray42 v
  · exact DirectImages.ray43 v

private theorem row_constants (i : Fin 44) :
    0 < (row i).seed ∧ (row i).seed%576=82 ∧ (row i).stride%576=0 := by
  fin_cases i <;> decide +kernel

-- END literal row table

def restrict (i : Fin 44) (r k : ℕ) : Form :=
  ⟨(row i).value r, (row i).stride * 2^k⟩

theorem restrict_value (i : Fin 44) (r k z : ℕ) :
    (restrict i r k).value z = (row i).value (r+2^k*z) := by
  simp only [restrict,value]
  ring

private theorem phase (i : Fin 44) (v : ℕ) : (row i).value v%576=82 :=
  addr (row_constants i).2.1 (row_constants i).2.2 v

private theorem restrict_pos (i : Fin 44) (r k : ℕ) : 0 < (restrict i r k).seed := by
  have pos := (row_constants i).1
  change 0 < (row i).seed+(row i).stride*r
  omega

private theorem restrict_phase (i : Fin 44) (r k z : ℕ) :
    (restrict i r k).value z%576=82 := by
  rw [restrict_value]
  exact phase i _

structure Leg where
  helper : Fin 44
  backwards : Bool
  fromClock : ℕ
  intoClock : ℕ

def Leg.entry (l : Leg) (r k : ℕ) : Form :=
  if l.backwards then (restrict l.helper r k).upper else restrict l.helper r k

def Leg.exit (l : Leg) (r k : ℕ) : Form :=
  if l.backwards then restrict l.helper r k else (restrict l.helper r k).upper

structure Plan where
  bits : ℕ
  helpers : List Leg
  lastFrom : ℕ
  lastInto : ℕ

/-- All paid edges are compared to the original buyer, even when there are
 several successive helpers. Each intervening orbit contact has its own clocks. -/
def WalkOK (b : Form) (r k j j' : ℕ) (start : Form) : List Leg → Prop
  | [] => start.Joins b.upper j j'
  | l::rest =>
    (restrict l.helper r k).seed < b.seed ∧ (restrict l.helper r k).stride ≤ b.stride ∧
    start.Joins (l.entry r k) l.fromClock l.intoClock ∧
    WalkOK b r k j j' (l.exit r k) rest

instance (b : Form) (r k j j' : ℕ) (start : Form) (walk : List Leg) :
    Decidable (WalkOK b r k j j' start walk) := by
  induction walk generalizing start with
  | nil => unfold WalkOK; infer_instance
  | cons l rest ih =>
    letI := ih (l.exit r k)
    unfold WalkOK
    infer_instance

def Plan.Valid (p : Plan) (i : Fin 44) (r : ℕ) : Prop :=
  WalkOK (restrict i r p.bits) r p.bits p.lastFrom p.lastInto (restrict i r p.bits) p.helpers

instance (p : Plan) (i : Fin 44) (r : ℕ) : Decidable (p.Valid i r) := by
  unfold Plan.Valid
  infer_instance

private theorem helper_label {P : ℕ → Prop} {i : Fin 44} {r k z : ℕ} {b : Form}
    (bp : b.value z%576=82) (below : Below stock P (b.value z))
    (small : (restrict i r k).seed < b.seed) (slopes : (restrict i r k).stride ≤ b.stride) :
    P ((restrict i r k).value z) ↔ P (9*(restrict i r k).value z-1) := by
  have cp := restrict_phase i r k z
  have pos : 0 < (restrict i r k).value z := by
    have seed := restrict_pos i r k
    unfold value
    omega
  have unit : (restrict i r k).value z%9=1 := by omega
  have direct : DirectImages ((restrict i r k).value z) := by
    rw [restrict_value]
    exact row_image i _
  have smaller : (restrict i r k).value z < b.value z := by
    have mul := Nat.mul_le_mul_right z slopes
    unfold value
    omega
  have old := Row314CrossedH1Circuits.ownOne_shield_weight_lt (fun _ => False) scale
    bp cp (live_of_phase bp) (live_of_phase cp) (Row314CarrySixShield.direct direct) smaller
  rw [empty_promotion] at old
  exact below _ pos unit old

private theorem walk_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : Form} {r k j j' z : ℕ} (pos : 0 < b.seed) (bp : b.value z%576=82)
    (below : Below stock P (b.value z)) {start : Form} {walk : List Leg}
    (ok : WalkOK b r k j j' start walk) :
    P (start.value z) ↔ P (9*b.value z-1) := by
  induction walk generalizing start with
  | nil =>
    have finish := join_labels inv ok z
    rwa [upper_value pos] at finish
  | cons l rest ih =>
    obtain ⟨small,slopes,join,tail⟩ := ok
    have helper := helper_label bp below small slopes
    have step : P ((l.entry r k).value z) ↔ P ((l.exit r k).value z) := by
      cases backwards : l.backwards
      · simpa [Leg.entry,Leg.exit,backwards,upper_value (restrict_pos l.helper r k)] using helper
      · simpa [Leg.entry,Leg.exit,backwards,upper_value (restrict_pos l.helper r k)] using helper.symm
    exact (join_labels inv join z).trans (step.trans (ih tail))

theorem Plan.pay {p : Plan} {i : Fin 44} {r : ℕ} (ok : p.Valid i r) (z : ℕ)
    (unmarked : ¬ Discounted ((row i).value (r+2^p.bits*z))) :
    Uniform weight ((row i).value (r+2^p.bits*z)) := by
  intro P inv below
  have old := stock_below unmarked below
  rw [← restrict_value] at old ⊢
  exact walk_label inv (restrict_pos i r p.bits) (restrict_phase i r p.bits z) old ok

structure Page (i : Fin 44) where
  plan : Plan
  residues : List ℕ
  checked : residues.all (fun r => decide (plan.Valid i r)) = true

def Page.Covered {i : Fin 44} (p : Page i) (v : ℕ) : Prop :=
  v%2^p.plan.bits ∈ p.residues

theorem Page.pay {i : Fin 44} {p : Page i} {v : ℕ} (hit : p.Covered v)
    (unmarked : ¬ Discounted ((row i).value v)) : Uniform weight ((row i).value v) := by
  have ok : p.plan.Valid i (v%2^p.plan.bits) :=
    of_decide_eq_true (List.all_eq_true.mp p.checked _ hit)
  have eq := Nat.mod_add_div v (2^p.plan.bits)
  exact eq ▸ Plan.pay ok (v/2^p.plan.bits) (eq.symm ▸ unmarked)

end CollatzConjecture.Row314DirectBudgetNetwork
