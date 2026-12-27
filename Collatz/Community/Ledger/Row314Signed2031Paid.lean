import Collatz.Community.Ledger.Row314BatchPointed

namespace CollatzConjecture.Row314Signed2031OriginalRates

open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentPointed (fee)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private guard_one live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
open private rank_cap from Collatz.Community.Ledger.TriplingNineStackedThree
open private cap cap_bound from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_bound from Collatz.Community.Ledger.ThreeLowPairRank
open private bound from Collatz.Community.Ledger.ThreeRow224Price

set_option exponentiation.threshold 10000

noncomputable abbrev stock :=
  Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale

abbrev buyer (t : ℕ) := 82 + 576*t
abbrev M : ℕ := 2^2122
abbrev F : ℕ := 9*196609*M

private abbrev baseCap : ℕ := 152*TriplingNineStackedThree.weight 5
private abbrev oldCap : ℕ :=
  (ThreeLowPairRank.step ThreeRow303Closed.budget)^2 * cap * baseCap

private theorem stacked_bound (n : ℕ) :
    TriplingNineStackedThree.rank n ≤ baseCap*n := by
  classical
  unfold TriplingNineStackedThree.rank
  split
  · exact (Nat.mul_le_mul_right n (rank_cap n)).trans
      (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_left _ (by decide : 0 < 152)))
  · dsimp [baseCap]
    exact le_of_eq (by ring)

private theorem closed303_bound (n : ℕ) :
    ThreeRow303Closed.weight n ≤ oldCap*n := by
  have first := factor_bound ThreeRow303Closed.budget n
  have second := (cap_bound n).trans
    (Nat.mul_le_mul_left _ (stacked_bound n))
  change ThreeLowPairRank.factor ThreeRow303Closed.budget n * ThreeHeightSixRank.W n ≤ _
  apply (Nat.mul_le_mul first second).trans_eq
  dsimp [oldCap]
  ring

/-- A global physical bound, including callers outside the live height-one rows. -/
theorem stock_linear (n : ℕ) : stock n ≤ 2^1792*n := by
  have four : Row224FourHeights.weight ThreeRow224Closed.scale n ≤
      ThreeRow224Closed.scale^4 * ThreeRow303Closed.weight n :=
    bound _ _ (fun x => Nat.pow_le_pow_right
      (by decide : 0 < ThreeRow224Closed.scale) (Row224FourHeights.grade_le x)) n
  have ceiling : Row314TariffBottom.ceiling Row314FootRank.high ≤ 2^807 := by
    decide +kernel
  have weight := ThreeRow314Price.weight_le (L := ThreeRow224Closed.scale)
    tariff.bounded n
  change stock n ≤ Row314TariffBottom.ceiling Row314FootRank.high *
    Row224FourHeights.weight ThreeRow224Closed.scale n at weight
  have numeric : 2^807 * ThreeRow224Closed.scale^4 * oldCap ≤ 2^1792 := by
    decide +kernel
  calc
    stock n ≤ Row314TariffBottom.ceiling Row314FootRank.high *
        Row224FourHeights.weight ThreeRow224Closed.scale n := weight
    _ ≤ 2^807 * (ThreeRow224Closed.scale^4 * (oldCap*n)) :=
      Nat.mul_le_mul ceiling (four.trans (Nat.mul_le_mul_left _ (closed303_bound n)))
    _ = (2^807 * ThreeRow224Closed.scale^4 * oldCap)*n := by ring
    _ ≤ 2^1792*n := Nat.mul_le_mul_right n numeric

/-- The original Batch rank, with its original discounted set. -/
theorem batch_linear (n : ℕ) : Row314BatchPointed.weight n ≤ M*n := by
  classical
  have first : Row314BatchPointed.weight n ≤ Row314CostedPointed.K * stock n :=
    Row314OwnTwoLift.subset_weight_le Row314CostlyTerminalLift.admissible
      (Nat.succ_pos _) (fun h _ => positive _) n
  have numeric : Row314CostedPointed.K * 2^1792 ≤ M := by decide +kernel
  exact (first.trans (Nat.mul_le_mul_left _ (stock_linear n))).trans
    ((by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right n numeric))

/-- Both original prices dominate the physical height-one buyer. -/
theorem root_lower (t : ℕ) :
    buyer t ≤ stock (buyer t) ∧ buyer t ≤ Row314BatchPointed.weight (buyer t) := by
  classical
  have address : buyer t = Row314CommonRank.parent (2*t) := by
    unfold buyer Row314CommonRank.parent
    omega
  have live : ThreeRow224Price.Live (buyer t) := by
    rw [address]
    exact live_of_guard (guard_one t)
  have actual : stock (buyer t) = fee (buyer t)*buyer t :=
    ThreeRow314Price.at_open314 live (by unfold buyer; omega)
  have low : buyer t ≤ stock (buyer t) := by
    rw [actual]
    exact Nat.le_mul_of_pos_left _ (positive _)
  refine ⟨low,?_⟩
  by_cases hit : Row314BatchPointed.Discounted (buyer t)
  · have same : Row314BatchPointed.weight (buyer t) = buyer t :=
      Row314CostlyTerminalLift.at_discount hit
    exact same.ge
  · have same : Row314BatchPointed.weight (buyer t) = Row314CostedPointed.K*stock (buyer t) :=
      Row314CostlyTerminalLift.at_retained hit
    rw [same]
    exact low.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end CollatzConjecture.Row314Signed2031OriginalRates

namespace CollatzConjecture.Row314Signed2031Batch

open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

def parameter (v : ℕ) := 2^169 * 3^29672 * v - 11
def buyer (v : ℕ) := 4799302354 + 19327352832 * parameter v

def first (v : ℕ) := 2^4178 * 3^25824 * v - 606065417653505194069910181206
def second (v : ℕ) := 2^42854 * 3^40 * v - 606065417653505194069910181206
def third (v : ℕ) := 2^39109 * 3^3785 * v - 606065417653505194069910181206

/-- Arithmetic at the three physical comparisons, with no label or price-rank premises. -/
structure Certificate (v : ℕ) : Prop where
  first_positive : 0 < first v
  second_positive : 0 < second v
  third_positive : 0 < third v
  first_address : first v % 9 = 1
  second_address : second v % 9 = 1
  third_address : third v % 9 = 1
  first_cost : 2^2122 * first v < buyer v
  second_cost : 2^2122 * second v < buyer v
  third_cost : 2^2122 * third v < buyer v
  join1 : shortcutStep^[158] (buyer v) = shortcutStep^[4136] (first v)
  join2 : shortcutStep^[526] (9*first v-1) = shortcutStep^[39202] (9*second v-1)
  join3 : shortcutStep^[4145] (second v) = shortcutStep^[400] (third v)
  join4 : shortcutStep^[39109] (9*third v-1) = shortcutStep^[200] (9*buyer v-1)

private theorem buyer_address (j : ℕ) :
    4799302354 + 19327352832*j =
      Row314Signed2031OriginalRates.buyer (8332122+33554432*j) := by
  unfold Row314Signed2031OriginalRates.buyer
  ring

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h x : ℕ) : P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

private theorem linked {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (hit : shortcutStep^[i] x = shortcutStep^[j] y) : P x ↔ P y := by
  calc
    P x ↔ P (shortcutStep^[i] x) := label inv i x
    _ ↔ P (shortcutStep^[j] y) := by rw [hit]
    _ ↔ P y := (label inv j y).symm

/-- Purchase the three comparisons using Below at the original physical buyer throughout. -/
theorem pay {v : ℕ} (_hv : 0 < v) (h : Certificate v)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below Row314BatchPointed.weight P (buyer v)) : Q P (buyer v) := by
  have addr : buyer v = Row314Signed2031OriginalRates.buyer (8332122+33554432*parameter v) :=
    buyer_address (parameter v)
  have lower : buyer v ≤ Row314BatchPointed.weight (buyer v) := by
    rw [addr]
    exact (Row314Signed2031OriginalRates.root_lower _).2
  have purchase (c : ℕ) (pos : 0 < c) (one : c % 9 = 1)
      (cost : 2^2122*c < buyer v) : Q P c :=
    below c pos one (((Row314Signed2031OriginalRates.batch_linear c).trans_lt cost).trans_le lower)
  calc
    P (buyer v) ↔ P (first v) := linked inv h.join1
    _ ↔ P (9*first v-1) := purchase _ h.first_positive h.first_address h.first_cost
    _ ↔ P (9*second v-1) := linked inv h.join2
    _ ↔ P (second v) := (purchase _ h.second_positive h.second_address h.second_cost).symm
    _ ↔ P (third v) := linked inv h.join3
    _ ↔ P (9*third v-1) := purchase _ h.third_positive h.third_address h.third_cost
    _ ↔ P (9*buyer v-1) := linked inv h.join4


end CollatzConjecture.Row314Signed2031Batch



namespace Row314Paid2031AffineClocks

def parity (z : Int) : Nat := if z%2=0 then 0 else 1
def step (z : Int) : Int := if z%2=0 then z/2 else (3*z+1)/2

def run : Nat → Int → Int
  | 0,z => z
  | k+1,z => run k (step z)

def odds : Nat → Int → Nat
  | 0,_ => 0
  | k+1,z => parity z + odds k (step z)

theorem run_add (z : Int) (k l : Nat) : run (k+l) z = run l (run k z) := by
  induction k generalizing z with
  | zero => simp [run]
  | succ k ih => rw [Nat.succ_add]; exact ih (step z)

theorem odds_add (z : Int) (k l : Nat) : odds (k+l) z = odds k z + odds l (run k z) := by
  induction k generalizing z with
  | zero => simp [run,odds]
  | succ k ih =>
    rw [Nat.succ_add]
    change parity z + odds (k+l) (step z) = (parity z + odds k (step z)) + odds l (run k (step z))
    rw [ih,Nat.add_assoc]

theorem shifted_step (z v : Int) :
    step (z+2*v)=step z+3^(parity z)*v := by
  have eq : (z+2*v)%2=z%2 := by omega
  unfold step parity
  rw [eq]
  split <;> simp <;> omega

theorem affine (h : Nat) (z k : Int) :
    run h (z+2^h*k) = run h z + 3^(odds h z)*k := by
  induction h generalizing z k with
  | zero => simp [run,odds]
  | succ h ih =>
    have b : (2:Int)^(h+1)*k = 2*(2^h*k) := by
      rw [Int.pow_succ,Int.mul_comm (2^h),Int.mul_assoc]
    change run h (step (z+2^(h+1)*k)) = run h (step z) + 3^(parity z+odds h (step z))*k
    rw [b,shifted_step]
    have s : 3^(parity z)*(2^h*k)=2^h*(3^(parity z)*k) := by
      rw [←Int.mul_assoc,Int.mul_comm (3^(parity z)) (2^h),Int.mul_assoc]
    rw [s,ih,Int.pow_add,←Int.mul_assoc,Int.mul_comm (3^(odds h (step z))) (3^(parity z))]

structure Segment (h : Nat) (z endpoint : Int) (o : Nat) : Prop where
  hit : run h z = endpoint
  count : odds h z = o

theorem Segment.append {h l a b : Nat} {z u v : Int}
    (p : Segment h z u a) (q : Segment l u v b) : Segment (h+l) z v (a+b) := by
  exact ⟨by rw [run_add,p.hit,q.hit],by rw [odds_add,p.hit,p.count,q.count]⟩

theorem Segment.loops {p o : Nat} {z : Int} (cycle : Segment p z z o) (k : Nat) :
    Segment (k*p) z z (k*o) := by
  induction k with
  | zero => simp only [Nat.zero_mul]; exact ⟨rfl,rfl⟩
  | succ k ih => simpa only [Nat.succ_mul] using ih.append cycle

theorem Segment.transfer {h o : Nat} {z stop : Int} (p : Segment h z stop o) (k : Int) :
    run h (z+2^h*k)=stop+3^o*k := by rw [affine,p.hit,p.count]

theorem Segment.value {h o : Nat} {z stop : Int} (p : Segment h z stop o) (a b : Nat) (t : Int) :
    run h (z+2^(h+a)*3^b*t)=stop+2^a*3^(o+b)*t := by
  calc run h (z+2^(h+a)*3^b*t) = run h (z+2^h*(2^a*3^b*t)) := by
         rw [Int.pow_add]; simp only [Int.mul_assoc]
       _ = stop+3^o*(2^a*3^b*t) := p.transfer _
       _ = stop+2^a*3^(o+b)*t := by rw [Int.pow_add]; ac_rfl

theorem upper_form (z : Int) (a b : Nat) (t : Int) :
    9*(z+2^a*3^b*t)-1=(9*z-1)+2^a*3^(b+2)*t := by
  rw [Int.mul_add,Int.pow_add]
  have prod : 9*((2:Int)^a*3^b*t)=2^a*(3^b*3^2)*t := by
    change (3:Int)^2*(2^a*3^b*t)=2^a*(3^b*3^2)*t
    ac_rfl
  rw [prod]; omega

end Row314Paid2031AffineClocks
namespace Row314Paid2031Signed
open Row314Paid2031AffineClocks
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def buyer (v : Int) := (-207801578798 : Int)+2^200*3^29674*v
def first (v : Int) := (-606065417653505194069910181206 : Int)+2^4178*3^25824*v
def second (v : Int) := (-606065417653505194069910181206 : Int)+2^42854*3^40*v
def third (v : Int) := (-606065417653505194069910181206 : Int)+2^39109*3^3785*v
private theorem p0_0 : Segment 158 (-207801578798) (-1) 76 := by
  have s0 : Segment 24 (-207801578798) (-6582395960) 12 := ⟨by decide,by decide⟩
  have s1 : Segment 24 (-6582395960) (-1876556618) 14 := ⟨by decide,by decide⟩
  have s2 : Segment 24 (-1876556618) (-178327403) 13 := ⟨by decide,by decide⟩
  have s3 : Segment 24 (-178327403) (-50838841) 14 := ⟨by decide,by decide⟩
  have s4 : Segment 24 (-50838841) (-59644) 9 := ⟨by decide,by decide⟩
  have s5 : Segment 24 (-59644) (-628) 11 := ⟨by decide,by decide⟩
  have s6 : Segment 14 (-628) (-1) 3 := ⟨by decide,by decide⟩
  exact s0 |>.append s1 |>.append s2 |>.append s3 |>.append s4 |>.append s5 |>.append s6

private theorem p0_1 : Segment 200 (-1870214209183) (-5) 102 := by
  have s0 : Segment 24 (-1870214209183) (-533174072842) 14 := ⟨by decide,by decide⟩
  have s1 : Segment 24 (-533174072842) (-456003259774) 15 := ⟨by decide,by decide⟩
  have s2 : Segment 24 (-456003259774) (-1604946641) 10 := ⟨by decide,by decide⟩
  have s3 : Segment 24 (-1604946641) (-152516564) 13 := ⟨by decide,by decide⟩
  have s4 : Segment 24 (-152516564) (-14493499) 13 := ⟨by decide,by decide⟩
  have s5 : Segment 24 (-14493499) (-1377298) 13 := ⟨by decide,by decide⟩
  have s6 : Segment 24 (-1377298) (-14542) 11 := ⟨by decide,by decide⟩
  have s7 : Segment 24 (-14542) (-152) 11 := ⟨by decide,by decide⟩
  have s8 : Segment 8 (-152) (-5) 2 := ⟨by decide,by decide⟩
  exact s0 |>.append s1 |>.append s2 |>.append s3 |>.append s4 |>.append s5 |>.append s6 |>.append s7 |>.append s8

private theorem p1_0 : Segment 400 (-606065417653505194069910181206) (-1) 190 := by
  have s0 : Segment 24 (-606065417653505194069910181206) (-108372941789657806289776) 1 := ⟨by decide,by decide⟩
  have s1 : Segment 24 (-108372941789657806289776) (-10298578362042462986543) 13 := ⟨by decide,by decide⟩
  have s2 : Segment 24 (-10298578362042462986543) (-108740464514537822644) 11 := ⟨by decide,by decide⟩
  have s3 : Segment 24 (-108740464514537822644) (-382722359247144692) 10 := ⟨by decide,by decide⟩
  have s4 : Segment 24 (-382722359247144692) (-1347027575444258) 10 := ⟨by decide,by decide⟩
  have s5 : Segment 24 (-1347027575444258) (-128006758997737) 13 := ⟨by decide,by decide⟩
  have s6 : Segment 24 (-128006758997737) (-12164361478417) 13 := ⟨by decide,by decide⟩
  have s7 : Segment 24 (-12164361478417) (-10403710101136) 15 := ⟨by decide,by decide⟩
  have s8 : Segment 24 (-10403710101136) (-1356179356) 7 := ⟨by decide,by decide⟩
  have s9 : Segment 24 (-1356179356) (-128876441) 13 := ⟨by decide,by decide⟩
  have s10 : Segment 24 (-128876441) (-992007514) 17 := ⟨by decide,by decide⟩
  have s11 : Segment 24 (-992007514) (-2545277504) 16 := ⟨by decide,by decide⟩
  have s12 : Segment 24 (-2545277504) (-995369) 8 := ⟨by decide,by decide⟩
  have s13 : Segment 24 (-995369) (-851290) 15 := ⟨by decide,by decide⟩
  have s14 : Segment 24 (-851290) (-26965) 12 := ⟨by decide,by decide⟩
  have s15 : Segment 24 (-26965) (-284) 11 := ⟨by decide,by decide⟩
  have s16 : Segment 16 (-284) (-1) 5 := ⟨by decide,by decide⟩
  exact s0 |>.append s1 |>.append s2 |>.append s3 |>.append s4 |>.append s5 |>.append s6 |>.append s7 |>.append s8 |>.append s9 |>.append s10 |>.append s11 |>.append s12 |>.append s13 |>.append s14 |>.append s15 |>.append s16

private theorem p1_1 : Segment 526 (-5454588758881546746629191630855) (-5) 269 := by
  have s0 : Segment 24 (-5454588758881546746629191630855) (-13995299367505920818484097873495) 16 := ⟨by decide,by decide⟩
  have s1 : Segment 24 (-13995299367505920818484097873495) (-3989880265027310049013141818157) 14 := ⟨by decide,by decide⟩
  have s2 : Segment 24 (-3989880265027310049013141818157) (-3412390998841060659495294912245) 15 := ⟨by decide,by decide⟩
  have s3 : Segment 24 (-3412390998841060659495294912245) (-36030699507695279875255406368) 11 := ⟨by decide,by decide⟩
  have s4 : Segment 24 (-36030699507695279875255406368) (-126813457919949208578703193) 10 := ⟨by decide,by decide⟩
  have s5 : Segment 24 (-126813457919949208578703193) (-976128019474499329780025983) 17 := ⟨by decide,by decide⟩
  have s6 : Segment 24 (-976128019474499329780025983) (-10306724921813555525096789) 11 := ⟨by decide,by decide⟩
  have s7 : Segment 24 (-10306724921813555525096789) (-979438340516123371448449) 13 := ⟨by decide,by decide⟩
  have s8 : Segment 24 (-979438340516123371448449) (-2513027726465496943731346) 16 := ⟨by decide,by decide⟩
  have s9 : Segment 24 (-2513027726465496943731346) (-79603550909790406303019) 12 := ⟨by decide,by decide⟩
  have s10 : Segment 24 (-79603550909790406303019) (-93390744480932031110) 9 := ⟨by decide,by decide⟩
  have s11 : Segment 24 (-93390744480932031110) (-986092699322919040) 11 := ⟨by decide,by decide⟩
  have s12 : Segment 24 (-986092699322919040) (-3470646608014049) 10 := ⟨by decide,by decide⟩
  have s13 : Segment 24 (-3470646608014049) (-2968310440078909) 15 := ⟨by decide,by decide⟩
  have s14 : Segment 24 (-2968310440078909) (-846227217750175) 14 := ⟨by decide,by decide⟩
  have s15 : Segment 24 (-846227217750175) (-26805391241810) 12 := ⟨by decide,by decide⟩
  have s16 : Segment 24 (-26805391241810) (-94344112123) 10 := ⟨by decide,by decide⟩
  have s17 : Segment 24 (-94344112123) (-80688887263) 15 := ⟨by decide,by decide⟩
  have s18 : Segment 24 (-80688887263) (-94664059) 9 := ⟨by decide,by decide⟩
  have s19 : Segment 24 (-94664059) (-333179) 10 := ⟨by decide,by decide⟩
  have s20 : Segment 24 (-333179) (-31660) 13 := ⟨by decide,by decide⟩
  have s21 : Segment 22 (-31660) (-5) 6 := ⟨by decide,by decide⟩
  exact s0 |>.append s1 |>.append s2 |>.append s3 |>.append s4 |>.append s5 |>.append s6 |>.append s7 |>.append s8 |>.append s9 |>.append s10 |>.append s11 |>.append s12 |>.append s13 |>.append s14 |>.append s15 |>.append s16 |>.append s17 |>.append s18 |>.append s19 |>.append s20 |>.append s21

private theorem cycle1 : Segment 1 (-1) (-1) 1 := by
  have s0 : Segment 1 (-1) (-1) 1 := ⟨by decide,by decide⟩
  exact s0

private theorem cycle5 : Segment 3 (-5) (-5) 2 := by
  have s0 : Segment 3 (-5) (-5) 2 := ⟨by decide,by decide⟩
  exact s0

theorem join1 (v : Int) : run 158 (buyer v) = run 4136 (first v) := by
  have s0 : Segment 158 (-207801578798) (-1) 76 := p0_0.append (cycle1.loops 0)
  have s1 : Segment 4136 (-606065417653505194069910181206) (-1) 3926 := p1_0.append (cycle1.loops 3736)
  have eq0 : run 158 (buyer v) = (-1:Int)+2^42*3^29750*v := by
    unfold buyer
    exact s0.value 42 29674 v
  have eq1 : run 4136 (first v) = (-1:Int)+2^42*3^29750*v := by
    unfold first
    exact s1.value 42 25824 v
  exact eq0.trans eq1.symm

theorem join2 (v : Int) : run 526 (9*first v-1) = run 39202 (9*second v-1) := by
  have s0 : Segment 526 (-5454588758881546746629191630855) (-5) 269 := p1_1.append (cycle5.loops 0)
  have s1 : Segment 39202 (-5454588758881546746629191630855) (-5) 26053 := p1_1.append (cycle5.loops 12892)
  have eq0 : run 526 (9*first v-1) = (-5:Int)+2^3652*3^26095*v := by
    unfold first
    rw [upper_form]
    exact s0.value 3652 25826 v
  have eq1 : run 39202 (9*second v-1) = (-5:Int)+2^3652*3^26095*v := by
    unfold second
    rw [upper_form]
    exact s1.value 3652 42 v
  exact eq0.trans eq1.symm

theorem join3 (v : Int) : run 4145 (second v) = run 400 (third v) := by
  have s0 : Segment 4145 (-606065417653505194069910181206) (-1) 3935 := p1_0.append (cycle1.loops 3745)
  have s1 : Segment 400 (-606065417653505194069910181206) (-1) 190 := p1_0.append (cycle1.loops 0)
  have eq0 : run 4145 (second v) = (-1:Int)+2^38709*3^3975*v := by
    unfold second
    exact s0.value 38709 40 v
  have eq1 : run 400 (third v) = (-1:Int)+2^38709*3^3975*v := by
    unfold third
    exact s1.value 38709 3785 v
  exact eq0.trans eq1.symm

theorem join4 (v : Int) : run 39109 (9*third v-1) = run 200 (9*buyer v-1) := by
  have s0 : Segment 39109 (-5454588758881546746629191630855) (-5) 25991 := p1_1.append (cycle5.loops 12861)
  have s1 : Segment 200 (-1870214209183) (-5) 102 := p0_1.append (cycle5.loops 0)
  have eq0 : run 39109 (9*third v-1) = (-5:Int)+2^0*3^29778*v := by
    unfold third
    rw [upper_form]
    exact s0.value 0 3787 v
  have eq1 : run 200 (9*buyer v-1) = (-5:Int)+2^0*3^29778*v := by
    unfold buyer
    rw [upper_form]
    exact s1.value 0 29676 v
  exact eq0.trans eq1.symm

end Row314Paid2031Signed

namespace CollatzConjecture.Row314Signed2031Joins
open Row314Signed2031Batch
open Function
set_option exponentiation.threshold 65536

private theorem physicalStep (n : ℕ) : Row314Paid2031AffineClocks.step (n:Int) = (shortcutStep n:Int) := by
  simp only [Row314Paid2031AffineClocks.step,shortcutStep,Nat.even_iff]
  split <;> split <;> omega

private theorem physicalClock (k n : ℕ) :
    Row314Paid2031AffineClocks.run k (n:Int) = (shortcutStep^[k] n:Int) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => change Row314Paid2031AffineClocks.run k (Row314Paid2031AffineClocks.step (n:Int)) = _
                 rw [physicalStep,ih,Function.iterate_succ_apply]

private theorem contact {i j a b : ℕ}
    (h : Row314Paid2031AffineClocks.run i (a:Int) = Row314Paid2031AffineClocks.run j (b:Int)) :
    shortcutStep^[i] a = shortcutStep^[j] b := by
  rw [physicalClock,physicalClock] at h
  exact_mod_cast h

private theorem natForm (a b off v : ℕ) (hv : 0<v) (bound : off≤2^a) :
    ((2^a*3^b*v-off : ℕ):Int) = -(off:Int)+(2:Int)^a*3^b*v := by
  have hb : 0<(3:ℕ)^b := Nat.pow_pos (by decide : 0<3)
  have le : off≤2^a*3^b*v := bound.trans ((Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ hv))
  rw [Int.ofNat_sub le]
  push_cast
  omega

private theorem root (v : ℕ) (hv : 0<v) : ((buyer v : ℕ):Int)=Row314Paid2031Signed.buyer v := by
  have hp : ((parameter v:ℕ):Int) = -11+(2:Int)^169*3^29672*v := by
    unfold parameter
    exact natForm 169 29672 11 v hv (by decide)
  change ((4799302354+19327352832*parameter v : ℕ):Int) = _
  push_cast
  rw [hp,Int.mul_add]
  have slope (w : Int) : 19327352832*((2:Int)^169*3^29672*w)=2^200*3^29674*w := by
    rw [show 200=31+169 by decide,show 29674=2+29672 by decide,Int.pow_add,Int.pow_add,
        show (19327352832:Int)=2^31*3^2 by decide]
    ac_rfl
  rw [slope]
  unfold Row314Paid2031Signed.buyer
  omega

private theorem upperNat (n : ℕ) (hn : 0<n) : ((9*n-1 : ℕ):Int)=9*(n:Int)-1 := by omega

private theorem firstForm (v : ℕ) (hv : 0<v) :
    ((first v:ℕ):Int) = Row314Paid2031Signed.first v := by
  exact natForm 4178 25824 606065417653505194069910181206 v hv
    ((by decide : 606065417653505194069910181206 ≤ (2:ℕ)^100).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 100≤4178)))

private theorem secondForm (v : ℕ) (hv : 0<v) :
    ((second v:ℕ):Int) = Row314Paid2031Signed.second v := by
  exact natForm 42854 40 606065417653505194069910181206 v hv
    ((by decide : 606065417653505194069910181206 ≤ (2:ℕ)^100).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 100≤42854)))

private theorem thirdForm (v : ℕ) (hv : 0<v) :
    ((third v:ℕ):Int) = Row314Paid2031Signed.third v := by
  exact natForm 39109 3785 606065417653505194069910181206 v hv
    ((by decide : 606065417653505194069910181206 ≤ (2:ℕ)^100).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 100≤39109)))

theorem join1 (v : ℕ) (hv : 0<v) :
    shortcutStep^[158] (buyer v)=shortcutStep^[4136] (first v) := by
  apply contact; rw [root v hv,firstForm v hv]; exact Row314Paid2031Signed.join1 _
theorem join2 (v : ℕ) (hv : 0<v) (p : 0<first v) (q : 0<second v) :
    shortcutStep^[526] (9*first v-1)=shortcutStep^[39202] (9*second v-1) := by
  apply contact; rw [upperNat _ p,upperNat _ q,firstForm v hv,secondForm v hv]
  exact Row314Paid2031Signed.join2 _
theorem join3 (v : ℕ) (hv : 0<v) :
    shortcutStep^[4145] (second v)=shortcutStep^[400] (third v) := by
  apply contact; rw [secondForm v hv,thirdForm v hv]; exact Row314Paid2031Signed.join3 _
theorem join4 (v : ℕ) (hv : 0<v) (p : 0<third v) :
    shortcutStep^[39109] (9*third v-1)=shortcutStep^[200] (9*buyer v-1) := by
  have pos : 0<buyer v := by unfold buyer; omega
  apply contact; rw [upperNat _ p,upperNat _ pos,thirdForm v hv,root v hv]
  exact Row314Paid2031Signed.join4 _
end CollatzConjecture.Row314Signed2031Joins


namespace CollatzConjecture.Row314Signed2031Scalar

open Row314Signed2031Batch (buyer first second third)

set_option exponentiation.threshold 100000
set_option maxHeartbeats 1000000

structure Scalars (v : ℕ) : Prop where
  first_positive : 0 < first v
  second_positive : 0 < second v
  third_positive : 0 < third v
  first_address : first v % 9 = 1
  second_address : second v % 9 = 1
  third_address : third v % 9 = 1
  first_cost : 2^2122 * first v < buyer v
  second_cost : 2^2122 * second v < buyer v
  third_cost : 2^2122 * third v < buyer v

private theorem one_gate (s a k m v : ℕ) (hv : 0 < v)
    (base : m < s) (smod : s%9 = 0) (mmod : m%9 = 8)
    (alarge : 22 ≤ a) (budget : (2*k)*s ≤ 19327352832*a) :
    0 < s*v-m ∧ (s*v-m)%9 = 1 ∧
      k*(s*v-m) < 4799302354+19327352832*(a*v-11) := by
  have large : m < s*v := base.trans_le (Nat.le_mul_of_pos_right s hv)
  have undone : s*v-m+m = s*v := Nat.sub_add_cancel large.le
  have divisible : (s*v)%9 = 0 := by
    rw [Nat.mul_mod,smod,Nat.zero_mul]
  have residue : ((s*v-m)%9 + m%9)%9 = 0 := by
    rw [← Nat.add_mod,undone,divisible]
  rw [mmod] at residue
  have aroom : 22 ≤ a*v := alarge.trans (Nat.le_mul_of_pos_right a hv)
  have room : a*v ≤ 2*(a*v-11) := by omega
  have twice : 2*(k*(s*v-m)) ≤ 2*(19327352832*(a*v-11)) := calc
    2*(k*(s*v-m)) ≤ 2*(k*(s*v)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left k (Nat.sub_le _ _))
    _ = ((2*k)*s)*v := by simp only [Nat.mul_assoc]
    _ ≤ (19327352832*a)*v := Nat.mul_le_mul_right v budget
    _ = 19327352832*(a*v) := Nat.mul_assoc _ _ _
    _ ≤ 19327352832*(2*(a*v-11)) := Nat.mul_le_mul_left _ room
    _ = 2*(19327352832*(a*v-11)) := Nat.mul_left_comm _ _ _
  exact ⟨by omega,by omega,by omega⟩

theorem facts {v : ℕ} (hv : 0 < v) : Scalars v := by
  have c1 := one_gate (2^4178*3^25824) (2^169*3^29672) (2^2122)
    606065417653505194069910181206 v hv (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have c2 := one_gate (2^42854*3^40) (2^169*3^29672) (2^2122)
    606065417653505194069910181206 v hv (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have c3 := one_gate (2^39109*3^3785) (2^169*3^29672) (2^2122)
    606065417653505194069910181206 v hv (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨c1.1,c2.1,c3.1,c1.2.1,c2.2.1,c3.2.1,c1.2.2,c2.2.2,c3.2.2⟩


end CollatzConjecture.Row314Signed2031Scalar


namespace CollatzConjecture.Row314Signed2031Paid
open Row314Signed2031Batch (Certificate buyer)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

/-- All three real gates, their original-price comparisons, and the four ordinary joins. -/
theorem certificate {v : ℕ} (hv : 0<v) : Certificate v := by
  have s := Row314Signed2031Scalar.facts hv
  exact ⟨s.first_positive,s.second_positive,s.third_positive,
    s.first_address,s.second_address,s.third_address,s.first_cost,s.second_cost,s.third_cost,
    Row314Signed2031Joins.join1 v hv,
    Row314Signed2031Joins.join2 v hv s.first_positive s.second_positive,
    Row314Signed2031Joins.join3 v hv,Row314Signed2031Joins.join4 v hv s.third_positive⟩

/-- The original buyer of the cheapest source-2031 slot pays throughout this mixed progression. -/
theorem paid {v : ℕ} (hv : 0<v) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : Below Row314BatchPointed.weight P (buyer v)) : Q P (buyer v) :=
  Row314Signed2031Batch.pay hv (certificate hv) inv below

end CollatzConjecture.Row314Signed2031Paid

#print axioms CollatzConjecture.Row314Signed2031Paid.certificate
#print axioms CollatzConjecture.Row314Signed2031Paid.paid
