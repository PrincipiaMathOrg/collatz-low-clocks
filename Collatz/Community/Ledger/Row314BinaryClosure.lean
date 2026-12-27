import Collatz.Community.Ledger.Row314BinaryGatesAB
import Collatz.Community.Ledger.Row314BinaryGatesCD
import Collatz.Community.Ledger.Row314BinaryCoverA
import Collatz.Community.Ledger.Row314BinaryCoverB
import Collatz.Community.Ledger.Row314BinaryCoverC
import Collatz.Community.Ledger.Row314BinaryFloorDone
import Collatz.Community.Ledger.Row314MiddleLast

namespace CollatzConjecture.Row314BinaryTable
open Row314BinaryHelper (Budget X B)
open Row314BinaryJoin (Result fork)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def Needed (S : ℕ → Prop) := Need0 S ∧ Need1 S

theorem root {P H : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a : Got0 P H) (b : Got1 P H) : Result H (X P false) (X P true) 0 1 := by
  apply fork
  · apply fork
    · exact go0of4 inv a b
    apply fork
    · exact go2of8 inv a b
    exact go6of8 inv a b
  exact go1of2 inv a b

theorem all {P H S : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (budget : Budget P H S) (need : Needed S) (k : ℕ) (h : H k) :
    P (B k) ↔ P (9*B k-1) := by
  have a:=page0 inv budget need.1
  have b:=page1 inv budget need.2
  have r:=root inv a b k
  rw [one_mul,zero_add] at r
  exact r h
#print axioms root
#print axioms all
end CollatzConjecture.Row314BinaryTable

namespace CollatzConjecture.Row314BinarySeed
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BinaryTable (Needed)
set_option maxRecDepth 50000
set_option maxHeartbeats 80000000

theorem all_needed : Needed Shield :=
  ⟨⟨⟨⟨seedAp0,seedAp1⟩,⟨seedAp2,seedAp3⟩⟩,⟨⟨seedBp0,seedBp1⟩,⟨seedBp2,seedBp3⟩⟩⟩,⟨⟨⟨seedCp0,seedCp1⟩,⟨seedCp2,seedCp3⟩⟩,⟨⟨seedDp0,seedDp1⟩,⟨seedDp2,seedDp3⟩⟩⟩⟩
#print axioms all_needed
end CollatzConjecture.Row314BinarySeed

namespace CollatzConjecture.Row314BinaryPayment
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314BinaryHelper (B Budget)
open Row314BinaryTable (Needed)
open Row314MiddleFootprints (weight)
open Row314ShieldFloor (joint)
open Row314CrossedMiddleInventory (Demand)
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 2048

theorem b_eq (k : ℕ) : B k=Original54Crossed.B 15 (699858423+967458816*k) := by
  show _ = 27154738+37748736*(699858423+967458816*k)
  unfold B; ring

theorem prices (L k d : ℕ) (sc : Shield d) (one : d%576=82) (size : d<34359738368*B k) :
    weight L d < weight L (B k) ∧ joint L d < joint L (B k) := by
  have five : B k%2304=2098 := by unfold B;omega
  have nr : ¬Row314OwnThreeFourFive.Raised (B k) := by
    rw [b_eq];exact Row314MiddleCrossed2533.not_raised 15 _ (by rw [←b_eq];exact five)
  have nf : ¬Row314StratifiedPrice.Floor LowDonors (B k) := by
    rw [b_eq];exact Row314MiddleFourParallel.Cell15Form2.noFloor _
  have lb : ThreeRow224Price.Live (B k) := by
    rw [show B k=2098+2304*(B k/2304) by omega];exact Original54CrossedRank.h2live _
  have cost : 1073741824*d<36893488147419103232*B k := by omega
  constructor
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (B k)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleCrossed2533.helper_fee one sc) (Row314MiddleCrossed2533.caller_fee five nr nf) cost
  · change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ (B k)
    exact Row314MiddleFull19.wlt lb (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc) (Row314MiddleFull19.joint_caller_fee five nr nf) cost

theorem transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (shield : Needed Shield) (W : ℕ → ℕ)
    (lt : ∀ k d, Shield d → d%576=82 → d<34359738368*B k → W d < W (B k)) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (B k)) : Q P (B k) := by
  have budget : Budget P (fun j => TriplingAgreementBelowWith W P (B j)) Shield := by
    intro j d h sc one sz
    exact h d (by omega) (by omega) (lt j d sc one sz)
  exact Row314BinaryTable.all inv budget shield k below

theorem lastPay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (shield : Needed Shield) (L : ℕ) : Row314MiddleLast.LastPay L P := by
  intro k
  dsimp only
  rw [←b_eq]
  exact transfer inv shield (weight L) (fun i d s o z => (prices L i d s o z).1) k

theorem jointPay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (shield : Needed Shield) (L k : ℕ) :
    let x := Original54Crossed.B 15 (699858423+967458816*k)
    TriplingAgreementBelowWith (joint L) P x → Q P x := by
  dsimp only
  rw [←b_eq]
  exact transfer inv shield (joint L) (fun i d s o z => (prices L i d s o z).2) k

theorem eight {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (shield : Needed Shield) (L : ℕ) : Demand L P (fun _ _ => True) :=
  (Row314MiddleLast.demand_iff_last inv L).2 (lastPay inv shield L)

#print axioms prices
#print axioms transfer
#print axioms lastPay
#print axioms jointPay
#print axioms eight
end CollatzConjecture.Row314BinaryPayment

/-! Complete payment throughout the eight Middle cells of the crossed H2
chart. The joint claim below concerns the exceptional cell-15 progression.
No transfer to a residual-buyer rank is assumed. -/
namespace CollatzConjecture.Row314BinaryPaid
open ThreeLowPairRank (Q)
open Original54Crossed (B)
open Row314MiddleFootprints (weight)
open Row314BinarySeed (all_needed)
open Row314CrossedMiddleInventory (Eight)
open Row314MiddleLast (FloorCell)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

theorem lastPay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleLast.LastPay L P := Row314BinaryPayment.lastPay inv all_needed L

theorem jointPay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L k : ℕ) :
    let x := B 15 (699858423+967458816*k)
    TriplingAgreementBelowWith (Row314ShieldFloor.joint L) P x → Q P x :=
  Row314BinaryPayment.jointPay inv all_needed L k

theorem eight {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) (v : Fin 36) (q : ℕ) (which : Eight v)
    (below : TriplingAgreementBelowWith (weight L) P (B v q)) : Q P (B v q) :=
  Row314BinaryPayment.eight inv all_needed L v q which trivial below

theorem outside_floor_cells {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) (v : Fin 36) (q : ℕ) (hv : 13 ≤ v.val) (nf : ¬FloorCell v)
    (below : TriplingAgreementBelowWith (weight L) P (B v q)) : Q P (B v q) := by
  by_cases h : Eight v
  · exact eight inv L v q h below
  exact Row314MiddleLast.paid_elsewhere inv L v q hv nf (fun e => h (.inl e.1)) below

#print axioms lastPay
#print axioms jointPay
#print axioms eight
#print axioms outside_floor_cells
end CollatzConjecture.Row314BinaryPaid

namespace CollatzConjecture.Row314BinaryJoint
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314LocalizedFootprints (LowDonors)
open Original54Crossed (B)
open Row314ShieldFloor (joint)
open Row314MiddleFootprints (Kept)
open Row314CrossedH2Kept
open Row314MiddleFourParallel
open Row314MiddleTwoHelpers
open Row314CrossedMiddleInventory (Eight)
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 2048

theorem swap {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    {x d i j k l : ℕ} (v : Fin 36) (q : ℕ) (e : x=B v q)
    (five : x%2304=2098) (one : d%576=82) (sc : Shield d)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors (B v q))
    (cost : 1073741824*d<36893488147419103232*x)
    (meet : shortcutStep^[i] (9*x-1)=shortcutStep^[j] d ∧ shortcutStep^[k] x=shortcutStep^[l] (9*d-1))
    (below : TriplingAgreementBelowWith (joint L) P x) : Q P x := by
  have nr : ¬Row314OwnThreeFourFive.Raised x := by
    rw [e];exact Row314MiddleCrossed2533.not_raised v _ (by rw [←e];exact five)
  have live : ThreeRow224Price.Live x := by
    rw [show x=2098+2304*(x/2304) by omega];exact Original54CrossedRank.h2live _
  rw [←e] at nf
  have cheaper : joint L d < joint L x := by
    change ThreeRow314Price.weight L _ _ d < ThreeRow314Price.weight L _ _ x
    exact Row314MiddleFull19.wlt live (by omega) (Row314MiddleFull19.live_one one) (by omega)
      (Row314MiddleFull19.joint_helper_fee one sc) (Row314MiddleFull19.joint_caller_fee five nr nf) cost
  exact Row314MiddleFull19.buyX inv (by omega) (by omega) cheaper meet.1 meet.2 below

open MiddlePartners2633.Cell26 in
theorem c26_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (joint L) P (B 26 (11772124+43046721*m))) : Q P (B 26 (11772124+43046721*m)) := by
  rw [←b_eq] at below ⊢
  exact swap inv L (d:=d m) 26 _ (b_eq m) (by unfold b; omega) (by unfold d; omega) (shield m)
    (Floor2629.floor26 _) (by unfold b d; omega) (contacts m) below

open Row314MiddleFull27.Cell27Form0 in
theorem c27_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (joint L) P (B 27 (21652921+43046721*m))) : Q P (B 27 (21652921+43046721*m)) := by
  rw [←b_eq] at below ⊢
  exact swap inv L (d:=d m) 27 _ (b_eq m) (by unfold b; omega) (by unfold d; omega) (shield m)
    (Floor27.floor27 _) (by unfold b d; omega) (contacts m) below

open Row314MiddleFull27.Cell27Form1 in
theorem c27_1 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (joint L) P (B 27 (3613010+4782969*m))) : Q P (B 27 (3613010+4782969*m)) := by
  rw [←b_eq] at below ⊢
  exact swap inv L (d:=d m) 27 _ (b_eq m) (by unfold b; omega) (by unfold d; omega) (shield m)
    (Floor27.floor27 _) (by unfold b d; omega) (contacts m) below

open Row314MiddleFull27.Cell27Form2 in
theorem c27_2 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (joint L) P (B 27 (12116066+14348907*m))) : Q P (B 27 (12116066+14348907*m)) := by
  rw [←b_eq] at below ⊢
  exact swap inv L (d:=d m) 27 _ (b_eq m) (by unfold b; omega) (by unfold d; omega) (shield m)
    (Floor27.floor27 _) (by unfold b d; omega) (contacts m) below

open Row314MiddleCell29Partner in
theorem c29_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (joint L) P (B 29 (34821528+43046721*m))) : Q P (B 29 (34821528+43046721*m)) := by
  rw [←b_eq] at below ⊢
  exact swap inv L (d:=d m) 29 _ (b_eq m) (by unfold b; omega) (by unfold d; omega) (shield m)
    (Floor2629.floor29 _) (by unfold b d; omega) (contacts m) below

open MiddlePartners2633.Cell33 in
theorem c33_0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L m : ℕ)
    (below : TriplingAgreementBelowWith (joint L) P (B 33 (39147970+43046721*m))) : Q P (B 33 (39147970+43046721*m)) := by
  rw [←b_eq] at below ⊢
  exact swap inv L (d:=d m) 33 _ (b_eq m) (by unfold b; omega) (by unfold d; omega) (shield m)
    (KeptFloor.floor33 _) (by unfold b d; omega) (contacts m) below

theorem eight_kept {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) (v : Fin 36) (q : ℕ) (e : Eight v) (kept : Kept (B v q))
    (below : TriplingAgreementBelowWith (joint L) P (B v q)) : Q P (B v q) := by
  unfold Eight Row314CrossedMiddleInventory.Six at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · by_cases h0 : q%967458816=699858423
    · rw [show q=699858423+967458816*(q/967458816) by omega] at below ⊢
      exact Row314BinaryPaid.jointPay inv L _ below
    by_cases h1 : q%33059881728=13506085517
    · rw [show q=13506085517+33059881728*(q/33059881728) by omega] at below ⊢
      exact (Cell15Row1.full inv L _).2 below
    by_cases h2 : q%892616806656=818507403149
    · rw [show q=818507403149+892616806656*(q/892616806656) by omega] at below ⊢
      exact (Cell15Form2.full15 inv L _).2 below
    by_cases h3 : q%892616806656=322609177229
    · rw [show q=322609177229+892616806656*(q/892616806656) by omega] at below ⊢
      exact (Cell15Row3.full inv L _).2 below
    by_cases h4 : q%892616806656=223429532045
    · rw [show q=223429532045+892616806656*(q/892616806656) by omega] at below ⊢
      exact (Cell15Row4.full inv L _).2 below
    exact (crossed_not_kept_off_15 q (by omega) kept).elim
  · by_cases h0 : q%129140163=48768888
    · rw [show q=48768888+129140163*(q/129140163) by omega] at below ⊢
      exact (Cell32Row0.full inv L _).2 below
    by_cases h1 : q%3486784401=1704207603
    · rw [show q=1704207603+3486784401*(q/3486784401) by omega] at below ⊢
      exact (Cell32Form1.full32 inv L _).2 below
    by_cases h2 : q%3486784401=2091628092
    · rw [show q=2091628092+3486784401*(q/3486784401) by omega] at below ⊢
      exact (Cell32Form2.full32 inv L _).2 below
    by_cases h3 : q%3486784401=2866469070
    · rw [show q=2866469070+3486784401*(q/3486784401) by omega] at below ⊢
      exact (Cell32Form3.full32 inv L _).2 below
    exact (crossed_not_kept_off_32 q (by omega) kept).elim
  · by_cases h0 : q%43046721=1730890
    · rw [show q=1730890+43046721*(q/43046721) by omega] at below ⊢
      exact Row314MiddleFull19Cut.paid_joint inv L _ below
    exact (crossed_not_kept_off_19 q (by omega) kept).elim
  · exact (Row314MiddleComplete22.kept_paid inv L q kept).2 below
  · by_cases h0 : q%43046721=11772124
    · rw [show q=11772124+43046721*(q/43046721) by omega] at below ⊢
      exact c26_0 inv L _ below
    exact (crossed_not_kept_off_26 q (by omega) kept).elim
  · by_cases h0 : q%43046721=21652921
    · rw [show q=21652921+43046721*(q/43046721) by omega] at below ⊢
      exact c27_0 inv L _ below
    by_cases h1 : q%129140163=70574576
    · rw [show q=3613010+4782969*(14+27*(q/129140163)) by exact (show q=70574576+129140163*(q/129140163) by omega).trans (by ring)] at below ⊢
      exact c27_1 inv L _ below
    by_cases h2 : q%3486784401=987841742
    · rw [show q=12116066+14348907*(68+243*(q/3486784401)) by exact (show q=987841742+3486784401*(q/3486784401) by omega).trans (by ring)] at below ⊢
      exact c27_2 inv L _ below
    by_cases h3 : q%3486784401=213000764
    · rw [show q=12116066+14348907*(14+243*(q/3486784401)) by exact (show q=213000764+3486784401*(q/3486784401) by omega).trans (by ring)] at below ⊢
      exact c27_2 inv L _ below
    by_cases h4 : q%3486784401=2150103209
    · rw [show q=12116066+14348907*(149+243*(q/3486784401)) by exact (show q=2150103209+3486784401*(q/3486784401) by omega).trans (by ring)] at below ⊢
      exact c27_2 inv L _ below
    exact (crossed_not_kept_off_27 q (by omega) kept).elim
  · by_cases h0 : q%43046721=34821528
    · rw [show q=34821528+43046721*(q/43046721) by omega] at below ⊢
      exact c29_0 inv L _ below
    exact (crossed_not_kept_off_29 q (by omega) kept).elim
  · by_cases h0 : q%43046721=39147970
    · rw [show q=39147970+43046721*(q/43046721) by omega] at below ⊢
      exact c33_0 inv L _ below
    exact (crossed_not_kept_off_33 q (by omega) kept).elim

theorem eight_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) (v : Fin 36) (q : ℕ) (e : Eight v) (kept : Row314ShieldFloor.Kept' (B v q))
    (below : TriplingAgreementBelowWith (joint L) P (B v q)) : Q P (B v q) :=
  eight_kept inv L v q e (Row314ShieldFloor.kept_subset kept) below

/-- The joint-rank guard selects no additional cell in the 13..35 chart. -/
theorem joint_chart {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : ℕ) (v : Fin 36) (q : ℕ) (hv : 13 ≤ v.val)
    (nf : ¬Row314MiddleLast.FloorCell v) (kept : Row314ShieldFloor.Kept' (B v q))
    (below : TriplingAgreementBelowWith (joint L) P (B v q)) : Q P (B v q) := by
  by_cases e : Eight v
  · exact eight_joint inv L v q e kept below
  exfalso
  apply absurd (Row314ShieldFloor.kept_subset kept)
  have a : v=13 ∨ v=14 ∨ v=16 ∨ v=17 ∨ v=21 ∨ v=23 ∨ v=24 ∨ v=25 ∨ v=30 ∨ v=35 := by
    unfold Eight Row314CrossedMiddleInventory.Six at e
    unfold Row314MiddleLast.FloorCell at nf
    omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact crossed_not_kept_13 q
  · exact crossed_not_kept_14 q
  · exact crossed_not_kept_16 q
  · exact crossed_not_kept_17 q
  · exact crossed_not_kept_21 q
  · exact crossed_not_kept_23 q
  · exact crossed_not_kept_24 q
  · exact crossed_not_kept_25 q
  · exact crossed_not_kept_30 q
  · exact crossed_not_kept_35 q

def Ask (P : ℕ → Prop) (L : ℕ) (C : Fin 36 → Prop) :=
  ∀ (v : Fin 36) (q : ℕ), 13 ≤ v.val → C v → Row314ShieldFloor.Kept' (B v q) →
    TriplingAgreementBelowWith (joint L) P (B v q) → Q P (B v q)

theorem floor_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Ask P L (fun _ => True) ↔ Ask P L Row314MiddleLast.FloorCell := by
  constructor
  · exact fun h v q hv _ => h v q hv trivial
  intro h v q hv _
  by_cases f : Row314MiddleLast.FloorCell v
  · exact h v q hv f
  exact joint_chart inv L v q hv f
#print axioms joint_chart
#print axioms floor_iff

#print axioms swap
#print axioms eight_kept
#print axioms eight_joint
end CollatzConjecture.Row314BinaryJoint

namespace CollatzConjecture.Row314BinaryJoint
open Original54Crossed (B)
open Row314ShieldFloor (Kept' joint)
open ThreeLowPairRank (Q)

/-- All 23 cells in the crossed companion-five chart at one joint price.
This leaves the even branch and sources outside the chart untouched. -/
theorem all_crossed {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Ask P L (fun _ => True) := by
  apply (floor_iff inv L).mpr
  intro v q _ hf kept
  exact (Row314BinaryFloor.five_excluded v q hf kept).elim

theorem at_caller {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (hv : 13 ≤ v.val) (kept : Kept' (B v q))
    (below : TriplingAgreementBelowWith (joint L) P (B v q)) : Q P (B v q) :=
  all_crossed inv L v q hv trivial kept below

/-- On this chart even the Kept' premise can be discharged. The Below
premise is still a hypothesis at the actual caller for every comparison. -/
theorem all_parameters {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    (v : Fin 36) (q : ℕ) (hv : 13 ≤ v.val)
    (below : TriplingAgreementBelowWith (joint L) P (B v q)) : Q P (B v q) := by
  by_cases kept : Kept' (B v q)
  · exact at_caller inv L v q hv kept below
  have res : B v q%2304=2098 := by
    rcases (Original54Crossed.rows v q).1 with p|p
    · exact (Nat.not_lt_of_ge hv p.2).elim
    exact p.1
  generalize B v q = b at res kept below ⊢
  have live : ThreeRow224Price.Live b := by
    rw [show b=2098+2304*(b/2304) by omega]
    exact Original54CrossedRank.h2live _
  obtain ⟨h,rfl,cls⟩ : ∃ h : ℕ, b=82+288*h ∧ h%8=7 :=
    ⟨b/288,by omega,by omega⟩
  exact Row314ShieldFloor.comp_five (E:=Row314MiddleFootprints.Allowed) (L:=L) (h:=h)
    inv cls kept live below

#print axioms all_parameters
#print axioms all_crossed
#print axioms at_caller
end CollatzConjecture.Row314BinaryJoint

namespace CollatzConjecture.Row314BinaryOutside
open Row314ShieldFloor (joint Remaining' Explicit')
open Original54CrossedRank (Swapped)
open Row314TariffBottom (parent Goal)
open Row314CommonRank (Paid)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

def OnChart (h : ℕ) := ∃ (v : Fin 36) (q : ℕ), 13 ≤ v.val ∧ parent h=Original54Crossed.B v q

/-- An actual remaining source at the same joint price. Explicit' contains
the original Tight, non-special, non-Six and non-Checked tests. -/
def Source (L h : ℕ) := Explicit' h ∧ ¬Paid (joint L) h ∧ ¬OnChart h ∧
  ¬Swapped (joint L) (parent h)

def Outside (L : ℕ) (P : ℕ → Prop) := ∀ h, Source L h → Goal (joint L) P h

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Remaining' L P ↔ Outside L P := by
  constructor
  · rintro done h ⟨⟨tight,ns,n6,nc⟩,np,_,_⟩
    exact done h tight ns n6 np nc
  intro outside h tight ns n6 np nc below
  by_cases inside : OnChart h
  · obtain ⟨v,q,hv,e⟩:=inside
    rw [e] at below ⊢
    exact Row314BinaryJoint.all_parameters inv L v q hv below
  by_cases sw : Swapped (joint L) (parent h)
  · exact Original54CrossedRank.buy inv sw below
  exact outside h ⟨⟨tight,ns,n6,nc⟩,np,inside,sw⟩ below

theorem open_steps_iff_outside {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Outside L ReachesOne :=
  (Row314ShieldFloor.open_steps_iff_remaining' big).trans (remaining_iff invariant L)

theorem collatz_iff_outside {L : ℕ} (big : 2^77<L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Outside L ReachesOne :=
  (Row314ShieldFloor.collatz_iff_remaining' big).trans (remaining_iff invariant L)

#print axioms remaining_iff
#print axioms open_steps_iff_outside
#print axioms collatz_iff_outside
end CollatzConjecture.Row314BinaryOutside
