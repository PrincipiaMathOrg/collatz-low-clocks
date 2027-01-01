import Collatz.Community.Ledger.OriginalSharpTowerObservationBlock
import Collatz.Community.Ledger.OriginalSharedTowerFeeSearch
import Collatz.Community.Ledger.OriginalSharpTowerPriceCuts
import Collatz.Community.Ledger.OriginalSharedTowerPriceBoundary

/-! # The exact incoming fee on the growing physical upper window

One fixed path pays at upper clock four at every integer fee through
155669. At every higher fee, cofinally many genuine fourth-residual
parents have a growing odd-step lower bound for every possible paid
contact, while the least-source original induction still pays the pair.
-/
namespace CollatzConjecture.OriginalSharpTowerObservation

open Function Filter
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalOddTowerObservationBlock (anchor depth precision head_odds head_line tail_line)
open OriginalSharpTowerObservationBlock (Placed origin spec)
open OriginalSharpTowerReference (initialNum positive_initial)
open TriplingPhysicalBitHorizonWords (Route odds itinerary)
open OriginalSharedTowerFeeSearch (best target targetStride class_iff target_line)
open OriginalSharedTowerPriceBoundary (Fifty)
open OriginalSharedTowerRankStep (least price)
open OriginalFourthSharedTowerReduction (lowerStart upperStart)
open OriginalRowZeroTwelveShortPath (accepts)
open OriginalUpperWindowDensity (Success sites)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidDiophantine (CZRational23)
open TriplingOneFamilySparseRequests (SourceRule RayBounds)
open TriplingMersenneSupport (paperRequests)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600

abbrev firstHardFee : ℕ := 155670

private theorem tower_cost {m B h j y : ℕ} (p : Placed m B) (scope : h ≤ depth m)
    (yp : 0<y) (paid : firstHardFee*y ≤ B) (hit : T^[j] y=T^[h] (anchor B)) :
    precision m+6+h<shortcutOddCount j y := by
  have scale:=p.scale
  have big : 2^500 ≤ B := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by omega : 500 ≤ 1000*m)).trans p.floor
  have small : y<anchor B := by
    have line:=head_line p.physical.binary
    change 155670*y ≤ B at paid
    omega
  apply OriginalOddTowerContactWindow.propagate (q:=89) (d:=176) p.tail small (by decide) ?_ ?_ scope hit
  · intro r room n time go
    exact OriginalSharpTowerPriceCuts.long p.pulse (tail_line p.physical.binary ((pow_dvd_pow 2 room).trans p.tail)) yp paid go time
  · intro n time go
    have room : 176 ≤ depth m := by dsimp only [depth];omega
    exact OriginalSharpTowerPriceCuts.early big p.pulse (by dsimp only [precision];omega)
      (tail_line p.physical.binary ((pow_dvd_pow 2 room).trans p.tail)) yp paid go time

/-- Every block index satisfies the incoming bound all the way through
clock `1000*m+109`, before any density filtering. -/
theorem scale_cost {m B s y j : ℕ} (p : Placed m B) (scope : s ≤ depth m+7)
    (yp : 0<y) (paid : firstHardFee*y ≤ B) (hit : T^[j] y=T^[s] (upper B)) :
    10*m<shortcutOddCount j y ∧ 10*m+s ≤ shortcutOddCount j y+1 := by
  have scale:=p.scale
  by_cases pre : s ≤ 7
  · have catchup : T^[j+(7-s)] y=anchor B := by
      rw [Nat.add_comm,iterate_add_apply,hit,←iterate_add_apply,Nat.sub_add_cancel pre]
    have high:=tower_cost (h:=0) p (Nat.zero_le _) yp paid catchup
    have split:=shortcutOddCount_add j (7-s) y
    rw [hit] at split
    have clock:=shortcutOddCount_le (7-s) (T^[s] (upper B))
    have head:=shortcutOddCount_add s (7-s) (upper B)
    rw [Nat.add_sub_of_le pre,head_odds p.physical.binary] at head
    dsimp only [precision] at high
    omega
  · let h:=s-7
    have eqn : s=h+7 := by dsimp only [h];omega
    have room : h ≤ depth m := by omega
    have enter : T^[j] y=T^[h] (anchor B) := by rw [hit,eqn,iterate_add_apply]
    have high:=tower_cost p room yp paid enter
    dsimp only [precision] at high
    omega

/-- The unscaled conclusion refers only to the physical parent and the
observed original upper clock. -/
def Window (F B : ℕ) : Prop := ∀ {s y j : ℕ}, 4*s ≤ 3*(B.log2+1) → 0<y → F*y ≤ B →
  T^[j] y=T^[s] (upper B) → B.log2+1+126*s<126*shortcutOddCount j y

theorem physical_window {m B F : ℕ} (p : Placed m B) (fee : firstHardFee ≤ F) : Window F B := by
  intro s y j scope yp paid hit
  have scale:=p.scale
  have len:=p.bits
  have room : s ≤ depth m+7 := by dsimp only [depth];omega
  have budget:=(scale_cost p room yp ((Nat.mul_le_mul_right y fee).trans paid) hit).2
  omega

noncomputable def parent (m t : ℕ) := origin m+stride m*t

private theorem floor : ∀ᶠ m in atTop, 2^(1000*m) ≤ origin m :=
  (eventually_ge_atTop 200).mono fun _ big=>(spec big).large

private theorem short (K : ℕ) : ∀ᶠ m in atTop, K*(accepts m (origin m)).card ≤ count m := by
  filter_upwards [eventually_ge_atTop 200,OriginalDyadicReferenceShort.scaled 82 initialNum K positive_initial]
    with m big est
  have data:=spec big
  apply est _ data.large data.initial
  intro t ht y j yp paid _ hit
  exact (scale_cost (s:=0) (data.points t ht) (Nat.zero_le _) yp
    ((Nat.mul_le_mul_right y (by decide : firstHardFee ≤ 196609)).trans paid) hit).1.le

structure Node (m B u : ℕ) : Prop where
  fifty : Fifty m B u
  window : Window firstHardFee B

private theorem transfer : ∀ᶠ m in atTop, ∀ t<count m, Success origin m t → ∃ u,Node m (parent m t) u := by
  filter_upwards [eventually_ge_atTop 200] with m big
  intro t ht no
  let B:=parent m t
  have p : Placed m B := (spec big).points t ht
  have ph:=p.physical
  obtain ⟨⟨u,power⟩,exactHeight⟩:=p.mass
  have res:=OriginalJointReturnResidual.scaled ph.large le_rfl ph.profile ph.live p.bits (D:=0) (by omega) rfl no
  refine ⟨u,⟨⟨ph,res,power,exactHeight,OriginalFourthSharedTowerReduction.paired ph.binary (by decide) power⟩,
     p.aligned,p.bits,?_⟩,physical_window p le_rfl⟩
  intro y j s cutoff yp paid hit
  exact (scale_cost p (by dsimp only [depth];omega) yp
    ((Nat.mul_le_mul_right y (by decide : firstHardFee ≤ 196609)).trans paid) hit).1

/-- Relative share one on the complete physical blocks. -/
theorem share (cz : CZRational23) :
    Tendsto (fun m=>((sites (fun m t=>∃ u,Node m (parent m t) u) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalUpperWindowDensity.share cz origin floor short _ transfer

/-- The selected genuine inputs lie beyond every prescribed cutoff. -/
theorem cofinal (cz : CZRational23) (L : ℕ) : ∃ B>L, ∃ m u, Node m B u := by
  obtain ⟨m,_,t,_,above,_,u,node⟩:=OriginalUpperWindowDensity.cofinal cz origin floor short _ transfer L
  exact ⟨parent m t,above,m,u,node⟩

/-- The least-source original induction pays these parents with the two
prescribed ordinary representatives. -/
theorem Node.source_step {m B u K : ℕ} (n : Node m B u) (raw : SourceRule paperRequests)
    (rows : RayBounds paperRequests K) {I : ℕ→Prop} (inv : Invariant I)
    (below : TriplingAgreementBelowWith price I B) : Q I B := n.fifty.source_step raw rows inv below

/-- One word, including its clock and odd count, valid throughout the
whole dyadic/ternary class. -/
def FixedAtFour (F : ℕ) : Prop := ∃ w : List Bool, w.length=66 ∧ odds w=55 ∧
  ∀ B : ℕ, B%128=106 → 3^50∣8192*B+25 → ∃ y>0, F*y ≤ B ∧ Route w y (T^[4] (upper B))

/-- Forty-nine odd steps followed by the forward parity string
`01011000101010000`, where one denotes an odd step. -/
def winningWord : List Bool := List.replicate 49 true ++
  [false,true,false,true,true,false,false,false,true,false,true,false,true,false,false,false,false]

/-- This single explicit word works for every parent in the full class
and every integer fee through 155669. -/
theorem winning_word {F B : ℕ} (fee : F ≤ 155669) (phase : B%128=106)
    (mass : 3^50∣8192*B+25) : ∃ y>0, F*y ≤ B ∧ Route winningWord y (T^[4] (upper B)) := by
  have path : Route winningWord best (target 4) :=
    (TriplingPhysicalBitHorizonWords.route_iff ..).mpr (by decide +kernel)
  have all : OriginalUniformIncomingWord.Uniform winningWord F
      OriginalSharedTowerFeeSearch.base OriginalSharedTowerFeeSearch.stride (target 4) (targetStride 4) := by
    apply (OriginalUniformIncomingWord.uniform_iff ..).mpr
    refine ⟨best,2^69,by decide +kernel,?_,path,by decide +kernel,?_⟩
    · exact (Nat.mul_le_mul_right best fee).trans (by decide +kernel)
    · exact (Nat.mul_le_mul_right (2^69) fee).trans (by decide +kernel)
  obtain ⟨t,rfl⟩:=(class_iff B).mp ⟨phase,mass⟩
  simpa only [upper,target_line 4 t (by decide)] using all t

theorem fixed_iff (F : ℕ) : FixedAtFour F ↔ F ≤ 155669 := by
  constructor
  · rintro ⟨w,_,_,fund⟩
    exact (OriginalSharedTowerFeeSearch.full_class_iff F).mp ⟨4,by decide,w,fund⟩
  · intro fees
    exact ⟨winningWord,by decide +kernel,by decide +kernel,fun _ p h=>winning_word fees p h⟩

private theorem bit_cap (b : ℕ) (loss : b+1+126*4<126*55) : b+1 ≤ 6425 := by omega

/-- A funded fixed word at clock four rules out the growing-window bound
above a finite bit length, even without a sparse or residual assumption. -/
theorem fixed_window_cap {F B : ℕ} (fund : FixedAtFour F) (phase : B%128=106)
    (mass : 3^50∣8192*B+25) (window : Window F B) : B.log2+1 ≤ 6425 := by
  obtain ⟨w,length,number,fund⟩:=fund
  obtain ⟨y,yp,paid,route⟩:=fund B phase mass
  obtain ⟨hit,count⟩:=itinerary route
  rw [length] at hit count
  rw [number] at count
  have base : 106 ≤ B := phase ▸ Nat.mod_le B 128
  have pos : 0<B := (by decide : 0<106).trans_le base
  have bits : 5 ≤ B.log2 := (Nat.le_log2 pos.ne').mpr ((by decide : 2^5 ≤ 106).trans base)
  have scope : 4*4 ≤ 3*(B.log2+1) := (by decide : 4*4 ≤ 3*(5+1)).trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ bits))
  have loss:=window (s:=4) (j:=66) scope yp paid hit
  rw [count] at loss
  exact bit_cap _ loss

/-- The high-cost upper observation and the successful original least-
source induction are required at the same physical parent. -/
structure Hard (F B : ℕ) : Prop where
  sparse : TriplingMersenneSupport.S B
  residual : TriplingFullHorizonResidual.Residual4 B
  binary : B%128=106
  height : ¬3^51∣8192*B+25
  starts : ∃ u, 8192*B+25=3^50*u ∧ lowerStart 50 u<least B ∧ upperStart 50 u<least B
  window : Window F B
  step : ∀ I : ℕ→Prop, Invariant I → TriplingAgreementBelowWith price I B → Q I B

private theorem node_hard {F m B u K : ℕ} (n : Node m B u) (fee : firstHardFee ≤ F)
    (raw : SourceRule paperRequests) (rows : RayBounds paperRequests K) : Hard F B := by
  refine ⟨n.fifty.site.sparse,n.fifty.site.residual,n.fifty.site.physical.binary,n.fifty.site.exact_height,
    ⟨u,n.fifty.site.power,n.fifty.source_prices⟩,?_,fun _ inv below=>n.source_step raw rows inv below⟩
  intro s y j scope yp paid hit
  exact n.window scope yp ((Nat.mul_le_mul_right y fee).trans paid) hit

/-- One cofinal sequence of residual parents serves every fee from
155670 upward, including the original 196609 fee. -/
theorem all_large_fees {K : ℕ} (cz : CZRational23) (raw : SourceRule paperRequests)
    (rows : RayBounds paperRequests K) (L : ℕ) : ∃ B>L, ∀ F ≥ 155670, Hard F B := by
  obtain ⟨B,above,m,u,n⟩:=cofinal cz L
  exact ⟨B,above,fun _ fee=>node_hard n fee raw rows⟩

private theorem log_bound {n B : ℕ} (above : 2^n<B) : n ≤ B.log2 :=
  (Nat.le_log2 ((by positivity : 0<2^n).trans above).ne').mpr above.le

/-- Sharp fee classification for both the full uniform class and the
cofinal actual residuals. The growing-window clause quantifies over all
donor words, all source values and all incoming clocks. -/
theorem dichotomy {K : ℕ} (cz : CZRational23) (raw : SourceRule paperRequests)
    (rows : RayBounds paperRequests K) (F : ℕ) :
    (FixedAtFour F ↔ F ≤ 155669) ∧ ((∀ L, ∃ B>L, Hard F B) ↔ 155670 ≤ F) := by
  refine ⟨fixed_iff F,?_,?_⟩
  · intro many
    by_contra! small
    have fixed:=(fixed_iff F).mpr (by omega)
    obtain ⟨B,above,n⟩:=many (2^6425)
    obtain ⟨u,power,_,_⟩:=n.starts
    have cap:=fixed_window_cap fixed n.binary (Dvd.intro u power.symm) n.window
    exact (Nat.lt_of_succ_le cap).not_ge (log_bound above)
  · intro fee L
    obtain ⟨B,above,all⟩:=all_large_fees cz raw rows L
    exact ⟨B,above,all F fee⟩

#print axioms fixed_window_cap
#print axioms physical_window
#print axioms share
#print axioms dichotomy
end CollatzConjecture.OriginalSharpTowerObservation
