import Collatz.Community.Ledger.OriginalOddTowerObservationBlock
import Collatz.Community.Ledger.OriginalOddTowerPriceCuts
import Collatz.Community.Ledger.OriginalSharedTowerPriceBoundary

/-! # A growing upper observation window on genuine fourth-residual parents

The complete height-50 blocks carry a long upper odd tower. Any donor
paid at the ordinary fee who contacts this increasing window must pay
an additional odd step for each additional observed upper clock, over
a positive fraction of the parent's binary length. The two named
partners still lie below the least original source.
-/
namespace CollatzConjecture.OriginalOddTowerObservation

open Function Filter
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalOddTowerObservationBlock (anchor depth precision Placed origin spec head_odds head_line tail_line)
open OriginalDyadicFourthPriceBarrier (initialNum positive_initial fee)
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
set_option exponentiation.threshold 450

private theorem tower_cost {m B h j y : ℕ} (p : Placed m B) (scope : h ≤ depth m)
    (yp : 0<y) (paid : fee*y ≤ B) (hit : T^[j] y=T^[h] (anchor B)) :
    precision m+6+h<shortcutOddCount j y := by
  have scale:=p.scale
  have big : 2^400 ≤ B := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by omega : 400 ≤ 1000*m)).trans p.floor
  have small : y<anchor B := by
    have line:=head_line p.physical.binary
    change 196609*y ≤ B at paid
    omega
  apply OriginalOddTowerContactWindow.propagate (q:=73) (d:=144) p.tail small (by decide) ?_ ?_ scope hit
  · intro r room n time go
    exact OriginalOddTowerPriceCuts.long p.pulse (tail_line p.physical.binary ((pow_dvd_pow 2 room).trans p.tail)) yp paid go time
  · intro n time go
    have room : 144 ≤ depth m := by dsimp only [depth];omega
    exact OriginalOddTowerPriceCuts.early big p.pulse (by dsimp only [precision];omega)
      (tail_line p.physical.binary ((pow_dvd_pow 2 room).trans p.tail)) yp paid go time

/-- Every block index satisfies the incoming bound all the way through
clock `1000*m+109`, before any density filtering. -/
theorem scale_cost {m B s y j : ℕ} (p : Placed m B) (scope : s ≤ depth m+7)
    (yp : 0<y) (paid : fee*y ≤ B) (hit : T^[j] y=T^[s] (upper B)) :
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
def Window (B : ℕ) : Prop := ∀ {s y j : ℕ}, 4*s ≤ 3*(B.log2+1) → 0<y → fee*y ≤ B →
  T^[j] y=T^[s] (upper B) → B.log2+1+126*s<126*shortcutOddCount j y

theorem physical_window {m B : ℕ} (p : Placed m B) : Window B := by
  intro s y j scope yp paid hit
  have scale:=p.scale
  have len:=p.bits
  have room : s ≤ depth m+7 := by dsimp only [depth];omega
  have budget:=(scale_cost p room yp paid hit).2
  omega

noncomputable def parent (m t : ℕ) := origin m+stride m*t

private theorem floor : ∀ᶠ m in atTop, 2^(1000*m) ≤ origin m :=
  (eventually_ge_atTop 200).mono fun _ big=>(spec big).large

private theorem short (K : ℕ) : ∀ᶠ m in atTop, K*(accepts m (origin m)).card ≤ count m := by
  filter_upwards [eventually_ge_atTop 200,OriginalDyadicReferenceShort.scaled 66 initialNum K positive_initial]
    with m big est
  have data:=spec big
  apply est _ data.large data.initial
  intro t ht y j yp paid _ hit
  exact (scale_cost (s:=0) (data.points t ht) (Nat.zero_le _) yp paid hit).1.le

structure Node (m B u : ℕ) : Prop where
  fifty : Fifty m B u
  window : Window B

private theorem transfer : ∀ᶠ m in atTop, ∀ t<count m, Success origin m t → ∃ u,Node m (parent m t) u := by
  filter_upwards [eventually_ge_atTop 200] with m big
  intro t ht no
  let B:=parent m t
  have p : Placed m B := (spec big).points t ht
  have ph:=p.physical
  obtain ⟨⟨u,power⟩,exactHeight⟩:=p.mass
  have res:=OriginalJointReturnResidual.scaled ph.large le_rfl ph.profile ph.live p.bits (D:=0) (by omega) rfl no
  refine ⟨u,⟨⟨ph,res,power,exactHeight,OriginalFourthSharedTowerReduction.paired ph.binary (by decide) power⟩,
     p.aligned,p.bits,?_⟩,physical_window p⟩
  intro y j s cutoff yp paid hit
  exact (scale_cost p (by dsimp only [depth];omega) yp paid hit).1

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

/-- The original sparse condition, historical fourth residual, exact
tower height, least-source prices and growing-window exclusion hold at
the same cofinal parents. -/
theorem cofinal_ranked {K : ℕ} (cz : CZRational23) (raw : SourceRule paperRequests)
    (rows : RayBounds paperRequests K) (L : ℕ) :
    ∃ B>L, TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
      Window B ∧ (∃ u, 8192*B+25=3^50*u ∧ ¬3^51∣8192*B+25 ∧
        lowerStart 50 u<least B ∧ upperStart 50 u<least B) ∧
      ∀ I : ℕ→Prop, Invariant I → TriplingAgreementBelowWith price I B → Q I B := by
  obtain ⟨B,above,m,u,n⟩:=cofinal cz L
  exact ⟨B,above,n.fifty.site.sparse,n.fifty.site.residual,n.window,
    ⟨u,n.fifty.site.power,n.fifty.site.exact_height,n.fifty.source_prices⟩,
    fun _ inv below=>n.source_step raw rows inv below⟩

#print axioms scale_cost
#print axioms physical_window
#print axioms share
#print axioms cofinal
#print axioms Node.source_step
#print axioms cofinal_ranked
end CollatzConjecture.OriginalOddTowerObservation
