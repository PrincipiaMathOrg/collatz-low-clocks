import Collatz.Community.Ledger.OriginalDyadicFiftyPlacement
import Collatz.Community.Ledger.OriginalDyadicPaidResidual
import Collatz.Community.Ledger.OriginalSharedTowerRankStep

/-! # A strict distinction between two prices on actual residual inputs

At exact height 50 the same pair comparison still reduces to two
smaller positive ordinary starts. Both are below the least live
source. The lower start pays the original fee. Every start that pays
that fee and enters any of the first five upper states must spend
arbitrarily many odd steps on cofinal genuine fourth-residual parents.
At exact height 51 both original fees are paid by fixed incoming paths.
-/
namespace CollatzConjecture.OriginalSharedTowerPriceBoundary

open Function Filter
open OriginalDyadicFiftyPlacement (origin spec Expensive)
open OriginalDyadicFourthPriceBarrier (initialNum positive_initial fee)
open OriginalSharedTowerResidualFamilies (Site)
open OriginalFourthSharedTowerReduction (lowerStart upperStart)
open OriginalSharedTowerRankStep (least price)
open OriginalSharedTowerRankTable (Bound bounds)
open OriginalSinglePairReduction (upper Q)
open OriginalRowZeroTwelveShortPath (accepts)
open OriginalUpperWindowDensity (Success sites)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidDiophantine (CZRational23)
open TriplingOneFamilySparseRequests (SourceRule RayBounds)
open TriplingMersenneSupport (paperRequests)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 2200000

noncomputable def parent (m t : ℕ) := origin m+stride m*t

structure Fifty (m B u : ℕ) : Prop where
  site : Site B 50 u
  aligned : 2^14∣729*B+166
  bits : B.log2+1≤1251*m
  expensive : Expensive m B

private theorem floor : ∀ᶠ m in atTop, 2^(1000*m)≤origin m :=
  (eventually_ge_atTop 200).mono fun _ h=>(spec h).large

private theorem short (K : ℕ) : ∀ᶠ m in atTop, K*(accepts m (origin m)).card≤count m := by
  filter_upwards [eventually_ge_atTop 200,OriginalDyadicReferenceShort.scaled 66 initialNum K positive_initial]
    with m hm est
  have data:=spec hm
  apply est _ data.large data.initial
  intro t ht y j yp paid _ hit
  obtain ⟨_,_,_,_,cost⟩:=data.points t ht
  exact (cost (s:=0) (by decide) yp paid hit).le

private theorem transfer : ∀ᶠ m in atTop, ∀ t<count m,Success origin m t → ∃ u,Fifty m (parent m t) u := by
  filter_upwards [eventually_ge_atTop 200] with m hm
  intro t ht miss
  let B:=parent m t
  obtain ⟨cap,ph,al,⟨⟨u,factor⟩,exactHeight⟩,cost⟩:=(spec hm).points t ht
  change 8192*B+25=3^50*u at factor
  have res:=OriginalJointReturnResidual.scaled ph.large le_rfl ph.profile ph.live cap (D:=0) (by omega) rfl miss
  exact ⟨u,⟨ph,res,factor,exactHeight,OriginalFourthSharedTowerReduction.paired ph.binary (by decide) factor⟩,
    al,cap,cost⟩

theorem share (cz : CZRational23) :
    Tendsto (fun m=>((sites (fun m t=>∃ u,Fifty m (parent m t) u) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalUpperWindowDensity.share cz origin floor short _ transfer

private abbrev tier : Bound := ⟨14,73706986,18⟩
private theorem member : tier∈bounds := by decide +kernel

/-- Only the lower of the two physical starts needs an original-price
certificate for this conclusion. -/
theorem Fifty.lower_price {m B u : ℕ} (node : Fifty m B u) : fee*lowerStart 50 u≤B := by
  have large:=node.site.physical.large
  have cap : 8192*B+25≤8193*B := by omega
  have rate : (fee*2^42)*8193≤3^50 := by decide +kernel
  have times : 3^50*(fee*(2^42*u))≤3^50*B := calc
    _ = (fee*2^42)*(8192*B+25) := by rw [node.site.power];ring
    _ ≤ (fee*2^42)*(8193*B) := Nat.mul_le_mul_left _ cap
    _ ≤ _ := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right B rate
  have can:=Nat.le_of_mul_le_mul_left times (by decide : 0<3^50)
  exact (Nat.mul_le_mul_left fee (Nat.sub_le (2^42*u) 1)).trans can

theorem Fifty.source_prices {m B u : ℕ} (node : Fifty m B u) :
    lowerStart 50 u<least B ∧ upperStart 50 u<least B := by
  have hi:=OriginalSharedTowerRankStep.below_rank member (by decide : tier.height≤50)
    node.aligned node.site.power node.site.sparse
  have shape:=node.site.contacts.relation
  exact ⟨(by omega : lowerStart 50 u<upperStart 50 u).trans hi,hi⟩

theorem Fifty.source_step {m B u K : ℕ} (node : Fifty m B u)
    (raw : SourceRule paperRequests) (rows : RayBounds paperRequests K)
    {I : ℕ→Prop} (inv : ∀ n,I n ↔ I (T n)) (below : TriplingAgreementBelowWith price I B) : Q I B :=
  OriginalSharedTowerRankStep.step member (by decide : tier.height≤50)
    node.aligned node.site.power node.site.sparse raw rows inv below

/-- Every paid contact with the first five upper states uses a positive
fraction of the parent's bit length in odd steps, for every incoming clock. -/
theorem Fifty.bit_cost {m B u y j s : ℕ} (node : Fifty m B u) (scope : s≤4) (yp : 0<y)
    (paid : fee*y≤B) (hit : T^[j] y=T^[s] (upper B)) : B.log2+1<126*shortcutOddCount j y := by
  have size:=node.bits
  have high:=node.expensive scope yp paid hit
  omega

/-- Both sides of the fee threshold occur on cofinal genuine residuals.
At height fifty the incoming word, the paid source and the upper clock
through four may all depend on the input. -/
theorem boundary (cz : CZRational23) (L J : ℕ) :
    (∃ B>L,OriginalDyadicPaidResidual.Paid B) ∧
    ∃ B>L, ∃ m u, Fifty m B u ∧ fee*lowerStart 50 u≤B ∧ B<fee*upperStart 50 u ∧
      (∀ {y j s : ℕ}, s≤4 → 0<y → fee*y≤B → T^[j] y=T^[s] (upper B) → J<shortcutOddCount j y) := by
  obtain ⟨m,large,t,_,above,_,u,node⟩:=OriginalUpperWindowDensity.cofinal cz origin floor short _ transfer (max (max L J) 67)
  have jl : J < m := (le_max_right L J).trans_lt ((le_max_left ..).trans_lt large)
  have bl : L<parent m t := (le_max_left L J).trans_lt ((le_max_left ..).trans_lt above)
  have gap : parent m t<fee*upperStart 50 u := by
    by_contra! paid
    have high:=node.expensive (s:=4) (by decide) node.site.contacts.upper_pos paid node.site.contacts.upper_hit
    have lim:=shortcutOddCount_le (50-1+17) (upperStart 50 u)
    omega
  refine ⟨OriginalDyadicPaidResidual.cofinal cz L,_,bl,m,u,node,node.lower_price,gap,?_⟩
  intro y j s scope pos pay hit
  exact (by omega : J≤10*m).trans_lt (node.expensive scope pos pay hit)

#print axioms share
#print axioms Fifty.source_step
#print axioms Fifty.bit_cost
#print axioms boundary
end CollatzConjecture.OriginalSharedTowerPriceBoundary
