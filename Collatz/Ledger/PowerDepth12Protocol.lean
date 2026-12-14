import Collatz.Ledger.PowerUnmarkedFunding
import Collatz.Ledger.PowerDepth12Separation

/-!
# Carry the exact depth-12 cuts through each matched demand

The narrow list is an interface to the checked physical path trees.
A cleared old source has no displaced position at any price. A demand
at a new position must also pass the physical cut at that position.
-/
namespace CollatzConjecture.PowerDepth12Protocol
open PowerDepth12Origins (B shieldRays)
open PowerDepth12Separation (charts Clear)
open PowerUnmarkedFunding (Paid)
open PowerTariffPaths (Funded)
open PowerOwnerRelease (Eligible price)
open PowerReleasedFrontier (Matched Demand)
open PowerThreadPair (Marked)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (parent Below)
open Row314CriticalTransfer (Active Link)
open Row314CriticalOriginal (old)
open Row314ResidualBuyerRank (Source)
open ThreeLowPairRank (Q)
set_option maxRecDepth 64000
set_option maxHeartbeats 68000000
set_option exponentiation.threshold 8192

def narrow : List (ℕ × ℕ) := [
  (12495493373755474,17332899271409664),
  (4090176755859538,4333224817852416),
  (5918255975891026,8666449635704832),
  (388697732659150930,554652776685109248),
  (645745982986911826,1109305553370218496),
  (634032734651154514,2218611106740436992),
  (2645768483242066,4333224817852416),
  (140622885421138,8666449635704832),
  (18929214869078098,554652776685109248),
  (275977465196838994,1109305553370218496),
  (1373569770231300178,2218611106740436992),
  (1130251557666898,1444408272617472),
  (1513922505080914,2888816545234944),
  (161854525205250130,184884258895036416),
  (49134257742938194,369768517790072832),
  (37421009407180882,739537035580145664),
  (1843319442899026,4333224817852416),
  (3671398662930514,8666449635704832),
  (429783123524714578,554652776685109248),
  (686831373852475474,1109305553370218496),
  (1784423678886936658,2218611106740436992)]

def wide : List (ℕ × ℕ) := [
  (1354539073618,1320903770112),
  (2023144685650,1320903770112)]

def On (xs : List (ℕ × ℕ)) (b : ℕ) := ∃ r∈xs, ∃ v, b=r.1+r.2*v
def Full (xs : List (ℕ × ℕ)) := ∀ r∈xs, ∀ v, Funded (r.1+r.2*v)
def Edge (b : ℕ) := Marked b ∨ (Shield b ∧ On wide b)
def Restriction (h : ℕ) := ¬On narrow (parent h) ∧
  ∀ t, h=2^12*(2*t+1) → Edge (parent h)

private def physical (r : ℕ × ℕ) : ℕ × ℕ := (B r.1,2359296*r.2)
private theorem check : shieldRays.all (fun r => decide (physical r ∈ narrow ++ wide))=true :=
  by decide +kernel

variable {b t h d : ℕ}
theorem project (sh : Shield (B t)) : On narrow (B t) ∨ On wide (B t) := by
  obtain ⟨r,m,k,rfl⟩:=PowerDepth12Origins.shield_rays sh
  have mem:=of_decide_eq_true (List.all_eq_true.mp check r m)
  have eq : B (r.1+r.2*k)=(physical r).1+(physical r).2*k := by unfold physical B;dsimp;ring
  rcases List.mem_append.mp mem with n|w
  · exact .inl ⟨_,n,k,eq⟩
  exact .inr ⟨_,w,k,eq⟩

private def ready (r : ℕ × ℕ) : Bool :=
  decide (r.1%576=82 ∧ r.2%576=0) &&
    charts.any (fun c => decide (r.1 % c.1 = c.2 ∧ r.2 % c.1 = 0))

private theorem all_ready : (narrow ++ wide).all ready=true := by decide +kernel

theorem physical_unmarked (hit : On narrow b ∨ On wide b) : b%576=82 ∧ ¬Marked b := by
  have union : On (narrow ++ wide) b := by
    rcases hit with ⟨r,m,e⟩|⟨r,m,e⟩
    · exact ⟨r,List.mem_append.mpr (.inl m),e⟩
    exact ⟨r,List.mem_append.mpr (.inr m),e⟩
  obtain ⟨r,m,v,rfl⟩:=union
  have test:=List.all_eq_true.mp all_ready r m
  unfold ready at test
  obtain ⟨a,find⟩:=Bool.and_eq_true_iff.mp test
  obtain ⟨first,step⟩:=of_decide_eq_true a
  constructor
  · rw [Nat.add_mod,Nat.mul_mod,step,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
    exact first
  obtain ⟨c,mem,ok⟩:=List.any_eq_true.mp find
  obtain ⟨base,slope⟩:=of_decide_eq_true ok
  apply PowerDepth12Separation.unmarked
  refine ⟨c,mem,?_⟩
  rw [Nat.add_mod,Nat.mul_mod,slope,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  exact base

theorem paid (ok : Full narrow) (hit : On narrow b) : Paid b := by
  obtain ⟨one,off⟩:=physical_unmarked (.inl hit)
  obtain ⟨r,m,v,rfl⟩:=hit
  exact ⟨one,off,ok r m v⟩

theorem old_guard (ok : Full narrow) (src : Source h) : Restriction h := by
  have off : ¬On narrow (parent h) :=
    fun hit => PowerUnmarkedFunding.not_source (paid ok hit) src
  refine ⟨off,?_⟩
  rintro t rfl
  rcases src.stalled with ⟨_,sh⟩|⟨m,_⟩
  · refine .inr ⟨sh,?_⟩
    rw [PowerDepth12Origins.address] at off sh ⊢
    exact (project sh).resolve_left off
  exact .inl m

theorem physical_guard (ok : Full narrow) (act : Active price (parent h)) :
    Restriction h := by
  have off : ¬On narrow (parent h) :=
    fun hit => PowerUnmarkedFunding.inactive (paid ok hit) Eligible act
  refine ⟨off,?_⟩
  rintro t rfl
  rcases PowerStockShield.branch act with m|sh
  · exact .inl m
  refine .inr ⟨sh,?_⟩
  rw [PowerDepth12Origins.address] at off sh ⊢
  exact (project sh).resolve_left off

def Remaining (P : ℕ → Prop) :=
  ∀ h, Demand h → Restriction h → (∀ j, Matched j (parent h) → Restriction j) →
    Below price P (parent h) → Q P (parent h)

theorem reduction (ok : Full narrow) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  rw [PowerReleasedFrontier.open_steps_iff]
  constructor
  · exact fun solve h ask _ _ => solve h ask
  intro solve h ask
  have act := (PowerReleasedFrontier.exact_demand PowerReleasedFrontier.closed).mpr ask
  exact solve h ask (physical_guard ok act) (fun _ m => old_guard ok m.2.1.1)

theorem sparse_reduction (ok : Full narrow) : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    PowerDirectMatch.Remaining (fun h => PowerDepth13Both.Allowed h ∧ Restriction h) :=
  PowerDirectMatch.carry (fun _ src => ⟨PowerDepth13Both.retain src,old_guard ok src⟩)

#print axioms project
#print axioms physical_unmarked
#print axioms paid
#print axioms old_guard
#print axioms physical_guard
#print axioms reduction
#print axioms sparse_reduction
end CollatzConjecture.PowerDepth12Protocol
