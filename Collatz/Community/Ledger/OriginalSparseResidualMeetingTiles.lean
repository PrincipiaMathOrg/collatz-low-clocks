import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.OneFamilyRetainedSource
import Collatz.Community.Ledger.Residual4MergeForm

namespace CollatzConjecture.OriginalSparseResidualMeetingTiles
open Function TriplingOneFamilySparseRequests
open TriplingFullHorizonResidual (Residual4 test4)
open OneFamilyRetainedSource (ForwardPaid)
open private HasWalletLabel labels_of_old label_of_search from
  Collatz.Community.Ledger.TriplingFullHorizonResidual
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private structure Seed where
  four : Bool
  parameter : ℕ
  clock : ℕ

private def zeroRay : RequestRay := ⟨615,576,154,144⟩
private def fourRay : RequestRay := ⟨21735,13824,55018,34992⟩
private def ray (p : Seed) := if p.four then fourRay else zeroRay
private def buyer (p : Seed) := parent (ray p) p.parameter
private def seeds : List Seed := [
  ⟨false,68,35⟩, ⟨true,3,37⟩, ⟨false,204,40⟩, ⟨false,418,54⟩,
  ⟨false,1298,61⟩, ⟨false,420,71⟩, ⟨false,100,100⟩, ⟨false,276,103⟩]

private theorem ray_member (p : Seed) : ray p ∈ TriplingMersenneSupport.paperRequests := by
  unfold ray
  split
  · apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨TriplingMersenneSupport.chunks[0]!, ?_, ?_⟩
    · exact List.mem_of_getElem? (show TriplingMersenneSupport.chunks[0]? =
        some (TriplingMersenneSupport.chunks[0]!) by decide +kernel)
    · decide +kernel
  · apply List.mem_append_left
    decide +kernel

private def Facts (p : Seed) : Prop :=
  0 < buyer p ∧ buyer p < 196609 ∧ buyer p % 144 = 10 ∧ 0 < (ray p).parentStride ∧
    drops (source (ray p) p.parameter) (Nat.size (source (ray p) p.parameter))
      (source (ray p) p.parameter) = false ∧
    shortcutStep^[p.clock] (buyer p) = shortcutStep^[p.clock] (9*buyer p-1) ∧
    shortcutSlope p.clock (buyer p) = 9 * shortcutSlope p.clock (9*buyer p-1)

private def check (p : Seed) : Bool := by
  exact @decide (Facts p) (by unfold Facts; infer_instance)

private theorem facts {p : Seed} (hp : p ∈ seeds) : Facts p := by
  have good : seeds.all check = true := by decide +kernel
  letI : Decidable (Facts p) := by unfold Facts; infer_instance
  exact of_decide_eq_true (List.all_eq_true.mp good p hp)

private theorem small_residual {b : ℕ} (small : b < 196609) (phase : b%144=10) : Residual4 b := by
  let k := b/144
  have addr : b=10+144*k := by dsimp [k]; omega
  have reject : test4 k=false := by
    cases ans : test4 k with
    | false => rfl
    | true =>
      exfalso
      have noLabel : ¬HasWalletLabel (fun _ => True) (10+144*k) (10+144*k) := by
        rintro ⟨y,pos,cost,_⟩
        omega
      apply noLabel
      obtain old|both := Bool.or_eq_true_iff.mp ans
      · exact (labels_of_old (P:=fun _ => True) (fun _ => Iff.rfl) old).1
      · obtain ⟨lo,_⟩ := Bool.and_eq_true_iff.mp both
        exact label_of_search (P:=fun _ => True) (fun _ => Iff.rfl) lo
  exact reject

/-- Initial buyer and common clock of each physical progression. -/
def tiles : List (ℕ × ℕ) := seeds.map fun p => (buyer p,p.clock)

/-- Physical parents with a fixed-clock merger at every natural cofactor. -/
def Covered (b : ℕ) : Prop :=
  ∃ p ∈ tiles, ∃ t : ℕ, b=p.1+2^p.2*t

/-- Original residual parents at the first address of each certified progression. -/
def bases : List ℕ := seeds.map buyer

theorem meeting {b : ℕ} (hit : Covered b) :
    ∃ j : ℕ, shortcutStep^[j] b=shortcutStep^[j] (9*b-1) := by
  obtain ⟨pair,mem,t,addr⟩ := hit
  obtain ⟨p,hp,eqn⟩ := List.mem_map.mp mem
  subst pair
  change b=buyer p+2^p.clock*t at addr
  obtain ⟨pos,_,_,_,_,base,slope⟩ := facts hp
  have mulEq : 9*(buyer p+2^p.clock*t)=9*buyer p+2^p.clock*(9*t) := by ring
  have upper : 9*(buyer p+2^p.clock*t)-1=(9*buyer p-1)+2^p.clock*(9*t) := by omega
  refine ⟨p.clock, ?_⟩
  rw [addr,upper,shortcutIterate_add_pow,shortcutIterate_add_pow,base,slope]
  ring

theorem genuine : bases.length=8 ∧ bases.Nodup ∧ ∀ b ∈ bases,
    Covered b ∧ TriplingMersenneSupport.S b ∧ Residual4 b ∧ ¬ForwardPaid b := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro b h
  change b ∈ seeds.map buyer at h
  obtain ⟨p,hp,addr⟩ := List.mem_map.mp h
  subst b
  obtain ⟨_,small,phase,stride,alive,_,_⟩ := facts hp
  refine ⟨⟨(buyer p,p.clock),List.mem_map.mpr ⟨p,hp,rfl⟩,0,by simp⟩, ?_, small_residual small phase, ?_⟩
  · exact sparse_of_request (ray_member p) stride phase alive
  · rintro ⟨i,j,pos,cost,_,_⟩
    omega

/-- The published original meeting criterion after paying the eight progressions. -/
theorem collatz_iff_remaining :
    (∀ n, 0 < n → ReachesOne n) ↔
    (∀ b, 0 < b → TriplingMersenneSupport.S b → Residual4 b → ¬Covered b →
      OriginalWalletGraph.Meet b (9*b-1)) := by
  rw [Residual4MergeForm.collatz_iff_meet_on_r4]
  constructor
  · intro all b pos sp res _
    exact all b pos sp res
  · intro rest b pos sp res
    by_cases hit : Covered b
    · obtain ⟨j,m⟩ := meeting hit
      exact ⟨j,j,m⟩
    · exact rest b pos sp res hit

#print axioms meeting
#print axioms genuine
#print axioms collatz_iff_remaining
end CollatzConjecture.OriginalSparseResidualMeetingTiles
