import Collatz.Community.Ledger.ReverseParentWords
import Collatz.Community.Ledger.ReverseParentMinimum
import Collatz.Community.Ledger.BoundedRepresentativePurchase
import Collatz.Community.Ledger.IndependentTypedFrontier
namespace CollatzConjecture.ReverseTypedFrontier
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentEndpoints (least horizon)
open IndependentParentFrontier (Q Refines Menu)
open BoundedRepresentativePurchase (Supports Equivalent)
open ReverseParentWords (best words)
open MixedNamedEvenHelper (a B)
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 1800000

def upper (b : ℕ) := best words (shortcutStep^[4] (9*b-1))
def size (b : ℕ) := max (least b (horizon b)) (min (least (9*b-1) (horizon b)) (upper b))

theorem short (b : ℕ) : size b ≤ IndependentParentEndpoints.cap b :=
  max_le_max le_rfl (min_le_left ..)

private theorem positive (k n : ℕ) (p : 0<n) : 0<shortcutStep^[k] n := by
  have h:=minimum n k
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at h;omega

theorem supports (b : ℕ) (bot : Bottom b) : Supports b (size b) := by
  have pos : 0<b := by rcases bot with h|h|h <;> omega
  have hp : 0<9*b-1 := by omega
  obtain ⟨i,_,lo⟩:=IndependentParentEndpoints.attains b (horizon b)
  obtain ⟨j,_,hi⟩:=IndependentParentEndpoints.attains (9*b-1) (horizon b)
  refine ⟨least b (horizon b),min (least (9*b-1) (horizon b)) (upper b),
    lo ▸ positive i b pos,le_max_left ..,?_,le_max_right ..,?_,?_⟩
  · apply lt_min
    · exact hi ▸ positive j _ hp
    exact (ReverseParentWords.achieves _ (positive 4 _ hp)).1
  · rw [←lo];exact BoundedRepresentativePurchase.forward b i
  intro P inv
  by_cases first : least (9*b-1) (horizon b) ≤ upper b
  · rw [min_eq_left first,←hi];exact BoundedRepresentativePurchase.forward _ j inv
  rw [min_eq_right (Nat.le_of_not_ge first)]
  obtain ⟨_,k,e⟩:=ReverseParentWords.achieves _ (positive 4 _ hp)
  have back:=BoundedRepresentativePurchase.forward (upper b) k inv
  change shortcutStep^[k] (upper b)=shortcutStep^[4] (9*b-1) at e
  rw [e] at back
  exact (BoundedRepresentativePurchase.forward _ 4 inv).trans back.symm

def frontier := BoundedRepresentativePurchase.cut SingleBottomPrice.frontier size
def guarded (root : ℕ→Bool) := BoundedRepresentativePurchase.guarded root SingleBottomPrice.frontier size

theorem subset (b : ℕ) : frontier b ⊆ IndependentTypedFrontier.frontier b :=
  BoundedRepresentativePurchase.subset (short b)

theorem guarded_subset (root : ℕ→Bool) (b : ℕ) :
    guarded root b ⊆ IndependentRootGuard.guarded root SingleBottomPrice.frontier b := by
  by_cases yes : root b=true
  · simp [guarded,BoundedRepresentativePurchase.guarded,IndependentRootGuard.guarded,yes]
  simpa [guarded,BoundedRepresentativePurchase.guarded,IndependentRootGuard.guarded,yes,frontier,
    IndependentTypedFrontier.frontier] using subset b

theorem guarded_criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (root : ℕ→Bool)
    (pay : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → root b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈guarded root b,Q P d) :=
  BoundedRepresentativePurchase.criterion IndependentTypedFrontier.receipts (fun b _ => short b) supports inv root pay

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) := by
  simpa [guarded,BoundedRepresentativePurchase.guarded,frontier] using
    guarded_criterion inv (fun _ => false) (by simp)

theorem exact_criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈guarded ExactEvenGateCriterion.accepts b,Q P d) :=
  guarded_criterion inv _ (fun _ h outer yes => ExactEvenGateCriterion.paid inv h outer yes)

theorem cheap {w : ReverseParentWords.Word} (mem : w∈words) {t : ℕ} (phase : t%729=w.phase) :
    8*size (B t)<5*B t := by
  have up:=ReverseParentWords.cheap mem phase
  change 8*upper (B t)<5*B t at up
  obtain ⟨eq,lo⟩:=ReverseParentMinimum.low t
  have pp:=Nat.two_pow_pos (a t-5)
  have split : (2:ℕ)^(a t)=32*2^(a t-5) := by
    rw [show (32:ℕ)=2^5 by decide,←pow_add];congr 1;unfold a;omega
  have low : 8*least (B t) (horizon (B t))<5*B t := by rw [lo,eq];unfold B;omega
  unfold size;omega

def witness (t : ℕ) := AllDyadicPhysicalGates.gate (a t+9)

theorem old (t : ℕ) : witness t∈IndependentTypedFrontier.frontier (B t) := by
  have bot : Bottom (B t) := by
    left;have h:=MixedPhysicalMember.chart t;unfold HeightThreeNormalForm.source at h;omega
  have fwd:=ReverseParentMinimum.cap_gt t
  have bar:=(IndependentParentFrontier.cap_le_top bot)
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤a t by unfold a;omega)
  have form : witness t=124416*2^(a t)-1430 := by unfold witness AllDyadicPhysicalGates.gate;rw [pow_add];ring_nf
  have b : B t=2^(a t)-12 := rfl
  have rare:=AllDyadicPhysicalGates.phase (a t+9) (by unfold a;omega)
  have previous:=EveryHeightThreeCut.old (b:=B t) (p:=a t+9) (by unfold a;omega)
  have price : W (B t)≤ExactEvenGatePrice.rate*witness t := by
    rw [MixedPhysicalMember.price]
    have scale:=Nat.le_mul_of_pos_left (witness t) (by decide +kernel : 0<ExactEvenGatePrice.rate)
    omega
  have cutoff : witness t<196609*IndependentParentEndpoints.cap (B t) := by omega
  exact mem_filter.mpr ⟨IndependentTypedFrontier.keep _ _ (previous price (by change witness t<_;omega))
    (by change AllDyadicPhysicalGates.gate (a t+9)%3456≠298;omega),cutoff⟩

theorem excluded {w : ReverseParentWords.Word} (mem : w∈words) {t : ℕ} (phase : t%729=w.phase) :
    witness t∉frontier (B t) := by
  have h:=cheap mem phase
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤a t by unfold a;omega)
  have form : witness t=124416*2^(a t)-1430 := by unfold witness AllDyadicPhysicalGates.gate;rw [pow_add];ring_nf
  have b : B t=2^(a t)-12 := rfl
  intro inside
  have lim:=(mem_filter.mp inside).2
  change witness t<196609*size (B t) at lim
  omega

theorem strict {w : ReverseParentWords.Word} (mem : w∈words) {t : ℕ} (phase : t%729=w.phase) :
    frontier (B t) ⊂ IndependentTypedFrontier.frontier (B t) :=
  (Finset.ssubset_iff_of_subset (subset _)).mpr ⟨_,old t,excluded mem phase⟩

#print axioms supports
#print axioms criterion
#print axioms exact_criterion
#print axioms old
#print axioms strict
end CollatzConjecture.ReverseTypedFrontier
