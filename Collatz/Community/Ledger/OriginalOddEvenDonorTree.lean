import Collatz.Community.Ledger.OriginalOddEvenDonorMinimum

/-! # A complete finite clock-labelled tree of strictly decreasing blocks

For every possible halving clock the exact ternary valuation bounds the
odd clock and gives the corresponding source. The quadratic source bound
cuts off the list of halving clocks. Recursion therefore decides a floor
on every positive source through any specified number of decreasing blocks.
-/
namespace CollatzConjecture.OriginalOddEvenDonorTree

open OriginalPositiveCenterTwoBlock (word)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalOddEvenDonorMinimum (tails height unit source_size in_range)
open TriplingPhysicalBitHorizonWords (Route)
open private split positive_unit from Collatz.Community.Ledger.OriginalOddEvenDonorMinimum

structure Edge where
  odds : ℕ
  evens : ℕ
  source : ℕ
  deriving DecidableEq,Repr

def source (m n X : ℕ) := 2^n*(3^(height m X-n)*unit m X)-1

theorem block_iff_source {X C n m : ℕ} :
    Route (word n m) C X ↔ n≤height m X ∧ C=source m n X := by
  constructor
  · intro h
    obtain ⟨r,eq,sz⟩:=source_size h
    have diff : height m X-n=r := by omega
    refine ⟨by omega,?_⟩
    unfold source
    rw [diff,←sz];omega
  · rintro ⟨le,rfl⟩
    have vp : 0<3^(height m X-n)*unit m X := Nat.mul_pos (by positivity) (positive_unit m X)
    refine block_iff.mpr ⟨_,vp,Nat.sub_add_cancel (by exact Nat.mul_pos (by positivity) vp),?_⟩
    rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]
    exact split m X

/-- Both clocks and the source are retained even when two block words
lead to the same source. -/
def children (X : ℕ) : List Edge :=
  ((List.range (tails (X-1) X)).flatMap fun m =>
    (List.range (height m X+1)).map fun n => Edge.mk n m (source m n X)).filter
    fun e => 0<e.source ∧ e.source<X

theorem mem_children {X n m C : ℕ} (xp : 0<X) :
    ⟨n,m,C⟩ ∈ children X ↔ 0<C ∧ C<X ∧ Route (word n m) C X := by
  unfold children
  simp only [List.mem_filter,List.mem_flatMap,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨m',_,n',lim,eq⟩,pos,small⟩
    cases eq
    exact ⟨pos,small,block_iff_source.mpr ⟨by omega,rfl⟩⟩
  · rintro ⟨pos,small,h⟩
    obtain ⟨lim,eq⟩:=block_iff_source.mp h
    exact ⟨⟨m,in_range xp (by omega : C≤X-1) h,n,by omega,by rw [eq]⟩,pos,small⟩

/-- The list is read starting at the target and moving to its smaller
ordinary ancestors. Each list element records the forward block clocks. -/
inductive Walk : ℕ → List (ℕ×ℕ) → ℕ → Prop where
  | nil (X : ℕ) : Walk X [] X
  | cons {X C Z n m : ℕ} {rest : List (ℕ×ℕ)} (pos : 0<C) (less : C<X)
      (head : Route (word n m) C X) (tail : Walk C rest Z) : Walk X ((n,m)::rest) Z

/-- A complete sequence of inverse block clocks determines at most one
endpoint for a fixed target. -/
theorem Walk.unique {X c z : ℕ} {w : List (ℕ×ℕ)} (left : Walk X w c) (right : Walk X w z) :
    c=z := by
  induction left generalizing z with
  | nil => cases right;rfl
  | cons _ _ head _ ih =>
    cases right with
    | cons _ _ other tail =>
      have eq:=(block_iff_source.mp head).2.trans (block_iff_source.mp other).2.symm
      cases eq
      exact ih tail

def allAbove : ℕ → ℕ → ℕ → Bool
  | 0, floor, X => decide (floor<X)
  | depth+1, floor, X => decide (floor<X) && (children X).all fun e => allAbove depth floor e.source

theorem allAbove_iff (depth floor X : ℕ) (xp : 0<X) :
    allAbove depth floor X=true ↔
      ∀ {w Z}, Walk X w Z → w.length≤depth → floor<Z := by
  induction depth generalizing X with
  | zero =>
    simp only [allAbove,decide_eq_true_eq]
    constructor
    · intro base w Z path short
      cases path with
      | nil => exact base
      | cons => simp at short
    · exact fun h=>h (.nil X) le_rfl
  | succ d ih =>
    rw [allAbove,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    constructor
    · rintro ⟨base,recur⟩ w Z path short
      cases path with
      | nil => exact base
      | @cons x c z n m rest pos less head tail =>
        have edge:=mem_children xp |>.mpr ⟨pos,less,head⟩
        exact (ih c pos).mp (recur _ edge) tail (by simpa only [List.length_cons,Nat.add_le_add_iff_right] using short)
    · intro test
      refine ⟨test (.nil X) (Nat.zero_le _),?_⟩
      rintro ⟨n,m,c⟩ mem
      obtain ⟨pos,less,head⟩:=(mem_children xp).mp mem
      apply (ih c pos).mpr
      intro w Z tail bound
      exact test (.cons pos less head tail) (Nat.succ_le_succ bound)

#print axioms mem_children
#print axioms allAbove_iff
end CollatzConjecture.OriginalOddEvenDonorTree
