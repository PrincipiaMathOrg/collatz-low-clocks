import Collatz.Community.Ledger.OriginalFiniteCenterClearance
import Collatz.Community.Ledger.OriginalOddEvenDonorOrder
import Collatz.Community.Ledger.OriginalOddEvenDonorTree

/-! # Preserving the entire tree of strictly decreasing ordinary block ancestors

At a positive ternary center each backwards edge is an actual ordinary
odd block followed chronologically by a halving tail. A finite collection
of exclusions gives cofinally many genuine physical terminals admitting
exactly the same finite sequences of decreasing edges, with their clock
labels preserved. Any number of rounds is allowed.
-/
namespace CollatzConjecture.OriginalDecreasingBlockTree

open OriginalPositiveCenterTwoBlock (word word_counts)
open OriginalPositiveCenterTwoBlockBarrier (block_iff)
open OriginalPositiveCenterTwoBlockSparseBarrier (Possible)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun grade)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open TriplingPhysicalBitHorizonWords (Route odds offset route_iff)
open TriplingInverseWordFirstAddress (Address address_iff_source positive_source)
open private route_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-- The clock pairs are read from the target backwards toward a source. -/
abbrev Path (xs : List (ℕ × ℕ)) (x z : ℕ) := OriginalOddEvenDonorTree.Walk x xs z

def trace : List (ℕ × ℕ) → List Bool
  | [] => []
  | e::xs => trace xs ++ word e.1 e.2

theorem Path.ordinary {xs a v} (p : Path xs a v) : Route (trace xs) v a := by
  induction p with
  | nil => rfl
  | cons _ _ step _ ih => exact (route_append ..).mpr ⟨_,ih,step⟩

/-- Matched paths give an exact numerical floor even after arbitrarily
many stages. -/
theorem Path.ratio {xs a X u c} (base : Path xs a u) (physical : Path xs X c) (scope : a ≤ X) :
    X*u ≤ a*c := by
  let w:=trace xs
  have low:=(route_iff w u a).mp base.ordinary
  have high:=(route_iff w c X).mp physical.ordinary
  have bias:=Nat.mul_le_mul_right (offset w) scope
  have scaled : 3^odds w*(X*u) ≤ 3^odds w*(a*c) := by
    nlinarith only [congrArg (X*·) low,congrArg (a*·) high,bias]
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

theorem Path.depth {xs a v} (p : Path xs a v) : xs.length+v ≤ a := by
  induction p with
  | nil => simp
  | cons _ smaller _ _ ih => simp only [List.length_cons];omega

structure State (b H a X : ℕ) : Prop where
  positive : 0 < a
  bounded : a ≤ b
  scope : a ≤ X
  size : X ≤ 2^(18*H)
  near : X ≡ a [MOD 3^(H+a*b+2)]

private theorem odd_bound {a v n m : ℕ} (route : Route (word n m) v a) (smaller : v < a) : n ≤ a := by
  obtain ⟨u,up,form,_⟩ := block_iff.mp route
  have bound : 2^n ≤ v+1 := form ▸ Nat.le_mul_of_pos_right _ up
  exact Nat.lt_two_pow_self.le.trans (bound.trans (by omega))

private theorem advance {b H a X u c n m : ℕ} (s : State b H a X)
    (pv : 0 < u) (uv : u < a) (cheap : c < X) (lower : Route (word n m) u a)
    (higher : Route (word n m) c X) : State b H u c := by
  let w := word n m
  have cn := (word_counts n m).2
  have p := (route_iff w u a).mp lower
  have q := (route_iff w c X).mp higher
  have forms := Nat.mul_le_mul_left (2^w.length) s.scope
  rw [p,q] at forms
  have scope := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right forms) (by positivity : 0 < 3^odds w)
  have clock := (odd_bound lower uv).trans s.bounded
  have budget := Nat.mul_le_mul_right b (show u+1 ≤ a from uv)
  rw [Nat.add_mul,one_mul] at budget
  have near := (s.near.of_dvd (pow_dvd_pow 3 (by omega : n+(H+u*b+2) ≤ H+a*b+2))).mul_left (2^w.length)
  rw [q,p,show odds w=n from cn,pow_add (3:ℕ) n (H+u*b+2)] at near
  have transfer := Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^n≠0)
    (Nat.ModEq.add_right_cancel' (offset w) near)
  exact ⟨pv,uv.le.trans s.bounded,scope,cheap.le.trans s.size,transfer⟩

private theorem project {b H a X c n m : ℕ} (s : State b H a X) (clear : ¬Possible a H)
    (cp : 0 < c) (cheap : c < X) (higher : Route (word n m) c X) :
    ∃ u, 0 < u ∧ u < a ∧ Route (word n m) u a ∧ State b H u c := by
  have near := s.near.of_dvd (pow_dvd_pow 3 (by omega : H+2 ≤ H+a*b+2))
  have bound := OriginalFiniteCenterClearance.short near s.size cheap clear higher
  have clock : odds (word n m) ≤ H := by rw [(word_counts n m).2];exact bound
  obtain ⟨u,up,lower,_,price⟩ := OriginalGradeTwoInverseBarrier.pull s.positive s.scope near cp higher clock
  have small : u < a := by
    by_contra! high
    have too := (Nat.mul_le_mul_left X high).trans price
    have drop := Nat.mul_lt_mul_of_pos_left cheap s.positive
    rw [Nat.mul_comm X a] at too
    omega
  exact ⟨u,up,small,lower,advance s up small cheap lower higher⟩

private theorem lift {b H a X u n m : ℕ} (s : State b H a X) (positive : 0 < u) (drop : u < a)
    (lower : Route (word n m) u a) : ∃ c, 0 < c ∧ c < X ∧ Route (word n m) c X ∧ State b H u c := by
  let w:=word n m
  have budget : n ≤ H+a*b+2 := by
    have clock := (odd_bound lower drop).trans s.bounded
    have room := Nat.le_mul_of_pos_left b s.positive
    omega
  have near := s.near.of_dvd (pow_dvd_pow 3 (by simpa [w,(word_counts n m).2] using budget : odds w ≤ H+a*b+2))
  have co := (address_iff_source w s.positive).mpr ⟨u,positive,lower⟩
  have addr : Address w X := (near.mul_left (2^w.length)).trans co
  obtain ⟨c,cp,higher⟩ := positive_source w (s.positive.trans_le s.scope) addr
  have smaller : c < X := by
    rcases s.scope.lt_or_eq with strict|same
    · by_contra! reverse
      have cmp := (OriginalOddEvenDonorOrder.order_iff s.positive strict
        (show Route (word 0 0) a a from rfl) (show Route (word 0 0) X X from rfl) lower higher).mp reverse
      omega
    · subst X
      have eqn := ((route_iff w c a).mp higher).symm.trans ((route_iff w u a).mp lower)
      have equal := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^odds w) (Nat.add_right_cancel eqn)
      omega
  exact ⟨c,cp,smaller,higher,advance s positive drop smaller lower higher⟩

/-- This is simultaneous for every clock sequence, with no limit on its
length. At every corresponding endpoint the state retains the remaining
ternary precision and its numerical comparison to the center. -/
theorem both {b H : ℕ} (cleared : ∀ {a}, 0 < a → a ≤ b → ¬Possible a H) :
    ∀ (xs : List (ℕ × ℕ)) {a X}, State b H a X →
      (∀ {c}, Path xs X c → ∃ u, Path xs a u ∧ State b H u c) ∧
      (∀ {u}, Path xs a u → ∃ c, Path xs X c ∧ State b H u c)
  | [], _, _, s => ⟨fun p => by cases p;exact ⟨_,.nil _,s⟩, fun p => by cases p;exact ⟨_,.nil _,s⟩⟩
  | _::xs, _, _, s => by
    constructor
    · intro c path
      cases path with
      | cons pos low step rest =>
        obtain ⟨v,vp,drop,center,next⟩ := project s (cleared s.positive s.bounded) pos low step
        obtain ⟨u,endp,state⟩ := (both cleared xs next).1 rest
        exact ⟨u,.cons vp drop center endp,state⟩
    · intro u path
      cases path with
      | cons pos drop center rest =>
        obtain ⟨c,cp,low,step,next⟩ := lift s pos drop center
        obtain ⟨v,endp,state⟩ := (both cleared xs next).2 rest
        exact ⟨v,.cons cp low step endp,state⟩

/-- A fixed positive grade-two center supplies the complete tree on
arbitrarily large genuine original parents with arbitrary earlier history. -/
theorem cofinal (d k r b N L h₀ : ℕ) (deep : 244 ≤ d) (bp : 0 < b) (value : grade b=2) :
    ∃ H≥h₀, ∃ w B C Z Y, L<w ∧ L<Y ∧ Y<B ∧ S B ∧ S C ∧
      ExactChain d k w B C Z ∧ Apart B N ∧ TerminalRun r Z Y ∧ State b H b Y ∧
      ∀ xs : List (ℕ × ℕ),
        (∀ {c}, Path xs Y c → ∃ u, Path xs b u ∧ State b H u c) ∧
        (∀ {u}, Path xs b u → ∃ c, Path xs Y c ∧ State b H u c) := by
  let t:=246+2*(d+24*(k+1)+19*(r+1))+b+N+L+h₀
  obtain ⟨H,large,clear⟩ := OriginalFiniteCenterClearance.clear b (b*b) t
  have depth := (le_max_left ..).trans large
  change t ≤ H at depth
  have buffer := (le_max_right ..).trans large
  change 2*(b*b)+16 ≤ H at buffer
  let P:=H+b*b
  have below : t < 3^(P+2) := (t.lt_pow_self (by decide : 1 < (3:ℕ))).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp only [P];omega))
  obtain ⟨w,B,C,Z,Y,far,size,less,cap,bs,cs,start,late,last,near⟩ :=
    OriginalOddEvenDonorCenterTransfer.bounded d k r P b deep value ((by dsimp only [t];omega : b ≤ t).trans_lt below)
      (by dsimp only [P,t] at *;omega)
  have state : State b H b Y := ⟨bp,le_rfl,((by dsimp only [t];omega : b ≤ t).trans below.le).trans size,
    (less.le.trans cap).trans (Nat.pow_le_pow_right (by decide) (by dsimp only [P];omega)),near⟩
  exact ⟨H,by dsimp only [t] at depth;omega,w,B,C,Z,Y,by dsimp only [P,t] at *;omega,
    ((by dsimp only [t];omega : L ≤ t).trans_lt below).trans_le size,less,bs,cs,start,
    fun i il j jl => late i (by dsimp only [P,t] at *;omega) j (by dsimp only [P,t] at *;omega),last,state,
    fun xs=>both (fun h e=>clear h e) xs state⟩

#print axioms both
#print axioms cofinal
end CollatzConjecture.OriginalDecreasingBlockTree
