import Collatz.Community.Ledger.OriginalSignedWallJointRank
import Collatz.Community.Ledger.OriginalSignedWallChildGrade
import Collatz.Community.Ledger.TowerClockChart

/-! # A single fixed child grade still has unbounded original meeting times

Two crossed ordinary matches with the same clock shift transfer the entire
subsequent pair of trajectories. Direct meeting times and induction ranks
can move in opposite directions. In the original paid construction the
binary grade drops to 23, while the child's first possible synchronous
meeting is 38 steps later. The earlier obstruction transfers to independent
clocks as well.
-/
namespace CollatzConjecture.OriginalSignedWallChildClocks

open Function
open OriginalSinglePairReduction (upper)
open OriginalReturnClockBarrier (Barrier)
open OriginalSignedWallJointRank (Step)
open TowerClockChart (FirstPair)
open TriplingMersenneSupport (S)
local notation "T" => shortcutStep
set_option maxHeartbeats 2000000

structure Shift (B C p q s : ℕ) : Prop where
  lowerMatch : T^[p] B=T^[p+s] (upper C)
  upperMatch : T^[q] (upper B)=T^[q+s] C

private theorem later {x y i j : ℕ} (le : i ≤ j) (eq : T^[i] x=T^[i] y) :
    T^[j] x=T^[j] y := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [Nat.add_comm i n,iterate_add_apply,iterate_add_apply,eq]

private theorem extendAt {x y p m s : ℕ} (le : p ≤ m) (link : T^[p] x=T^[p+s] y) :
    T^[m] x=T^[m+s] y := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le le
  rw [show p+n=n+p by omega,show n+p+s=n+(p+s) by omega,iterate_add_apply,iterate_add_apply,link]

theorem Shift.after {B C p q s i j : ℕ} (h : Shift B C p q s) (ip : p ≤ i) (jq : q ≤ j) :
    (T^[i] B=T^[j] (upper B) ↔ T^[j+s] C=T^[i+s] (upper C)) := by
  rw [extendAt ip h.lowerMatch,extendAt jq h.upperMatch,eq_comm]

/-- Synchronous first meetings beyond the two entrance times have the
same value and an exact additive clock difference in the two pairs. -/
theorem Shift.first {B C p q s n z : ℕ} (h : Shift B C p q s) (p0 : p ≤ n) (q0 : q ≤ n) :
    FirstPair B (upper B) (n+1) z ↔ FirstPair C (upper C) (n+1+s) z := by
  have pp:=extendAt (p0.trans (Nat.le_succ n)) h.lowerMatch
  have qq:=extendAt (q0.trans (Nat.le_succ n)) h.upperMatch
  have mid:=h.after p0 q0
  constructor
  · intro b
    refine ⟨qq.symm.trans b.upper,pp.symm.trans b.lower,?_⟩
    intro i cap eq
    exact b.earlier n (by omega) (mid.mpr (later (by omega : i ≤ n+s) eq))
  · intro c
    refine ⟨pp.trans c.upper,qq.trans c.lower,?_⟩
    intro i cap eq
    exact c.earlier (n+s) (by omega) (mid.mp (later (by omega : i ≤ n) eq))

/-- The excluded parent rectangle transfers to the independent child
clocks up to d+s whenever their separation is at most d-max(p,q). -/
theorem Shift.band {B C p q s d i j : ℕ} (h : Shift B C p q s) (wall : Barrier B d)
    (enough : max p q ≤ d) (clock : max i j ≤ d+s)
    (spread : max i j-min i j ≤ d-max p q) : T^[i] C≠T^[j] (upper C) := by
  intro eq
  let r:=max p q+s-min i j
  have minA : max p q+s ≤ i+r := by dsimp only [r];omega
  have minB : max p q+s ≤ j+r := by dsimp only [r];omega
  have capA : i+r ≤ d+s := by dsimp only [r];omega
  have capB : j+r ≤ d+s := by dsimp only [r];omega
  have meet:=congrArg (T^[r]) eq
  rw [←iterate_add_apply,←iterate_add_apply] at meet
  let a:=j+r-s
  let b:=i+r-s
  have ae : a+s=r+j := by dsimp only [a];omega
  have be : b+s=r+i := by dsimp only [b];omega
  have original := (h.after (show p ≤ a by dsimp only [a];omega) (show q ≤ b by dsimp only [b];omega)).mpr
    (by rw [ae,be];exact meet)
  exact wall.apart a (by dsimp only [a];omega) b (by dsimp only [b];omega) original

theorem paid_shift {B C : ℕ} (paid : Step B C) : Shift B C 4 52 38 :=
  ⟨paid.same_pair.lower,paid.same_pair.upper⟩

private theorem child_big {w N C B : ℕ} (big : 282429536481*N+3009986450758 < w)
    (wc : w ≤ B+6) (lift : B+6 ≤ 274877906944*(B+6))
    (scale : 282429536481*C+3009986450758=274877906944*(B+6)) : N < C :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (big.trans_le (wc.trans (lift.trans_eq scale.symm))))

attribute [local irreducible] TriplingMersenneSupport.S TriplingMersenneSupport.paperRequests

/-- At grade 23, arbitrarily large genuine sparse children evade every
prescribed square of independent ordinary meeting clocks. -/
theorem fixed_grade (N : ℕ) : ∃ C > N, S C ∧ (C+6).factorization 2=23 ∧
    ∀ i ≤ N, ∀ j ≤ N, T^[i] C≠T^[j] (upper C) := by
  let d:=N+244
  obtain ⟨w,big,odd,B,C,mass,wall,paid⟩:=OriginalSignedWallJointRank.every_grade
    (show 244 ≤ d by dsimp only [d];omega) (282429536481*N+3009986450758)
  have scale:=paid.same_pair.equation
  change 282429536481*C+3009986450758=274877906944*(B+6) at scale
  have wc : w ≤ B+6 := (Nat.le_mul_of_pos_left w (by positivity : 0 < 2^d)).trans_eq mass.symm
  have lift : B+6 ≤ 274877906944*(B+6) := Nat.le_mul_of_pos_left _ (by decide)
  have large := @child_big w N C B big wc lift scale
  have grade := @OriginalSignedWallChildGrade.chart_grade .profileTen B C paid.same_pair
  change (C+6).factorization 2=23 at grade
  refine Exists.intro C (And.intro large (And.intro paid.child_sparse (And.intro grade ?_)))
  intro i ci j cj
  have transfer := (paid_shift paid).band (i:=i) (j:=j) wall
  clear w big odd mass wc lift scale paid wall grade large B
  apply transfer <;> dsimp only [d] <;> omega

#print axioms Shift.first
#print axioms Shift.band
#print axioms fixed_grade
end CollatzConjecture.OriginalSignedWallChildClocks
