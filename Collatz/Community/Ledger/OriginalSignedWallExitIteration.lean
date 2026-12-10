import Collatz.Community.Ledger.OriginalPairDoublingTransfer
import Collatz.Community.Ledger.OriginalSignedWallIterationTariff

/-! # Repeating the 19-odd-step original-pair descent

The two arms of each smaller child reach the doubled parent in reverse
order at clock 29. Every such child is 15 modulo 16. At the next step
this makes the comparison with its own double an ordinary two-step
merge. Divisibility at the fixed point counts the available steps. -/
namespace CollatzConjecture.OriginalSignedWallExitIteration

open Function
open OriginalSinglePairReduction (Coupled upper)
open OriginalSignedWallIterationTariff (tariff)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open private line positive_upper from Collatz.Community.Ledger.OriginalSignedWallSingleChild
local notation "T" => shortcutStep

abbrev A : ℕ := 2^30
abbrev Q : ℕ := 3^19
abbrev G : ℕ := 1355769307

def centered (x : ℕ) := 88519643*x+G
def grade (x : ℕ) := (centered x).factorization 3
def Edge (x y : ℕ) : Prop := Q*y+G=A*x

inductive Run : ℕ → ℕ → ℕ → Prop where
  | zero (x : ℕ) : Run 0 x x
  | succ {r x y z : ℕ} (head : Edge x y) (tail : Run r y z) : Run (r+1) x z

private theorem positive (x : ℕ) : 0<centered x := by unfold centered G;omega

theorem edge_balance {x y : ℕ} : Edge x y ↔ Q*centered y=A*centered x := by
  have lhs : 88519643*(Q*y+G)+A*G=Q*centered y := by dsimp only [A,Q,G,centered];ring
  have rhs : 88519643*(A*x)+A*G=A*centered x := by dsimp only [centered];ring
  constructor
  · intro e
    exact lhs.symm.trans ((congrArg (fun n=>88519643*n+A*G) e).trans rhs)
  · intro e
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<88519643)
      (Nat.add_right_cancel (lhs.trans (e.trans rhs.symm)))

private theorem root_class {x : ℕ} : Q∣centered x ↔ x ≡ 355140190 [MOD Q] := by
  have base : centered 355140190 ≡ 0 [MOD Q] := by decide +kernel
  rw [←Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Q.Coprime 88519643)
      (Nat.ModEq.add_right_cancel' G (h.trans base.symm))
  · intro h
    exact ((h.mul_left 88519643).add_right G).trans base

private theorem progression (t : ℕ) : Edge (355140190+Q*t) (328092159+A*t) := by
  dsimp only [Edge,A,Q,G];ring

theorem edge_exists {x : ℕ} : (∃ y, Edge x y) ↔ Q∣centered x := by
  constructor
  · rintro ⟨y,e⟩
    exact (by decide : Q.Coprime A).dvd_of_dvd_mul_left
      (show Q∣A*centered x from ⟨centered y,(edge_balance.mp e).symm⟩)
  · intro div
    have r : x%Q=355140190 := root_class.mp div
    have h:=Nat.mod_add_div x Q
    rw [r] at h
    exact ⟨_,h ▸ progression (x/Q)⟩

theorem Edge.unique {x y z : ℕ} (a : Edge x y) (b : Edge x z) : y=z :=
  Nat.eq_of_mul_eq_mul_left (by decide : 0<Q) (Nat.add_right_cancel (a.trans b.symm))

theorem Edge.shape {x y : ℕ} (e : Edge x y) :
    x=355140190+Q*(x/Q) ∧ y=328092159+A*(x/Q) := by
  have rem : x%Q=355140190 := root_class.mp (edge_exists.mp ⟨y,e⟩)
  have h:=Nat.mod_add_div x Q
  rw [rem] at h
  exact ⟨h.symm,e.unique ((congrArg (fun b=>Edge b (328092159+A*(x/Q))) h).mp
    (progression (x/Q)))⟩

theorem Edge.bounds {x y : ℕ} (e : Edge x y) :
    0<y ∧ y<x ∧ x%9=1 ∧ y%16=15 := by
  obtain ⟨l,r⟩:=e.shape
  change x=355140190+1162261467*(x/Q) at l
  change y=328092159+1073741824*(x/Q) at r
  exact ⟨by omega,by omega,by omega,by omega⟩

set_option maxRecDepth 9000 in
private theorem paths (t : ℕ) :
    T^[29] (328092159+A*t)=upper (2*(355140190+Q*t)) ∧
    T^[29] (upper (328092159+A*t))=2*(355140190+Q*t) := by
  constructor
  · rw [line (by decide : 2^29∣A),
      show T^[29] 328092159=6392523419 by decide +kernel,
      show shortcutSlope 29 328092159*(A/2^29)=18*Q by decide +kernel]
    unfold upper
    change 6392523419+18*1162261467*t=9*(2*(355140190+1162261467*t))-1
    omega
  · unfold upper
    rw [positive_upper (by decide : 0<328092159),line (by decide : 2^29∣9*A),
      show T^[29] (9*328092159-1)=2*355140190 by decide +kernel,
      show shortcutSlope 29 (9*328092159-1)*(9*A/2^29)=2*Q by decide +kernel]
    ring

/-- The primitive 29-step chart holds even when the child is outside
the admitted ternary residue. -/
theorem Edge.reversed {x y : ℕ} (e : Edge x y) :
    T^[29] y=upper (2*x) ∧ T^[29] (upper y)=2*x := by
  obtain ⟨l,r⟩:=e.shape
  exact (congrArg₂ (fun a b=>T^[29] b=upper (2*a) ∧ T^[29] (upper b)=2*a) l r).mpr
    (paths (x/Q))

/-- Both starting residues have an ordinary two-step finish on the
upper arms of x and its double. The first covers the even original
terminal and the second covers every later child. -/
theorem Edge.coupled {x y : ℕ} (e : Edge x y) (phase : x%16=10 ∨ x%4=3) : Coupled x y := by
  obtain ⟨l,r⟩:=e.reversed
  have doubled : Coupled y (2*x) := .inr ⟨⟨29,0,l⟩,⟨29,0,r⟩⟩
  apply Coupled.trans _ doubled.symm
  rcases phase with even|odd
  · apply OriginalPairDoublingTransfer.doubling_of_phase (d:=1) (u:=x/2)
    · change x=2*(x/2);omega
    · omega
    · change 3*(9*(x/2))%4=3;omega
  · apply OriginalPairDoublingTransfer.doubling_of_phase (d:=0) (u:=x)
    · simp
    · omega
    · simp only [OriginalPairDoublingTransfer.crest,pow_zero,one_mul];omega

theorem Run.balance {r x y : ℕ} (run : Run r x y) : Q^r*centered y=A^r*centered x := by
  induction run with
  | zero => simp
  | @succ r x z y e _ ih =>
    calc Q^(r+1)*centered y=Q*(Q^r*centered y) := by rw [pow_succ];ring
         _=A^r*(Q*centered z) := by rw [ih];ring
         _=A^(r+1)*centered x := by rw [edge_balance.mp e,pow_succ];ring

theorem Run.grade_balance {r x y : ℕ} (run : Run r x y) : 19*r+grade y=grade x := by
  have h:=congrArg (fun n : ℕ=>n.factorization 3) run.balance
  change (Q^r*centered y).factorization 3=(A^r*centered x).factorization 3 at h
  rw [Nat.factorization_mul (by positivity) (positive y).ne',Nat.factorization_mul (by positivity)
    (positive x).ne',Finsupp.add_apply,Finsupp.add_apply,show Q^r=3^(19*r) by rw [pow_mul],
    Nat.factorization_pow_self (by decide : Nat.Prime 3),
    show A^r=2^(30*r) by rw [pow_mul],Nat.factorization_pow,Finsupp.smul_apply,
    show (2:ℕ).factorization 3=0 by apply Nat.factorization_eq_zero_of_not_dvd;decide] at h
  simpa only [grade,smul_zero,Nat.zero_add] using h

private theorem cost (x h : ℕ) : 3^h∣centered x ↔ h≤grade x :=
  (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (positive x).ne'

/-- The largest integral length is the quotient of the ternary grade by 19. -/
theorem time {r x : ℕ} : (∃ y, Run r x y) ↔ 19*r≤grade x := by
  constructor
  · rintro ⟨y,run⟩
    have := run.grade_balance
    omega
  · induction r generalizing x with
    | zero => exact fun _=>⟨x,.zero x⟩
    | succ r ih =>
      intro hy
      obtain ⟨y,e⟩:=edge_exists.mpr ((cost x 19).mpr (by omega))
      have used := (Run.succ e (.zero y)).grade_balance
      obtain ⟨z,tail⟩:=ih (x:=y) (by omega)
      exact ⟨z,.succ e tail⟩

/-- Two additional ternary factors buy the admission of the final child. -/
theorem admitted_time {r x : ℕ} :
    (∃ y, Run r x y ∧ y%9=1) ↔ 19*r+2≤grade x := by
  have admitted (n : ℕ) : n%9=1 ↔ 2≤grade n := by
    rw [←cost]
    change n ≡ 1 [MOD 9] ↔ 9∣centered n
    rw [←Nat.modEq_zero_iff_dvd]
    have base : centered 1 ≡ 0 [MOD 9] := by decide +kernel
    exact ⟨fun h=>((h.mul_left 88519643).add_right G).trans base,fun h=>
      Nat.ModEq.cancel_left_of_coprime (by decide : (9:ℕ).Coprime 88519643)
        (Nat.ModEq.add_right_cancel' G (h.trans base.symm))⟩
  constructor
  · rintro ⟨y,run,rem⟩
    have := run.grade_balance
    have := (admitted y).mp rem
    omega
  · intro room
    obtain ⟨y,run⟩:=time.mpr (show 19*r≤grade x by omega)
    exact ⟨y,run,(admitted y).mpr (by have := run.grade_balance;omega)⟩

theorem Run.coupled {r x y : ℕ} (run : Run r x y) (phase : x%16=10 ∨ x%4=3) : Coupled x y := by
  induction run with
  | zero => exact .inl ⟨⟨0,0,rfl⟩,⟨0,0,rfl⟩⟩
  | succ e _ ih => exact (e.coupled phase).trans (ih (.inr (by have := e.bounds.2.2.2;omega)))

theorem Run.le {r x y : ℕ} (run : Run r x y) : y≤x := by
  induction run with
  | zero => exact le_rfl
  | succ e _ ih => exact ih.trans e.bounds.2.1.le

theorem Run.last {r x y : ℕ} (run : Run (r+1) x y) : 0<y ∧ y<x ∧ y%16=15 := by
  have tail {n a b : ℕ} (h : Run n a b) (p : 0<a) (f : a%16=15) : 0<b ∧ b%16=15 := by
    induction h with
    | zero => exact ⟨p,f⟩
    | succ e _ ih => exact ih e.bounds.1 e.bounds.2.2.2
  cases run with
  | succ e s =>
    have ⟨p,f⟩:=tail s e.bounds.1 e.bounds.2.2.2
    exact ⟨p,s.le.trans_lt e.bounds.2.1,f⟩

theorem outside {x : ℕ} (phase : x%16=15) : ¬S x ∧ V x=tariff*x := by
  have ns : ¬S x := by
    intro h
    have := TriplingOneFamilySparseRequests.sparse_profile h
    omega
  exact ⟨ns,by unfold V TriplingOneFamilySparseRequests.rank;exact ite_eq_right ns⟩

/-- After the first exit both parents carry the actual full tariff and
each comparison is strictly earlier in the original rank. -/
theorem Run.lower_rank {r x y : ℕ} (run : Run (r+1) x y) (phase : x%16=15) : V y<V x := by
  rw [(outside run.last.2.2).2,(outside phase).2]
  exact Nat.mul_lt_mul_of_pos_left run.last.2.1 (by decide)

#print axioms Edge.reversed
#print axioms admitted_time
#print axioms Run.coupled
#print axioms Run.lower_rank
end CollatzConjecture.OriginalSignedWallExitIteration
