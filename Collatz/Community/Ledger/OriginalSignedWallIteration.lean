import Mathlib

/-! # Exact stopping grade of the repeated signed-wall child

A positive linear expression in the parent is multiplied by 2^38/3^24
at every step. The integer solutions to one step form one progression.
Its first term ensures positivity, strict decrease and a usable binary
address at every following step. -/
namespace CollatzConjecture.OriginalSignedWallIteration

abbrev A : ℕ := 2^38
abbrev Q : ℕ := 3^24

def centered (x : ℕ) := 7551629537*x+1747985061190

def Edge (x y : ℕ) : Prop := Q*y+3397252502854=A*(x+6)

inductive Run : ℕ → ℕ → ℕ → Prop where
  | zero (x : ℕ) : Run 0 x x
  | succ {k x y z : ℕ} (head : Edge x y) (tail : Run k y z) : Run (k+1) x z

private theorem pos (x : ℕ) : 0<centered x := by unfold centered;omega

theorem centered_injective : Function.Injective centered := by intro x y h;unfold centered at h;omega

theorem edge_balance {x y : ℕ} : Edge x y ↔ Q*centered y=A*centered x := by
  let D : ℕ := 7551629537
  let P : ℕ := 3397252502854
  let K : ℕ := 1747985061190
  have lhs : D*(Q*y+P)+Q*K=Q*centered y+D*P := by
    dsimp only [D,K,centered];ring
  have rhs : D*(A*(x+6))+Q*K=A*centered x+D*P := by
    dsimp only [D,P,K,centered,A,Q];ring
  change Q*y+P=A*(x+6) ↔ _
  constructor
  · intro h
    exact Nat.add_right_cancel (lhs.symm.trans ((congrArg (fun n=>D*n+Q*K) h).trans rhs))
  · intro h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<D) (Nat.add_right_cancel
      (lhs.trans ((congrArg (fun n=>n+D*P) h).trans rhs.symm)))

private theorem root_class {x : ℕ} : Q∣centered x ↔ x ≡ 5451895576 [MOD Q] := by
  have base : centered 5451895576 ≡ 0 [MOD Q] := by decide +kernel
  rw [←Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Q.Coprime 7551629537)
      (Nat.ModEq.add_right_cancel' 1747985061190 (h.trans base.symm))
  · intro h
    exact ((h.mul_left 7551629537).add_right 1747985061190).trans base

private theorem edge_progression (t : ℕ) : Edge (5451895576+Q*t) (5306122234+A*t) := by
  dsimp only [Edge,A,Q];ring

/-- There is at most one positive next parent, and its existence is
equivalent to a full block of twenty-four ternary factors. -/
theorem edge_exists {x : ℕ} : (∃ y, Edge x y) ↔ Q∣centered x := by
  constructor
  · rintro ⟨y,h⟩
    exact (by decide : Q.Coprime A).dvd_of_dvd_mul_left
      (show Q∣A*centered x from ⟨centered y,(edge_balance.mp h).symm⟩)
  · intro div
    have r : x%Q=5451895576 := (root_class.mp div)
    have eqn:=Nat.mod_add_div x Q
    rw [r] at eqn
    exact ⟨_,eqn ▸ edge_progression (x/Q)⟩

theorem Edge.shape {x y : ℕ} (step : Edge x y) :
    x=5451895576+Q*(x/Q) ∧ y=5306122234+A*(x/Q) := by
  have r : x%Q=5451895576 := root_class.mp (edge_exists.mp ⟨y,step⟩)
  have eqn:=Nat.mod_add_div x Q
  rw [r] at eqn
  have also : Edge x (5306122234+A*(x/Q)) :=
    (congrArg (fun n => Edge n (5306122234+A*(x/Q))) eqn).mp (edge_progression (x/Q))
  unfold Edge at step also
  exact ⟨eqn.symm,Nat.eq_of_mul_eq_mul_left (by decide : 0<Q)
    (Nat.add_right_cancel (step.trans also.symm))⟩

/-- Every edge is a strict descent. Its source is admitted. The target
has exactly sixteen initial binary digits available at the signed center. -/
theorem Edge.bounds {x y : ℕ} (step : Edge x y) :
    0<y ∧ y<x ∧ x%9=1 ∧ y%16=10 ∧ 2^16∣y+6 ∧ ¬2^17∣y+6 := by
  obtain ⟨u,v⟩:=step.shape
  change x=5451895576+282429536481*(x/Q) at u
  change y=5306122234+274877906944*(x/Q) at v
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Edge.unique {x y z : ℕ} (l : Edge x y) (r : Edge x z) : y=z :=
  centered_injective (Nat.eq_of_mul_eq_mul_left (by decide : 0<Q) ((edge_balance.mp l).trans (edge_balance.mp r).symm))

theorem Run.balance {k x y : ℕ} (run : Run k x y) :
    Q^k*centered y=A^k*centered x := by
  induction run with
  | zero => simp
  | @succ k x z y h run ih =>
    calc Q^(k+1)*centered y=Q*(Q^k*centered y) := by rw [pow_succ];ring
         _=A^k*(Q*centered z) := by rw [ih];ring
         _=A^(k+1)*centered x := by rw [edge_balance.mp h,pow_succ];ring

theorem Run.unique {k x y z : ℕ} (l : Run k x y) (r : Run k x z) : y=z :=
  centered_injective (Nat.eq_of_mul_eq_mul_left (by positivity : 0<Q^k) (l.balance.trans r.balance.symm))

/-- The divisibility condition is sufficient for an actual sequence of
natural-number steps. It buys exactly k positive integer outputs. -/
theorem exists_run_iff {k x : ℕ} : (∃ y, Run k x y) ↔ Q^k∣centered x := by
  constructor
  · rintro ⟨y,run⟩
    exact ((by decide : Q.Coprime A).pow k k).dvd_of_dvd_mul_left ⟨_,run.balance.symm⟩
  · induction k generalizing x with
    | zero => exact fun _=>⟨x,.zero x⟩
    | succ k ih =>
      rintro ⟨v,raw⟩
      have div : Q∣centered x := ⟨Q^k*v,by rw [raw,pow_succ];ring⟩
      obtain ⟨z,step⟩:=edge_exists.mpr div
      have yz : Q*centered z=Q*(Q^k*(A*v)) := calc
        _=A*centered x := edge_balance.mp step
        _=_ := by rw [raw,pow_succ];ring
      obtain ⟨y,run⟩:=ih (x:=z) ⟨A*v,Nat.eq_of_mul_eq_mul_left (by decide : 0<Q) yz⟩
      exact ⟨y,.succ step run⟩

theorem run_iff {k x y : ℕ} : Run k x y ↔ Q^k*centered y=A^k*centered x := by
  refine ⟨Run.balance,fun eqn=>?_⟩
  have div:=((by decide : Q.Coprime A).pow k k).dvd_of_dvd_mul_left
    (show Q^k∣A^k*centered x from ⟨_,eqn.symm⟩)
  obtain ⟨z,run⟩:=exists_run_iff.mpr div
  have e:=centered_injective (Nat.eq_of_mul_eq_mul_left (by positivity : 0<Q^k) (run.balance.trans eqn.symm))
  exact e ▸ run

private theorem shifted_nine (y : ℕ) : 9∣centered y ↔ y%9=1 := by
  have base : centered 1 ≡ 0 [MOD 9] := by decide +kernel
  rw [←Nat.modEq_zero_iff_dvd]
  change (centered y ≡ 0 [MOD 9]) ↔ y ≡ 1 [MOD 9]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 9 7551629537)
      (Nat.ModEq.add_right_cancel' 1747985061190 (h.trans base.symm))
  · intro h
    exact ((h.mul_left 7551629537).add_right 1747985061190).trans base

/-- An admitted last parent costs precisely two additional ternary digits.
Every earlier parent in a nonempty run is already admitted by its next step. -/
theorem exists_admitted_iff {k x : ℕ} :
    (∃ y, Run k x y ∧ y%9=1) ↔ 3^(24*k+2)∣centered x := by
  have scale : 3^(24*k+2)=Q^k*9 := by rw [pow_add,pow_mul];rfl
  rw [scale]
  constructor
  · rintro ⟨y,run,phase⟩
    obtain ⟨n,eqn⟩:=(shifted_nine y).mpr phase
    have cp : (Q^k*9).Coprime (A^k) := by
      rw [←scale,show A^k=2^(38*k) by rw [pow_mul]]
      exact (by decide : Nat.Coprime 3 2).pow _ _
    apply cp.dvd_of_dvd_mul_left
    exact ⟨n,by rw [←run.balance,eqn];ring⟩
  · rintro ⟨n,eqn⟩
    have div : Q^k∣centered x := ⟨9*n,by rw [eqn];ring⟩
    obtain ⟨y,run⟩:=exists_run_iff.mpr div
    refine ⟨y,run,(shifted_nine y).mp ⟨A^k*n,?_⟩⟩
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<Q^k)
    rw [run.balance,eqn];ring

def grade (x : ℕ) := (centered x).factorization 3

theorem Run.grade_balance {k x y : ℕ} (run : Run k x y) : 24*k+grade y=grade x := by
  have h:=congrArg (fun n : ℕ=>n.factorization 3) run.balance
  change ((Q^k)*(centered y)).factorization 3=((A^k)*(centered x)).factorization 3 at h
  rw [Nat.factorization_mul (by positivity) (pos y).ne',Nat.factorization_mul (by positivity) (pos x).ne',
    Finsupp.add_apply,Finsupp.add_apply,show Q^k=3^(24*k) by rw [pow_mul],
    Nat.factorization_pow_self (by decide : Nat.Prime 3),
    show A^k=2^(38*k) by rw [pow_mul],Nat.factorization_pow,Finsupp.smul_apply,
    show (2:ℕ).factorization 3=0 by apply Nat.factorization_eq_zero_of_not_dvd;decide] at h
  simpa only [grade,smul_zero,Nat.zero_add] using h

theorem longest {k x : ℕ} : (∃ y, Run k x y) ↔ k≤grade x/24 := by
  rw [exists_run_iff,show Q^k=3^(24*k) by rw [pow_mul],
    Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) (pos x).ne']
  unfold grade;omega

theorem admitted_time {k x : ℕ} : (∃ y, Run k x y ∧ y%9=1) ↔ 24*k+2≤grade x := by
  rw [exists_admitted_iff];exact (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (pos x).ne'

/-- At the last attainable step the remaining ternary grade is exactly
the old grade modulo 24. No integral next original comparison exists. -/
theorem terminal (x : ℕ) : ∃! y, Run (grade x/24) x y ∧ grade y=grade x%24 ∧ ¬∃ z, Edge y z := by
  obtain ⟨y,run⟩:=longest.mpr (le_rfl : grade x/24≤_)
  have bal:=run.grade_balance
  refine ⟨y,⟨run,by omega,?_⟩,fun z hz=>hz.1.unique run⟩
  intro ⟨z,step⟩
  have one:Run 1 y z:=.succ step (.zero z)
  have b:=one.grade_balance
  omega

theorem Run.admitted_before_end {k x y : ℕ} (run : Run (k+1) x y) : x%9=1 := by
  cases run with | succ step _ => exact step.bounds.2.2.1

theorem Run.le {k x y : ℕ} (h : Run k x y) : y≤x := by
  induction h with
  | zero => rfl
  | succ head _ ih => exact ih.trans head.bounds.2.1.le

theorem Run.strict {k x y : ℕ} (h : Run (k+1) x y) : y<x := by
  cases h with | succ head tail => exact tail.le.trans_lt head.bounds.2.1

theorem Run.positive {k x y : ℕ} (h : Run k x y) (hp : 0<x) : 0<y := by
  induction h with
  | zero => exact hp
  | succ head _ ih => exact ih head.bounds.1

#print axioms run_iff
#print axioms exists_admitted_iff
#print axioms terminal
end CollatzConjecture.OriginalSignedWallIteration
