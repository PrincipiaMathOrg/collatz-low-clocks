import Collatz.Community.Ledger.TowerDescentPlacement

/-! # Exact stopping time for an admitted affine descent

A block with numerator a positive power of two and denominator a larger
power of three spends exactly q ternary factors of its fixed-center mass.
The bound on the offset ensures a positive, admitted natural child even
for the smallest eligible parents. -/
namespace CollatzConjecture.OriginalAffineWordStopping

open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

structure Block where
  j : ℕ
  q : ℕ
  K : ℕ
  clock_pos : 0<j
  digits : 2≤q
  contracts : 2^j<3^q
  offset_pos : 0<K
  compatible : 2^j ≡ K [MOD 9]
  offset_odd : Odd K
  room : K<17*(3^q-2^j)

namespace Block

abbrev A (f : Block) := 2^f.j
abbrev Q (f : Block) := 3^f.q
def D (f : Block) := f.Q-f.A
def mass (f : Block) (B : ℕ) := f.D*B+f.K
def grade (f : Block) (B : ℕ) := (f.mass B).factorization 3
def duration (f : Block) (B : ℕ) := (f.grade B-2)/f.q

/-- The target of each edge is an admitted natural original parent. -/
structure Edge (f : Block) (B C : ℕ) : Prop where
  admitted : C%9=1
  balance : f.Q*C+f.K=f.A*B

inductive Run (f : Block) : ℕ → ℕ → ℕ → Prop where
  | zero (B : ℕ) : Run f 0 B B
  | succ {n B C Z : ℕ} (edge : f.Edge B C) (tail : Run f n C Z) : Run f (n+1) B Z

private theorem diff (f : Block) : f.D+f.A=f.Q := Nat.sub_add_cancel f.contracts.le
private theorem positive (f : Block) (B : ℕ) : 0<f.mass B := Nat.add_pos_right _ f.offset_pos

private theorem factors (f : Block) (B n : ℕ) : 3^n∣f.mass B ↔ n≤f.grade B :=
  (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (f.positive B).ne'

private theorem unit (f : Block) : Nat.Coprime 3 f.D := by
  have prime : Nat.Prime 3 := by decide
  apply prime.coprime_iff_not_dvd.mpr
  intro d
  have dq : 3∣f.Q := dvd_pow_self 3 (by have := f.digits;omega)
  have sum : 3∣f.D+f.A := f.diff.symm ▸ dq
  have da : 3∣f.A := (Nat.dvd_add_iff_right d).mpr sum
  exact (prime.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 3 2).pow_right f.j)) da

/-- The two reserved ternary digits are precisely ordinary admission. -/
theorem admitted_iff (f : Block) (B : ℕ) : B%9=1 ↔ 2≤f.grade B := by
  have zero : f.Q ≡ 0 [MOD 9] :=
    Nat.modEq_zero_iff_dvd.mpr (show 3^2∣3^f.q from pow_dvd_pow 3 f.digits)
  have base : f.mass 1 ≡ 0 [MOD 9] := calc
    f.mass 1 = f.D+f.K := by simp [mass]
    _ ≡ f.D+f.A [MOD 9] := f.compatible.symm.add_left _
    _ = f.Q := f.diff
    _ ≡ 0 [MOD 9] := zero
  rw [←f.factors]
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((((show B ≡ 1 [MOD 9] from h).mul_left f.D).add_right f.K).trans base)
  · intro h
    have same : f.mass B ≡ f.mass 1 [MOD 9] := (Nat.modEq_zero_iff_dvd.mpr h).trans base.symm
    exact Nat.ModEq.cancel_left_of_coprime (show (9:ℕ).Coprime f.D from f.unit.pow_left 2)
      (Nat.ModEq.add_right_cancel' f.K same)

theorem Edge.unique {f : Block} {B C Z : ℕ} (e : f.Edge B C) (e' : f.Edge B Z) : C=Z :=
  Nat.eq_of_mul_eq_mul_left (by positivity : 0<f.Q) (Nat.add_right_cancel (e.balance.trans e'.balance.symm))

theorem Edge.value {f : Block} {B C : ℕ} (e : f.Edge B C) : C=(f.A*B-f.K)/f.Q := by
  rw [←e.balance,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by positivity)]

theorem Edge.bounds {f : Block} {B C : ℕ} (e : f.Edge B C) : 0<C ∧ C<B := by
  have pos : 0<C := by have := e.admitted;omega
  have tight:=Nat.mul_lt_mul_of_pos_right f.contracts pos
  have less : f.A*C<f.A*B := tight.trans_le (e.balance ▸ Nat.le_add_right _ _)
  exact ⟨pos,Nat.lt_of_mul_lt_mul_left less⟩

theorem Edge.centered {f : Block} {B C : ℕ} (e : f.Edge B C) :
    f.Q*f.mass C=f.A*f.mass B := calc
  _ = f.D*(f.Q*C+f.K)+f.A*f.K := by
    unfold mass
    rw [show f.D*(f.Q*C+f.K)+f.A*f.K=f.D*(f.Q*C)+(f.D+f.A)*f.K by ring,f.diff];ring
  _ = _ := by rw [e.balance];unfold mass;ring

theorem Edge.grade_balance {f : Block} {B C : ℕ} (e : f.Edge B C) : f.q+f.grade C=f.grade B := by
  have h:=congrArg (fun n : ℕ=>n.factorization 3) e.centered
  change (3^f.q*f.mass C).factorization 3=(2^f.j*f.mass B).factorization 3 at h
  rw [Nat.factorization_mul (by positivity) (f.positive C).ne',Nat.factorization_mul (by positivity)
    (f.positive B).ne',Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self (by decide : Nat.Prime 3),
    Nat.factorization_pow,Finsupp.smul_apply,show (2:ℕ).factorization 3=0 by
      apply Nat.factorization_eq_zero_of_not_dvd;decide] at h
  simpa only [grade,smul_zero,Nat.zero_add] using h

/-- Divisibility gives a genuine admitted natural child at every parent size. -/
theorem edge_iff (f : Block) (B : ℕ) : (∃ C, f.Edge B C) ↔ f.q+2≤f.grade B := by
  constructor
  · rintro ⟨C,e⟩
    have := e.grade_balance
    have := (f.admitted_iff C).mp e.admitted
    omega
  · intro high
    have input := (f.admitted_iff B).mpr (by omega)
    have div : f.Q*9∣f.mass B := by
      have h:=(f.factors B (f.q+2)).mpr high
      simpa only [pow_add,show (3:ℕ)^2=9 by decide] using h
    let M:=f.A*(B+17)+(17*f.D-f.K)
    have gap : f.K<17*f.D := f.room
    have positiveM : 0<M := Nat.add_pos_right _ (Nat.sub_pos_of_lt gap)
    have eqn : M+f.K=f.A*B+17*f.Q := calc
      M+f.K=f.A*(B+17)+17*f.D := by dsimp only [M];rw [Nat.add_assoc,Nat.sub_add_cancel gap.le]
      _=f.A*B+17*(f.D+f.A) := by ring
      _=_ := by rw [f.diff]
    have aux : M+f.mass B=f.Q*(B+17) := calc
      M+f.mass B=(M+f.K)+f.D*B := by unfold mass;ring
      _=(f.D+f.A)*B+17*f.Q := by rw [eqn];ring
      _=_ := by rw [f.diff];ring
    have nine : 9∣B+17 := by omega
    have sumDiv : f.Q*9∣M+f.mass B := by rw [aux];exact Nat.mul_dvd_mul_left f.Q nine
    have divisible : f.Q*9∣M := (Nat.dvd_add_iff_left div).mpr sumDiv
    obtain ⟨u,form⟩:=divisible
    have evenA : 2∣f.A*B := dvd_mul_of_dvd_left (dvd_pow_self 2 f.clock_pos.ne') B
    have enough : 2≤u := by
      by_contra! low
      have nonzero : u≠0 := by intro h;rw [h,Nat.mul_zero] at form;omega
      have one : u=1 := by omega
      have parity : f.K=f.A*B+8*f.Q := by rw [form,one,Nat.mul_one] at eqn;omega
      obtain ⟨t,ht⟩:=evenA
      have odd:=Nat.odd_iff.mp f.offset_odd
      omega
    let C:=9*u-17
    have shifted : C+17=9*u := by dsimp only [C];omega
    refine ⟨C,⟨by dsimp only [C];omega,?_⟩⟩
    apply Nat.add_right_cancel (m:=f.Q*17)
    calc (f.Q*C+f.K)+f.Q*17=f.Q*(C+17)+f.K := by ring
         _=M+f.K := by rw [shifted,form];ring
         _=f.A*B+f.Q*17 := by rw [eqn];ring

theorem Run.grade_balance {f : Block} {n B C : ℕ} (run : f.Run n B C) : f.q*n+f.grade C=f.grade B := by
  induction run with
  | zero => simp
  | @succ n B U C e _ ih =>
    rw [Nat.mul_succ]
    have step:=e.grade_balance
    omega

theorem Run.preserves {f : Block} {n B C : ℕ} (run : f.Run n B C) (start : B%9=1) : C%9=1 := by
  induction run with
  | zero => exact start
  | succ e _ ih => exact ih e.admitted

theorem Run.unique {f : Block} {n B C Z : ℕ} (run : f.Run n B C) (other : f.Run n B Z) : C=Z := by
  induction run generalizing Z with
  | zero => cases other;rfl
  | succ e _ ih =>
    cases other with
    | succ e' tail => obtain rfl:=e.unique e';exact ih tail

theorem Run.snoc {f : Block} {n B C Z : ℕ} (run : f.Run n B C) (e : f.Edge C Z) : f.Run (n+1) B Z := by
  induction run with
  | zero => exact .succ e (.zero _)
  | succ head _ ih => exact .succ head (ih e)

private theorem run_of_grade (f : Block) (n B : ℕ) (room : f.q*n+2≤f.grade B) :
    ∃ C, f.Run n B C := by
  induction n generalizing B with
  | zero => exact ⟨B,.zero _⟩
  | succ n ih =>
    rw [Nat.mul_succ] at room
    obtain ⟨C,e⟩:=(f.edge_iff B).mpr (by omega)
    have spent:=e.grade_balance
    obtain ⟨Z,tail⟩:=ih C (by omega)
    exact ⟨Z,.succ e tail⟩

/-- Exact law for every nonempty admitted run. -/
theorem run_iff (f : Block) {n B : ℕ} (pos : 0<n) :
    (∃ C, f.Run n B C) ↔ f.q*n+2≤f.grade B := by
  refine ⟨?_,f.run_of_grade n B⟩
  rintro ⟨C,run⟩
  have balance:=run.grade_balance
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  have final : C%9=1 := by cases run with | succ e rest => exact rest.preserves e.admitted
  have := (f.admitted_iff C).mp final
  omega

/-- An exact positive stopping length occupies the half-open grade interval
between the corresponding two consecutive thresholds. -/
theorem stops_after (f : Block) {n B : ℕ} (pos : 0<n) :
    (∃ C, f.Run n B C ∧ ¬∃ Z, f.Edge C Z) ↔
      f.q*n+2≤f.grade B ∧ f.grade B<f.q*(n+1)+2 := by
  constructor
  · rintro ⟨C,run,endpt⟩
    have bal:=run.grade_balance
    have hi:=mt (f.edge_iff C).mpr endpt
    rw [Nat.mul_succ]
    exact ⟨(f.run_iff pos).mp ⟨C,run⟩,by omega⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨C,run⟩:=f.run_of_grade n B lo
    refine ⟨C,run,?_⟩
    rintro ⟨Z,e⟩
    exact hi.not_ge ((f.run_iff (by omega : 0<n+1)).mp ⟨Z,run.snoc e⟩)

/-- The duration is the greatest length, including the zero run. -/
theorem possible (f : Block) (B n : ℕ) : (∃ C, f.Run n B C) ↔ n≤f.duration B := by
  by_cases zero : n=0
  · subst n;exact ⟨fun _=>Nat.zero_le _,fun _=>⟨B,.zero B⟩⟩
  rw [f.run_iff (Nat.pos_of_ne_zero zero)]
  have qp : 0<f.q := by have := f.digits;omega
  have prod : 0<f.q*n := Nat.mul_pos qp (Nat.pos_of_ne_zero zero)
  unfold duration
  rw [Nat.le_div_iff_mul_le qp,Nat.mul_comm n f.q]
  omega

/-- The maximal run has a unique terminal parent. An admitted input leaves
between two and q+1 ternary digits, inclusive. -/
theorem stopping (f : Block) (B : ℕ) :
    ∃! C, f.Run (f.duration B) B C ∧ ¬(∃ Z, f.Edge C Z) ∧
      f.grade C<f.q+2 ∧ (B%9=1 → f.grade C=2+(f.grade B-2)%f.q) := by
  obtain ⟨C,run⟩:=(f.possible B _).mpr (Nat.le_refl _)
  have stuck : ¬∃ Z, f.Edge C Z := by
    rintro ⟨Z,e⟩
    have long:=(f.possible B _).mp ⟨Z,run.snoc e⟩
    omega
  have high:=mt (f.edge_iff C).mpr stuck
  have residue (ad : B%9=1) : f.grade C=2+(f.grade B-2)%f.q := by
    have low:=(f.admitted_iff B).mp ad
    have split:=Nat.mod_add_div (f.grade B-2) f.q
    have used:=run.grade_balance
    unfold duration at used
    omega
  exact ⟨C,⟨run,stuck,by omega,residue⟩,fun Z p=>p.1.unique run⟩

/-- A positive length is available on exactly one ternary input class. -/
theorem input_class (f : Block) (n : ℕ) (pos : 0<n) :
    ∃ a<3^(f.q*n+2), ∀ B, (∃ C, f.Run n B C) ↔ B ≡ a [MOD 3^(f.q*n+2)] := by
  obtain ⟨a,small,choose⟩:=linear_class (p:=3^(f.q*n+2)) (a:=f.D) (b:=f.K) (t:=0)
    (by positivity) (f.unit.pow_left _)
  refine ⟨a,small,fun B=>?_⟩
  rw [f.run_iff pos,←f.factors,←Nat.modEq_zero_iff_dvd]
  simpa only [mass,Nat.add_comm f.K] using choose B

/-- An exact final residue is feasible at every parent size precisely
when the affine equation holds to the corresponding extra precision. -/
theorem edge_residue_iff (f : Block) (B : ℕ) {p c : ℕ} (digits : 2≤p) (admitted : c%9=1) :
    (∃ C, f.Edge B C ∧ C ≡ c [MOD 3^p]) ↔
      f.A*B ≡ f.Q*c+f.K [MOD f.Q*3^p] := by
  constructor
  · rintro ⟨C,e,res⟩
    rw [←e.balance]
    exact (res.mul_left' f.Q).add_right f.K
  · intro h
    have divQ : 9∣f.Q := pow_dvd_pow 3 f.digits
    have vanishes : f.Q*c ≡ 0 [MOD 9] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left divQ c)
    have admissible : f.A*B ≡ f.A*1 [MOD 9] := calc
      f.A*B ≡ f.Q*c+f.K [MOD 9] := h.of_dvd (dvd_mul_of_dvd_left divQ _)
      _ ≡ f.K [MOD 9] := by simpa only [Nat.zero_add] using vanishes.add_right f.K
      _ ≡ f.A*1 [MOD 9] := by simpa only [Nat.mul_one] using f.compatible.symm
    have phase : B ≡ c [MOD 9] := (Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 9 2).pow_right f.j) admissible).trans (show c ≡ 1 [MOD 9] from admitted).symm
    have nine : 9∣3^p := pow_dvd_pow 3 digits
    have short := h.of_dvd (Nat.mul_dvd_mul_left f.Q nine)
    have shifted : f.A*B+f.mass B ≡ f.A*B+0 [MOD f.Q*9] := calc
      f.A*B+f.mass B = f.Q*B+f.K := by
        unfold mass
        rw [show f.A*B+(f.D*B+f.K)=(f.D+f.A)*B+f.K by ring,f.diff]
      _ ≡ f.Q*c+f.K [MOD f.Q*9] := (phase.mul_left' f.Q).add_right f.K
      _ ≡ f.A*B+0 [MOD f.Q*9] := by simpa only [Nat.add_zero] using short.symm
    have div : 3^(f.q+2)∣f.mass B := by
      rw [pow_add]
      exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (f.A*B) shifted)
    obtain ⟨C,e⟩:=(f.edge_iff B).mpr ((f.factors B _).mp div)
    rw [←e.balance] at h
    exact ⟨C,e,Nat.ModEq.mul_left_cancel' (by positivity : f.Q≠0) (Nat.ModEq.add_right_cancel' f.K h)⟩

/-- Each prescribed admitted output class has one admitted source residue
at the full input precision. -/
theorem edge_input_class (f : Block) (p c : ℕ) (digits : 2≤p) (admitted : c%9=1) :
    ∃ a<f.Q*3^p, a%9=1 ∧ ∀ B, (∃ C, f.Edge B C ∧ C ≡ c [MOD 3^p]) ↔
      B ≡ a [MOD f.Q*3^p] := by
  have cp : (f.Q*3^p).Coprime f.A := by
    change (3^f.q*3^p).Coprime (2^f.j)
    rw [←pow_add]
    exact (by decide : Nat.Coprime 3 2).pow _ _
  obtain ⟨a,small,choose⟩:=linear_class (p:=f.Q*3^p) (a:=f.A) (b:=0) (t:=f.Q*c+f.K) (by positivity) cp
  have test (B : ℕ) : (∃ C, f.Edge B C ∧ C ≡ c [MOD 3^p]) ↔ B ≡ a [MOD f.Q*3^p] :=
    (f.edge_residue_iff B digits admitted).trans (by simpa only [Nat.zero_add] using choose B)
  obtain ⟨C,e,_⟩:=(test a).mpr (Nat.ModEq.refl a)
  have budget:=(f.edge_iff a).mp ⟨C,e⟩
  exact ⟨a,small,(f.admitted_iff a).mpr (by omega),test⟩

/-- Uniqueness of the reduced representative, with both the edge and
the prescribed output class retained in the specification. -/
theorem edge_input_unique (f : Block) (p c : ℕ) (digits : 2≤p) (admitted : c%9=1) :
    ∃! a : Fin (f.Q*3^p), ∀ B, (∃ C, f.Edge B C ∧ C ≡ c [MOD 3^p]) ↔
      B ≡ a.val [MOD f.Q*3^p] := by
  obtain ⟨a,small,_,test⟩:=f.edge_input_class p c digits admitted
  refine ⟨⟨a,small⟩,test,?_⟩
  intro z other
  apply Fin.ext
  exact ((test z.val).mp ((other z.val).mpr (Nat.ModEq.refl z.val))).eq_of_lt_of_lt z.isLt small

#print axioms edge_residue_iff
#print axioms edge_input_class
#print axioms edge_input_unique
#print axioms edge_iff
#print axioms run_iff
#print axioms stops_after
#print axioms stopping
#print axioms input_class
end Block
end CollatzConjecture.OriginalAffineWordStopping
