import Collatz.Community.Ledger.OriginalSignedWallIteration
import Collatz.Community.Ledger.OriginalSignedWallNestedChild

/-! # Exact finite chains from genuine sparse parents at every binary grade

Each repeated comparison costs thirty-eight clocks at the final pair.
The ternary address can prescribe an arbitrary finite number of steps
and leave an admitted terminal value with no further integral step. -/
namespace CollatzConjecture.OriginalSignedWallIteration

open Function
open OriginalSinglePairReduction (Coupled upper)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep

/-- Successive crossed comparisons interchange the terminal arms. -/
def facing (k x : ℕ) := if k%2=0 then x else 9*x-1

private theorem period (k x : ℕ) : facing (k+1+1) x=facing k x := by
  unfold facing;rw [show (k+1+1)%2=k%2 by omega]

/-- The clocks on the initial pair stay at 4 and 8 for every run
length. Both clocks on the terminal pair increase by exactly 38 per step. -/
theorem Run.endpoints {k x y : ℕ} (run : Run k x y) (initial : 2^8∣x+6) :
    T^[4] x=T^[4+38*k] (facing k y) ∧
    T^[8] (9*x-1)=T^[8+38*k] (facing (k+1) y) := by
  induction run with
  | zero => simp [facing]
  | @succ k x z y head tail ih =>
    obtain ⟨_,_,l,r⟩:=OriginalSignedWallNestedChild.edge initial head
    have clean : 2^8∣z+6 := (by decide : 2^8∣2^16).trans head.bounds.2.2.2.2.1
    obtain ⟨ll,rr⟩:=ih clean
    constructor
    · calc T^[4] x=T^[34] (T^[8] (9*z-1)) := l.trans (iterate_add_apply T 34 8 _)
           _=T^[34] (T^[8+38*k] (facing (k+1) y)) := by rw [rr]
           _=_ := by rw [←iterate_add_apply,show 34+(8+38*k)=4+38*(k+1) by omega]
    · calc T^[8] (9*x-1)=T^[42] (T^[4] z) := r.trans (iterate_add_apply T 42 4 _)
           _=T^[42] (T^[4+38*k] (facing k y)) := by rw [ll]
           _=_ := by rw [←iterate_add_apply,period,show 42+(4+38*k)=8+38*(k+1) by omega]

theorem Run.coupled {k x y : ℕ} (run : Run k x y) (initial : 2^8∣x+6) : Coupled x y := by
  obtain ⟨l,r⟩:=run.endpoints initial
  by_cases parity : k%2=0
  · have phase : (k+1)%2≠0 := by omega
    exact Or.inl ⟨⟨4,4+38*k,by simpa [facing,parity] using l⟩,
      ⟨8,8+38*k,by simpa [facing,phase] using r⟩⟩
  · have phase : (k+1)%2=0 := by omega
    exact Or.inr ⟨⟨4,4+38*k,by simpa [facing,parity] using l⟩,
      ⟨8,8+38*k,by simpa [facing,phase] using r⟩⟩

/-- The first edge comes with actual sparse membership and an original
rank decrease. The terminal parent is admitted and has the exact stopping grade. -/
structure ExactChain (d k w B C Z : ℕ) : Prop where
  mass : B+6=2^d*w
  barrier : OriginalReturnClockBarrier.Barrier B d
  first : OriginalSignedWallJointRank.Step B C
  dyadic : 2^8∣C+6
  run : Run k C Z
  admitted : Z%9=1
  lastGrade : grade Z=10
  stopped : ¬∃ U, Edge Z U

/-- The terminal comparison has the same original parent residue modulo 144. -/
theorem ExactChain.profile {d k w B C Z : ℕ} (s : ExactChain d k w B C Z) : Z%144=10 := by
  have binary {n x y : ℕ} (path : Run n x y) (init : x%16=10) : y%16=10 := by
    induction path with
    | zero => exact init
    | succ head _ ih => exact ih head.bounds.2.2.2.1
  have start : C ≡ 10 [MOD 144] := s.first.same_pair.profile
  have mod16 : Z ≡ 10 [MOD 16] := binary s.run (start.of_dvd (by decide : 16∣144))
  have mod9 : Z ≡ 10 [MOD 9] := s.admitted
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 9)).mp ⟨mod16,mod9⟩

/-- The two physical parent clocks are independent of the number of
strictly smaller original pairs traversed. -/
theorem ExactChain.endpoints {d k w B C Z : ℕ} (s : ExactChain d k w B C Z) :
    T^[4] B=T^[4+38*(k+1)] (facing (k+1) Z) ∧
    T^[52] (9*B-1)=T^[52+38*(k+1)] (facing k Z) := by
  obtain ⟨l,r⟩:=s.run.endpoints s.dyadic
  have bl : T^[4] B=T^[42] (9*C-1) := s.first.same_pair.lower
  have br : T^[52] (9*B-1)=T^[90] C := s.first.same_pair.upper
  constructor
  · calc T^[4] B=T^[34] (T^[8] (9*C-1)) := bl.trans (iterate_add_apply T 34 8 _)
         _=T^[34] (T^[8+38*k] (facing (k+1) Z)) := by rw [r]
         _=_ := by rw [←iterate_add_apply,show 34+(8+38*k)=4+38*(k+1) by omega]
  · calc T^[52] (9*B-1)=T^[86] (T^[4] C) := br.trans (iterate_add_apply T 86 4 _)
         _=T^[86] (T^[4+38*k] (facing k Z)) := by rw [l]
         _=_ := by rw [←iterate_add_apply,show 86+(4+38*k)=52+38*(k+1) by omega]

private abbrev delta : ℕ := 7551629537
private abbrev carry : ℕ := 1747985061190
private abbrev intercept : ℕ := 3009986450758

private theorem marked_grade {x h : ℕ} (mark : centered x ≡ 3^h [MOD 3^(h+1)]) : grade x=h := by
  have cmp := @Nat.Prime.pow_dvd_iff_le_factorization 3 h (centered x)
    (by decide : Nat.Prime 3) (by unfold centered;omega)
  have low : 3^h∣centered x := Nat.modEq_zero_iff_dvd.mp
    ((mark.of_dvd (pow_dvd_pow 3 (Nat.le_succ h))).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have high : ¬3^(h+1)∣centered x := by
    intro hdiv
    have bad : 3^(h+1)∣3^h := Nat.modEq_zero_iff_dvd.mp
      (mark.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(3:ℕ))).mp bad
    omega
  have rhs := @Nat.Prime.pow_dvd_iff_le_factorization 3 (h+1) (centered x)
    (by decide : Nat.Prime 3) (by unfold centered;omega)
  have lo:=cmp.mp low
  have hi:=mt rhs.mpr high
  unfold grade;omega

/-- At every fixed outer grade the genuine first edge can be followed by
exactly k more integral crossed descents on arbitrarily large inputs.
The final parent has ten remaining ternary factors. -/
theorem cofinal_exact (d k N : ℕ) (deep : 244≤d) :
    ∃ w>N, Odd w ∧ ∃ B C Z, ExactChain d k w B C Z := by
  let e:=24*(k+1)+10
  have digits : 32≤e := by dsimp only [e];omega
  have modulus : 32≤e+1 := by omega
  have cp : (3^(e+1)).Coprime ((delta*A)*2^d) :=
    ((by decide : Nat.Coprime 3 (delta*A)).mul_right
      ((by decide : Nat.Coprime 3 2).pow_right d)).pow_left _
  obtain ⟨a,_,choose⟩:=linear_class (p:=3^(e+1)) (a:=(delta*A)*2^d) (b:=Q*carry)
    (t:=delta*intercept+3^e) (by positivity) cp
  have seed : Q*carry+(delta*A)*(2^d*a) ≡ delta*intercept+3^e [MOD 3^(e+1)] := by
    simpa only [Nat.mul_assoc] using (choose a).mpr (Nat.ModEq.refl a)
  have low : Q*carry+(delta*A)*(2^d*a) ≡ delta*intercept [MOD 3^32] :=
    (seed.of_dvd (pow_dvd_pow 3 modulus)).trans ((Nat.ModEq.refl (delta*intercept)).add
      (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 digits)))
  have base : Q*carry+(delta*A)*1427203250446588 ≡ delta*intercept [MOD 3^32] := by decide +kernel
  have refinePhase : 2^d*a ≡ 1427203250446588 [MOD 3^32] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (3^32).Coprime (delta*A))
      (Nat.ModEq.add_left_cancel' (Q*carry) (low.trans base.symm))
  have allow : 2^26*(2^d*a) ≡ 2264237915113009 [MOD 3^32] :=
    (refinePhase.mul_left (2^26)).trans (by decide +kernel)
  obtain ⟨w,large,odd,addr,B,C,mass,barrier,first⟩:=
    OriginalSignedWallJointRank.cofinal (s:=e+1) deep allow N
  have raw : Q*C+intercept=A*(B+6) := first.same_pair.equation
  have affine : Q*centered C+delta*intercept=Q*carry+(delta*A)*(B+6) := calc
    _=Q*carry+delta*(Q*C+intercept) := by dsimp only [centered,delta,carry];ring
    _=_ := by rw [raw];ring
  have mark : Q*centered C ≡ 3^e [MOD 3^(e+1)] := by
    apply Nat.ModEq.add_right_cancel' (delta*intercept)
    rw [affine,mass,Nat.add_comm (3^e) (delta*intercept)]
    exact ((((addr.mul_left (2^d)).mul_left (delta*A)).add_left (Q*carry)).trans seed)
  have scale : 3^e=Q*3^(24*k+10) := by
    rw [show e=24+(24*k+10) by dsimp only [e];omega,pow_add]
  have scaleNext : 3^(e+1)=Q*3^((24*k+10)+1) := by
    rw [show e+1=24+((24*k+10)+1) by dsimp only [e];omega,pow_add]
  rw [scaleNext,scale] at mark
  have startGrade:=marked_grade (Nat.ModEq.mul_left_cancel' (by decide : Q≠0) mark)
  obtain ⟨Z,run,admitted⟩:=admitted_time.mpr (show 24*k+2≤grade C by omega)
  have remain:=run.grade_balance
  have terminalGrade:grade Z=10:=by omega
  have stopped : ¬∃U, Edge Z U := by
    rintro ⟨U,edge⟩
    have step : Run 1 Z U := .succ edge (.zero U)
    have z:=step.grade_balance;omega
  have dyadic : 2^8∣C+6 := by
    have div : 256∣Q*C+intercept := ⟨2^30*(B+6),by rw [raw];dsimp only [A];ring⟩
    have base : Q*250+intercept ≡ 0 [MOD 256] := by decide +kernel
    have phase : C ≡ 250 [MOD 256] :=
      Nat.ModEq.cancel_left_of_coprime (by decide : (256:ℕ).Coprime Q)
        (Nat.ModEq.add_right_cancel' intercept ((Nat.modEq_zero_iff_dvd.mpr div).trans base.symm))
    exact Nat.modEq_zero_iff_dvd.mp ((phase.add_right 6).trans (by decide))
  exact ⟨w,large,odd,B,C,Z,mass,barrier,first,dyadic,run,admitted,terminalGrade,stopped⟩

#print axioms cofinal_exact
#print axioms ExactChain.endpoints
end CollatzConjecture.OriginalSignedWallIteration
