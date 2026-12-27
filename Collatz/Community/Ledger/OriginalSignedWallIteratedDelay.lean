import Collatz.Community.Ledger.OriginalSignedWallFixedGradeDelay
import Collatz.Community.Ledger.OriginalSignedWallIterationRealization
import Collatz.Community.Ledger.OriginalSignedWallChildGrade

/-! # Independent meeting delay with a prescribed exact descent chain

One additional ternary digit past the initial centered valuation preserves
the entire number of repeated descents. The independent binary refinement
then delays ordinary meeting while retaining any requested ternary precision
around the starting cofactor. -/
namespace CollatzConjecture.OriginalSignedWallIteratedDelay

open OriginalSignedWallIteration OriginalSignedWallFixedGradeDelay

private abbrev intercept : ℕ := 3009986450758

private theorem cost (x p : ℕ) : 3^p∣centered x ↔ p≤grade x :=
  (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by unfold centered;omega)

private theorem grade_congr {x y h : ℕ} (same : centered x ≡ centered y [MOD 3^(h+1)])
    (exact_y : grade y=h) : grade x=h := by
  have small := same.of_dvd (pow_dvd_pow 3 (Nat.le_succ h))
  have lowY:= (cost y h).mpr exact_y.ge
  have lowX:= (cost x h).mp (Nat.modEq_zero_iff_dvd.mp (small.trans (Nat.modEq_zero_iff_dvd.mpr lowY)))
  have hiX : ¬h+1≤grade x := by
    intro fit
    have div:=(cost x (h+1)).mpr fit
    have nom:=(cost y (h+1)).mp (Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr div)))
    omega
  omega

private theorem allowed {d k w B C Z : ℕ} (p : ExactChain d k w B C Z) :
    2^26*(2^d*w) ≡ 2264237915113009 [MOD 3^32] := by
  let delta : ℕ:=7551629537
  let carry : ℕ:=1747985061190
  have grade0:=p.run.grade_balance
  have leftover:=p.lastGrade
  have vv : 3^8∣centered C := (cost C 8).mpr (by omega)
  have full : 3^32∣Q*centered C := by
    change 3^(24+8)∣3^24*centered C
    rw [pow_add (3:ℕ) 24 8]
    exact Nat.mul_dvd_mul_left _ vv
  have zero : Q*centered C ≡ 0 [MOD 3^32] := Nat.modEq_zero_iff_dvd.mpr full
  have eqn : Q*C+intercept=A*(B+6) := p.first.same_pair.equation
  have aff : Q*centered C+delta*intercept=Q*carry+(delta*A)*(B+6) := calc
    _=Q*carry+delta*(Q*C+intercept) := by dsimp only [centered,delta,carry];ring
    _=_ := by rw [eqn];ring
  have left : Q*carry+(delta*A)*(B+6) ≡ delta*intercept [MOD 3^32] := by
    rw [←aff];simpa only [Nat.zero_add] using zero.add_right (delta*intercept)
  have base : Q*carry+(delta*A)*1427203250446588 ≡ delta*intercept [MOD 3^32] := by decide +kernel
  have red : B+6 ≡ 1427203250446588 [MOD 3^32] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (3^32).Coprime (delta*A))
      (Nat.ModEq.add_left_cancel' (Q*carry) (left.trans base.symm))
  rw [←p.mass]
  exact (red.mul_left (2^26)).trans (by decide +kernel)

private theorem reproduce {d k w₀ b c z w B C : ℕ} (p : ExactChain d k w₀ b c z)
    (same : w ≡ w₀ [MOD 3^(24*(k+1)+11)]) (mass : B+6=2^d*w)
    (wall : OriginalReturnClockBarrier.Barrier B d) (step : OriginalSignedWallJointRank.Step B C) :
    ∃ Z, ExactChain d k w B C Z := by
  have cmass : B+6 ≡ b+6 [MOD 3^(24*(k+1)+11)] := by
    rw [mass,p.mass]; exact same.mul_left (2^d)
  have eqn : Q*C+intercept=A*(B+6) := step.same_pair.equation
  have old : Q*c+intercept=A*(b+6) := p.first.same_pair.equation
  have prod : Q*C ≡ Q*c [MOD 3^(24*(k+1)+11)] := by
    apply Nat.ModEq.add_right_cancel' intercept
    rw [eqn,old];exact cmass.mul_left A
  rw [show 24*(k+1)+11=24+((24*k+10)+1) by omega,pow_add] at prod
  have small : C ≡ c [MOD 3^((24*k+10)+1)] :=
    Nat.ModEq.mul_left_cancel' (by decide : Q≠0) prod
  have preserved : centered C ≡ centered c [MOD 3^((24*k+10)+1)] :=
    (small.mul_left 7551629537).add_right 1747985061190
  have g := grade_congr preserved (p.run.grade_balance.symm.trans (congrArg (24*k+·) p.lastGrade))
  obtain ⟨Z,run,admit⟩:=admitted_time.mpr (show 24*k+2≤grade C by omega)
  have remain:=run.grade_balance
  have gt : grade Z=10 := by omega
  have stop : ¬∃U, Edge Z U := by
    rintro ⟨U,head⟩
    have unit : Run 1 Z U := .succ head (.zero U)
    have bound:=unit.grade_balance;omega
  have binary : (C+6).factorization 2=23 := OriginalSignedWallChildGrade.chart_grade step.same_pair
  have dv : 2^8∣C+6 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : C+6≠0)).mpr (by omega)
  exact ⟨Z,mass,wall,step,dv,run,admit,gt,stop⟩

/-- Around every actual exact chain, arbitrary finer ternary precision,
size and independent meeting delay can be imposed simultaneously. -/
theorem around {d k w₀ b c z : ℕ} (deep : 244≤d) (p : ExactChain d k w₀ b c z) (s N L : ℕ) :
    ∃ w>L, Odd w ∧ w≡w₀ [MOD 3^s] ∧
      ∃ B C Z, L<B ∧ ExactChain d k w B C Z ∧ Apart B N := by
  let e:=24*(k+1)+11
  obtain ⟨w,large,odd,addr,B,C,bLarge,mass,wall,step,apart⟩:=
    OriginalSignedWallFixedGradeDelay.cofinal (s:=max e s) deep (allowed p) N L
  obtain ⟨Z,path⟩:=reproduce p (addr.of_dvd (pow_dvd_pow 3 (le_max_left e s))) mass wall step
  exact ⟨w,large,odd,addr.of_dvd (pow_dvd_pow 3 (le_max_right e s)),B,C,Z,bLarge,path,apart⟩

/-- The grade, the exact descent count, the square of independent clocks,
and the size threshold are four independent parameters. -/
theorem cofinal (d k N L : ℕ) (deep : 244≤d) :
    ∃ w>L, Odd w ∧ ∃ B C Z, L<B ∧ ExactChain d k w B C Z ∧ Apart B N := by
  obtain ⟨w₀,_,_,b,c,z,p⟩:=OriginalSignedWallIteration.cofinal_exact d k 0 deep
  obtain ⟨w,large,odd,_,data⟩:=around deep p 0 N L
  exact ⟨w,large,odd,data⟩

#print axioms around
#print axioms cofinal
end CollatzConjecture.OriginalSignedWallIteratedDelay
