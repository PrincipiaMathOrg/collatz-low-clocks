import Collatz.Community.Ledger.OriginalSignedWallIteratedDelay

/-! # Prescribing the terminal ternary class of a finite original-pair descent

In the centered coordinate the k stationary steps multiply by
(2^38/3^24)^k. Accounting for the outer physical edge gives one
invertible linear congruence in the original odd cofactor. -/
namespace CollatzConjecture.OriginalSignedWallTerminalClass

open OriginalSignedWallIteration OriginalSignedWallFixedGradeDelay
open private cost grade_congr from Collatz.Community.Ledger.OriginalSignedWallIteratedDelay
open private shifted_nine from Collatz.Community.Ledger.OriginalSignedWallIteration
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

private abbrev delta : ℕ := 7551629537
private abbrev carry : ℕ := 1747985061190
private abbrev intercept : ℕ := 3009986450758

/-- Exact ternary congruence on the outer cofactor for a prescribed
terminal parent b modulo 3^s after k stationary edges. -/
def Address (d k s b w : ℕ) : Prop :=
  A^k*(Q*carry+(delta*A)*(2^d*w)) ≡
    A^k*(delta*intercept)+Q^(k+1)*centered b [MOD 3^(24*(k+1)+s)]

/-- The cofactor criterion is exactly one class at the displayed precision. -/
theorem address_class (d k s b : ℕ) :
    ∃ a<3^(24*(k+1)+s), ∀ w, Address d k s b w ↔ w ≡ a [MOD 3^(24*(k+1)+s)] := by
  have cp : Nat.Coprime 3 (A^k*(delta*A)*2^d) :=
    (((by decide : Nat.Coprime 3 A).pow_right k).mul_right (by decide : Nat.Coprime 3 (delta*A))).mul_right
      ((by decide : Nat.Coprime 3 2).pow_right d)
  obtain ⟨a,small,test⟩:=linear_class (p:=3^(24*(k+1)+s)) (a:=A^k*(delta*A)*2^d)
    (b:=A^k*(Q*carry)) (t:=A^k*(delta*intercept)+Q^(k+1)*centered b) (by positivity) (cp.pow_left _)
  refine ⟨a,small,fun w=>?_⟩
  unfold Address
  rw [show A^k*(Q*carry+(delta*A)*(2^d*w))=A^k*(Q*carry)+(A^k*(delta*A)*2^d)*w by ring]
  exact test w

private theorem at_child {d k s b w B C : ℕ} (mass : B+6=2^d*w)
    (first : OriginalSignedWallJointRank.Step B C) :
    Address d k s b w ↔ A^k*centered C ≡ Q^k*centered b [MOD Q^k*3^s] := by
  have h : Q*C+intercept=A*(B+6) := first.same_pair.equation
  have affine : Q*carry+(delta*A)*(2^d*w)=Q*centered C+delta*intercept := calc
    _=Q*carry+delta*(Q*C+intercept) := by rw [h,←mass];ring
    _=_ := by dsimp only [centered,delta,carry];ring
  have scale : 3^(24*(k+1)+s)=Q*(Q^k*3^s) := by rw [pow_add,pow_mul,pow_succ];ring
  unfold Address
  rw [affine,show A^k*(Q*centered C+delta*intercept)=Q*(A^k*centered C)+A^k*(delta*intercept) by ring,
    show A^k*(delta*intercept)+Q^(k+1)*centered b=Q*(Q^k*centered b)+A^k*(delta*intercept) by
      rw [pow_succ];ring,scale]
  exact ⟨fun e => Nat.ModEq.mul_left_cancel' (by decide : Q≠0)
      (Nat.ModEq.add_right_cancel' (A^k*(delta*intercept)) e),
    fun e => (e.mul_left' Q).add_right _⟩

/-- The criterion gives a genuine run of positive integer parents.
It is also necessary, at every ternary precision. -/
theorem exact_iff {d k s b w B C : ℕ} (mass : B+6=2^d*w) (first : OriginalSignedWallJointRank.Step B C) :
    Address d k s b w ↔ ∃ Z, Run k C Z ∧ Z ≡ b [MOD 3^s] := by
  rw [at_child mass first]
  constructor
  · intro h
    have div : Q^k∣A^k*centered C := Nat.modEq_zero_iff_dvd.mp
      ((h.of_dvd (dvd_mul_right (Q^k) (3^s))).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
    have runDiv := ((by decide : Q.Coprime A).pow k k).dvd_of_dvd_mul_left div
    obtain ⟨Z,run⟩:=exists_run_iff.mpr runDiv
    rw [←run.balance] at h
    have fixed : centered Z ≡ centered b [MOD 3^s] :=
      Nat.ModEq.mul_left_cancel' (by positivity : Q^k≠0) h
    exact ⟨Z,run,Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 delta).pow_left s)
      (Nat.ModEq.add_right_cancel' carry fixed)⟩
  · rintro ⟨Z,run,phase⟩
    rw [←run.balance]
    exact ((phase.mul_left delta).add_right carry).mul_left' (Q^k)

private theorem outer_ok {d k s b w : ℕ} (precision : 11 ≤ s) (value : grade b=10)
    (address : Address d k s b w) :
    2^26*(2^d*w) ≡ 2264237915113009 [MOD 3^32] := by
  have small : 32≤24*(k+1)+s := by omega
  have divb : 3^8∣centered b := (cost b 8).mpr (by omega)
  have qp : Q∣Q^(k+1) := dvd_pow_self _ (by omega)
  have tail : 3^32∣Q^(k+1)*centered b := by
    change 3^(24+8)∣Q^(k+1)*centered b
    rw [pow_add (3:ℕ) 24 8]
    exact Nat.mul_dvd_mul qp divb
  have low := (address.of_dvd (pow_dvd_pow 3 small)).trans
    ((Nat.ModEq.refl (A^k*(delta*intercept))).add (Nat.modEq_zero_iff_dvd.mpr tail))
  have clean : A^k*(Q*carry+(delta*A)*(2^d*w)) ≡ A^k*(delta*intercept) [MOD 3^32] := by
    simpa only [Nat.add_zero] using low
  have src : Q*carry+(delta*A)*(2^d*w) ≡ delta*intercept [MOD 3^32] := by
    apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 A).pow 32 k)
    exact clean
  have base : Q*carry+(delta*A)*1427203250446588 ≡ delta*intercept [MOD 3^32] := by decide +kernel
  have red : 2^d*w ≡ 1427203250446588 [MOD 3^32] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (3^32).Coprime (delta*A))
      (Nat.ModEq.add_left_cancel' (Q*carry) (src.trans base.symm))
  exact (red.mul_left (2^26)).trans (by decide +kernel)

/-- Arbitrary length, grade-ten terminal residue, independent meeting
delay and size occur together at each fixed physical binary grade. -/
theorem cofinal (d k s b N L : ℕ) (deep : 244≤d) (precision : 11 ≤ s) (value : grade b=10) :
    ∃ w>L, Odd w ∧ ∃ B C Z, L<B ∧ ExactChain d k w B C Z ∧ (Z ≡ b [MOD 3^s]) ∧ Apart B N := by
  obtain ⟨a,_,select⟩:=address_class d k s b
  have viable := outer_ok precision value ((select a).mpr (Nat.ModEq.refl a))
  obtain ⟨w,large,odd,ph,B,C,bLarge,mass,wall,first,apart⟩ :=
    OriginalSignedWallFixedGradeDelay.cofinal (s:=24*(k+1)+s) deep viable N L
  obtain ⟨Z,run,out⟩:=(exact_iff mass first).mp ((select w).mpr ph)
  have residue : centered Z ≡ centered b [MOD 3^(10+1)] :=
    ((out.of_dvd (pow_dvd_pow 3 precision)).mul_left delta).add_right carry
  have gradeZ:=grade_congr residue value
  have admitted : Z%9=1 := (shifted_nine Z).mp ((cost Z 2).mpr (by omega))
  have stopped : ¬∃ U, Edge Z U := by
    rintro ⟨U,e⟩
    have one : Run 1 Z U := .succ e (.zero U)
    have ob:=one.grade_balance;omega
  have binary : (C+6).factorization 2=23 := OriginalSignedWallChildGrade.chart_grade first.same_pair
  have dyadic : 2^8∣C+6 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : C+6≠0)).mpr (by omega)
  exact ⟨w,large,odd,B,C,Z,bLarge,⟨mass,wall,first,dyadic,run,admitted,gradeZ,stopped⟩,out,apart⟩

/-- The terminal residue used for the 19-denominator comparison has
centered valuation ten. -/
theorem exit_value : grade 8490970459=10 := by
  have low := (cost 8490970459 10).mp (by decide +kernel)
  have high : ¬11≤grade 8490970459 :=
    mt (cost 8490970459 11).mpr (by decide +kernel)
  omega

#print axioms exact_iff
#print axioms cofinal
end CollatzConjecture.OriginalSignedWallTerminalClass
