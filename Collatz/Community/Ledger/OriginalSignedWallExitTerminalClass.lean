import Collatz.Community.Ledger.OriginalSignedWallExitIterationRealization

/-! # Prescribing the terminal residue of the second original-pair descent

The centered balance gives a single starting residue for any fixed run
length and terminal ternary residue. When the latter has grade two, the
former supplies the physical exit from the grade-ten first rule. The
two run lengths and the independent ordinary meeting delay stay free.
-/
namespace CollatzConjecture.OriginalSignedWallExitTerminalClass

open OriginalSignedWallExitIteration (A Q G centered grade Run TerminalRun time edge_of_exit)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallTerminalExit (Exit)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private cost from Collatz.Community.Ledger.OriginalSignedWallExitIteration
open private ten dyadic from Collatz.Community.Ledger.OriginalSignedWallExitIterationRealization

/-- The pullback of a terminal residue through n steps of the second rule. -/
def Address (n s b z : ℕ) : Prop :=
  A^n*centered z ≡ Q^n*centered b [MOD 3^(19*n+s)]

/-- Every terminal residue pulls back to exactly one starting residue. -/
theorem address_class (n s b : ℕ) :
    ∃ a<3^(19*n+s), ∀ z, Address n s b z ↔ z ≡ a [MOD 3^(19*n+s)] := by
  have cp : Nat.Coprime 3 (A^n*88519643) :=
    ((by decide : Nat.Coprime 3 A).pow_right n).mul_right (by decide)
  obtain ⟨a,small,select⟩:=linear_class (p:=3^(19*n+s)) (a:=A^n*88519643)
    (b:=A^n*G) (t:=Q^n*centered b) (by positivity) (cp.pow_left _)
  refine ⟨a,small,fun z=>?_⟩
  unfold Address
  rw [show A^n*centered z=A^n*G+(A^n*88519643)*z by unfold centered;ring]
  exact select z

/-- The congruence is necessary and sufficient for a run on natural parents
with the specified terminal residue, before imposing either rule's grade. -/
theorem exact_iff {n s b z : ℕ} :
    Address n s b z ↔ ∃ y, Run n z y ∧ y ≡ b [MOD 3^s] := by
  unfold Address
  rw [show 3^(19*n+s)=Q^n*3^s by rw [pow_add,pow_mul]]
  constructor
  · intro h
    have div : Q^n∣A^n*centered z := Nat.modEq_zero_iff_dvd.mp
      ((h.of_dvd (dvd_mul_right (Q^n) (3^s))).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (Q^n) (centered b))))
    have seed := ((by decide : Q.Coprime A).pow n n).dvd_of_dvd_mul_left div
    obtain ⟨y,run⟩:=time.mpr ((cost z (19*n)).mp (by simpa only [pow_mul] using seed))
    rw [←run.balance] at h
    have final : centered y ≡ centered b [MOD 3^s] :=
      Nat.ModEq.mul_left_cancel' (by positivity : Q^n≠0) h
    exact ⟨y,run,Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 88519643).pow_left s)
      (Nat.ModEq.add_right_cancel' G final)⟩
  · rintro ⟨y,run,phase⟩
    rw [←run.balance]
    exact ((phase.mul_left 88519643).add_right G).mul_left' (Q^n)

private theorem grade_of_class {s h b y : ℕ} (precision : h+1≤ s) (value : grade b=h)
    (phase : y ≡ b [MOD 3^s]) : grade y=h := by
  have h1 : centered y ≡ centered b [MOD 3^(h+1)] :=
    ((phase.of_dvd (pow_dvd_pow 3 precision)).mul_left 88519643).add_right G
  have low := (cost y h).mp (Nat.modEq_zero_iff_dvd.mp
    ((h1.of_dvd (pow_dvd_pow 3 (Nat.le_succ h))).trans
      (Nat.modEq_zero_iff_dvd.mpr ((cost b h).mpr value.ge))))
  have high : ¬h+1≤grade y := by
    intro fit
    have bad := (cost b (h+1)).mp (Nat.modEq_zero_iff_dvd.mp
      (h1.symm.trans (Nat.modEq_zero_iff_dvd.mpr ((cost y (h+1)).mpr fit))))
    omega
  omega

private theorem entrance {r z y : ℕ} (run : Run (r+1) z y) (value : grade y=2) :
    OriginalSignedWallTerminalExit.Address z := by
  have reserve:=run.grade_balance
  have vanish : centered z ≡ 0 [MOD 3^21] :=
    Nat.modEq_zero_iff_dvd.mpr ((cost z 21).mpr (by omega))
  have reference : centered 8490970459 ≡ 0 [MOD 3^21] := by decide +kernel
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (3^21).Coprime 88519643)
    (Nat.ModEq.add_right_cancel' G (vanish.trans reference.symm))

private theorem remainder {r z y x : ℕ} (run : Run (r+1) z y) (wall : Exit z x) : Run r x y := by
  cases run with
  | succ e tail => exact e.unique (edge_of_exit wall) ▸ tail

/-- With the binary entrance to the physical exit and a grade-two target,
the same class is equivalent to the complete terminal run. -/
theorem terminal_iff {r s b z : ℕ} (precision : 3≤ s) (value : grade b=2) (binary : 2^8∣z+6) :
    Address (r+1) s b z ↔ ∃ y, TerminalRun r z y ∧ y ≡ b [MOD 3^s] := by
  constructor
  · intro address
    obtain ⟨y,run,phase⟩:=exact_iff.mp address
    have last := grade_of_class precision value phase
    obtain ⟨x,wall⟩:=OriginalSignedWallTerminalExit.exists_exit binary (entrance run last)
    have sixteen:=run.last.2.2
    have admit : y%9=1 := by
      obtain ⟨a,path,ok⟩:=(OriginalSignedWallExitIteration.admitted_time (x:=y) (r:=0)).mpr (by omega)
      cases path
      exact ok
    exact ⟨y,⟨⟨x,wall,remainder run wall⟩,by omega,last⟩,phase⟩
  · rintro ⟨y,run,phase⟩
    exact exact_iff.mpr ⟨y,run.run,phase⟩

/-- For each original physical grade and each pair of run lengths, every
grade-two final ternary class occurs above any specified size, together
with any prescribed independent ordinary meeting delay. -/
theorem cofinal (d k r s b N L : ℕ) (deep : 244≤d) (precision : 3≤ s) (grade2 : grade b=2) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y, L<B ∧ ExactChain d k w B C Z ∧
      Apart B N ∧ TerminalRun r Z Y ∧ Y ≡ b [MOD 3^s] := by
  obtain ⟨a,_,select⟩:=address_class (r+1) s b
  obtain ⟨y,run,phase⟩:=exact_iff.mp ((select a).mpr (Nat.ModEq.refl a))
  have oldGrade:=ten (entrance run (grade_of_class precision grade2 phase))
  obtain ⟨w,big,odd,B,C,Z,large,chain,input,apart⟩:=
    OriginalSignedWallTerminalClass.cofinal d k (19*(r+1)+s) a N L deep (by omega) oldGrade
  obtain ⟨Y,finish,final⟩:=(terminal_iff precision grade2 (dyadic chain.run chain.dyadic)).mp
    ((select Z).mpr input)
  exact ⟨w,big,odd,B,C,Z,Y,large,chain,apart,finish,final⟩

/-- The final parents themselves can also be taken above the cutoff in the
prescribed residue. This allows a later rule to require an arbitrarily
large input at the end of the two completed runs. -/
theorem cofinal_final (d k r s b N L : ℕ) (deep : 244≤d) (precision : 3≤ s) (grade2 : grade b=2) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y, L<B ∧ ExactChain d k w B C Z ∧
      Apart B N ∧ TerminalRun r Z Y ∧ L<Y ∧ Y ≡ b [MOD 3^s] := by
  let a:=b+3^s*(L+1)
  let H:=s+a
  have same : a ≡ b [MOD 3^s] := by dsimp only [a];simp [Nat.ModEq]
  have growing : L<a := by
    have prod:=Nat.le_mul_of_pos_left (L+1) (by positivity : 0<(3:ℕ)^s)
    dsimp only [a];omega
  have wide : s≤H := by dsimp only [H];omega
  have room : a<3^H := (a.lt_pow_self (by decide : 1<(3:ℕ))).trans_le
    (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by dsimp only [H];omega))
  obtain ⟨w,big,odd,B,C,Z,Y,large,chain,apart,finish,phase⟩:=
    cofinal d k r H a N L deep (precision.trans wide) (grade_of_class precision grade2 same)
  have rem : Y%3^H=a := (show Y%3^H=a%3^H from phase).trans (Nat.mod_eq_of_lt room)
  have bound:=Nat.mod_le Y (3^H)
  exact ⟨w,big,odd,B,C,Z,Y,large,chain,apart,finish,by omega,
    (phase.of_dvd (pow_dvd_pow 3 wide)).trans same⟩

#print axioms address_class
#print axioms exact_iff
#print axioms terminal_iff
#print axioms cofinal
#print axioms cofinal_final
end CollatzConjecture.OriginalSignedWallExitTerminalClass
