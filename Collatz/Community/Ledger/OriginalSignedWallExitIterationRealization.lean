import Collatz.Community.Ledger.OriginalSignedWallExitIteration
import Collatz.Community.Ledger.OriginalSignedWallTerminalClass

/-! # Realizing two prescribed descent lengths on genuine sparse parents

After a fixed number of stationary descents the first rule stops at
grade ten. A single ternary choice at that parent prescribes the length
of the next run and leaves its last child at grade two. -/
namespace CollatzConjecture.OriginalSignedWallExitIteration

open Function
open OriginalSignedWallIteration (ExactChain facing)
open OriginalSignedWallTerminalExit (Exit)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSinglePairReduction (Coupled upper)
open OriginalSignedWallIterationTariff (tariff)
open OneFamilyChainEndToEnd (V)
open TriplingMersenneSupport (S)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private grade_congr from Collatz.Community.Ledger.OriginalSignedWallIteratedDelay
open private cost from Collatz.Community.Ledger.OriginalSignedWallExitIteration
open private crest_pair from Collatz.Community.Ledger.SparseRow6138Meeting
open TriplingProfile214ThickOriginalS (even_step odd_step_minus_one)
local notation "T" => shortcutStep

theorem edge_of_exit {x y : ℕ} (e : Exit x y) : Edge x y := by
  have h:=e.equation
  rw [show 7798220251=G+A*6 by decide +kernel,Nat.mul_add,←Nat.add_assoc] at h
  exact Nat.add_right_cancel h

private theorem free {h : ℕ} (phase : h%4=3) : T^[2] (h-1)=T^[2] (3*h-1) :=
  (crest_pair phase).2.2.trans (crest_pair phase).2.1.symm

private theorem adjacent {x : ℕ} (phase : x%16=10 ∨ x%4=3) :
    T^[3] (upper x)=T^[3] (27*x-1) := by
  rcases phase with even|odd
  · let u:=x/2
    have form : x=2*u := by dsimp only [u];omega
    have p : 0<u := by dsimp only [u];omega
    have l : T (upper x)=3*(9*u)-1 := by
      change T (9*x-1)=_
      rw [form,show 9*(2*u)=2*(9*u) by ring]
      exact odd_step_minus_one (9*u) (by positivity)
    have r : T (27*x-1)=3*(3*(9*u))-1 := by
      rw [form,show 27*(2*u)=2*(27*u) by ring,show 3*(9*u)=27*u by ring]
      exact odd_step_minus_one (27*u) (by positivity)
    rw [iterate_succ_apply T 2,iterate_succ_apply T 2,l,r]
    apply free
    dsimp only [u];omega
  · rw [iterate_succ_apply' T 2,iterate_succ_apply' T 2]
    apply congrArg T
    simpa only [upper,←Nat.mul_assoc] using free (h:=9*x) (by omega)

/-- The lower parent reaches the opposite child with offset 30 already
at clock zero. Clock three suffices for both arms in both input phases. -/
theorem Edge.clocks {x y : ℕ} (e : Edge x y) (phase : x%16=10 ∨ x%4=3) :
    T^[30] (upper y)=x ∧ T^[3] (upper x)=T^[33] y := by
  obtain ⟨l,r⟩:=e.reversed
  have xp:=e.bounds.1.trans e.bounds.2.1
  have h : T^[30] y=27*x-1 := by
    rw [iterate_succ_apply' T 29,l]
    change T (9*(2*x)-1)=_
    rw [show 9*(2*x)=2*(9*x) by ring,show 27*x=3*(9*x) by ring]
    exact odd_step_minus_one (9*x) (by positivity)
  exact ⟨(iterate_succ_apply' T 29 _).trans ((congrArg T r).trans (even_step x)),
    (adjacent phase).trans ((congrArg (T^[3]) h.symm).trans (iterate_add_apply T 3 30 y).symm)⟩

private theorem clocks_three {r x y : ℕ} (run : Run r x y) (phase : x%16=10 ∨ x%4=3) (i : ℕ) :
    T^[3] (facing i x)=T^[3+30*r] (facing (i+r) y) := by
  induction run generalizing i with
  | zero => simp
  | @succ r x z y e _ ih =>
    obtain ⟨l,h⟩:=e.clocks phase
    have rev : T^[3] (facing i x)=T^[33] (facing (i+1) z) := by
      by_cases par : i%2=0
      · have op : (i+1)%2≠0 := by omega
        simpa only [facing,ite_eq_left par,ite_eq_right op,upper] using
          ((congrArg (T^[3]) l.symm).trans (iterate_add_apply T 3 30 (upper z)).symm)
      · have op : (i+1)%2=0 := by omega
        simpa only [facing,ite_eq_right par,ite_eq_left op,upper] using h
    have onward:=ih (Or.inr (by have := e.bounds.2.2.2;omega)) (i+1)
    calc T^[3] (facing i x)=T^[30] (T^[3] (facing (i+1) z)) := rev.trans (iterate_add_apply T 30 3 _)
         _=T^[30] (T^[3+30*r] (facing (i+1+r) y)) := congrArg (T^[30]) onward
         _=_ := by rw [←iterate_add_apply,show 30+(3+30*r)=3+30*(r+1) by omega,
                    show i+1+r=i+(r+1) by omega]

/-- Each step swaps the two arms and adds exactly 30 ordinary clocks
to their replay. The source clock is uniform over all run lengths. -/
theorem Run.clocks {r x y : ℕ} (run : Run r x y) (phase : x%16=10 ∨ x%4=3)
    (i t : ℕ) (early : 3≤t) : T^[t] (facing i x)=T^[t+30*r] (facing (i+r) y) := by
  obtain ⟨a,eqn⟩:=Nat.exists_eq_add_of_le early
  calc T^[t] (facing i x)=T^[a] (T^[3] (facing i x)) := by rw [←iterate_add_apply];congr 1;omega
       _=T^[a] (T^[3+30*r] (facing (i+r) y)) := congrArg (T^[a]) (clocks_three run phase i)
       _=_ := by rw [←iterate_add_apply];congr 1;omega

/-- One physical exit followed by r further strict original-pair
descents, ending at an admitted and arithmetically terminal child. -/
structure TerminalRun (r z y : ℕ) : Prop where
  path : ∃ x, Exit z x ∧ Run r x y
  profile : y%144=127
  lastGrade : grade y=2

theorem TerminalRun.run {r z y : ℕ} (p : TerminalRun r z y) : Run (r+1) z y := by
  obtain ⟨x,e,s⟩:=p.path
  exact .succ (edge_of_exit e) s

theorem TerminalRun.stopped {r z y : ℕ} (p : TerminalRun r z y) : ¬∃ t, Edge y t := by
  rintro ⟨t,e⟩
  have balance:=(Run.succ e (.zero t)).grade_balance
  have last:=p.lastGrade
  omega

theorem TerminalRun.coupled {r z y : ℕ} (p : TerminalRun r z y) : Coupled z y := by
  obtain ⟨x,e,s⟩:=p.path
  exact e.coupled.trans (s.coupled (.inr (by have := e.profile;omega)))

theorem TerminalRun.original {d k w b c z y r : ℕ} (first : ExactChain d k w b c z)
    (tail : TerminalRun r z y) : Coupled b y ∧ ¬S y ∧ V y=tariff*y :=
  ⟨first.first.same_pair.coupled.trans ((first.run.coupled first.dyadic).trans tail.coupled),
    outside (by have := tail.profile;omega)⟩

/-- The two physical source clocks stay at 4 and 52 for arbitrary
lengths of both successive descent rules. -/
theorem TerminalRun.endpoints {d k w B C Z Y r : ℕ} (first : ExactChain d k w B C Z)
    (tail : TerminalRun r Z Y) :
    T^[4] B=T^[4+38*(k+1)+30*(r+1)] (facing (k+1+(r+1)) Y) ∧
    T^[52] (upper B)=T^[52+38*(k+1)+30*(r+1)] (facing (k+(r+1)) Y) := by
  obtain ⟨l,h⟩:=first.endpoints
  have phase : Z%16=10 ∨ Z%4=3 := .inl (by have := first.profile;omega)
  exact ⟨l.trans (tail.run.clocks phase (k+1) _ (by omega)),h.trans (tail.run.clocks phase k _ (by omega))⟩

private theorem marked {n h : ℕ} (mark : centered n ≡ 3^h [MOD 3^(h+1)]) : grade n=h := by
  have low := (cost n h).mp (Nat.modEq_zero_iff_dvd.mp
    ((mark.of_dvd (pow_dvd_pow 3 (Nat.le_succ h))).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))
  have high : ¬h+1≤grade n := by
    intro fit
    have bad : 3^(h+1)∣3^h := Nat.modEq_zero_iff_dvd.mp
      (mark.symm.trans (Nat.modEq_zero_iff_dvd.mpr ((cost n (h+1)).mpr fit)))
    have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(3:ℕ))).mp bad
    omega
  omega

private theorem address {b h : ℕ} (room : 21≤h)
    (mark : centered b ≡ 3^h [MOD 3^(h+1)]) : OriginalSignedWallTerminalExit.Address b := by
  have vanishes : centered b ≡ 0 [MOD 3^21] :=
    (mark.of_dvd (pow_dvd_pow 3 (by omega))).trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 3 room))
  have base : centered 8490970459 ≡ 0 [MOD 3^21] := by decide +kernel
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (3^21).Coprime 88519643)
    (Nat.ModEq.add_right_cancel' G (vanishes.trans base.symm))

private theorem ten {b : ℕ} (phase : OriginalSignedWallTerminalExit.Address b) :
    OriginalSignedWallIteration.grade b=10 := by
  have low : b ≡ 8490970459 [MOD 3^(10+1)] := phase.of_dvd (pow_dvd_pow 3 (by decide : 10+1≤21))
  exact grade_congr ((low.mul_left 7551629537).add_right 1747985061190) OriginalSignedWallTerminalClass.exit_value

private theorem dyadic {k x y : ℕ} (run : OriginalSignedWallIteration.Run k x y)
    (start : 2^8∣x+6) : 2^8∣y+6 := by
  induction run with
  | zero => exact start
  | succ e _ ih => exact ih ((by decide : 2^8∣2^16).trans e.bounds.2.2.2.2.1)

/-- At each fixed physical grade, the old and new descent lengths and
the independent ordinary meeting delay can be chosen separately. The
last child is admitted and admits no further integral step under this
rule. The old parent and first child carry genuine sparse membership. -/
theorem cofinal (d k r N L : ℕ) (deep : 244≤d) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y, L<B ∧ ExactChain d k w B C Z ∧
      Apart B N ∧ TerminalRun r Z Y := by
  let h:=19*(r+1)+2
  have room : 21≤h := by dsimp only [h];omega
  have cp : (3^(h+1)).Coprime 88519643 := (by decide : Nat.Coprime 3 88519643).pow_left _
  obtain ⟨b,_,select⟩:=linear_class (p:=3^(h+1)) (a:=88519643) (b:=G) (t:=3^h) (by positivity) cp
  have mark : centered b ≡ 3^h [MOD 3^(h+1)] := by
    simpa only [centered,Nat.add_comm G] using (select b).mpr (Nat.ModEq.refl b)
  have phase:=address room mark
  obtain ⟨w,big,odd,B,C,Z,large,chain,charted,apart⟩:=
    OriginalSignedWallTerminalClass.cofinal d k (h+1) b N L deep (by omega) (ten phase)
  have zm : centered Z ≡ 3^h [MOD 3^(h+1)] := ((charted.mul_left 88519643).add_right G).trans mark
  obtain ⟨x,exit⟩:=OriginalSignedWallTerminalExit.exists_exit (dyadic chain.run chain.dyadic) (address room zm)
  have spent:=(Run.succ (edge_of_exit exit) (.zero x)).grade_balance
  have startGrade:=marked zm
  obtain ⟨Y,tail,admitted⟩:=admitted_time.mpr (show 19*r+2≤grade x by dsimp only [h] at startGrade;omega)
  have complete : Run (r+1) Z Y := .succ (edge_of_exit exit) tail
  have mod16 := complete.last.2.2
  have mod144 : Y%144=127 := by omega
  have last:=complete.grade_balance
  exact ⟨w,big,odd,B,C,Z,Y,large,chain,apart,⟨⟨x,exit,tail⟩,mod144,by dsimp only [h] at startGrade;omega⟩⟩

#print axioms cofinal
#print axioms TerminalRun.original
#print axioms TerminalRun.endpoints
#print axioms TerminalRun.stopped
end CollatzConjecture.OriginalSignedWallExitIteration
