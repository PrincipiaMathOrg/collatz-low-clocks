import Collatz.Community.Ledger.PaidTowerFixedPoint
import Collatz.Community.Ledger.TriplingSparseRowZeroTail
import Collatz.Community.Ledger.TowerClockChart
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Size

/-! # An earlier sparse gate pays a canonical tower through a variable-clock merger

At a crest `8*C+1`, the tower asks for the label of `9*C+1` from the
label of `C`. This replaces the upper arm of the literal earlier gate
by an ordinary merger between `9*C-1` and `9*C+1`.

A pair of explicit cofinal row-zero families gives genuine sparse inner
and outer parents. The canonical queries satisfy the original cap and
evade both preexisting covered cases. -/

namespace CollatzConjecture.EarlierSparseGateCycleRelay

open Function
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingMersenneSupport (S)

private theorem step_even (n : ℕ) : shortcutStep (2*n)=n := by
  rw [TowerJumpIsCollatz.ss_even _ (by omega)]
  omega

private theorem step_odd (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
  omega

private theorem lap_left (a : ℕ) (ap : 0 < a) : shortcutStep^[3] (8*a-7)=9*a-7 := by
  obtain ⟨k,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
  change shortcutStep (shortcutStep (shortcutStep (8*(k+1)-7)))=_
  rw [show 8*(k+1)-7=2*(4*k)+1 by omega,step_odd,
    show 3*(4*k)+2=2*(6*k+1) by omega,step_even,
    show 6*k+1=2*(3*k)+1 by omega,step_odd]
  omega

private theorem lap_right (a : ℕ) (ap : 0 < a) :
    shortcutStep (8*a-5)=12*a-7 ∧ shortcutStep^[2] (8*a-5)=18*a-10 ∧
      shortcutStep^[3] (8*a-5)=9*a-5 := by
  obtain ⟨k,rfl⟩ : ∃ k, a=k+1 := ⟨a-1,by omega⟩
  have h1 : shortcutStep (8*(k+1)-5)=12*k+5 := by
    rw [show 8*(k+1)-5=2*(4*k+1)+1 by omega,step_odd]
    omega
  have h2 : shortcutStep^[2] (8*(k+1)-5)=18*k+8 := by
    change shortcutStep (shortcutStep (8*(k+1)-5))=_
    rw [h1,show 12*k+5=2*(6*k+2)+1 by omega,step_odd]
    omega
  have h3 : shortcutStep^[3] (8*(k+1)-5)=9*k+4 := by
    change shortcutStep (shortcutStep^[2] (8*(k+1)-5))=_
    rw [h2,show 18*k+8=2*(9*k+4) by omega,step_even]
  exact ⟨by rw [h1]; omega,by rw [h2]; omega,by rw [h3]; omega⟩

private theorem laps (h q : ℕ) (qp : 0 < q) :
    shortcutStep^[3*h] (8^h*q-7)=9^h*q-7 ∧
      shortcutStep^[3*h] (8^h*q-5)=9^h*q-5 := by
  induction h generalizing q with
  | zero => simp
  | succ h ih =>
    have form : 8^(h+1)*q=8*(8^h*q) := by rw [pow_succ];ring
    have coeff : 9*(8^h*q)=8^h*(9*q) := by ring
    obtain ⟨l,r⟩ := ih (9*q) (by omega)
    have endeq : 9^h*(9*q)=9^(h+1)*q := by rw [pow_succ];ring
    rw [show 3*(h+1)=3*h+3 by omega,iterate_add_apply,iterate_add_apply,form,
      lap_left _ (by positivity),(lap_right _ (by positivity)).2.2,coeff,l,r,endeq]
    exact ⟨rfl,rfl⟩

private theorem finish (k : ℕ) :
    shortcutStep^[4] (16*k+8)=3*k+2 ∧ shortcutStep^[4] (16*k+10)=3*k+2 := by
  constructor
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (16*k+8))))=_
    rw [show 16*k+8=2*(2*(2*(2*k+1))) by omega,step_even,step_even,step_even,step_odd]
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (16*k+10))))=_
    rw [show 16*k+10=2*(2*(4*k+2)+1) by omega,step_even,step_odd,
      show 3*(4*k+2)+2=2*(2*(3*k+2)) by omega,step_even,step_even]

/-- An unbounded ordinary clock replaces the upper arm of the earlier gate. -/
theorem gate_arm_meeting {C h q : ℕ} (cp : 0 < C) (qp : 0 < q)
    (shape : 9*C+6=8^h*q) (phase : (9^h*q)%16=15) :
    shortcutStep^[3*h+4] (9*C-1)=shortcutStep^[3*h+4] (9*C+1) := by
  obtain ⟨l,r⟩ := laps h q qp
  let k := (9^h*q)/16
  have form : 9^h*q=16*k+15 := by dsimp [k]; omega
  obtain ⟨endL,endR⟩ := finish k
  rw [show 3*h+4=4+3*h by omega,iterate_add_apply,iterate_add_apply,
    show 9*C-1=8^h*q-7 by omega,show 9*C+1=8^h*q-5 by omega,l,r,form,
    show 16*k+15-7=16*k+8 by omega,show 16*k+15-5=16*k+10 by omega,endL,endR]

/-- The synchronized merger time grows with the number of laps. -/
theorem gate_arm_first_meeting {C h q : ℕ} (cp : 0 < C) (qp : 0 < q)
    (shape : 9*C+6=8^h*q) (phase : (9^h*q)%16=15) :
    shortcutStep^[3*h+4] (9*C-1)=shortcutStep^[3*h+4] (9*C+1) ∧
      ∀ i < 3*h+4, shortcutStep^[i] (9*C-1)≠shortcutStep^[i] (9*C+1) := by
  refine ⟨gate_arm_meeting cp qp shape phase, ?_⟩
  obtain ⟨l,r⟩ := laps h q qp
  let k := (9^h*q)/16
  have form : 9^h*q=16*k+15 := by dsimp [k]; omega
  have lf : shortcutStep^[3] (16*k+8)=2*k+1 := by
    change shortcutStep (shortcutStep (shortcutStep (16*k+8)))=_
    rw [show 16*k+8=2*(2*(2*(2*k+1))) by omega,step_even,step_even,step_even]
  have rf : shortcutStep^[3] (16*k+10)=6*k+4 := by
    change shortcutStep (shortcutStep (shortcutStep (16*k+10)))=_
    rw [show 16*k+10=2*(2*(4*k+2)+1) by omega,step_even,step_odd,
      show 3*(4*k+2)+2=2*(6*k+4) by omega,step_even]
  have before : shortcutStep^[3*h+3] (9*C-1)≠shortcutStep^[3*h+3] (9*C+1) := by
    rw [show 3*h+3=3+3*h by omega,iterate_add_apply,iterate_add_apply,
      show 9*C-1=8^h*q-7 by omega,show 9*C+1=8^h*q-5 by omega,l,r,form,
      show 16*k+15-7=16*k+8 by omega,show 16*k+15-5=16*k+10 by omega,lf,rf]
    omega
  intro i hi common
  apply before
  rw [show 3*h+3=(3*h+3-i)+i by omega,iterate_add_apply,iterate_add_apply,common]

/-- The earlier genuine sparse gate is bought at its original literal price. -/
theorem paid_of_earlier_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B C s w h q : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B)
    (earlier : S C) (cp : 0 < C) (lt : C < B) (qp : 0 < q)
    (crest : 3^(s+2)*w=8*C+1) (shape : 9*C+6=8^h*q)
    (phase : (9^h*q)%16=15) : PhysicalBinaryRank.Tower P s w := by
  have gate := OneFamilyStepBridge.q_of_sparse_below live earlier lt below
  have meet := gate_arm_meeting cp qp shape phase
  have upper : P (9*C-1) ↔ P (9*C+1) :=
    (label_iterate hp (3*h+4) _).trans
      (by rw [meet]; exact (label_iterate hp (3*h+4) _).symm)
  have lo : P (2*C) ↔ P C := by simpa only [step_even] using hp (2*C)
  have hi : P (2*(9*C+1)) ↔ P (9*C+1) := by
    simpa only [step_even] using hp (2*(9*C+1))
  apply (FixedPointTowerShadow.tower_iff hp (h:=1) (a:=2*C) (by rw [crest]; omega)).mpr
  change P (2*C) ↔ P (2+9*(2*C))
  rw [show 2+9*(2*C)=2*(9*C+1) by ring]
  exact lo.trans (gate.trans (upper.trans hi.symm))

private theorem high_arm_survives (h q : ℕ) (qp : 0 < q) :
    ∀ i ≤ 3*h, 8^h*q-5 ≤ shortcutStep^[i] (8^h*q-5) := by
  induction h generalizing q with
  | zero =>
    intro i hi
    have : i=0 := by omega
    simp [this]
  | succ h ih =>
    intro i hi
    have form : 8^(h+1)*q=8*(8^h*q) := by rw [pow_succ];ring
    obtain ⟨l,m,r⟩ := lap_right (8^h*q) (by positivity)
    by_cases i0 : i=0
    · subst i; rfl
    by_cases i1 : i=1
    · subst i; rw [iterate_one,form,l]; omega
    by_cases i2 : i=2
    · subst i; rw [form,m]; omega
    have tail := ih (9*q) (by omega) (i-3) (by omega)
    have coeff : 9*(8^h*q)=8^h*(9*q) := by ring
    rw [show i=i-3+3 by omega,iterate_add_apply,form,r,coeff]
    exact (by omega : 8*(8^h*q)-5 ≤ 8^h*(9*q)-5).trans tail

private theorem reserve (h : ℕ) (deep : 80 ≤ h) : 1024*8^h ≤ 9^h := by
  induction h,deep using Nat.le_induction with
  | base => decide
  | succ h _ ih =>
    rw [pow_succ,pow_succ]
    calc
      1024*(8^h*8) = (1024*8^h)*8 := by ring
      _ ≤ 9^h*8 := Nat.mul_le_mul_right _ ih
      _ ≤ 9^h*9 := Nat.mul_le_mul_left _ (by decide)

private theorem row_zero_stays {C h m : ℕ} (deep : 80 ≤ h) (mlo : 149 ≤ m) (mhi : m ≤ 1445)
    (shape : 3*C+2=8^h*m) (cp : 154 ≤ C) :
    ∀ i ≤ Nat.size (4*C-1), 4*C-1 ≤ shortcutStep^[i] (4*C-1) := by
  let n := 4*C-1
  change ∀ i ≤ Nat.size n, n ≤ shortcutStep^[i] n
  have form : 3*n+11=4*(8^h*m) := by dsimp [n]; omega
  have head : shortcutStep n=8^h*(2*m)-5 := by
    rw [TowerJumpIsCollatz.ss_odd _ (by dsimp [n]; omega)]
    have e : 8^h*(2*m)=2*(8^h*m) := by ring
    omega
  have head_ge : n ≤ 8^h*(2*m)-5 := by
    have e : 8^h*(2*m)=2*(8^h*m) := by ring
    omega
  have cap : Nat.size n ≤ 3*h+11 := by
    apply Nat.size_le.mpr
    have e : (2:ℕ)^(3*h+11)=2048*8^h := by rw [pow_add,pow_mul]; ring
    have size := Nat.mul_le_mul_left (8^h) mhi
    rw [e]
    omega
  have last : shortcutStep^[3*h+1] n=9^h*(2*m)-5 := by
    rw [iterate_succ_apply,head,(laps h (2*m) (by omega)).2]
  have cushion : 1024*n ≤ 9^h*(2*m)-5 := by
    have rr := Nat.mul_le_mul_right (2*m) (reserve h deep)
    have eq1 : (1024*8^h)*(2*m)=2048*(8^h*m) := by ring
    rw [eq1] at rr
    omega
  intro i hi
  by_cases early : i ≤ 3*h+1
  · rcases i with _|j
    · simp
    · rw [iterate_succ_apply,head]
      exact head_ge.trans (high_arm_survives h (2*m) (by omega) j (by omega))
  · let j := i-(3*h+1)
    have short : j ≤ 10 := by dsimp [j]; omega
    have shift : i=j+(3*h+1) := by dsimp [j];omega
    rw [shift,iterate_add_apply,last]
    have floor := TriplingProfile214ThickOriginalS.worst_halvings (9^h*(2*m)-5) j
    change 9^h*(2*m)-5 ≤ 2^j*(shortcutStep^[j] (9^h*(2*m)-5)) at floor
    have power : (2:ℕ)^j ≤ 1024 := Nat.pow_le_pow_right (by decide) short
    have mul := Nat.mul_le_mul_right (shortcutStep^[j] (9^h*(2*m)-5)) power
    omega

private theorem drops_false :
    ∀ (N f x : ℕ), (∀ i ≤ f, N ≤ shortcutStep^[i] x) →
      TriplingOneFamilySparseRequests.drops N f x = false
  | N, 0, x, h => by
      have h0 : N ≤ x := h 0 le_rfl
      simp only [TriplingOneFamilySparseRequests.drops,decide_eq_false_iff_not,not_and,not_lt]
      exact fun _ => h0
  | N, f+1, x, h => by
      have h0 : N ≤ x := h 0 (Nat.zero_le _)
      have rest := drops_false N f (shortcutStep x) (fun i hi => by
        have := h (i+1) (by omega)
        rwa [iterate_succ_apply] at this)
      simp only [TriplingOneFamilySparseRequests.drops,rest,Bool.or_false,
        decide_eq_false_iff_not,not_and,not_lt]
      exact fun _ => h0

def depth (j : ℕ) : ℕ := 110+54*j

def parent (j m : ℕ) : ℕ := (8^(depth j)*m-2)/3

private theorem coordinates (j m : ℕ) (hm : m=149 ∨ m=1445) :
    3*parent j m+2=8^(depth j)*m ∧ parent j m%432=154 := by
  have period : (8:ℕ)^(54*(j+2)) ≡ 1 [MOD 81] := by
    rw [pow_mul]
    simpa only [one_pow] using (show (8:ℕ)^54 ≡ 1 [MOD 81] by decide).pow (j+2)
  have poweq : (8:ℕ)^(depth j)=64*8^(54*(j+2)) := by
    rw [show depth j=2+54*(j+2) by dsimp [depth];omega,pow_add]
    rfl
  have congr : 8^(depth j)*m ≡ 64*m [MOD 1296] := by
    rw [poweq,show 64*8^(54*(j+2))*m=16*(8^(54*(j+2))*(4*m)) by ring]
    simpa only [one_mul,show 16*(4*m)=64*m by ring] using (period.mul_right (4*m)).mul_left' 16
  have r : 8^(depth j)*m%1296=464 := by
    change 8^(depth j)*m%1296=(64*m)%1296 at congr
    rcases hm with rfl|rfl <;> exact congr
  have coord : 8^(depth j)*m=1296*((8^(depth j)*m)/1296)+464 := by omega
  dsimp [parent]
  omega

private theorem sparse_parent (j m : ℕ) (hm : m=149 ∨ m=1445) : S (parent j m) := by
  obtain ⟨eq,phase⟩ := coordinates j m hm
  have pos : 154 ≤ parent j m := by omega
  have stays := row_zero_stays (h:=depth j) (m:=m) (by dsimp [depth];omega)
    (by rcases hm with rfl|rfl <;> decide) (by rcases hm with rfl|rfl <;> decide) eq pos
  apply TriplingMersenneSupport.sparse_of_row_zero
  all_goals first | exact drops_false _ _ _ stays | exact pos | omega

set_option maxHeartbeats 1000000 in
private theorem wallet_checks {j x C B w : ℕ} (jx : j < x)
    (ec : 3*C+2=x*149) (eb : 3*B+2=x*1445)
    (mc : C%432=154) (cw : 8*C+1=9*w) :
    j < B ∧ 0 < C ∧ C < B ∧ Odd w ∧ w%3≠0 ∧ w%4=1 ∧ 2*w ≤ B ∧
      B < 196609*(8*w-1) ∧ (2*w)%144≠10 := by
  have wp : 0 < w := by omega
  have bound : B < 12*w := by omega
  have small : 12*w ≤ 3*(8*w-1) := by
    clear jx ec eb mc cw bound
    omega
  have fee : 12*w ≤ 196609*(8*w-1) :=
    small.trans (Nat.mul_le_mul_right _ (show 3 ≤ 196609 from Nat.le_add_right 3 196606))
  exact ⟨by omega,by omega,by omega,Nat.odd_iff.mpr (by omega),by omega,by omega,by omega,
    bound.trans_le fee,by omega⟩

/-- The unmarked queries occur at cofinally many actual sparse parents.
The fee uses the literal original rank and the cap is the original one. -/
theorem cofinal_unmarked_payments (j : ℕ) :
    let C := parent j 149
    let B := parent j 1445
    let w := (8*C+1)/9
    j < B ∧ S C ∧ S B ∧ C < B ∧ Odd w ∧ w%3≠0 ∧ w%4=1 ∧ 2*w ≤ B ∧
      shortcutStep^[3*(depth j)+4] (9*C-1)=shortcutStep^[3*(depth j)+4] (9*C+1) ∧
      (∀ i < 3*(depth j)+4, shortcutStep^[i] (9*C-1)≠shortcutStep^[i] (9*C+1)) ∧
      ¬ (196609*(8*w-1) ≤ B ∨ PhysicalBinaryRank.EarlierSparse B w) ∧
      (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → PhysicalBinaryRank.Tower P 0 w) := by
  let C := parent j 149
  let B := parent j 1445
  let w := (8*C+1)/9
  let x := (8:ℕ)^(depth j)
  change j < B ∧ S C ∧ S B ∧ C < B ∧ Odd w ∧ w%3≠0 ∧ w%4=1 ∧ 2*w ≤ B ∧
    shortcutStep^[3*(depth j)+4] (9*C-1)=shortcutStep^[3*(depth j)+4] (9*C+1) ∧
    (∀ i < 3*(depth j)+4, shortcutStep^[i] (9*C-1)≠shortcutStep^[i] (9*C+1)) ∧
    ¬(196609*(8*w-1) ≤ B ∨ PhysicalBinaryRank.EarlierSparse B w) ∧ _
  obtain ⟨ec,mc⟩ := coordinates j 149 (Or.inl rfl)
  obtain ⟨eb,mb⟩ := coordinates j 1445 (Or.inr rfl)
  change 3*C+2=x*149 at ec
  change 3*B+2=x*1445 at eb
  change C%432=154 at mc
  change B%432=154 at mb
  have cw : 8*C+1=9*w := by dsimp [w]; omega
  have xs : j < x := by
    have hh : j < depth j := by dsimp [depth];omega
    exact hh.trans_le (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 8)))
  have xl : 1 ≤ x := by omega
  have liveC : S C := sparse_parent j 149 (Or.inl rfl)
  have liveB : S B := sparse_parent j 1445 (Or.inr rfl)
  obtain ⟨jB,cp,cB,wo,wu,w4,fee,unmarked,notEarlier⟩ := wallet_checks xs ec eb mc cw
  have phase : (9^(depth j)*447)%16=15 := by
    have p : (9:ℕ)^(depth j) ≡ 1 [MOD 16] := by
      rw [show depth j=2*(55+27*j) by dsimp [depth];omega,pow_mul]
      simpa only [one_pow] using (show (9:ℕ)^2 ≡ 1 [MOD 16] by decide).pow (55+27*j)
    have pm := p.mul_right 447
    rw [one_mul] at pm
    exact pm
  have shape : 9*C+6=x*447 := by omega
  obtain ⟨meet,first⟩ := gate_arm_first_meeting cp (by decide : 0 < 447) shape phase
  refine ⟨jB,liveC,liveB,cB,wo,wu,w4,fee,meet,first,?_,?_⟩
  · rintro (cash | old)
    · exact (not_le_of_gt unmarked) cash
    · apply notEarlier
      have form := TriplingSparsePivotWallet.sparse_index old.1
      change 2*w=10+144*(2*w/144) at form
      omega
  · intro P hp below
    apply paid_of_earlier_gate hp liveB below liveC cp cB
      (q:=447) (h:=depth j) (by decide) _ shape phase
    change 9*w=8*C+1
    exact cw.symm

#print axioms gate_arm_meeting
#print axioms gate_arm_first_meeting
#print axioms paid_of_earlier_gate
#print axioms cofinal_unmarked_payments

end CollatzConjecture.EarlierSparseGateCycleRelay
