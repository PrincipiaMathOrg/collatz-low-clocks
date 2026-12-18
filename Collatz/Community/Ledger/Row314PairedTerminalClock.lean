import Collatz.Community.Ledger.CollatzCompletionExponent
import Collatz.Community.Ledger.Row314SeamUniversal

namespace CollatzConjecture.Row314PairedTerminalClock
open CollatzCompletionExponent (Model ones)
open CollatzSequentialRay (state event ray29)
open CollatzSameClockFirstHit (First run)
open CoefficientForms (Hits shortcut hits_step)
open Row314Ray29Seam (buyerIndex donorIndex)
open Row314RayFirstFailureCriteria (Goals)

/-- The two lower endpoints in the same physical comparison, on the terminal subfamily. -/
def positive (j : ℕ) := ray29 (buyerIndex (3+6*j))
def terminal (j : ℕ) := ray29 (donorIndex (3+6*j))

/-- First physical hitting time, with value zero for inputs which never reach one. -/
noncomputable def firstClock (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, run k x = 1 then Nat.find h else 0

/-- Clock after the first i buyers, when they all finish. -/
noncomputable def elapsed (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => elapsed B i + firstClock (B i)

private theorem head (h x : ℕ) : run h (shortcut x) = run (h+1) x := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem has_run (x : ℕ) : Hits x ↔ ∃ k, run k x = 1 := by
  constructor
  · intro hit
    induction hit with
    | one => exact ⟨0,rfl⟩
    | @before x _ ih =>
      obtain ⟨k,h⟩ := ih
      exact ⟨k+1,(head k x).symm.trans h⟩
  · rintro ⟨k,h⟩
    induction k generalizing x with
    | zero => change x=1 at h; exact h ▸ Hits.one
    | succ k ih => exact (hits_step x).mpr (ih _ ((head k x).trans h))

private theorem as_reaches (x : ℕ) : Hits x ↔ ReachesOne x := by
  have eq (k n : ℕ) : run k n = shortcutStep^[k] n := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change shortcut (run k n) = _
      rw [ih,Function.iterate_succ_apply']
      change (if _%2=0 then _ else _) = (if Even _ then _ else _)
      simp only [Nat.even_iff]
  rw [has_run,reachesOne_iff_shortcut]
  exact exists_congr (fun k => by rw [eq])

private theorem clock_spec {x : ℕ} (hit : Hits x) : First x (firstClock x) := by
  classical
  have ex := (has_run x).mp hit
  simp only [firstClock,dite_eq_left ex]
  exact ⟨Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩

private theorem clock_unique {x h : ℕ} (hit : First x h) : firstClock x = h := by
  have c := clock_spec ((has_run x).mpr ⟨h,hit.1⟩)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun w => c.2 _ w hit.1))
    (Nat.le_of_not_gt (fun w => hit.2 _ w c.1))

private theorem pstart (j : ℕ) : positive j ≠ 1 := by
  change 5004055690642 + _ ≠ 1
  omega
private theorem dstart (j : ℕ) : terminal j ≠ 1 := by
  change 5004055690642 + _ ≠ 1
  omega

private theorem hit_iff (j : ℕ) : Hits (positive j) ↔ Hits (terminal j) := by
  have walk (n h : ℕ) : Hits n ↔ Hits (run h n) := by
    induction h with
    | zero => rfl
    | succ h ih => exact ih.trans (hits_step _)
  obtain ⟨d,_,p⟩ := Row314Ray29Seam.clocks (3+6*j)
  calc
    Hits (positive j) ↔ Hits (run 17 (positive j)) := walk _ _
    _ ↔ Hits (run 85 (terminal j)) := by rw [positive,terminal,p,d]
    _ ↔ Hits (terminal j) := (walk _ _).symm

private theorem shift {j : ℕ} (ok : Hits (positive j)) :
    firstClock (terminal j) = firstClock (positive j)+68 :=
  clock_unique (((Row314Ray29Seam.duration (3+6*j) _).1).mp (clock_spec ok))

/-- Each integer-model criterion uses the actual reset-to-next-buyer event stream. -/
theorem model_criteria :
    ((∃ E, Model positive E) ↔ ¬Goals) ∧ ((∃ E, Model terminal E) ↔ ¬Goals) := by
  classical
  have pg : Goals ↔ ∀ j, ReachesOne (positive j) :=
    Row314SeamUniversal.goals_iff_buyer_refinement 3 1 1
  have dg : Goals ↔ ∀ j, ReachesOne (terminal j) :=
    Row314SeamUniversal.goals_iff_donor_refinement 3 1 1
  have criterion (B : ℕ → ℕ) (start : ∀ j, B j ≠ 1)
      (goals : Goals ↔ ∀ j, ReachesOne (B j)) : (∃ E, Model B E) ↔ ¬Goals := by
    rw [CollatzCompletionExponent.exists_iff _ start,goals,not_forall]
    exact exists_congr (fun j => not_congr (as_reaches _))
  exact ⟨criterion positive pstart pg,criterion terminal dstart dg⟩

theorem paired_iff :
    (∃ E F : ℕ, Model positive E ∧ Model terminal F) ↔ ¬Goals := by
  obtain ⟨p,d⟩ := model_criteria
  constructor
  · rintro ⟨E,_,h,_⟩
    exact p.mp ⟨E,h⟩
  · intro h
    obtain ⟨E,a⟩ := p.mpr h
    obtain ⟨F,b⟩ := d.mpr h
    exact ⟨E,F,a,b⟩

/-- The two natural exponents count exactly the same first nonreaching index. -/
theorem same_ones {E F : ℕ} (p : Model positive E) (d : Model terminal F) :
    ones E = ones F := by
  obtain ⟨pr,pb⟩ := CollatzCompletionExponent.first _ pstart p
  obtain ⟨dr,db⟩ := CollatzCompletionExponent.first _ dstart d
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => db ((hit_iff _).mp (pr _ h))))
    (Nat.le_of_not_gt (fun h => pb ((hit_iff _).mpr (dr _ h))))

private theorem at_clock {B : ℕ → ℕ} {E : ℕ} (model : Model B E) (start : ∀ j, B j ≠ 1)
    (i : ℕ) (le : i ≤ ones E) :
    state B (elapsed B i) = (i,B i) ∧ (i=0 ∨ E.testBit (elapsed B i)=true) := by
  induction i with
  | zero => exact ⟨rfl,Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨before,_⟩ := ih (by omega)
    have spec := clock_spec ((CollatzCompletionExponent.first _ start model).1 i (by omega))
    have nz : firstClock (B i) ≠ 0 := by
      intro z
      rw [z] at spec
      exact start i spec.1
    obtain ⟨k,eqn⟩ := Nat.exists_eq_succ_of_ne_zero nz
    rw [eqn] at spec
    obtain ⟨_,bit,after⟩ := CollatzSameClockFirstHit.record before spec
    have pos := (model.2 _).mpr bit
    rw [elapsed,eqn]
    exact ⟨after,Or.inr pos⟩

private theorem occupied_prefix {B : ℕ → ℕ} {E : ℕ} (model : Model B E)
    (start : ∀ j, B j ≠ 1) (n : ℕ) (le : n ≤ ones E) {t : ℕ}
    (bit : E.testBit t = true) (before : t ≤ elapsed B n) :
    ∃ i, 0 < i ∧ i ≤ n ∧ elapsed B i = t := by
  induction n with
  | zero =>
    have eqn : t=0 := Nat.eq_zero_of_le_zero before
    rw [eqn,model.1] at bit
    contradiction
  | succ n ih =>
    by_cases old : t ≤ elapsed B n
    · obtain ⟨i,pos,hi,eqn⟩ := ih (by omega) old
      exact ⟨i,pos,by omega,eqn⟩
    · by_cases endEq : t=elapsed B (n+1)
      · exact ⟨n+1,by omega,Nat.le_refl _,endEq.symm⟩
      · have spec := clock_spec ((CollatzCompletionExponent.first _ start model).1 n (by omega))
        have nz : firstClock (B n) ≠ 0 := by
          intro z
          rw [z] at spec
          exact start n spec.1
        obtain ⟨k,eqn⟩ := Nat.exists_eq_succ_of_ne_zero nz
        rw [eqn] at spec
        have no := (CollatzSameClockFirstHit.record (at_clock model start n (by omega)).1 spec).1
        obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show elapsed B n + 1 ≤ t by omega)
        have upper : t < elapsed B n+(k+1) := by
          rw [elapsed,eqn] at before endEq
          omega
        have teq : t=(elapsed B n+u)+1 := by omega
        rw [teq] at bit
        exact False.elim (no u (by omega) ((model.2 _).mp bit))

private theorem unfinished {B : ℕ → ℕ} {j s : ℕ}
    (init : state B s = (j,B j)) (bad : ¬ Hits (B j)) (k : ℕ) :
    state B (s+k) = (j,run k (B j)) := by
  induction k with
  | zero => exact init
  | succ k ih =>
    have ne : shortcut (run k (B j)) ≠ 1 := fun hh => bad ((has_run _).mpr ⟨k+1,hh⟩)
    change state B ((s+k)+1) = _
    rw [state,ih]
    exact ite_eq_right ne

private theorem last_clock {B : ℕ → ℕ} {E : ℕ} (model : Model B E) (start : ∀ j, B j ≠ 1) :
    E.log2 = elapsed B (ones E) := by
  let t := elapsed B (ones E)
  obtain ⟨atEnd,occupied⟩ := at_clock model start (ones E) (Nat.le_refl _)
  have bad := (CollatzCompletionExponent.first _ start model).2
  have top : E.log2 ≤ t := by
    by_contra! lt
    obtain ⟨k,eqn⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ E.log2 by omega)
    have logEq : E.log2 = (t+k)+1 := by omega
    have nz : E ≠ 0 := by
      rintro rfl
      simp at lt
    have bit := Nat.testBit_log2 nz
    rw [logEq] at bit
    have ev := (model.2 _).mp bit
    change shortcut (state B (t+k)).2=1 at ev
    rw [unfinished atEnd bad k] at ev
    exact bad ((has_run _).mpr ⟨k+1,ev⟩)
  apply Nat.le_antisymm top
  rcases occupied with zero | yes
  · exact (show t=0 by simp [t,zero,elapsed]) ▸ Nat.zero_le _
  · by_contra! beyond
    have bound := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=E))
      (Nat.pow_le_pow_right (by decide : 0<2) (show E.log2+1≤t by omega))
    have clash := Nat.testBit_lt_two_pow bound
    exact Bool.noConfusion (clash.symm.trans yes)

/-- At each completed physical buyer the occupied terminal bit shifts by 68 per buyer. -/
theorem cumulative {E F : ℕ} (p : Model positive E) (d : Model terminal F)
    (i : ℕ) (le : i ≤ ones E) :
    elapsed terminal i = elapsed positive i + 68*i ∧
    (0 < i → E.testBit (elapsed positive i)=true ∧
      F.testBit (elapsed positive i+68*i)=true) := by
  have changeClock : elapsed terminal i = elapsed positive i+68*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have delta := shift ((CollatzCompletionExponent.first _ pstart p).1 i (by omega))
      rw [elapsed,elapsed,ih (by omega),delta,Nat.mul_succ]
      omega
  refine ⟨changeClock,?_⟩
  intro pos
  have a := (at_clock p pstart i le).2.resolve_left (by omega)
  have b := (at_clock d dstart i (by rwa [←same_ones p d])).2.resolve_left (by omega)
  exact ⟨a,changeClock ▸ b⟩

private theorem support {B : ℕ → ℕ} {E : ℕ} (model : Model B E) (start : ∀ j, B j ≠ 1)
    (t : ℕ) : E.testBit t = true ↔ ∃ i, 0 < i ∧ i ≤ ones E ∧ elapsed B i = t := by
  constructor
  · intro bit
    have high : t ≤ E.log2 := by
      by_contra! gt
      have bound := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=E))
        (Nat.pow_le_pow_right (by decide : 0<2) (show E.log2+1 ≤ t by omega))
      exact Bool.noConfusion ((Nat.testBit_lt_two_pow bound).symm.trans bit)
    rw [last_clock model start] at high
    exact occupied_prefix model start _ (Nat.le_refl _) bit high
  · rintro ⟨i,pos,le,rfl⟩
    exact (at_clock model start i le).2.resolve_left (by omega)

/-- Complete support of both actual exponents, in terms of the positive first hits. -/
theorem bit_support {E F : ℕ} (p : Model positive E) (d : Model terminal F) (t : ℕ) :
    (E.testBit t = true ↔ ∃ i, 0 < i ∧ i ≤ ones E ∧ elapsed positive i = t) ∧
    (F.testBit t = true ↔ ∃ i, 0 < i ∧ i ≤ ones E ∧ elapsed positive i+68*i = t) := by
  refine ⟨support p pstart t,?_⟩
  rw [support d dstart,←same_ones p d]
  constructor
  · rintro ⟨i,pos,le,hit⟩
    exact ⟨i,pos,le,((cumulative p d i le).1).symm.trans hit⟩
  · rintro ⟨i,pos,le,hit⟩
    exact ⟨i,pos,le,((cumulative p d i le).1).trans hit⟩

/-- The highest occupied bits differ by precisely 68 times the common popcount. -/
theorem top_bit {E F : ℕ} (p : Model positive E) (d : Model terminal F) :
    F.log2 = E.log2 + 68*ones E := by
  rw [last_clock d dstart,last_clock p pstart,←same_ones p d]
  exact (cumulative p d _ (Nat.le_refl _)).1

#print axioms paired_iff
#print axioms same_ones
#print axioms cumulative
#print axioms bit_support
#print axioms top_bit
end CollatzConjecture.Row314PairedTerminalClock
