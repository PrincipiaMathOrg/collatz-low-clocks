import Collatz.Community.Ledger.OriginalSignedWallShadowArithmetic
import Collatz.Community.Ledger.OriginalRowZeroInheritedCallback

/-!
# Finite signed-orbit certificates for a two-arm reduction

A common expanding gain preserves a pair of signed cycles, with a possibly
different preperiod on each arm. The finite checks give ordinary returns
on positive integers, a full row-zero prefix bound at every dyadic depth,
and exclusion of independent meetings by separating signed residues.
-/
namespace CollatzConjecture.OriginalSignedCycleKernel
open Function
open OriginalRowZeroInheritedCallback (rowSource source_upper)
open OriginalSinglePairReduction (upper)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1800
-- Each numerical chart installs its parameters in its own namespace only.
set_option linter.concreteInstances false

class Params where
  period : ℕ
  odds : ℕ
  intercept : ℕ
  head : ℕ
  bits : ℕ
  lowEntry : ℕ
  highEntry : ℕ

variable [p : Params]
abbrev period := p.period
abbrev odds := p.odds
abbrev intercept := p.intercept
abbrev head := p.head
abbrev bits := p.bits
abbrev lowEntry := p.lowEntry
abbrev highEntry := p.highEntry
abbrev den : ℕ := 3^odds-2^period
abbrev size : ℕ := head+period
def mass (P : ℕ) := den*P+intercept
def Phase (P : ℕ) : Prop := 16∣mass P
def Edge (P C : ℕ) : Prop := 3^odds*C+intercept=2^period*P

private abbrev upperNum := 9*intercept+den
private abbrev rawNum := 4*intercept+den
private def mag (x : ℕ) := if x%2=0 then x/2 else (3*x-den)/2

private def run : ℕ → ℕ → ℕ×ℕ
  | 0,x => (x,0)
  | n+1,x => let z:=run n x; (mag z.1,z.2+z.1%2)

private abbrev num (x i : ℕ) := (run i x).1
private abbrev tally (x i : ℕ) := (run i x).2
private abbrev Closed (x t : ℕ) := num x (t+period)=num x t ∧ tally x (t+period)=tally x t+odds
private abbrev Cyclic (x : ℕ) := Closed x head

private def safeCode : ℕ → ℕ → Bool
  | 0,_ => true
  | i+1,x => decide (den≤3*x) && safeCode i (mag x)

private def floorCode : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | i+1,x,a,b => decide (a≤b) && floorCode i (mag x) (2*a) (3^(x%2)*b)

private def residues (b : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | i+1,x => (x%2^b)::residues b i (mag x)

/-- A finite certificate for all physical clocks in the stated dyadic neighborhood. -/
class Checked [p : Params] : Prop where
  period_pos : 0<period
  gain : 2^period≤3^odds
  den_pos : 0<den
  den_odd : den%2=1
  lower_scope : lowEntry≤4
  upper_scope : highEntry≤4
  nonzero : ¬16∣mass 0
  lower_cycle : Cyclic intercept
  upper_cycle : Cyclic upperNum
  raw_cycle : Cyclic rawNum
  lower_contact : Closed intercept lowEntry
  upper_contact : Closed upperNum highEntry
  lower_safe : safeCode size intercept=true
  upper_safe : safeCode size upperNum=true
  raw_safe : safeCode size rawNum=true
  raw_floor : floorCode size rawNum 1 1=true
  separate : (residues bits size intercept).all (fun k=>!(residues bits size upperNum).contains k)=true

private theorem compose (x i j : ℕ) : run (i+j) x =
    (num (num x i) j,tally x i+tally (num x i) j) := by
  induction j with
  | zero => simp [num,tally,run]
  | succ j ih =>
    rw [Nat.add_succ,run,ih]
    simp only [num,tally,run,Nat.add_assoc]

private theorem num_add (x i j : ℕ) : num x (i+j)=num (num x i) j :=
  by have e:=congrArg Prod.fst (compose x i j); exact e
private theorem tally_add (x i j : ℕ) : tally x (i+j)=tally x i+tally (num x i) j :=
  congrArg Prod.snd (compose x i j)

private theorem lap {x : ℕ} (cy : Cyclic x) (i : ℕ) :
    num x ((head+i)+period)=num x (head+i) ∧ tally x ((head+i)+period)=tally x (head+i)+odds := by
  rw [show head+i+period=(head+period)+i by omega, num_add x (head+period),tally_add x (head+period),
      cy.1,cy.2,num_add x head,tally_add x head]
  exact ⟨rfl, by omega⟩

variable [good : Checked]

private theorem reduce {x : ℕ} (cy : Cyclic x) (i : ℕ) : ∃ j<size, num x i=num x j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i<size
    · exact ⟨i,hi,rfl⟩
    · obtain ⟨j,hj,eqn⟩:=ih (head+(i-size)) (by have := Checked.period_pos (p:=p); dsimp only [size] at *; omega)
      have step:=(lap cy (i-size)).1
      rw [show head+(i-size)+period=i by dsimp only [size] at *;omega] at step
      exact ⟨j,hj,step.trans eqn⟩

omit good in
private theorem mem_keys {x i n b : ℕ} (hi : i<n) : num x i%2^b∈residues b n x := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i =>
      apply List.mem_cons_of_mem
      rw [show i+1=1+i by omega,num_add]
      exact ih (x:=mag x) (by omega)

private theorem signed_disjoint (i j : ℕ) : ¬num intercept i ≡ num upperNum j [MOD 2^bits] := by
  obtain ⟨u,hu,eu⟩:=reduce (Checked.lower_cycle (p:=p)) i
  obtain ⟨v,hv,ev⟩:=reduce (Checked.upper_cycle (p:=p)) j
  intro same
  change num intercept i%2^bits=num upperNum j%2^bits at same
  rw [eu,ev] at same
  have miss:= List.all_eq_true.mp (Checked.separate (p:=p)) _ (mem_keys (x:=intercept) hu)
  have hit: (residues bits size upperNum).contains (num intercept u%2^bits)=true :=
    List.contains_iff_mem.mpr (same.symm ▸ mem_keys (x:=upperNum) hv)
  exact (show num intercept u%2^bits∉residues bits size upperNum from by simpa using miss) (List.contains_iff_mem.mp hit)

/-- Numerator magnitudes of the two negative ordinary reference orbits. -/
def signedNumerator (high : Bool) (i : ℕ) := num (if high then upperNum else intercept) i

def signedOdds (high : Bool) (i : ℕ) := tally (if high then upperNum else intercept) i

theorem signed_separate (i j : ℕ) :
    ¬signedNumerator false i ≡ signedNumerator true j [MOD 2^bits] := signed_disjoint i j

omit good in
private theorem at_entry {x t : ℕ} (cy : Closed x t) (i : ℕ) :
    num x (t+i+period)=num x (t+i) ∧ tally x (t+i+period)=tally x (t+i)+odds := by
  rw [show t+i+period=(t+period)+i by omega,num_add x (t+period),tally_add x (t+period),
    cy.1,cy.2,num_add x t,tally_add x t]
  exact ⟨rfl,by omega⟩

theorem signed_laps (i : ℕ) :
    signedNumerator false (lowEntry+i+period)=signedNumerator false (lowEntry+i) ∧
    signedOdds false (lowEntry+i+period)=signedOdds false (lowEntry+i)+odds ∧
    signedNumerator true (highEntry+i+period)=signedNumerator true (highEntry+i) ∧
    signedOdds true (highEntry+i+period)=signedOdds true (highEntry+i)+odds := by
  obtain ⟨l,lOdds⟩:=at_entry (Checked.lower_contact (p:=p)) i
  exact ⟨l,lOdds,at_entry (Checked.upper_contact (p:=p)) i⟩

omit good in
private theorem safe_for {x n i : ℕ} (hc : safeCode n x=true) (hi : i<n) : den≤3*num x i := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    obtain ⟨now,next⟩:=Bool.and_eq_true_iff.mp hc
    cases i with
    | zero => exact of_decide_eq_true now
    | succ i =>
      rw [show i+1=1+i by omega,num_add]
      exact ih next (by omega)

private theorem safe_all {x : ℕ} (cy : Cyclic x) (hc : safeCode size x=true) (i : ℕ) : den≤3*num x i := by
  obtain ⟨j,hj,eqn⟩:=reduce cy i
  rw [eqn]
  exact safe_for hc hj

omit good in
private theorem floor_for {x a b n i : ℕ} (hc : floorCode n x a b=true) (hi : i<n) :
    2^i*a≤3^(tally x i)*b := by
  induction n generalizing x a b i with
  | zero => omega
  | succ n ih =>
    obtain ⟨now,next⟩:=Bool.and_eq_true_iff.mp hc
    cases i with
    | zero => simpa [tally,run] using (of_decide_eq_true now : a≤b)
    | succ i =>
      have h:=ih next (by omega : i<n)
      rw [show i+1=1+i by omega,tally_add,pow_add,pow_add]
      simpa [num,tally,run,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

private theorem raw_floor (i : ℕ) : 2^i≤3^(tally rawNum i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i<size
    · have bound := floor_for (x:=rawNum) (a:=1) (b:=1) (n:=size) (i:=i) (p:=p) (Checked.raw_floor (p:=p)) hi
      simpa only [Nat.mul_one] using bound
    · let j:=head+(i-size)
      have ij : j+period=i := by dsimp only [j,size] at *;omega
      have early:=ih j (by have := Checked.period_pos (p:=p); dsimp only [j,size] at *;omega)
      have steps : tally rawNum i=tally rawNum j+odds :=
        (congrArg (tally rawNum) ij.symm).trans (lap (Checked.raw_cycle (p:=p)) (i-size)).2
      calc
        2^i = 2^j*2^period := (congrArg (fun n : ℕ => 2^n) ij.symm).trans (pow_add ..)
        _ ≤ 3^(tally rawNum j)*3^odds :=
          Nat.mul_le_mul early (Checked.gain (p:=p))
        _ = 3^(tally rawNum j+odds) := (pow_add ..).symm
        _ = _ := congrArg (fun n : ℕ => 3^n) steps.symm

private abbrev Safe (x : ℕ) := ∀ i, den≤3*num x i
private theorem lo_safe : Safe intercept :=safe_all (Checked.lower_cycle (p:=p)) (Checked.lower_safe (p:=p))
private theorem hi_safe : Safe upperNum :=safe_all (Checked.upper_cycle (p:=p)) (Checked.upper_safe (p:=p))
private theorem raw_safe : Safe rawNum :=safe_all (Checked.raw_cycle (p:=p)) (Checked.raw_safe (p:=p))

private theorem word {x X n w i : ℕ} (safe : Safe x) (initial : den*X+x=2^n*w) (hi : i≤n) :
    den*T^[i] X+num x i=2^(n-i)*(3^(tally x i)*w) :=
  OriginalSignedWallShadowArithmetic.word (num x) (tally x) (Checked.den_odd (p:=p)) safe rfl
    (fun _=>rfl) (fun _=>rfl) initial hi

private theorem cleared {x X i : ℕ} (safe : Safe x) (near : 2^i∣den*X+x) :
    2^i*(den*T^[i] X+num x i)=3^(tally x i)*(den*X+x) := by
  obtain ⟨w,hw⟩:=near
  rw [word safe hw le_rfl,hw,Nat.sub_self,pow_zero,one_mul]
  ring

omit good in
private theorem grow (x i : ℕ) : 2^i*num x i≤3^(tally x i)*x := by
  induction i with
  | zero => simp [num,tally,run]
  | succ i ih =>
    have one (z : ℕ) : 2*mag z≤3^(z%2)*z := by
      unfold mag
      split <;> rename_i hz
      · rw [hz,pow_zero,one_mul];omega
      · rw [show z%2=1 by omega,pow_one];omega
    change 2^(i+1)*mag (num x i)≤3^(tally x i+num x i%2)*x
    rw [pow_succ,pow_add]
    calc
      _ = 2^i*(2*mag (num x i)) := by ring
      _ ≤ 2^i*(3^(num x i%2)*num x i) := Nat.mul_le_mul_left _ (one _)
      _ = 3^(num x i%2)*(2^i*num x i) := by ring
      _ ≤ 3^(num x i%2)*(3^(tally x i)*x) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

omit good in
private theorem high_mass {P : ℕ} (hp : 0<P) : den*(upper P)+upperNum=9*mass P := by
  have nt : upper P+1=9*P := by unfold upper;omega
  calc
    _ = den*(upper P+1)+9*intercept := by ring
    _ = _ := by rw [nt];unfold mass;ring

omit good in
private theorem raw_mass {P : ℕ} (hp : 0<P) : den*(rowSource P)+rawNum=4*mass P := by
  have nt : rowSource P+1=4*P := by unfold rowSource;omega
  calc
    _ = den*(rowSource P+1)+4*intercept := by ring
    _ = _ := by rw [nt];unfold mass;ring

private theorem floor_pos {P n : ℕ} (hp : 0<P) (near : 2^n∣mass P) : ∀ i≤n+2,rowSource P≤T^[i] (rowSource P) := by
  intro i hi
  have div : 2^(n+2)∣den*rowSource P+rawNum := by
    obtain ⟨t,ht⟩:=near
    exact ⟨t,by rw [raw_mass hp,ht,pow_add];ring⟩
  have eqn:=cleared raw_safe ((pow_dvd_pow 2 hi).trans div)
  have a:=grow rawNum i
  have b:=Nat.mul_le_mul_right (den*rowSource P) (raw_floor i)
  have lhs : 2^i*(den*T^[i] (rowSource P))+2^i*num rawNum i =
      3^(tally rawNum i)*(den*rowSource P)+3^(tally rawNum i)*rawNum := by
    simpa only [Nat.mul_add] using eqn
  have money : (2^i*den)*rowSource P≤(2^i*den)*T^[i] (rowSource P) := by
    rw [Nat.mul_assoc,Nat.mul_assoc];omega
  exact Nat.le_of_mul_le_mul_left money (Nat.mul_pos (by positivity) (Checked.den_pos (p:=p)))

theorem source_head {P n : ℕ} (near : 2^n∣mass P) : ∀ i≤n+2,rowSource P≤T^[i] (rowSource P) := by
  by_cases hp : 0<P
  · exact floor_pos hp near
  · have z : P=0 := by omega
    subst P
    intro i _
    exact Nat.zero_le _

theorem Edge.centered {P C : ℕ} (edge : Edge P C) : 3^odds*mass C=2^period*mass P := by
  have delta : 2^period+den=3^odds := by exact Nat.add_sub_of_le (Checked.gain (p:=p))
  calc
    _ = den*(3^odds*C+intercept)+2^period*intercept := by unfold mass;rw [←delta];ring
    _ = _ := by rw [show 3^odds*C+intercept=2^period*P from edge];unfold mass;ring

omit good in
private theorem more {X Y p : ℕ} (bal : 3^odds*Y=2^period*X) (near : 2^p∣X) :
    2^(p+period)∣Y := by
  apply ((by decide : Nat.Coprime 2 3).pow (p+period) odds).dvd_of_dvd_mul_left
  obtain ⟨v,hv⟩:=near
  exact ⟨v,by rw [bal,hv,pow_add];ring⟩

theorem Edge.deeper {P C n : ℕ} (edge : Edge P C) (near : 2^n∣mass P) :
    2^(n+period)∣mass C := more edge.centered near

theorem Edge.phase {P C : ℕ} (edge : Edge P C) (near : Phase P) : Phase C :=
  ((pow_dvd_pow 2 (Nat.le_add_right 4 period)).trans (edge.deeper (n:=4) near))

theorem phase_pos {P : ℕ} (hp : Phase P) : 0<P := by
  by_contra! h
  have z : P=0 := by omega
  subst P
  exact (Checked.nonzero (p:=p)) hp

private theorem hit {x X Y t : ℕ} (safe : Safe x)
    (closed : num x (t+period)=num x t ∧ tally x (t+period)=tally x t+odds)
    (bal : 3^odds*(den*Y+x)=2^period*(den*X+x)) (near : 2^t∣den*X+x) :
    T^[t+period] Y=T^[t] X := by
  have cr:=cleared safe (more bal near)
  have pr:=cleared safe near
  have target : 2^(t+period)*(den*T^[t+period] Y+num x t)=
      2^(t+period)*(den*T^[t] X+num x t) := calc
    _ = 3^(tally x (t+period))*(den*Y+x) := by rw [←closed.1];exact cr
    _ = 3^(tally x t)*(3^odds*(den*Y+x)) := by rw [closed.2,pow_add];ring
    _ = (2^t*(den*T^[t] X+num x t))*2^period := by rw [bal,pr];ring
    _ = _ := by rw [pow_add];ring
  exact Nat.eq_of_mul_eq_mul_left (Checked.den_pos (p:=p)) (Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^(t+period)) target))

theorem Edge.lower {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    T^[lowEntry+period] C=T^[lowEntry] P :=
  hit lo_safe (Checked.lower_contact (p:=p)) edge.centered
    ((pow_dvd_pow 2 (Checked.lower_scope (p:=p))).trans phase)

theorem Edge.upper {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    T^[highEntry+period] (OriginalSinglePairReduction.upper C)=T^[highEntry] (OriginalSinglePairReduction.upper P) := by
  have bal : 3^odds*(den*(OriginalSinglePairReduction.upper C)+upperNum)=
      2^period*(den*(OriginalSinglePairReduction.upper P)+upperNum) := by
    rw [high_mass (phase_pos (edge.phase phase)),high_mass (phase_pos phase)]
    calc _ = 9*(3^odds*mass C) := by ring
         _ = _ := by rw [edge.centered];ring
  have near : 2^highEntry∣den*(OriginalSinglePairReduction.upper P)+upperNum := by
    rw [high_mass (phase_pos phase)]
    exact ((pow_dvd_pow 2 (Checked.upper_scope (p:=p))).trans phase).mul_left 9
  exact hit hi_safe (Checked.upper_contact (p:=p)) bal near

theorem Edge.source_return {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    T^[(highEntry+period)+2] (rowSource C)=T^[highEntry+2] (rowSource P) := by
  calc
    _ = T^[highEntry+period] (OriginalSinglePairReduction.upper C) := by rw [iterate_add_apply,source_upper]
    _ = T^[highEntry] (OriginalSinglePairReduction.upper P) := edge.upper phase
    _ = _ := by rw [iterate_add_apply,source_upper]

theorem Edge.source_head {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    ∀ i≤highEntry+period+2,rowSource C≤T^[i] (rowSource C) := by
  apply OriginalSignedCycleKernel.source_head (n:=highEntry+period)
  exact (pow_dvd_pow 2 (Nat.add_le_add_right (Checked.upper_scope (p:=p)) period)).trans
    (edge.deeper (n:=4) phase)

private theorem zero_bits {x X h i b : ℕ} (safe : Safe x) (near : 2^(h+b)∣den*X+x) (small : i≤h) :
    den*T^[i] X+num x i ≡ 0 [MOD 2^b] := by
  obtain ⟨w,hw⟩:=near
  apply Nat.modEq_zero_iff_dvd.mpr
  rw [word safe hw (show i≤h+b by omega)]
  exact (pow_dvd_pow 2 (by omega : b≤h+b-i)).trans (dvd_mul_right ..)

theorem no_meeting {P h : ℕ} (hp : 0<P) (near : 2^(h+bits)∣mass P) :
    ∀ i≤h,∀ j≤h,T^[i] P≠T^[j] (upper P) := by
  intro i hi j hj eqn
  have lower:=zero_bits lo_safe near hi
  have upperNear : 2^(h+bits)∣den*(upper P)+upperNum := by rw [high_mass hp];exact near.mul_left 9
  have higher:=zero_bits hi_safe upperNear hj
  rw [←eqn] at higher
  exact signed_disjoint i j (Nat.ModEq.add_left_cancel' _ (lower.trans higher.symm))

/-- A finite one-orbit table proves that no positive-time upper iterate of
one lifted label can equal the initial upper of another. -/
class InitialSeparated [p : Params] (width : ℕ) : Prop where
  away : (residues width size (mag upperNum)).contains (upperNum%2^width)=false

theorem no_upper_return {C P h b : ℕ} [test : InitialSeparated b] (cp : 0<C) (pp : 0<P)
    (nearC : 2^(h+b)∣mass C) (nearP : 2^b∣mass P) :
    ∀ j, 0<j → j≤h → T^[j] (upper C)≠upper P := by
  rintro (_|j) jp small same
  · omega
  have posCy : Cyclic (mag upperNum) := by
    have old:=(lap (Checked.upper_cycle (p:=p)) 1)
    have h1 : head+1+period=1+(head+period) := by omega
    have h2 : head+1=1+head := by omega
    rw [h1,h2,num_add upperNum 1,num_add upperNum 1,tally_add upperNum 1,tally_add upperNum 1] at old
    exact ⟨old.1,by rw [Nat.add_assoc] at old;exact Nat.add_left_cancel old.2⟩
  obtain ⟨k,hk,eqk⟩:=reduce posCy j
  have uc : 2^(h+b)∣den*(upper C)+upperNum := by rw [high_mass cp];exact nearC.mul_left 9
  have up : den*(upper P)+upperNum ≡ 0 [MOD 2^b] := by
    rw [high_mass pp];exact Nat.modEq_zero_iff_dvd.mpr (nearP.mul_left 9)
  have moved:=zero_bits hi_safe uc small
  rw [same,show j+1=1+j by omega,num_add upperNum 1] at moved
  have compare : num (mag upperNum) j ≡ upperNum [MOD 2^b] :=
    Nat.ModEq.add_left_cancel' (den*(upper P)) (moved.trans up.symm)
  change num (mag upperNum) j%2^b=upperNum%2^b at compare
  rw [eqk] at compare
  have mem : upperNum%2^b∈residues b size (mag upperNum) :=
    compare ▸ mem_keys (x:=mag upperNum) hk
  have hit:=List.contains_iff_mem.mpr mem
  rw [test.away] at hit
  contradiction

#print axioms Edge.source_return
#print axioms source_head
#print axioms no_meeting
#print axioms no_upper_return
end CollatzConjecture.OriginalSignedCycleKernel
