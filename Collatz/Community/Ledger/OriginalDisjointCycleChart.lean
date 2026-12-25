import Collatz.Community.Ledger.OriginalSignedWallShadowArithmetic
import Collatz.Community.Ledger.OriginalRowZeroInheritedCallback

/-!
# A repeatable ordinary reduction with disjoint signed cycles

At the negative center `-intercept / den` the lower arm enters a 290-step
cycle after two steps. The upper arm starts on a different 290-step cycle.
Both laps have 183 odd steps. The actual two arms of a smaller physical
label return separately to the larger pair. The full preperiod and lap of
the row-zero source give its prefix bound at arbitrary dyadic precision.
Twenty-two bits distinguish all lower and upper signed numerators.
-/
namespace CollatzConjecture.OriginalDisjointCycleChart

open Function
open OriginalRowZeroInheritedCallback (rowSource source_upper)
open OriginalSinglePairReduction (upper)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1800

abbrev period : ℕ := 290
abbrev odds : ℕ := 183
abbrev intercept : ℕ := 19651804170994411718340307251475199183786437653939076491555272361180627530938816163837698
abbrev den : ℕ := 3^odds-2^period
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
private abbrev Cyclic (x : ℕ) :=
  num x (2+period)=num x 2 ∧ tally x (2+period)=tally x 2+odds

private def safeCode : ℕ → ℕ → Bool
  | 0,_ => true
  | i+1,x => decide (den≤3*x) && safeCode i (mag x)

private def floorCode : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | i+1,x,a,b => decide (a≤b) && floorCode i (mag x) (2*a) (3^(x%2)*b)

private def keys : ℕ → ℕ → List ℕ
  | 0,_ => []
  | i+1,x => (x%2^22)::keys i (mag x)

private theorem certificate : Cyclic intercept ∧ Cyclic upperNum ∧ Cyclic rawNum ∧
    num upperNum period=upperNum ∧ tally upperNum period=odds ∧
    safeCode 292 intercept=true ∧ safeCode 292 upperNum=true ∧ safeCode 292 rawNum=true ∧
    floorCode 292 rawNum 1 1=true := by decide +kernel

private theorem colors :
    (keys 292 intercept).all (fun k=>!(keys 292 upperNum).contains k)=true := by decide +kernel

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
    num x ((2+i)+period)=num x (2+i) ∧ tally x ((2+i)+period)=tally x (2+i)+odds := by
  rw [show 2+i+period=(2+period)+i by omega, num_add x (2+period),tally_add x (2+period),
      cy.1,cy.2,num_add x 2,tally_add x 2]
  exact ⟨rfl, by omega⟩

private theorem reduce {x : ℕ} (cy : Cyclic x) (i : ℕ) : ∃ j<292, num x i=num x j := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i<292
    · exact ⟨i,hi,rfl⟩
    · obtain ⟨j,hj,eqn⟩:=ih (2+(i-292)) (by omega)
      have step:=(lap cy (i-292)).1
      rw [show 2+(i-292)+period=i by dsimp only [period];omega] at step
      exact ⟨j,hj,step.trans eqn⟩

private theorem mem_keys {x i n : ℕ} (hi : i<n) : num x i%2^22∈keys n x := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i =>
      apply List.mem_cons_of_mem
      rw [show i+1=1+i by omega,num_add]
      exact ih (x:=mag x) (by omega)

private theorem signed_disjoint (i j : ℕ) : ¬num intercept i ≡ num upperNum j [MOD 2^22] := by
  obtain ⟨u,hu,eu⟩:=reduce certificate.1 i
  obtain ⟨v,hv,ev⟩:=reduce certificate.2.1 j
  intro same
  change num intercept i%2^22=num upperNum j%2^22 at same
  rw [eu,ev] at same
  have miss:= List.all_eq_true.mp colors _ (mem_keys (x:=intercept) hu)
  have hit: (keys 292 upperNum).contains (num intercept u%2^22)=true :=
    List.contains_iff_mem.mpr (same.symm ▸ mem_keys (x:=upperNum) hv)
  exact (show num intercept u%2^22∉keys 292 upperNum from by simpa using miss) (List.contains_iff_mem.mp hit)

/-- Numerator magnitudes of the two negative ordinary reference orbits. -/
def signedNumerator (high : Bool) (i : ℕ) := num (if high then upperNum else intercept) i

def signedOdds (high : Bool) (i : ℕ) := tally (if high then upperNum else intercept) i

theorem signed_separate (i j : ℕ) :
    ¬signedNumerator false i ≡ signedNumerator true j [MOD 2^22] := signed_disjoint i j

theorem signed_laps (i : ℕ) :
    signedNumerator false (2+i+period)=signedNumerator false (2+i) ∧
    signedOdds false (2+i+period)=signedOdds false (2+i)+odds ∧
    signedNumerator true (i+period)=signedNumerator true i ∧
    signedOdds true (i+period)=signedOdds true i+odds := by
  obtain ⟨left,tallyLeft⟩:=lap certificate.1 i
  refine ⟨left,tallyLeft,?_⟩
  change num upperNum (i+period)=num upperNum i ∧ tally upperNum (i+period)=tally upperNum i+odds
  rw [Nat.add_comm i period,num_add upperNum period,tally_add upperNum period,
    certificate.2.2.2.1,certificate.2.2.2.2.1,Nat.add_comm odds]
  exact ⟨rfl,rfl⟩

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

private theorem safe_all {x : ℕ} (cy : Cyclic x) (hc : safeCode 292 x=true) (i : ℕ) : den≤3*num x i := by
  obtain ⟨j,hj,eqn⟩:=reduce cy i
  rw [eqn]
  exact safe_for hc hj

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
    by_cases hi : i<292
    · have bound := @floor_for rawNum 1 1 292 i certificate.2.2.2.2.2.2.2.2 hi
      simpa only [Nat.mul_one] using bound
    · let j:=2+(i-292)
      have ij : j+period=i := by dsimp only [j,period];omega
      have early:=ih j (by dsimp only [j];omega)
      have steps : tally rawNum i=tally rawNum j+odds :=
        (congrArg (tally rawNum) ij.symm).trans (lap certificate.2.2.1 (i-292)).2
      calc
        2^i = 2^j*2^period := (congrArg (fun n : ℕ => 2^n) ij.symm).trans (pow_add ..)
        _ ≤ 3^(tally rawNum j)*3^odds :=
          Nat.mul_le_mul early (by decide +kernel : 2^period≤3^odds)
        _ = 3^(tally rawNum j+odds) := (pow_add ..).symm
        _ = _ := congrArg (fun n : ℕ => 3^n) steps.symm

private abbrev Safe (x : ℕ) := ∀ i, den≤3*num x i
private theorem lo_safe : Safe intercept :=safe_all certificate.1 certificate.2.2.2.2.2.1
private theorem hi_safe : Safe upperNum :=safe_all certificate.2.1 certificate.2.2.2.2.2.2.1
private theorem raw_safe : Safe rawNum :=safe_all certificate.2.2.1 certificate.2.2.2.2.2.2.2.1

private theorem word {x X n w i : ℕ} (safe : Safe x) (initial : den*X+x=2^n*w) (hi : i≤n) :
    den*T^[i] X+num x i=2^(n-i)*(3^(tally x i)*w) :=
  OriginalSignedWallShadowArithmetic.word (num x) (tally x) (by decide +kernel) safe rfl
    (fun _=>rfl) (fun _=>rfl) initial hi

private theorem cleared {x X i : ℕ} (safe : Safe x) (near : 2^i∣den*X+x) :
    2^i*(den*T^[i] X+num x i)=3^(tally x i)*(den*X+x) := by
  obtain ⟨w,hw⟩:=near
  rw [word safe hw le_rfl,hw,Nat.sub_self,pow_zero,one_mul]
  ring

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

private theorem high_mass {P : ℕ} (hp : 0<P) : den*(upper P)+upperNum=9*mass P := by
  have nt : upper P+1=9*P := by unfold upper;omega
  calc
    _ = den*(upper P+1)+9*intercept := by ring
    _ = _ := by rw [nt];unfold mass;ring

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
  exact Nat.le_of_mul_le_mul_left money (Nat.mul_pos (by positivity) (by decide +kernel))

theorem source_head {P n : ℕ} (near : 2^n∣mass P) : ∀ i≤n+2,rowSource P≤T^[i] (rowSource P) := by
  by_cases hp : 0<P
  · exact floor_pos hp near
  · have z : P=0 := by omega
    subst P
    intro i _
    exact Nat.zero_le _

theorem Edge.centered {P C : ℕ} (edge : Edge P C) : 3^odds*mass C=2^period*mass P := by
  have delta : 2^period+den=3^odds := by decide +kernel
  calc
    _ = den*(3^odds*C+intercept)+2^period*intercept := by unfold mass;rw [←delta];ring
    _ = _ := by rw [show 3^odds*C+intercept=2^period*P from edge];unfold mass;ring

private theorem more {X Y p : ℕ} (bal : 3^odds*Y=2^period*X) (near : 2^p∣X) :
    2^(p+period)∣Y := by
  apply ((by decide : Nat.Coprime 2 3).pow (p+period) odds).dvd_of_dvd_mul_left
  obtain ⟨v,hv⟩:=near
  exact ⟨v,by rw [bal,hv,pow_add];ring⟩

theorem Edge.deeper {P C n : ℕ} (edge : Edge P C) (near : 2^n∣mass P) :
    2^(n+period)∣mass C := more edge.centered near

theorem Edge.phase {P C : ℕ} (edge : Edge P C) (near : Phase P) : Phase C :=
  ((pow_dvd_pow 2 (by decide : 4≤4+period)).trans (edge.deeper (n:=4) near))

theorem phase_pos {P : ℕ} (hp : Phase P) : 0<P := by
  by_contra! h
  have z : P=0 := by omega
  subst P
  exact (by decide +kernel : ¬16∣mass 0) hp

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
  exact Nat.eq_of_mul_eq_mul_left (by decide +kernel : 0<den) (Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^(t+period)) target))

theorem Edge.lower {P C : ℕ} (edge : Edge P C) (phase : Phase P) : T^[292] C=T^[2] P :=
  hit lo_safe certificate.1 edge.centered ((by decide : 2^2∣16).trans phase)

theorem Edge.upper {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    T^[period] (OriginalSinglePairReduction.upper C)=OriginalSinglePairReduction.upper P := by
  have bal : 3^odds*(den*(OriginalSinglePairReduction.upper C)+upperNum)=
      2^period*(den*(OriginalSinglePairReduction.upper P)+upperNum) := by
    rw [high_mass (phase_pos (edge.phase phase)),high_mass (phase_pos phase)]
    calc _ = 9*(3^odds*mass C) := by ring
         _ = _ := by rw [edge.centered];ring
  exact hit hi_safe ⟨certificate.2.2.2.1,certificate.2.2.2.2.1⟩ bal (one_dvd _)

theorem Edge.source_return {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    T^[292] (rowSource C)=T^[2] (rowSource P) := by
  rw [show 292=period+2 by decide,iterate_add_apply,source_upper,edge.upper phase,source_upper]

theorem Edge.source_head {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    ∀ i≤292,rowSource C≤T^[i] (rowSource C) := by
  apply OriginalDisjointCycleChart.source_head (n:=290)
  exact (pow_dvd_pow 2 (by decide : 290≤4+period)).trans (edge.deeper (n:=4) phase)

private theorem zero_bits {x X h i : ℕ} (safe : Safe x) (near : 2^(h+22)∣den*X+x) (small : i≤h) :
    den*T^[i] X+num x i ≡ 0 [MOD 2^22] := by
  obtain ⟨w,hw⟩:=near
  apply Nat.modEq_zero_iff_dvd.mpr
  rw [word safe hw (show i≤h+22 by omega)]
  exact (pow_dvd_pow 2 (by omega : 22≤h+22-i)).trans (dvd_mul_right ..)

theorem no_meeting {P h : ℕ} (hp : 0<P) (near : 2^(h+22)∣mass P) :
    ∀ i≤h,∀ j≤h,T^[i] P≠T^[j] (upper P) := by
  intro i hi j hj eqn
  have lower:=zero_bits lo_safe near hi
  have upperNear : 2^(h+22)∣den*(upper P)+upperNum := by rw [high_mass hp];exact near.mul_left 9
  have higher:=zero_bits hi_safe upperNear hj
  rw [←eqn] at higher
  exact signed_disjoint i j (Nat.ModEq.add_left_cancel' _ (lower.trans higher.symm))

#print axioms Edge.lower
#print axioms Edge.upper
#print axioms Edge.source_head
#print axioms no_meeting
end CollatzConjecture.OriginalDisjointCycleChart
