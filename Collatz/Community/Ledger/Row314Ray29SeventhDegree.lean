import Collatz.Community.Ledger.Row314Ray29EightConsecutive
import Collatz.Community.Ledger.CollatzEqualGapCarry
import Collatz.Community.Ledger.Row314Ray29MultiplierScreen

namespace CollatzConjecture.Row314Ray29SeventhDegree

open CoefficientForms (Hits hits_step shortcut)
open CollatzSequentialRay (ray29 state event)
open CollatzCompletionExponent (Model ones)
open CollatzSameClockFirstHit (run First)
open Row314RayFirstFailureCriteria (Goals)

set_option exponentiation.threshold 10000

private theorem run_comm (k x : ℕ) : run k (shortcut x) = shortcut (run k x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg shortcut ih

private theorem first_time {x : ℕ} (hits : Hits x) : ∃ h, First x h := by
  have ex : ∃ h, run h x = 1 := by
    induction hits with
    | one => exact ⟨0,rfl⟩
    | @before x _ ih =>
      obtain ⟨h,e⟩ := ih
      exact ⟨h+1,(run_comm h x).symm.trans e⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ lt => Nat.find_min ex lt⟩

private theorem run_hits (k x : ℕ) (h : Hits x) : Hits (run k x) := by
  induction k with
  | zero => exact h
  | succ k ih => exact (hits_step _).mp ih

private theorem retained (k x : ℕ) : x ≤ 2^k * run k x := by
  induction k with
  | zero => change x ≤ 1*x; omega
  | succ k ih =>
    have half (z : ℕ) : z ≤ 2*shortcut z := by unfold shortcut; split <;> omega
    calc
      x ≤ 2^k * run k x := ih
      _ ≤ 2^k * (2*shortcut (run k x)) := Nat.mul_le_mul_left _ (half _)
      _ = 2^(k+1)*run (k+1) x := by rw [pow_succ, Nat.mul_assoc]; rfl

private theorem entry {E : ℕ} (model : Model ray29 E) (t : ℕ) (ok : t ≤ ones E) :
    ∃ s, t ≤ s ∧ state ray29 s = (t,ray29 t) := by
  induction t with
  | zero => exact ⟨0,le_refl _,rfl⟩
  | succ i ih =>
    have early := (CollatzCompletionExponent.first ray29
      (fun j => by unfold ray29; omega) model).1 i (by omega)
    obtain ⟨s,le,start⟩ := ih (by omega)
    obtain ⟨h,first⟩ := first_time early
    cases h with
    | zero =>
      have e : ray29 i=1 := first.1
      unfold ray29 at e
      omega
    | succ d =>
      have reset := (CollatzSameClockFirstHit.record start first).2.2
      exact ⟨s+d+1,by omega,reset⟩

private theorem opening {E : ℕ} (model : Model ray29 E) :
    E/2^258 ≡ 1+2^200 [MOD 2^401] := by
  have sched := CollatzRay29ClockWitness.ray29_first_forty_three
  have first : event ray29 257 := sched.2.1
  have no2 : ∀ j < 199, ¬event ray29 (258+j) := sched.2.2.1
  have second : event ray29 457 := sched.2.2.2.1
  have no3 : ∀ j < 247, ¬event ray29 (458+j) := sched.2.2.2.2.1
  change (E/2^258)%2^401=(1+2^200)%2^401
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases lt : i<401
  · simp only [decide_eq_true lt, Bool.true_and]
    have w : (1+2^200 : ℕ) = 2^0 ||| 2^200 := by decide +kernel
    rw [w, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases zero : i=0
    · subst i
      exact (model.2 257).mpr first
    by_cases mid : i=200
    · subst i
      exact (model.2 457).mpr second
    have no : ¬event ray29 (257+i) := by
      by_cases small : i<200
      · have r := no2 (i-1) (by omega)
        rwa [show 258+(i-1)=257+i by omega] at r
      · have r := no3 (i-201) (by omega)
        rwa [show 458+(i-201)=257+i by omega] at r
    have bit := Bool.eq_false_iff.mpr (fun yes => no ((model.2 _).mp yes))
    simpa [Ne.symm zero, Ne.symm mid, zero, mid, show 257+i+1=258+i by omega,
      Nat.add_comm i 258] using bit
  · simp [lt]

private theorem next_bit (A k : ℕ) :
    A % 2^(k+1) = A % 2^k + (if A.testBit k then 2^k else 0) := by
  rw [pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  by_cases one : A/2^k % 2 = 1
  · simp [one]
  · have zero : A/2^k % 2 = 0 := by omega
    simp [zero]

private theorem quiet (A k d : ℕ) (empty : ∀ j<d, A.testBit (k+j)=false) :
    A%2^(k+d) = A%2^k := by
  induction d with
  | zero => rfl
  | succ j ih =>
    rw [show k+(j+1)=k+j+1 by omega, next_bit, empty j (by omega)]
    exact ih (fun l lt => empty l (by omega))

private theorem repeated {E s a t d : ℕ} (model : Model ray29 E)
    (atClock : s=a+258) (start : state ray29 s=(t,ray29 t))
    (firsts : ∀ i<8, First (ray29 (t+i)) (d+1)) (i : ℕ) (hi : i≤8) :
    let h := d+1
    let A := E/2^258
    state ray29 (s+i*h)=(t+i,ray29 (t+i)) ∧
    (i≠0 → A.testBit (a+i*h)=true) ∧
    (2^h-1)*(A%2^(a+i*h+1)) + 2^(a+h) =
      (2^h-1)*(A%2^(a+1)) + 2^(a+i*h+h) := by
  dsimp only
  induction i with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero, ne_eq, not_true_eq_false,
      false_implies, true_and, and_true, and_self] using start
  | succ i ih =>
    let h := d+1
    let aᵢ := a+i*h
    let A := E/2^258
    obtain ⟨st, _, balance⟩ := ih (by omega)
    obtain ⟨silent,hit,reset⟩ := CollatzSameClockFirstHit.record st (firsts i (by omega))
    have no (j : ℕ) (lt : j<d) : A.testBit ((aᵢ+1)+j)=false := by
      change (E/2^258).testBit _ = false
      rw [Nat.testBit_div_two_pow]
      have ix : (aᵢ+1+j)+258=(s+i*h+j)+1 := by dsimp [aᵢ]; omega
      rw [ix]
      exact Bool.eq_false_iff.mpr (fun bit => silent j lt ((model.2 _).mp bit))
    have yes : A.testBit (aᵢ+h)=true := by
      change (E/2^258).testBit _ = true
      rw [Nat.testBit_div_two_pow]
      have ix : (aᵢ+h)+258=(s+i*h+d)+1 := by dsimp [aᵢ,h]; omega
      rw [ix]
      exact (model.2 _).mpr hit
    have move : A%2^(aᵢ+h+1)=A%2^(aᵢ+1)+2^(aᵢ+h) := by
      rw [next_bit,yes]
      have q := quiet A (aᵢ+1) d no
      rw [show aᵢ+1+d=aᵢ+h by dsimp [h]; omega] at q
      rw [q]; rfl
    have next_bal :
        (2^h-1)*(A%2^(aᵢ+h+1)) + 2^(a+h) =
        (2^h-1)*(A%2^(a+1)) + 2^(aᵢ+h+h) := by
      rw [move,Nat.mul_add,Nat.add_right_comm, balance, pow_add (2:ℕ) (aᵢ+h) h]
      have pos := Nat.two_pow_pos h
      have eq : 1+(2^h-1)=2^h := by omega
      calc
        _ = (2^h-1)*(A%2^(a+1)) + (1+(2^h-1))*2^(aᵢ+h) := by
          change (2^h-1)*(A%2^(a+1))+2^(aᵢ+h)+(2^h-1)*2^(aᵢ+h)=_
          ring
        _ = _ := by rw [eq,Nat.mul_comm (2^h)]
    refine ⟨?_,?_,?_⟩
    · simpa only [Nat.succ_mul, Nat.add_assoc] using reset
    · intro _
      simpa only [aᵢ,h,A,Nat.succ_mul,Nat.add_assoc] using yes
    · simpa only [aᵢ,h,A,Nat.succ_mul,Nat.add_assoc] using next_bal

private theorem bit_floor (x k : ℕ) (mark : x.testBit k=true) : 2^k≤x := by
  apply Nat.le_of_not_gt
  intro small
  have no : x.testBit k=false := @Nat.testBit_lt_two_pow x k small
  exact Bool.noConfusion (mark.symm.trans no)

set_option maxHeartbeats 300000 in
private theorem block_bound {E n k a s t d : ℕ} (model : Model ray29 E) (hn : 0<n)
    (power : n*(E/2^258)+1=2^k) (atClock : s=a+258) (long : 401≤a)
    (start : state ray29 s = (t,ray29 t))
    (firsts : ∀ i<8, First (ray29 (t+i)) (d+1)) : 2^(7*(d+1))≤n := by
  let A := E/2^258
  let h := d+1
  let c := 2^h-1
  let u := a+8*h
  let P₀ := A%2^(a+1)
  let P₈ := A%2^(u+1)
  obtain ⟨_,mark,bal⟩ := repeated model atClock start firsts 8 (by decide)
  have yes : A.testBit u=true := mark (by decide)
  have above : 2^u≤A := bit_floor A u yes
  have size : 2^u≤2^k := calc
    2^u ≤ A := above
    _ ≤ n*A := by simpa using Nat.mul_le_mul_right A (show 1≤n by omega)
    _ ≤ 2^k := by change n*A+1=2^k at power; omega
  have le : u≤k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  have zero (j : ℕ) (hj : j≤k) : (1+n*A) ≡ 0 [MOD 2^j] := by
    rw [Nat.add_comm 1, show n*A+1=2^k from power]
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hj)
  have tail : P₈ ≡ A [MOD 2^u] := Nat.mod_mod_of_dvd A (pow_dvd_pow 2 (by omega : u≤u+1))
  have z : (1+n*P₈) ≡ 0 [MOD 2^u] := ((tail.mul_left n).add_left 1).trans (zero u le)
  have sh : 2^(u+h) ≡ 0 [MOD 2^u] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))
  change c*P₈+2^(a+h)=c*P₀+2^(u+h) at bal
  have algebra : c*(1+n*P₀)+n*2^(u+h)=c*(1+n*P₈)+n*2^(a+h) := calc
    _ = c+n*(c*P₀+2^(u+h)) := by ring
    _ = c+n*(c*P₈+2^(a+h)) := congrArg (fun z => c+n*z) bal.symm
    _ = _ := by ring
  have left : c*(1+n*P₀)+n*2^(u+h) ≡ c*(1+n*P₀) [MOD 2^u] := by
    simpa only [Nat.mul_zero,Nat.add_zero] using (sh.mul_left n).add_left (c*(1+n*P₀))
  have right : c*(1+n*P₈)+n*2^(a+h) ≡ n*2^(a+h) [MOD 2^u] := by
    simpa only [Nat.mul_zero,Nat.zero_add] using (z.mul_left c).add_right (n*2^(a+h))
  rw [← algebra] at right
  exact CollatzEqualGapCarry.bound_of_prefix n h 8 a P₀ A hn (by dsimp [h];omega) (by decide)
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (left.symm.trans right) (opening model)
    (zero 401 (by dsimp [u] at le;omega))

/-- At a genuine finite original exponent, a passing binary-power multiplier
strictly exceeds a seventh-degree budget in the first failing buyer index. -/
theorem lower {E n k : ℕ} (model : Model ray29 E) (hn : 0<n)
    (power : n*(E/2^258)+1=2^k) : 2^1400*(ones E)^7 < n := by
  let m := ones E
  by_cases small : m<2^230
  · have sm := Nat.pow_le_pow_left (Nat.le_of_lt small) 7
    have price : 2^1400*m^7 ≤ 2^1400*((2:ℕ)^230)^7 := Nat.mul_le_mul_left _ sm
    exact (price.trans_lt (by decide +kernel : (2:ℕ)^1400*(2^230)^7<2^9906)).trans_le
      (Row314Ray29MultiplierScreen.lower model hn power)
  let v := m/2^230
  let t := 275243+2^229*v
  let z := 668+3^139*v
  have vpos : 1 ≤ v := by dsimp [v]; omega
  have vlarge : m < 2^231*v := by dsimp [v]; omega
  have before : t+7 < m := by dsimp [t,v]; omega
  have hits : Hits (ray29 t) := (CollatzCompletionExponent.first ray29
    (fun j => by unfold ray29; omega) model).1 _ (by change t < m; omega)
  have meet (i : ℕ) (hi : i<8) : run 253 (ray29 (t+i))=z :=
    Row314Ray29EightConsecutive.meet _ _ hi
  have zero := meet 0 (by decide)
  rw [Nat.add_zero] at zero
  obtain ⟨d,first⟩ := first_time (zero ▸ run_hits 253 _ hits : Hits z)
  have lasts (i : ℕ) (hi : i<8) : First (ray29 (t+i)) (253+d) := by
    apply CollatzSameClockFirstHit.prepend (k:=253)
    · rw [meet i hi]; dsimp [z]; omega
    · rwa [meet i hi]
  obtain ⟨s,ts,st⟩ := entry model t (by change t ≤ m; omega)
  let a := s-258
  have late : 401≤a := by dsimp [a,t] at *; omega
  have atClock : s=a+258 := by dsimp [a,t] at *; omega
  have budget : 2^(7*(253+d)) ≤ n := by
    have bs := block_bound (d:=252+d) model hn power atClock late st (fun i hi => by
      simpa only [show 252+d+1=253+d by omega] using lasts i hi)
    simpa only [show 252+d+1=253+d by omega] using bs
  have endpoint : z ≤ 2^d := by
    have cap := retained d z
    rw [first.1, Nat.mul_one] at cap
    exact cap
  have mul : 2^200*m < 2^(253+d) := calc
    _ < 2^200*(2^231*v) := Nat.mul_lt_mul_of_pos_left vlarge (Nat.two_pow_pos _)
    _ ≤ 2^253*z := by dsimp [z]; omega
    _ ≤ 2^253*2^d := Nat.mul_le_mul_left _ endpoint
    _ = _ := (pow_add _ _ _).symm
  have seven := Nat.pow_lt_pow_left mul (by decide : (7:ℕ)≠0)
  rw [Nat.mul_pow, ← pow_mul, ← pow_mul] at seven
  change 2^1400*m^7 < n
  exact seven.trans_le (by simpa only [Nat.mul_comm 7] using budget)

/-- Supplying one passing multiplier within this polynomial budget at each
hypothetical finite original history proves both original goals. -/
theorem goals_of_budget (supply : ∀ E, Model ray29 E →
    ∃ n j : ℕ, 0<n ∧ n≤2^1400*(ones E)^7 ∧ n*(E/2^258)+1=4^j) : Goals := by
  apply Row314CompletionExponentCriterion.goals_iff_no_exponent.mpr
  rintro ⟨E,model⟩
  obtain ⟨n,j,hn,small,power⟩ := supply E model
  have binary : n*(E/2^258)+1=2^(2*j) := by
    simpa only [pow_mul, show (2:ℕ)^2=4 by decide] using power
  exact (Nat.not_lt_of_ge small) (lower model hn binary)

#print axioms lower
#print axioms goals_of_budget
end CollatzConjecture.Row314Ray29SeventhDegree
