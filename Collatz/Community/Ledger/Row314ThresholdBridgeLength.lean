import Collatz.Community.Ledger.TriplingProfile214Core
import Collatz.Community.Ledger.Row314CostedPointed

/-! Bounds on prepaid bridge length. The abstract argument and source through
chart_hops_parameter_le are by @kelvinleung (Principia n-6e81648c74).
The last two results specialize to the project map and fee multiplier.
All positive agreement gates are allowed here, independent of tariff. -/

namespace CollatzConjecture.Row314ThresholdBridgeLength

inductive Move
  | evenForward | oddForward | evenBackward | oddBackward | tripling | reverseTripling

def Move.num : Move → ℕ
  | .evenForward => 1
  | .oddForward => 3
  | .evenBackward => 2
  | .oddBackward => 2
  | .tripling => 9
  | .reverseTripling => 1

def Move.den : Move → ℕ
  | .evenForward => 2
  | .oddForward => 2
  | .evenBackward => 1
  | .oddBackward => 3
  | .tripling => 1
  | .reverseTripling => 9

def Move.offset : Move → ℤ
  | .evenForward => 0
  | .oddForward => 1
  | .evenBackward => 0
  | .oddBackward => -1
  | .tripling => -1
  | .reverseTripling => 1

def Move.Holds (m : Move) (x y : ℕ) : Prop :=
  (m.den : ℤ)*y=(m.num : ℤ)*x+m.offset

def Walk : List Move → ℕ → ℕ → Prop
  | [], x, y => x=y
  | m::ms, x, z => ∃ y, m.Holds x y ∧ Walk ms y z

private theorem move_bounds (m : Move) :
    0 < m.num ∧ 0 < m.den ∧ m.num≤9 ∧ m.den≤9 ∧ m.offset.natAbs≤1 ∧ m.num∣36 := by
  cases m <;> decide

theorem walk_formula {K x y : ℕ} {word : List Move} (coprime : K.Coprime 6)
    (walk : Walk word x y) :
    ∃ p d : ℕ, ∃ o : ℤ, 0<p ∧ 0<d ∧ K.Coprime p ∧
      p≤10^word.length ∧ d≤10^word.length ∧ o.natAbs≤10^word.length ∧
      (d:ℤ)*y=(p:ℤ)*x+o := by
  induction word generalizing x with
  | nil =>
    change x=y at walk
    exact ⟨1,1,0,by decide,by decide,Nat.coprime_one_right K,by simp,by simp,by simp,
      by simp [walk]⟩
  | cons m rest ih =>
    obtain ⟨z,first,tail⟩ := walk
    obtain ⟨p,d,o,pp,dp,pc,pb,db,ob,formula⟩ := ih tail
    obtain ⟨np,denp,nb,denb,offb,ndvd⟩ := move_bounds m
    have cop : K.Coprime m.num :=
      Nat.Coprime.of_dvd_right ndvd (by simpa using coprime.pow_right 2)
    refine ⟨p*m.num,d*m.den,(p:ℤ)*m.offset+o*m.den,
      Nat.mul_pos pp np,Nat.mul_pos dp denp,pc.mul_right cop,?_,?_,?_,?_⟩
    · simpa [pow_succ] using Nat.mul_le_mul pb (nb.trans (by decide : 9≤10))
    · simpa [pow_succ] using Nat.mul_le_mul db (denb.trans (by decide : 9≤10))
    · calc
        ((p:ℤ)*m.offset+o*m.den).natAbs ≤
          ((p:ℤ)*m.offset).natAbs+(o*m.den).natAbs := Int.natAbs_add_le _ _
        _ = p*m.offset.natAbs+o.natAbs*m.den := by simp [Int.natAbs_mul]
        _ ≤ 10^rest.length*1+10^rest.length*9 :=
          Nat.add_le_add (Nat.mul_le_mul pb offb) (Nat.mul_le_mul ob denb)
        _ = 10^(m::rest).length := by simp [pow_succ]; ring
    · have step : (m.den:ℤ)*z=(m.num:ℤ)*x+m.offset := first
      push_cast
      calc
        (d:ℤ)*m.den*y=(m.den:ℤ)*(d*y) := by ring
        _=(m.den:ℤ)*(p*z+o) := by rw [formula]
        _=(p:ℤ)*(m.den*z)+o*m.den := by ring
        _=(p:ℤ)*(m.num*x+m.offset)+o*m.den := by rw [step]
        _=(p:ℤ)*m.num*x+((p:ℤ)*m.offset+o*m.den) := by ring

/-- A bounded word cannot connect points from two affine rays with a new
    slope factor K coprime to six once the parameter exceeds this bound. -/
theorem parameter_le_of_walk {K a s c t u : ℕ} {word : List Move}
    (large : 1<K) (coprime : K.Coprime 6) (scale : K∣t)
    (sourceCoprime : K.Coprime s)
    (walk : Walk word (a+s*u) (c+t*u)) :
    u ≤ 10^word.length*(a+c+1) := by
  obtain ⟨p,d,o,_pp,_dp,pc,pb,db,ob,formula⟩ := walk_formula coprime walk
  have different : (d:ℤ)*t-(p:ℤ)*s≠0 := by
    intro equal
    have smooth : K.Coprime (p*s) := pc.mul_right sourceCoprime
    have natEq : d*t=p*s := by exact_mod_cast (sub_eq_zero.mp equal)
    obtain ⟨f,tf⟩ := scale
    have divides : K∣p*s := by
      rw [←natEq,tf,Nat.mul_left_comm]
      exact dvd_mul_right _ _
    have one := Nat.eq_one_of_dvd_coprimes smooth (dvd_refl K) divides
    omega
  have linear : ((d:ℤ)*t-(p:ℤ)*s)*u=(p:ℤ)*a+o-(d:ℤ)*c := by
    push_cast at formula
    linarith only [formula]
  have norm : u ≤ (((d:ℤ)*t-(p:ℤ)*s)*u).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr different)
  calc
    u ≤ (((d:ℤ)*t-(p:ℤ)*s)*u).natAbs := norm
    _ = ((p:ℤ)*a+o-(d:ℤ)*c).natAbs := by rw [linear]
    _ ≤ ((p:ℤ)*a).natAbs+o.natAbs+((d:ℤ)*c).natAbs := by
      rw [sub_eq_add_neg]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
        (Int.natAbs_add_le _ _) (by simp))
    _ = p*a+o.natAbs+d*c := by simp [Int.natAbs_mul]
    _ ≤ 10^word.length*a+10^word.length+10^word.length*c :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ pb) ob) (Nat.mul_le_mul_right _ db)
    _ = 10^word.length*(a+c+1) := by ring

#print axioms walk_formula
#print axioms parameter_le_of_walk


def arm (upper : Bool) (n : ℕ) : ℕ := if upper then 9*n-1 else n

private def armSlope (upper : Bool) : ℕ := if upper then 9 else 1

private theorem arm_add (upper : Bool) {a : ℕ} (positive : 0<a) (s u : ℕ) :
    arm upper (a+s*u)=arm upper a+armSlope upper*s*u := by
  cases upper
  · simp [arm,armSlope]
  · simp [arm,armSlope,Nat.mul_add,Nat.mul_assoc]
    omega

private theorem arm_bound (upper : Bool) (a : ℕ) : arm upper a≤9*a := by
  cases upper
  · simp [arm]
    omega
  · simp [arm]

abbrev chartBuyer (u : ℕ) : ℕ := 3182690386+5159780352*u
abbrev chartCandidate (K r u : ℕ) : ℕ := (K*2^30)*chartBuyer u+9*r

/-- Even when every comparison gate is allowed, no uniformly bounded
    walk joins a candidate arm to a buyer arm over an unbounded tail. -/
theorem chart_arm_parameter_le {K r u : ℕ} {word : List Move}
    (large : 1<K) (coprime : K.Coprime 6) (candidate : r<2690)
    (lowerUpper candidateUpper : Bool)
    (walk : Walk word (arm lowerUpper (chartBuyer u))
      (arm candidateUpper (chartCandidate K r u))) :
    u≤10^word.length*(9*3182690386+9*((K*2^30)*3182690386+24210)+1) := by
  let c := (K*2^30)*3182690386+9*r
  have cPos : 0<c := by
    unfold c
    positivity
  have cw : chartCandidate K r u=c+((K*2^30)*5159780352)*u := by
    unfold chartCandidate chartBuyer c
    ring
  unfold chartBuyer at walk
  rw [cw,arm_add lowerUpper (by decide),arm_add candidateUpper cPos] at walk
  have dc : K ∣ armSlope candidateUpper*((K*2^30)*5159780352) := by
    refine ⟨armSlope candidateUpper*2^30*5159780352,?_⟩
    ring
  have two : K.Coprime 2 := Nat.Coprime.of_dvd_right (by decide : (2:ℕ)∣6) coprime
  have three : K.Coprime 3 := Nat.Coprime.of_dvd_right (by decide : (3:ℕ)∣6) coprime
  have base : K.Coprime 5159780352 := by
    rw [show (5159780352:ℕ)=2^18*3^9 by decide]
    exact (two.pow_right 18).mul_right (three.pow_right 9)
  have sc : K.Coprime (armSlope lowerUpper*5159780352) := by
    cases lowerUpper
    · simpa [armSlope] using base
    · simpa [armSlope,show (9:ℕ)=3^2 by decide] using (three.pow_right 2).mul_right base
  have bound := parameter_le_of_walk large coprime dc sc walk
  apply bound.trans
  apply Nat.mul_le_mul_left
  have first := arm_bound lowerUpper 3182690386
  have second := arm_bound candidateUpper c
  have range : c≤(K*2^30)*3182690386+24210 := by
    unfold c
    omega
  exact Nat.add_le_add_right (Nat.add_le_add first
    (second.trans (Nat.mul_le_mul_left 9 range))) 1

#print axioms chart_arm_parameter_le


def Move.reverse : Move → Move
  | .evenForward => .evenBackward
  | .oddForward => .oddBackward
  | .evenBackward => .evenForward
  | .oddBackward => .oddForward
  | .tripling => .reverseTripling
  | .reverseTripling => .tripling

private theorem reverse_move {m : Move} {x y : ℕ} (h : m.Holds x y) :
    m.reverse.Holds y x := by
  cases m <;> simp [Move.reverse,Move.Holds,Move.num,Move.den,Move.offset] at * <;> omega

inductive Hop (step : ℕ → ℕ) : ℕ → ℕ → Prop
  | stepForward (a : ℕ) : Hop step a (step a)
  | stepBackward (a : ℕ) : Hop step (step a) a
  | agreementForward {a : ℕ} (positive : 0<a) : Hop step a (9*a-1)
  | agreementBackward {a : ℕ} (positive : 0<a) : Hop step (9*a-1) a

inductive Hops (step : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | refl (a : ℕ) : Hops step 0 a a
  | cons {n a b c : ℕ} : Hop step a b → Hops step n b c → Hops step (n+1) a c

private theorem step_move {step : ℕ → ℕ}
    (formula : ∀ n, step n=if n%2=0 then n/2 else (3*n+1)/2) (a : ℕ) :
    ∃ move : Move, move.Holds a (step a) := by
  rw [formula]
  by_cases even : a%2=0
  · refine ⟨.evenForward,?_⟩
    simp [Move.Holds,Move.den,Move.num,Move.offset,even]
    omega
  · refine ⟨.oddForward,?_⟩
    simp [Move.Holds,Move.den,Move.num,Move.offset,even]
    omega

private theorem hop_move {step : ℕ → ℕ}
    (formula : ∀ n, step n=if n%2=0 then n/2 else (3*n+1)/2) {a b : ℕ}
    (h : Hop step a b) : ∃ move : Move, move.Holds a b := by
  cases h with
  | stepForward a => exact step_move formula a
  | stepBackward =>
    obtain ⟨move,original⟩ := step_move formula b
    exact ⟨move.reverse,reverse_move original⟩
  | @agreementForward a positive =>
    refine ⟨.tripling,?_⟩
    simp [Move.Holds,Move.den,Move.num,Move.offset]
    omega
  | @agreementBackward a positive =>
    refine ⟨.reverseTripling,?_⟩
    simp [Move.Holds,Move.den,Move.num,Move.offset]
    omega

theorem word_of_hops {step : ℕ → ℕ} {n a b : ℕ}
    (formula : ∀ x, step x=if x%2=0 then x/2 else (3*x+1)/2)
    (walk : Hops step n a b) :
    ∃ word : List Move, word.length=n ∧ Walk word a b := by
  induction walk with
  | refl => exact ⟨[],rfl,rfl⟩
  | cons step hops ih =>
    obtain ⟨move,hm⟩ := hop_move formula step
    obtain ⟨word,len,tail⟩ := ih
    exact ⟨move::word,by simp [len],⟨_,hm,tail⟩⟩

theorem chart_hops_parameter_le {step : ℕ → ℕ} {K r u n : ℕ}
    (formula : ∀ x, step x=if x%2=0 then x/2 else (3*x+1)/2)
    (large : 1<K) (coprime : K.Coprime 6) (candidate : r<2690)
    (buyerUpper candidateUpper : Bool)
    (walk : Hops step n (arm buyerUpper (chartBuyer u))
      (arm candidateUpper (chartCandidate K r u))) :
    u≤10^n*(9*3182690386+9*((K*2^30)*3182690386+24210)+1) := by
  obtain ⟨word,len,encoded⟩ := word_of_hops formula walk
  simpa only [len] using
    chart_arm_parameter_le large coprime candidate buyerUpper candidateUpper encoded

#print axioms word_of_hops
#print axioms chart_hops_parameter_le

open Row314CostedPointed (K)

def cutoff (N : ℕ) := 10^N*(9*3182690386+9*((K*2^30)*3182690386+24210)+1)

/-- The metric bound with the actual shortcut map and multiplier. -/
theorem shortcut_bound {r u n : ℕ} (candidate : r < 2690)
    (a b : Bool) (walk : Hops shortcutStep n (arm a (chartBuyer u))
      (arm b (chartCandidate K r u))) : u ≤ cutoff n := by
  exact chart_hops_parameter_le (step := shortcutStep) (K := K)
    (fun x => (TriplingProfile214.stepN_eq x).symm)
    (by decide +kernel) (by decide +kernel) candidate a b walk

/-- One cutoff works for both orientations, all offsets, and every
    path up to the given length, including the empty path. -/
theorem no_short_attachment {N u r n : ℕ} (past : cutoff N < u)
    (candidate : r < 2690) (within : n ≤ N) (a b : Bool) :
    ¬ Hops shortcutStep n (arm a (chartBuyer u)) (arm b (chartCandidate K r u)) := by
  intro walk
  have mono : cutoff n ≤ cutoff N :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) within)
  exact past.not_ge ((shortcut_bound candidate a b walk).trans mono)

#print axioms shortcut_bound
#print axioms no_short_attachment
end CollatzConjecture.Row314ThresholdBridgeLength
