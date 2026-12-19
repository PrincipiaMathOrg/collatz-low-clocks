import Collatz.Community.Ledger.Ray40ForwardEndpointClock
import Collatz.Community.Ledger.Ray40Depth8430SlopeBand
import Collatz.Community.Ledger.Ray40Depth8430FeeBoundary

namespace CollatzConjecture.Ray40Clock19Enumeration

open Function

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

private structure Affine where
  initial : ℕ
  stride : ℕ

private def evaluate (f : Affine) (z : ℕ) : ℕ := f.initial+f.stride*z

private def advance (f : Affine) (p : ℕ) : Affine :=
  let x := evaluate f p
  ⟨shortcutStep x,(if Even x then 1 else 3)*f.stride⟩

private theorem advance_value (f : Affine) (p z : ℕ) :
    shortcutStep (evaluate f (p+2*z)) = evaluate (advance f p) z := by
  let x := evaluate f p
  have addr : evaluate f (p+2*z)=x+2*(f.stride*z) := by dsimp [x,evaluate]; ring
  have same : (x+2*(f.stride*z))%2=x%2 := by omega
  rw [addr]
  change shortcutStep (x+2*(f.stride*z)) =
    shortcutStep x+((if Even x then 1 else 3)*f.stride)*z
  rw [Nat.mul_assoc]
  simp only [shortcutStep,Nat.even_iff,same]
  split_ifs
  · simpa only [one_mul] using Nat.add_mul_div_left x (f.stride*z) (by decide : 0<(2:ℕ))
  · have move : 3*(x+2*(f.stride*z))+1=(3*x+1)+2*(3*(f.stride*z)) := by ring
    rw [move,Nat.add_mul_div_left _ _ (by decide : 0<(2:ℕ))]

private def follow (remaining : ℕ) (f : Affine) (z : ℕ) : Affine :=
  match remaining with
  | 0 => f
  | n+1 => follow n (advance f (z%2)) (z/2)

private theorem half_lt {n z : ℕ} (small : z<2^(n+1)) : z/2<2^n := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0<(2 : ℕ))).mpr
  rwa [← pow_succ]

private theorem slope_succ (n x : ℕ) :
    shortcutSlope (n+1) x =
      (if Even x then 1 else 3)*shortcutSlope n (shortcutStep x) := rfl

private theorem follow_correct (remaining : ℕ) (f : Affine) (z : ℕ)
    (small : z<2^remaining) :
    (follow remaining f z).initial = (shortcutStep^[remaining]) (evaluate f z) ∧
      (follow remaining f z).stride = f.stride*shortcutSlope remaining (evaluate f z) := by
  induction remaining generalizing f z with
  | zero =>
    have zzero : z=0 := by simpa only [pow_zero,Nat.lt_one_iff] using small
    subst z
    exact ⟨by simp [follow,evaluate],by change f.stride = f.stride*1; simp⟩
  | succ n ih =>
    let g := advance f (z%2)
    have gVal : evaluate g (z/2) = shortcutStep (evaluate f z) := calc
      _ = shortcutStep (evaluate f (z%2+2*(z/2))) := (advance_value f (z%2) (z/2)).symm
      _ = _ := by rw [Nat.mod_add_div]
    have gSize : g.stride = (if Even (evaluate f z) then 1 else 3)*f.stride := by
      have par : evaluate f (z%2)%2=evaluate f z%2 := by
        have eq : evaluate f z = evaluate f (z%2)+2*(f.stride*(z/2)) := calc
          _ = evaluate f (z%2+2*(z/2)) := by rw [Nat.mod_add_div]
          _ = _ := by unfold evaluate; ring
        rw [eq]
        omega
      unfold g advance
      dsimp only
      simp only [Nat.even_iff,par]
    obtain ⟨truthL,truthS⟩ := ih g (z/2) (half_lt small)
    constructor
    · change (follow n g (z/2)).initial=_
      rw [truthL,gVal,iterate_succ_apply]
    · change (follow n g (z/2)).stride=_
      rw [truthS,gVal,gSize,slope_succ]
      ring

private theorem advance_range (f : Affine) (p : ℕ) :
    f.stride≤(advance f p).stride ∧ (advance f p).stride≤3*f.stride := by
  unfold advance
  dsimp only
  split <;> omega

private theorem follow_range (n : ℕ) (f : Affine) (z : ℕ) :
    f.stride≤(follow n f z).stride ∧ (follow n f z).stride≤3^n*f.stride := by
  induction n generalizing f z with
  | zero => simp [follow]
  | succ n ih =>
    let g := advance f (z%2)
    have ⟨first,second⟩ := advance_range f (z%2)
    have ⟨low,high⟩ := ih g (z/2)
    refine ⟨first.trans low, high.trans ?_⟩
    rw [pow_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ second

/-- Search only branches whose final slopes can still reach the chosen targets. -/
private def scan (bad : ℕ → Affine → Affine → Bool) (leftSlope rightSlope : ℕ) :
    ℕ → ℕ → ℕ → Affine → Affine → Bool
  | 0, origin, _, l, r => bad origin l r
  | n+1, origin, stride, l, r =>
    if l.stride≤leftSlope ∧ leftSlope≤3^(n+1)*l.stride ∧
      r.stride≤rightSlope ∧ rightSlope≤3^(n+1)*r.stride then
      scan bad leftSlope rightSlope n origin (2*stride) (advance l 0) (advance r 0) ||
        scan bad leftSlope rightSlope n (origin+stride) (2*stride) (advance l 1) (advance r 1)
    else false

private theorem scan_complete (bad : ℕ → Affine → Affine → Bool) (wantL wantR n : ℕ)
    {base stride : ℕ} {l r : Affine} {z : ℕ} (zSmall : z<2^n)
    (ls : (follow n l z).stride=wantL) (rs : (follow n r z).stride=wantR)
    (hit : bad (base+stride*z) (follow n l z) (follow n r z)=true) :
    scan bad wantL wantR n base stride l r=true := by
  induction n generalizing base stride l r z with
  | zero =>
    have zzero : z=0 := by simpa only [pow_zero,Nat.lt_one_iff] using zSmall
    subst z
    simpa only [scan,follow,mul_zero,add_zero] using hit
  | succ n ih =>
    have keepL := follow_range (n+1) l z
    have keepR := follow_range (n+1) r z
    rw [ls] at keepL
    rw [rs] at keepR
    have admissible : l.stride≤wantL ∧ wantL≤3^(n+1)*l.stride ∧
        r.stride≤wantR ∧ wantR≤3^(n+1)*r.stride :=
      ⟨keepL.1,keepL.2,keepR.1,keepR.2⟩
    have address : base+stride*z =
        (base+stride*(z%2))+(2*stride)*(z/2) := calc
      _ = base+stride*(z%2+2*(z/2)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
    rw [scan,ite_eq_left admissible,Bool.or_eq_true]
    rcases (show z%2=0 ∨ z%2=1 by omega) with even|odd
    · refine Or.inl (ih (half_lt zSmall) ?_ ?_ ?_)
      · simpa only [follow,even] using ls
      · simpa only [follow,even] using rs
      · rw [even,mul_zero,add_zero] at address
        simpa only [follow,even,address] using hit
    · refine Or.inr (ih (half_lt zSmall) ?_ ?_ ?_)
      · simpa only [follow,odd] using ls
      · simpa only [follow,odd] using rs
      · rw [odd,mul_one] at address
        simpa only [follow,odd,address] using hit

private def initialLower : Affine := ⟨1,1⟩
private def initialUpper : Affine := ⟨2,3⟩

private def straightBad (_ : ℕ) (l r : Affine) : Bool :=
  decide (l.stride=3^12 ∧ r.stride=3^14 ∧ r.initial+1=9*l.initial ∧ l.initial%9=1)

private def crossedBad (a : ℕ) (l r : Affine) : Bool :=
  decide (l.stride=3^14 ∧ r.stride=3^12 ∧ l.initial+1=9*r.initial ∧ r.initial%9=1 ∧
    a≠5457 ∧ a≠109021 ∧ a≠307517)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem straight_clear :
    scan straightBad (3^12) (3^14) 18 1 2 (advance initialLower 1) (advance initialUpper 1)=false := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 15000000 in
private theorem crossed_clear :
    scan crossedBad (3^14) (3^12) 18 1 2 (advance initialLower 1) (advance initialUpper 1)=false := by
  decide +kernel

private theorem odd_start_complete {bad : ℕ → Affine → Affine → Bool} {a leftSlope rightSlope : ℕ}
    (small : a<2^19) (odd : a%2=1)
    (ls : (follow 19 initialLower a).stride=leftSlope)
    (rs : (follow 19 initialUpper a).stride=rightSlope)
    (hit : bad a (follow 19 initialLower a) (follow 19 initialUpper a)=true) :
    scan bad leftSlope rightSlope 18 1 2 (advance initialLower 1) (advance initialUpper 1)=true := by
  have q : a=1+2*(a/2) := by
    have eq := Nat.mod_add_div a 2
    rwa [odd,eq_comm] at eq
  apply scan_complete bad leftSlope rightSlope 18 (z := a/2) (half_lt (n := 18) small)
  · simpa only [follow,odd] using ls
  · simpa only [follow,odd] using rs
  · simp only [follow,odd] at hit
    rw [← q]
    exact hit

private theorem root_values {a : ℕ} (small : a<2^19) :
    (follow 19 initialLower a).initial = (shortcutStep^[19]) (a+1) ∧
      (follow 19 initialUpper a).initial = (shortcutStep^[19]) (3*a+2) ∧
      (follow 19 initialLower a).stride = shortcutSlope 19 (a+1) ∧
      (follow 19 initialUpper a).stride = 3*shortcutSlope 19 (3*a+2) := by
  obtain ⟨lValue,lSlope⟩ := follow_correct 19 initialLower a small
  obtain ⟨rValue,rSlope⟩ := follow_correct 19 initialUpper a small
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [initialLower,evaluate,one_mul,Nat.add_comm 1 a] using lValue
  · simpa only [initialUpper,evaluate,Nat.add_comm 2 (3*a)] using rValue
  · simpa only [initialLower,evaluate,one_mul,Nat.add_comm 1 a] using lSlope
  · simpa only [initialUpper,evaluate,Nat.add_comm 2 (3*a)] using rSlope

/-- Exhaustion of all odd residue representatives for a straight unit
at the unique above-one charged coefficient. -/
theorem no_straight_19 {a : ℕ} (small : a<2^19) (odd : a%2=1)
    (ls : shortcutSlope 19 (a+1)=3^12) (rs : shortcutSlope 19 (3*a+2)=3^13) :
    ¬((shortcutStep^[19]) (3*a+2)+1=9*(shortcutStep^[19]) (a+1) ∧
       (shortcutStep^[19]) (a+1)%9=1) := by
  intro pair
  obtain ⟨lValue,rValue,lSlope,rSlope⟩ := root_values small
  have lSlope' := lSlope.trans ls
  have rSlope' : (follow 19 initialUpper a).stride=3^14 := by rw [rSlope,rs]; decide
  have witness : straightBad a (follow 19 initialLower a) (follow 19 initialUpper a)=true := by
    apply decide_eq_true
    refine ⟨lSlope',rSlope',?_,?_⟩
    · rw [lValue,rValue]
      exact pair.1
    · rw [lValue]
      exact pair.2
  have found := odd_start_complete small odd lSlope' rSlope' witness
  exact Bool.false_ne_true (straight_clear.symm.trans found)

/-- Exhaustion of all odd residue representatives for a crossed unit
at the unique above-one charged coefficient. -/
theorem crossed_19_residue {a : ℕ} (small : a<2^19) (odd : a%2=1)
    (ls : shortcutSlope 19 (a+1)=3^14) (rs : shortcutSlope 19 (3*a+2)=3^11)
    (pair : (shortcutStep^[19]) (a+1)+1=9*(shortcutStep^[19]) (3*a+2))
    (unit : (shortcutStep^[19]) (3*a+2)%9=1) :
    a=5457 ∨ a=109021 ∨ a=307517 := by
  by_contra! miss
  obtain ⟨lValue,rValue,lSlope,rSlope⟩ := root_values small
  have lSlope' := lSlope.trans ls
  have rSlope' : (follow 19 initialUpper a).stride=3^12 := by rw [rSlope,rs]; decide
  have witness : crossedBad a (follow 19 initialLower a) (follow 19 initialUpper a)=true := by
    apply decide_eq_true
    refine ⟨lSlope',rSlope',?_,?_,miss.1,miss.2.1,miss.2.2⟩
    · rw [lValue,rValue]
      exact pair
    · rw [rValue]
      exact unit
  have found := odd_start_complete small odd lSlope' rSlope' witness
  exact Bool.false_ne_true (crossed_clear.symm.trans found)

private theorem slope_shift_pow (n x z : ℕ) :
    shortcutSlope n (x+2^n*z)=shortcutSlope n x := by
  induction n generalizing x z with
  | zero => rfl
  | succ n ih =>
    have shift : x+2^(n+1)*z=x+2*(2^n*z) := by rw [pow_succ]; ring
    have parity : (x+2^(n+1)*z)%2=x%2 := by rw [shift]; omega
    have same : Even (x+2^(n+1)*z) ↔ Even x := by simp only [Nat.even_iff,parity]
    have step : shortcutStep (x+2^(n+1)*z) =
        shortcutStep x + 2^n*((if Even x then 1 else 3)*z) := by
      have move := advance_value ⟨x,z⟩ 0 (2^n)
      change shortcutStep (x+z*(0+2*2^n)) =
        shortcutStep (x+z*0)+((if Even (x+z*0) then 1 else 3)*z)*2^n at move
      simp only [mul_zero,add_zero,zero_add] at move
      rw [shift,show x+2*(2^n*z)=x+z*(2*2^n) by ring,move]
      ring
    rw [slope_succ,slope_succ]
    simp only [same]
    rw [step,ih]

private theorem residue_transport (q b c : ℕ) :
    let a := q%2^19
    let z := q/2^19
    (shortcutStep^[19]) (b*q+c) =
      (shortcutStep^[19]) (b*a+c)+(b*shortcutSlope 19 (b*a+c))*z ∧
      shortcutSlope 19 (b*q+c)=shortcutSlope 19 (b*a+c) := by
  let a := q%2^19
  let z := q/2^19
  have eq : q=a+2^19*z := (Nat.mod_add_div q (2^19)).symm
  have address : b*q+c=b*a+c+2^19*(b*z) := by rw [eq]; ring
  constructor
  · rw [address,shortcutIterate_add_pow]
    ring
  · rw [address,slope_shift_pow]

private theorem candidate_unit_transport {x a s z : ℕ} (addr : x=a+s*z)
    (multiple : 9∣s) (unit : x%9=1) : a%9=1 := by
  have congr : x ≡ a [MOD 9] := by
    rw [addr]
    have nearly : 9∣s*z := dvd_mul_of_dvd_left multiple z
    simpa only [Nat.add_zero] using (Nat.ModEq.refl a).add nearly.modEq_zero_nat
  exact (show x%9=a%9 from congr).symm.trans unit

theorem no_straight_actual_19 {q : ℕ} (odd : q%2=1)
    (ls : shortcutSlope 19 (q+1)=3^12) (rs : shortcutSlope 19 (3*q+2)=3^13) :
    ¬((shortcutStep^[19]) (3*q+2)+1=9*(shortcutStep^[19]) (q+1) ∧
       (shortcutStep^[19]) (q+1)%9=1) := by
  intro hit
  let a := q%2^19
  let z := q/2^19
  have small : a<2^19 := Nat.mod_lt q (by decide)
  have congr : q ≡ a [MOD 2^19] := by unfold a Nat.ModEq; rw [Nat.mod_mod]
  have aOdd : a%2=1 := (show q%2=a%2 from congr.of_dvd (by decide)).symm.trans odd
  obtain ⟨left,lsame⟩ := residue_transport q 1 1
  obtain ⟨right,rsame⟩ := residue_transport q 3 2
  simp only [one_mul] at left lsame
  have leftSlope : shortcutSlope 19 (a+1)=3^12 := lsame.symm.trans ls
  have rightSlope : shortcutSlope 19 (3*a+2)=3^13 := rsame.symm.trans rs
  have leftAddr : (shortcutStep^[19]) (q+1)=(shortcutStep^[19]) (a+1)+3^12*z := by
    rw [← leftSlope]
    exact left
  have rightAddr : (shortcutStep^[19]) (3*q+2)=(shortcutStep^[19]) (3*a+2)+3^14*z := by
    have three : 3^14=3*(3^13) := by decide
    rw [three,← rightSlope]
    exact right
  have unit := candidate_unit_transport leftAddr (by decide) hit.2
  have pair := hit.1
  rw [leftAddr,rightAddr] at pair
  exact no_straight_19 small aOdd leftSlope rightSlope ⟨by omega,unit⟩

theorem crossed_actual_19_residue {q : ℕ} (odd : q%2=1)
    (ls : shortcutSlope 19 (q+1)=3^14) (rs : shortcutSlope 19 (3*q+2)=3^11)
    (pair : (shortcutStep^[19]) (q+1)+1=9*(shortcutStep^[19]) (3*q+2))
    (unit : (shortcutStep^[19]) (3*q+2)%9=1) :
    q%2^19=5457 ∨ q%2^19=109021 ∨ q%2^19=307517 := by
  let a := q%2^19
  let z := q/2^19
  have small : a<2^19 := Nat.mod_lt q (by decide)
  have congr : q ≡ a [MOD 2^19] := by unfold a Nat.ModEq; rw [Nat.mod_mod]
  have aOdd : a%2=1 := (show q%2=a%2 from congr.of_dvd (by decide)).symm.trans odd
  obtain ⟨left,lsame⟩ := residue_transport q 1 1
  obtain ⟨right,rsame⟩ := residue_transport q 3 2
  simp only [one_mul] at left lsame
  have leftSlope : shortcutSlope 19 (a+1)=3^14 := lsame.symm.trans ls
  have rightSlope : shortcutSlope 19 (3*a+2)=3^11 := rsame.symm.trans rs
  have leftAddr : (shortcutStep^[19]) (q+1)=(shortcutStep^[19]) (a+1)+3^14*z := by
    rw [← leftSlope]
    exact left
  have rightAddr : (shortcutStep^[19]) (3*q+2)=(shortcutStep^[19]) (3*a+2)+3^12*z := by
    have three : 3^12=3*(3^11) := by decide
    rw [three,← rightSlope]
    exact right
  have unit₀ := candidate_unit_transport rightAddr (by decide) unit
  have same : ((shortcutStep^[19]) (a+1)+1)+3^14*z =
      9*(shortcutStep^[19]) (3*a+2)+3^14*z := calc
    _ = (shortcutStep^[19]) (q+1)+1 := by rw [leftAddr]; ring
    _ = 9*(shortcutStep^[19]) (3*q+2) := pair
    _ = _ := by rw [rightAddr]; ring
  exact crossed_19_residue small aOdd leftSlope rightSlope (Nat.add_right_cancel same) unit₀

#print axioms no_straight_actual_19
#print axioms crossed_actual_19_residue
#print axioms no_straight_19
#print axioms crossed_19_residue
end CollatzConjecture.Ray40Clock19Enumeration

namespace CollatzConjecture.Ray40Clock19Enumeration

open Ray40Depth8430SlopeBand (charged_superunit_forward)
open private same_clock_weighted from Collatz.Community.Ledger.Ray40ForwardEndpointClock

set_option exponentiation.threshold 30000
set_option maxHeartbeats 3000000

private theorem straight_ratio {i j q : ℕ} (li : i≤20) (uj : j≤20) (large : 2^66≤q)
    (pair : shortcutStep^[j] (3*q+2)+1=9*shortcutStep^[i] (q+1)) :
    i=j ∧ 9*shortcutSlope i (q%2^20+1)=3*shortcutSlope j (3*(q%2^20)+2) := by
  obtain ⟨clock,_,ratio⟩ := same_clock_weighted (m:=9) (n:=1) (c:=0) (d:=1)
    li uj large (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [one_mul,add_zero] using pair.symm)
  exact ⟨clock,by simpa only [one_mul,Nat.mul_comm 3] using ratio⟩

private theorem crossed_ratio {i j q : ℕ} (li : i≤20) (uj : j≤20) (large : 2^66≤q)
    (pair : shortcutStep^[i] (q+1)+1=9*shortcutStep^[j] (3*q+2)) :
    i=j ∧ shortcutSlope i (q%2^20+1)=27*shortcutSlope j (3*(q%2^20)+2) := by
  obtain ⟨clock,_,ratio⟩ := same_clock_weighted (m:=1) (n:=9) (c:=1) (d:=0)
    li uj large (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [one_mul,add_zero] using pair)
  refine ⟨clock,?_⟩
  simpa only [one_mul,show (27:ℕ)=9*3 by decide,Nat.mul_assoc,Nat.mul_comm 3] using ratio

/-- The straight endpoint equation forces one more odd letter on the upper arm. -/
theorem straight_odd_count {i j q l u : ℕ} (li : i≤20) (uj : j≤20) (large : 2^66≤q)
    (pair : shortcutStep^[j] (3*q+2)+1=9*shortcutStep^[i] (q+1))
    (left : shortcutSlope i (q%2^20+1)=3^l) (right : shortcutSlope j (3*(q%2^20)+2)=3^u) :
    i=j ∧ u=l+1 := by
  obtain ⟨clock,ratio⟩ := straight_ratio li uj large pair
  rw [left,right] at ratio
  refine ⟨clock,Nat.pow_right_injective (by decide : 1<(3:ℕ)) ?_⟩
  change (3:ℕ)^u=3^(l+1)
  apply Nat.mul_left_cancel (by decide : 0<(3:ℕ))
  rw [pow_succ]
  calc
    3*3^u = 9*3^l := ratio.symm
    _ = 3*(3^l*3) := by ring

/-- The crossed endpoint equation forces three more odd letters on the lower arm. -/
theorem crossed_odd_count {i j q l u : ℕ} (li : i≤20) (uj : j≤20) (large : 2^66≤q)
    (pair : shortcutStep^[i] (q+1)+1=9*shortcutStep^[j] (3*q+2))
    (left : shortcutSlope i (q%2^20+1)=3^l) (right : shortcutSlope j (3*(q%2^20)+2)=3^u) :
    i=j ∧ l=u+3 := by
  obtain ⟨clock,ratio⟩ := crossed_ratio li uj large pair
  rw [left,right] at ratio
  refine ⟨clock,Nat.pow_right_injective (by decide : 1<(3:ℕ)) ?_⟩
  calc
    3^l = 27*3^u := ratio
    _ = 3^(u+3) := by rw [pow_add,show (3:ℕ)^3=27 by decide,Nat.mul_comm]

private theorem slope_residue20 (q b c : ℕ) :
    shortcutSlope 19 (b*q+c)=shortcutSlope 19 (b*(q%2^20)+c) := by
  have division : q=q%2^20+2^20*(q/2^20) := (Nat.mod_add_div q (2^20)).symm
  have address : b*q+c=(b*(q%2^20)+c)+2^19*(2*b*(q/2^20)) := by
    calc
      _ = b*(q%2^20+2^20*(q/2^20))+c := congrArg (fun n => b*n+c) division
      _ = _ := by rw [show (2:ℕ)^20=2*2^19 by decide]; ring
  rw [address,slope_shift_pow]

/-- The original charged super-unit straight band has no bounded forward unit. -/
theorem no_straight_superunit {i j q : ℕ} (li : i≤20) (uj : j≤20) (large : 2^75≤q)
    (odd : q%2=1)
    (above : 2^i<shortcutSlope i (q%2^20+1))
    (size : 10000000000*shortcutStep^[i] (q+1)<10199358519*q)
    (pair : shortcutStep^[j] (3*q+2)+1=9*shortcutStep^[i] (q+1))
    (unit : (shortcutStep^[i] (q+1))%9=1) : False := by
  have large' : 2^66≤q := (by decide : (2:ℕ)^66≤2^75).trans large
  obtain ⟨same,ratio⟩ := straight_ratio li uj large' pair
  obtain ⟨clock,left⟩ := charged_superunit_forward (b:=1) (c:=1) li large (Or.inl rfl)
    (by simpa only [one_mul] using size) (by simpa only [one_mul] using above)
  subst i
  subst j
  simp only [one_mul] at left
  have right : shortcutSlope 19 (3*(q%2^20)+2)=3^13 := by
    rw [left] at ratio
    exact Nat.mul_left_cancel (by decide : 0<(3:ℕ)) (ratio.symm.trans (by decide))
  have actualL : shortcutSlope 19 (q+1)=3^12 := by
    have shift := slope_residue20 q 1 1
    simp only [one_mul] at shift
    exact shift.trans left
  have actualR := (slope_residue20 q 3 2).trans right
  exact no_straight_actual_19 odd actualL actualR ⟨pair,unit⟩

/-- The original charged super-unit crossed band forces the unique clock and
one of the complete three physical unit residues. -/
theorem crossed_superunit_residue {i j q : ℕ} (li : i≤20) (uj : j≤20) (large : 2^75≤q)
    (odd : q%2=1)
    (above : 2^j<3*shortcutSlope j (3*(q%2^20)+2))
    (size : 10000000000*shortcutStep^[j] (3*q+2)<10199358519*q)
    (pair : shortcutStep^[i] (q+1)+1=9*shortcutStep^[j] (3*q+2))
    (unit : (shortcutStep^[j] (3*q+2))%9=1) :
    i=19 ∧ j=19 ∧ (q%2^19=5457 ∨ q%2^19=109021 ∨ q%2^19=307517) := by
  have large' : 2^66≤q := (by decide : (2:ℕ)^66≤2^75).trans large
  obtain ⟨same,ratio⟩ := crossed_ratio li uj large' pair
  obtain ⟨clock,coeff⟩ := charged_superunit_forward (b:=3) (c:=2) uj large (Or.inr rfl) size above
  subst j
  subst i
  have right : shortcutSlope 19 (3*(q%2^20)+2)=3^11 :=
    Nat.mul_left_cancel (by decide : 0<(3:ℕ)) (coeff.trans (by decide))
  have left : shortcutSlope 19 (q%2^20+1)=3^14 := by
    rw [right] at ratio
    exact ratio.trans (by decide)
  have actualL : shortcutSlope 19 (q+1)=3^14 := by
    have shift := slope_residue20 q 1 1
    simp only [one_mul] at shift
    exact shift.trans left
  have actualR := (slope_residue20 q 3 2).trans right
  exact ⟨rfl,rfl,crossed_actual_19_residue odd actualL actualR pair unit⟩

#print axioms straight_odd_count
#print axioms crossed_odd_count
#print axioms no_straight_superunit
#print axioms crossed_superunit_residue
end CollatzConjecture.Ray40Clock19Enumeration

namespace CollatzConjecture.Ray40Clock19Enumeration

open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A)
open Row314CostedPointed (K)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Ray40Depth8430FeeBoundary (charged_slope_4215)
open Ray40Clock19Crossed (Phase)

set_option exponentiation.threshold 30000
set_option maxHeartbeats 3000000

private theorem cofactor_large {q w : ℕ} (positive : 0<w) (address : q=3^4215*w) : 2^75≤q := by
  rw [address]
  exact (by decide +kernel : (2:ℕ)^75≤3^4215).trans (Nat.le_mul_of_pos_right _ positive)

/-- The straight exclusion at the literal original depth-8430 tariff. -/
theorem no_straight_original {i j q v w : ℕ} (li : i≤20) (uj : j≤20) (wp : 0<w)
    (chart : terminal v=1+4^4215*w) (address : q=3^4215*w) (odd : q%2=1)
    (above : 2^i<shortcutSlope i (q%2^20+1))
    (charge : old (shortcutStep^[i] (q+1))=K*152*A*(shortcutStep^[i] (q+1)))
    (cheap : old (shortcutStep^[i] (q+1))<old (buyer v))
    (pair : shortcutStep^[j] (3*q+2)+1=9*shortcutStep^[i] (q+1))
    (unit : (shortcutStep^[i] (q+1))%9=1) : False := by
  have size := charged_slope_4215 wp chart charge cheap
  rw [← address] at size
  exact no_straight_superunit li uj (cofactor_large wp address) odd above size pair unit

/-- The three crossed classes are exhaustive for the charged, super-unit
forward comparisons at the original buyer and clocks through twenty. -/
theorem crossed_original_residue {i j q v w : ℕ} (li : i≤20) (uj : j≤20) (wp : 0<w)
    (chart : terminal v=1+4^4215*w) (address : q=3^4215*w) (odd : q%2=1)
    (above : 2^j<3*shortcutSlope j (3*(q%2^20)+2))
    (charge : old (shortcutStep^[j] (3*q+2))=K*152*A*(shortcutStep^[j] (3*q+2)))
    (cheap : old (shortcutStep^[j] (3*q+2))<old (buyer v))
    (pair : shortcutStep^[i] (q+1)+1=9*shortcutStep^[j] (3*q+2))
    (unit : (shortcutStep^[j] (3*q+2))%9=1) :
    i=19 ∧ j=19 ∧ (q%2^19=5457 ∨ q%2^19=109021 ∨ q%2^19=307517) := by
  have size := charged_slope_4215 wp chart charge cheap
  rw [← address] at size
  exact crossed_superunit_residue li uj (cofactor_large wp address) odd above size pair unit

/-- The already checked paid witnesses in these residue classes directly
contradict the Source.crossed field at the literal original price. -/
theorem no_source_of_crossed_residue {q v w h : ℕ} (wp : 0<w)
    (chart : terminal v=1+4^4215*w) (address : q=3^4215*w) (caller : parent h=buyer v)
    (phase : q%2^19=5457 ∨ q%2^19=109021 ∨ q%2^19=307517) : ¬Source h := by
  have ⟨c,witness⟩ : ∃ c, Phase (q%2^19) c := by
    rcases phase with p|p|p <;> rw [p]
    · exact ⟨5536,Phase.phase5457⟩
    · exact ⟨110512,Phase.phase109021⟩
    · exact ⟨311716,Phase.phase307517⟩
  have decomposition : 3^4215*w=q%2^19+2^19*(q/2^19) := by
    rw [← address]
    exact (Nat.mod_add_div q (2^19)).symm
  exact Ray40Clock19Crossed.no_source witness wp chart decomposition caller

#print axioms no_straight_original
#print axioms crossed_original_residue
#print axioms no_source_of_crossed_residue
end CollatzConjecture.Ray40Clock19Enumeration
