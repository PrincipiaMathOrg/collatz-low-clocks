import Collatz.Community.Ledger.TriplingMixed214VariableHalving

/-! Compose an upper first-halving exit with the existing positive-cycle law.
All prices and all induction comparisons remain at the original full-family parent.
This is a reusable terminal composition, not an all-cofactor214 closure. -/
set_option maxHeartbeats 600000

namespace CollatzConjecture.TriplingMixed214PositiveTerminal
open TriplingOneFamilyMixed214Interval
open private positive_laps from Collatz.Community.Ledger.TriplingOneFamilyMixed214Interval

private theorem affine_strict {a b c d v : ℕ} (pos : 0<v)
    (slope : c<a) (base : d+c<b+a) : d+c*v<b+a*v := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤v from pos)
  have grow := Nat.mul_le_mul_right t (Nat.le_of_lt slope)
  nlinarith only [base,grow]

/-- The first-halving path followed by a positive-cycle contraction. -/
theorem upper_cycle {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {H s a k w v : ℕ} (shape : 17+243*k=2^H*w)
    (stop : 3^(H+2)*w=1+2^s*(1+4^a*v)) :
    P (9*(10+144*k)-1) ↔ P (1+3^a*v) :=
  (TriplingMixed214VariableHalving.upper_variable (P:=P) (k:=k) (H:=H)
    (s:=s) (w:=w) (z:=1+4^a*v) hp shape stop).trans (positive_laps hp a v)

/-- Slope and intercept tests pay the positive-cycle endpoint for every v>=1. -/
theorem terminal_price {H s a k w v : ℕ} (positive : 0<v)
    (shape : 17+243*k=2^H*w) (stop : 3^(H+2)*w=1+2^s*(1+4^a*v))
    (slope : (16*2^H)*2^s*4^a > (27*196609)*3^(H+2)*3^a)
    (base : (16*2^H)*(1+2^s*(1+4^a)) > 3^(H+2)*(2+(27*196609)*(1+3^a))) :
    196609*(1+3^a*v)<10+144*k := by
  have rate : 3^(H+2)*(27*196609)*3^a < (16*2^H)*2^s*4^a := by
    nlinarith only [slope]
  have start : 3^(H+2)*(2+27*196609)+3^(H+2)*(27*196609)*3^a <
      (16*2^H)*(1+2^s)+(16*2^H)*2^s*4^a := by
    nlinarith only [base]
  have line := affine_strict positive rate start
  have compare : 3^(H+2)*(2+(27*196609)*(1+3^a*v)) <
      (16*2^H)*(1+2^s*(1+4^a*v)) := by
    nlinarith only [line]
  have bond : 27*(10+144*k)+2=(16*2^H)*w := by rw [Nat.mul_assoc,←shape]; ring
  have scaled : 3^(H+2)*(2+(27*196609)*(1+3^a*v)) <
      3^(H+2)*(27*(10+144*k)+2) := calc
    _ < (16*2^H)*(1+2^s*(1+4^a*v)) := compare
    _ = (16*2^H)*(3^(H+2)*w) := by rw [stop]
    _ = 3^(H+2)*((16*2^H)*w) := by ring
    _ = 3^(H+2)*(27*(10+144*k)+2) := by rw [bond]
  by_contra! bad
  have badmul := Nat.mul_le_mul_left (27*3^(H+2)) bad
  nlinarith only [scaled,badmul]

/-- Both labels are funded from smaller full-family comparisons at the SAME B.
No sparse SourceRule or intermediate comparison hypothesis occurs. -/
theorem original_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {H s a k w v : ℕ} (high : 83≤H) (positive : 0<v)
    (shape : 17+243*k=2^H*w) (stop : 3^(H+2)*w=1+2^s*(1+4^a*v))
    (slope : (16*2^H)*2^s*4^a > (27*196609)*3^(H+2)*3^a)
    (base : (16*2^H)*(1+2^s*(1+4^a)) > 3^(H+2)*(2+(27*196609)*(1+3^a)))
    (below : ∀ i : ℕ, 10+144*i<10+144*k →
      (P (10+144*i) ↔ P (9*(10+144*i)-1))) :
    (P (10+144*k) ↔ P 1) ∧ (P (9*(10+144*k)-1) ↔ P 1) := by
  have split : 17+243*k=2^83*(2^(H-83)*w) := by
    calc
      17+243*k=2^H*w := shape
      _ = 2^(83+(H-83))*w := by rw [Nat.add_sub_of_le high]
      _ = (2^83*2^(H-83))*w := by rw [pow_add]
      _ = 2^83*(2^(H-83)*w) := Nat.mul_assoc _ _ _
  obtain ⟨lower,lowerpaid⟩ := lower_forty (P:=P) (k:=k) (v:=2^(H-83)*w) hp split
  have upperpaid := terminal_price (H:=H) (s:=s) (a:=a) (k:=k) (w:=w) (v:=v)
    positive shape stop slope base
  have pay (n : ℕ) (pos : 0<n) (fits : 196609*n<10+144*k) : P n ↔ P 1 :=
    OneFamilyReduction.invariant_below_of_profile214 hp n
      (fun i hi => below i (hi.trans fits)) n pos le_rfl
  exact ⟨lower.trans (pay (1+3^40*(2^(H-83)*w)) (by positivity) lowerpaid),
    (upper_cycle (P:=P) (H:=H) (s:=s) (a:=a) (k:=k) (w:=w) (v:=v) hp shape stop).trans
      (pay (1+3^a*v) (by positivity) upperpaid)⟩

/-- Nonvacuity: the whole H96/s77/two-lap physical progression. -/
theorem height96_first77_two_laps {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ)
    (below : ∀ i : ℕ, 10+144*i<10+144*(45217208217120959903377151279642902214521574882239509+2^177*t) →
      (P (10+144*i) ↔ P (9*(10+144*i)-1))) :
    (P (10+144*(45217208217120959903377151279642902214521574882239509+2^177*t)) ↔ P 1) ∧
    (P (9*(10+144*(45217208217120959903377151279642902214521574882239509+2^177*t))-1) ↔ P 1) := by
  apply original_labels (P:=P) (H:=96) (s:=77) (a:=2)
    (k:=45217208217120959903377151279642902214521574882239509+2^177*t) (w:=138685301388658853450632889+243*2^81*t)
    (v:=3284609528373757107916950854435545922605763093199+243*3^98*t) hp (by decide) (by positivity)
  · norm_num; ring
  · norm_num; ring
  · decide +kernel
  · decide +kernel
  · exact below

#print axioms upper_cycle
#print axioms terminal_price
#print axioms original_labels
#print axioms height96_first77_two_laps
end CollatzConjecture.TriplingMixed214PositiveTerminal
