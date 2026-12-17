import Collatz.Community.Ledger.OriginalSplicedMeetingClock
import Collatz.Community.Ledger.OriginalDisjointCycleTerminal
import Collatz.Community.Ledger.OriginalTransientUpperCycleTerminal

/-! # Prescribing every sufficiently large first synchronous clock

Two consecutive initial clocks have nonfalling raw sources. Ordinary
returns with delays 290 and 328 preserve the first meeting and the live
prefix on full dyadic cylinders. The two delays divided by two are
coprime, so the resulting first clocks contain every integer from 47219.
-/
namespace CollatzConjecture.OriginalPrescribedMeetingClock

open Function
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper)
open OriginalSeparatedCycleBlocks (Parameters Certified)
open private dyadic_ten raw_return from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
open private line source_checked guard from Collatz.Community.Ledger.OriginalRepeatingMeetingChart
open private bit from Collatz.Community.Ledger.OriginalRepeatingMeetingExact
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private rates_of_head from Collatz.Community.Ledger.OriginalSplicedMeetingClock
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1800

structure Physical (J Z : ℕ) : Prop where
  head : ∀ i≤J+2, rowSource Z≤T^[i] (rowSource Z)
  meeting : T^[J] Z=T^[J] (upper Z)
  apart : T^[J-1] Z≠T^[J-1] (upper Z)

/-- The returned residue is the least nonnegative representative of a full
binary cylinder; its last unequal synchronous pair is at clock J−1. -/
def Cylinder (J : ℕ) := ∃ b, 0<b ∧ b<2^J ∧ b%16=10 ∧
  ∀ {Z : ℕ}, Z≡b [MOD 2^J] → Physical J Z

private theorem given {j b : ℕ} (pos : 0<b) (small : b<2^(j+1)) (phase : b%16=10)
    (test : guard (j+1+2) (rowSource b) 1 1=true)
    (base : T^[j+1] b=T^[j+1] (upper b)) (slope : shortcutSlope (j+1) b=9*shortcutSlope (j+1) (upper b))
    (off : ¬T^[j] b≡T^[j] (upper b) [MOD 2]) : Cylinder (j+1) := by
  refine ⟨b,pos,small,phase,fun {Z} near=>?_⟩
  let t:=Z/2^(j+1)
  have start : Z=b+2^(j+1)*t := line small near
  have companion : upper Z=upper b+2^(j+1)*(9*t) := by
    unfold upper
    rw [start,Nat.mul_add,show 9*(2^(j+1)*t)=2^(j+1)*(9*t) by ring]
    omega
  refine ⟨source_checked pos small near test,?_,?_⟩
  · rw [companion,start,shortcutIterate_add_pow,shortcutIterate_add_pow,base,slope];ring
  · change T^[j] Z≠T^[j] (upper Z)
    rw [companion,start]
    intro eqn
    exact off ((bit j b t).symm.trans (eqn ▸ bit j (upper b) (9*t)))

private abbrev oddSeed : ℕ := 21755311558453933211442971052509315974735027341295629668249313868169577268152331066
private abbrev evenSeed : ℕ := 53250759831003938366654278974872426910824463170349863086981776718321948530214923066

private theorem initial_odd : Cylinder 275 := by
  apply given (j:=274) (b:=oddSeed) <;> decide +kernel

private theorem initial_even : Cylinder 276 := by
  apply given (j:=275) (b:=evenSeed) <;> decide +kernel

private theorem inverse_class (f : Parameters) (j b : ℕ) :
    ∃ c<2^(f.period+j), ∀ {Z : ℕ}, Z≡c [MOD 2^(f.period+j)] →
      ∃ P, f.Edge P Z ∧ P≡b [MOD 2^j] := by
  obtain ⟨c,small,sel⟩:=linear_class (p:=2^(f.period+j)) (a:=3^f.odds)
    (b:=f.intercept) (t:=2^f.period*b) (by positivity) ((by decide : Nat.Coprime 2 3).pow ..)
  refine ⟨c,small,fun {Z} near=>?_⟩
  have full : 3^f.odds*Z+f.intercept≡2^f.period*b [MOD 2^(f.period+j)] := by
    simpa only [Nat.add_comm f.intercept] using (sel Z).mpr near
  have simple:=full.of_dvd (pow_dvd_pow 2 (Nat.le_add_right f.period j))
  obtain ⟨P,eqn⟩:=Nat.modEq_zero_iff_dvd.mp
    (simple.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
  rw [eqn,pow_add] at full
  exact ⟨P,eqn,Nat.ModEq.mul_left_cancel' (by positivity : 2^f.period≠0) full⟩

private theorem move {g d P Z : ℕ} {a : ℕ→ℕ}
    (hop : T^[g+d] (a Z)=T^[d] (a P)) {s : ℕ} (room : d≤ s) :
    T^[g+s] (a Z)=T^[s] (a P) := by
  rw [show g+s=(s-d)+(g+d) by omega,iterate_add_apply,hop,←iterate_add_apply,Nat.sub_add_cancel room]

/-- An ordinary affine return can be inserted in front of a meeting
cylinder if both tips have entered the return by clock four. -/
private theorem prepend {f : Parameters} {lo up : ℕ} (cert : Certified f lo up)
    (lo4 : lo≤4) (up4 : up≤4)
    (deeper : ∀ {P Z : ℕ}, f.Edge P Z → f.Near 4 P → f.Near (f.period+4) Z)
    {j : ℕ} (room : 5≤j) (old : Cylinder j) : Cylinder (f.period+j) := by
  obtain ⟨b,_,_,ten,run⟩:=old
  obtain ⟨c,small,choose⟩:=inverse_class f j b
  have make {Z : ℕ} (near : Z≡c [MOD 2^(f.period+j)]) : Z%16=10 ∧ Physical (f.period+j) Z := by
    obtain ⟨P,edge,pbase⟩:=choose near
    have prior:=run pbase
    have pten : P≡10 [MOD 16] := (pbase.of_dvd (pow_dvd_pow 2 (by omega : 4≤j))).trans ten
    have phase : f.Near 4 P := Nat.modEq_zero_iff_dvd.mp
      (((pten.mul_left f.den).add_right f.intercept).trans (Nat.modEq_zero_iff_dvd.mpr cert.binary_ten))
    have close:=deeper edge phase
    have zten:=dyadic_ten cert ((pow_dvd_pow 2 (Nat.le_add_left 4 f.period)).trans close)
    have price : Z≤P := by
      have smaller:=Nat.mul_le_mul_right Z cert.expands.le
      exact Nat.le_of_mul_le_mul_left (smaller.trans ((Nat.le_add_right ..).trans_eq edge)) (by positivity)
    have raw:=raw_return cert edge phase 4 up4
    have loT:=cert.lower edge phase
    have hiT:=cert.upper_return edge phase
    have leading {s : ℕ} (enough : 4 ≤ s) :
        T^[f.period+s] Z=T^[s] P ∧ T^[f.period+s] (upper Z)=T^[s] (upper P) :=
      ⟨move (a:=id) loT (lo4.trans enough),move hiT (up4.trans enough)⟩
    refine ⟨zten,?_,?_,?_⟩
    · intro i hi
      by_cases before : i≤f.period+4+2
      · exact cert.raw_prefix close i before
      · rw [show i=(i-(f.period+4+2))+(f.period+4+2) by omega,iterate_add_apply,raw,
          ←iterate_add_apply]
        have order : rowSource Z≤rowSource P := by unfold rowSource;omega
        exact order.trans (prior.head _ (by omega))
    · obtain ⟨left,right⟩:=leading (s:=j) (by omega)
      rw [left,right,prior.meeting]
    · obtain ⟨left,right⟩:=leading (s:=j-1) (by omega)
      rw [show f.period+j-1=f.period+(j-1) by omega,left,right]
      exact prior.apart
  have positive:= (make (Z:=c) Nat.ModEq.rfl).1
  exact ⟨c,by omega,small,positive,fun h=>(make h).2⟩

theorem add_290 {j : ℕ} (room : 5≤j) (h : Cylinder j) : Cylinder (290+j) := by
  apply prepend OriginalDisjointCycleTerminal.certified (by decide) (by decide) _ room h
  intro P Z edge ph
  exact OriginalDisjointCycleChart.Edge.deeper edge ph

theorem add_328 {j : ℕ} (room : 5≤j) (h : Cylinder j) : Cylinder (328+j) := by
  apply prepend OriginalTransientUpperCycleTerminal.certified (by decide) (by decide) _ room h
  intro P Z edge ph
  exact OriginalTransientUpperCycleChart.Edge.deeper edge ph

private theorem iterate_delay (d : ℕ) (step : ∀{j}, 5≤j → Cylinder j → Cylinder (d+j))
    {j : ℕ} (room : 5≤j) (start : Cylinder j) (a : ℕ) : Cylinder (d*a+j) := by
  induction a with
  | zero => simpa using start
  | succ a ih =>
    rw [Nat.mul_succ,show d*a+d+j=d+(d*a+j) by omega]
    exact step (by omega) ih

/-- The Frobenius conductor of the normalized delays 145 and 164 is 23472. -/
private theorem coins {n : ℕ} (large : 23472≤n) : ∃ a b, 145*a+164*b=n := by
  let b:=84*n%145
  have small : b<145 := Nat.mod_lt _ (by decide)
  have base : 164*b≡n [MOD 145] := by
    have h : b≡84*n [MOD 145] := by simp [b,Nat.ModEq]
    have unit := (by decide : 164*84≡1 [MOD 145]).mul_right n
    simpa only [Nat.mul_assoc,Nat.one_mul] using (h.mul_left 164).trans (by simpa only [Nat.mul_assoc,Nat.one_mul] using unit)
  have less : 164*b≤n := by change (164*b)%145=n%145 at base;omega
  obtain ⟨a,eqn⟩:=(Nat.modEq_iff_dvd' less).mp base
  exact ⟨a,b,by omega⟩

/-- Every integer from 47219 onward occurs as the exact first
synchronous meeting on an indefinitely extendible row-zero cylinder. -/
theorem prescribed (J : ℕ) (large : 47219≤J) : Cylinder J := by
  let z:=275+(J-275)%2
  have start : Cylinder z := by
    rcases Nat.mod_two_eq_zero_or_one (J-275) with h|h
    · simpa [z,h] using initial_odd
    · simpa [z,h] using initial_even
  have low : 5≤z := by dsimp only [z];omega
  obtain ⟨a,b,amount⟩:=coins (n:=(J-z)/2) (by dsimp only [z];omega)
  have shape : 290*a+(328*b+z)=J := by dsimp only [z] at *;omega
  rw [←shape]
  exact iterate_delay 290 add_290 (by omega) (iterate_delay 328 add_328 low start b) a

theorem Physical.first {J Z i : ℕ} (h : Physical J Z) (early : i<J) : T^[i] Z≠T^[i] (upper Z) := by
  intro same
  have eqn:=congrArg (T^[(J-1)-i]) same
  rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel (by omega)] at eqn
  exact h.apart eqn

theorem rates {j : ℕ} (h : Cylinder j) :
    ∃ b, 0<b ∧ b<2^j ∧ b%16=10 ∧ ∀ {Z : ℕ}, Z≡b [MOD 2^j] →
      Physical j Z ∧ ∀ i≤j+2, 2^i≤3^(shortcutOddCount i (rowSource Z)) := by
  obtain ⟨b,bp,small,ten,all⟩:=h
  refine ⟨b,bp,small,ten,fun {Z} near=>⟨all near,fun i early=>?_⟩⟩
  have reduced : Z%2^j=b := Eq.trans (show Z%2^j=b%2^j from near) (Nat.mod_eq_of_lt small)
  have zp : 0<Z := bp.trans_le (reduced ▸ Nat.mod_le Z (2^j))
  rw [←shortcutSlope_eq_three_pow]
  apply rates_of_head zp early
  intro v
  have same : Z+2^j*v≡Z [MOD 2^j] := Nat.add_mul_mod_self_left ..
  exact (all (same.trans near)).head i early

#print axioms prescribed
#print axioms Physical.first
#print axioms rates
end CollatzConjecture.OriginalPrescribedMeetingClock
