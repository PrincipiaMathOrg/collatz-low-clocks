import Collatz.Community.Ledger.OriginalPrimitiveRowTransfer

/-! # A repeatable direct original meeting

After 301 ordinary shortcut steps the lower and upper affine maps agree
on a single binary residue. Its continuation has 312 steps and 200 odd
steps. A child on that continuation reaches its parent and preserves a
nonfalling prefix on the row-zero source.
-/
namespace CollatzConjecture.OriginalRepeatingMeetingChart

open Function FullHorizonOccupancy
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource source_upper)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 1600

abbrev clock : ℕ := 301
abbrev period : ℕ := 312
abbrev odds : ℕ := 200
abbrev seed : ℕ := 1852104601909243930333178884890739727942791846522359896858443258022944073659530620533865274
abbrev intercept : ℕ := 2701777635564993742235376273658084456868651389920048771251253796070239348578387489684958479196294

private abbrev periodSeed : ℕ := 5823700924965870478485550956358893524013039460943768164214947847512844698797275836892683565882
private abbrev childSeed : ℕ := 13468530163735962499773829113994182779874600075190872375875756653341501804178834919286292177425372740224386611495264725730335641416163205171405412158508785954100498963141568845822425914

def Phase (P : ℕ) := P ≡ seed [MOD 2^clock]
def Edge (P C : ℕ) := 3^odds*C+intercept=2^period*P

private theorem line {x b n : ℕ} (small : b<2^n) (near : x ≡ b [MOD 2^n]) :
    x=b+2^n*(x/2^n) := by
  have mass:=Nat.mod_add_div x (2^n)
  change x%2^n=b%2^n at near
  rw [near,Nat.mod_eq_of_lt small] at mass
  exact mass.symm

private def guard : ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,a,b => decide (a≤b)
  | k+1,x,a,b => decide (a≤b) &&
      guard k (T x) (2*a) ((if Even x then 1 else 3)*b)

private theorem guard_sound {k x a b : ℕ} (valid : guard k x a b=true) (i : ℕ) (hi : i≤k) :
    2^i*a ≤ shortcutSlope i x*b := by
  induction k generalizing x a b i with
  | zero =>
    have : i=0 := by omega
    subst i
    simpa only [pow_zero,shortcutSlope,one_mul] using (of_decide_eq_true valid : a≤b)
  | succ k ih =>
    change (_ && _)=true at valid
    obtain ⟨now,next⟩:=Bool.and_eq_true_iff.mp valid
    cases i with
    | zero => simpa only [pow_zero,shortcutSlope,one_mul] using (of_decide_eq_true now : a≤b)
    | succ i =>
      have move:=ih next i (by omega)
      rw [pow_succ,shortcutSlope]
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using move

private theorem base_meeting :
    T^[clock] seed=T^[clock] (upper seed) ∧ shortcutSlope clock seed=9*shortcutSlope clock (upper seed) := by
  decide +kernel

/-- Synchronous contact holds for every integer on this binary residue. -/
theorem meeting {P : ℕ} (phase : Phase P) : T^[clock] P=T^[clock] (upper P) := by
  let t:=P/2^clock
  have lower : P=seed+2^clock*t := line (by decide +kernel) phase
  have upperLine : upper P=upper seed+2^clock*(9*t) := by
    unfold upper
    rw [lower,Nat.mul_add]
    have rearr : 9*(2^clock*t)=2^clock*(9*t) := by ring
    rw [rearr]
    have pos : 0 < 9*seed := by decide +kernel
    omega
  rw [upperLine,lower,shortcutIterate_add_pow,shortcutIterate_add_pow,base_meeting.1,base_meeting.2]
  ring

private theorem source_line {x b n : ℕ} (bp : 0<b) (small : b<2^n) (free : x ≡ b [MOD 2^n]) :
    rowSource x ≡ rowSource b [MOD 2^(n+2)] := by
  obtain ⟨t,h⟩:=(show ∃ t,x=b+2^n*t from ⟨_,line small free⟩)
  have form : rowSource x=rowSource b+2^(n+2)*t := by
    unfold rowSource;rw [h,Nat.mul_add,pow_add]
    have shift : 4*(2^n*t)=2^n*2^2*t := by ring
    rw [shift];omega
  rw [form];exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

private theorem source_checked {k x b : ℕ} (bp : 0<b) (small : b<2^k)
    (near : x ≡ b [MOD 2^k]) (safe : guard (k+2) (rowSource b) 1 1=true) :
    ∀ i≤k+2,rowSource x≤T^[i] (rowSource x) := by
  intro i hi
  have rates : 2^i ≤ shortcutSlope i (rowSource b) := by simpa using guard_sound safe i hi
  exact prefix_no_drop ((source_line bp small near).of_dvd (pow_dvd_pow 2 hi)) rates

private theorem header : guard (clock+2) (rowSource seed) 1 1=true := by decide +kernel

theorem source_rates (i : ℕ) (hi : i≤clock+2) : 2^i ≤ shortcutSlope i (rowSource seed) := by
  simpa using guard_sound header i hi

theorem source_head {P : ℕ} (phase : Phase P) : ∀ i≤clock+2, rowSource P≤T^[i] (rowSource P) :=
  source_checked (by decide +kernel) (by decide +kernel) phase header

theorem raw_meeting {P : ℕ} (phase : Phase P) : T^[clock+2] (rowSource P)=T^[clock] P := by
  rw [iterate_add_apply,source_upper,meeting phase]

private theorem deeper {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    C ≡ childSeed [MOD 2^(period+clock)] := by
  have narrow:=phase.mul_left' (2^period)
  rw [←pow_add] at narrow
  have moved : 3^odds*C+intercept ≡ 2^period*seed [MOD 2^(period+clock)] :=
    (show 3^odds*C+intercept=2^period*P from edge) ▸ narrow
  have base : 2^period*seed ≡ 3^odds*childSeed+intercept [MOD 2^(period+clock)] := by decide +kernel
  have drop := Nat.ModEq.add_right_cancel' intercept (moved.trans base)
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel) drop

theorem Edge.phase {P C : ℕ} (edge : Edge P C) (physical : Phase P) : Phase C :=
  ((deeper edge physical).of_dvd (pow_dvd_pow 2 (by decide : clock≤period+clock))).trans (by decide +kernel)

private theorem child_safe : guard (period+clock+2) (rowSource childSeed) 1 1=true := by decide +kernel

theorem Edge.source_head {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    ∀ i≤period+clock+2,rowSource C≤T^[i] (rowSource C) :=
  source_checked (by decide +kernel) (by decide +kernel) (deeper edge phase) child_safe

theorem Edge.lower {P C : ℕ} (edge : Edge P C) : T^[period] C=P := by
  have start : 3^odds*C+intercept ≡ 0 [MOD 2^period] := by
    rw [show 3^odds*C+intercept=2^period*P from edge]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have base : 0 ≡ 3^odds*periodSeed+intercept [MOD 2^period] := by decide +kernel
  have equal := Nat.ModEq.add_right_cancel' intercept (start.trans base)
  have ph := Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.gcd (2^period) (3^odds)=1) equal
  let t:=C/2^period
  have form : C=periodSeed+2^period*t := line (by decide +kernel) ph
  have constant : 2^period*T^[period] periodSeed=3^odds*periodSeed+intercept := by decide +kernel
  have slope : shortcutSlope period periodSeed=3^odds := by decide +kernel
  have amount : 2^period*(T^[period] periodSeed+3^odds*t)=2^period*P := calc
    _ = 2^period*T^[period] periodSeed+3^odds*(2^period*t) := by ring
    _ = 3^odds*C+intercept := by rw [constant,form];ring
    _ = _ := edge
  rw [form,shortcutIterate_add_pow,slope]
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^period) amount

theorem Edge.source_return {P C : ℕ} (edge : Edge P C) (phase : Phase P) :
    T^[period+clock+2] (rowSource C)=T^[clock+2] (rowSource P) := by
  rw [show period+clock+2=period+(clock+2) by decide,iterate_add_apply,raw_meeting (edge.phase phase),
    ←iterate_add_apply,Nat.add_comm period clock,iterate_add_apply,edge.lower,raw_meeting phase]

theorem Edge.contracts {P C : ℕ} (edge : Edge P C) : 31*C<P := by
  have rate : 2^period*31≤3^odds := by decide +kernel
  have cost : 0 < intercept := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=2^period)
  calc
    _ = (2^period*31)*C := by ring
    _ ≤ 3^odds*C := Nat.mul_le_mul_right _ rate
    _ < 3^odds*C+intercept := by omega
    _ = _ := edge

/-- The rational fixed point of the ordinary period has both the physical
profile and the complete 613-bit phase used in the source transfer. -/
theorem fixed_phase : let D:=3^odds-2^period
    0<D ∧ (D*10+intercept)%144=0 ∧ (D*childSeed+intercept)%2^(period+clock)=0 := by decide +kernel

#print axioms meeting
#print axioms source_head
#print axioms Edge.source_return
#print axioms Edge.contracts
end CollatzConjecture.OriginalRepeatingMeetingChart
