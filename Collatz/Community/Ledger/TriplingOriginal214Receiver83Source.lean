import Collatz.Community.Ledger.TriplingSurvivingSourceTransfer
import Mathlib.NumberTheory.PowModTotient

/-! Original source survival at the physical 214 receiver of height 83.
The finite trace uses the upper input of the 8571 crest meeting. -/
namespace CollatzConjecture.TriplingOriginal214Receiver83Source
open Function TriplingProfile214 TriplingOneFamilyEvenMergers
open TriplingBinarySurvivalRays TriplingSurvivingSourceTransfer
open private odd_run from Collatz.Community.Ledger.TriplingBinarySurvivalRays
open private step_shift from Collatz.Community.Ledger.TriplingOneFamilyEvenMergers

set_option maxRecDepth 4096
set_option maxHeartbeats 150000

/-- Check both coefficients at each clock and return the final affine form. -/
private def trace (lo gain : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, x, s => if lo ≤ x ∧ gain ≤ s then some (x,s) else none
  | h+1, x, s =>
    if lo ≤ x ∧ gain ≤ s ∧ s % 2 = 0 then
      trace lo gain h (stepN x) (factor x * (s/2))
    else none

private theorem trace_sound {lo gain h x s y t : ℕ}
    (checked : trace lo gain h x s = some (y,t)) (q : ℕ) :
    (∀ i ≤ h, lo+gain*q ≤ shortcutStep^[i] (x+s*q)) ∧
      shortcutStep^[h] (x+s*q) = y+t*q := by
  induction h generalizing x s with
  | zero =>
    simp only [trace] at checked
    split at checked
    next ok =>
      obtain ⟨left,right⟩ := ok
      simp only [Option.some.injEq,Prod.mk.injEq] at checked
      obtain ⟨rfl,rfl⟩ := checked
      exact ⟨fun i hi => by have : i=0 := by omega
                            subst i
                            exact Nat.add_le_add left (Nat.mul_le_mul_right q right), rfl⟩
    next => contradiction
  | succ h ih =>
    simp only [trace] at checked
    split at checked
    next ok =>
      obtain ⟨left,right,even⟩ := ok
      have half : 2*(s/2)=s := by omega
      have step : shortcutStep (x+s*q) = stepN x + (factor x*(s/2))*q := by
        rw [←stepN_eq,show s*q=2*(s/2*q) by rw [←Nat.mul_assoc,half],step_shift]
        ring
      obtain ⟨bounds,last⟩ := ih checked
      refine ⟨?_,?_⟩
      · intro i hi
        cases i with
        | zero => exact Nat.add_le_add left (Nat.mul_le_mul_right q right)
        | succ i =>
          rw [iterate_succ_apply,step]
          exact bounds i (by omega)
      · rw [iterate_succ_apply,step,last]
    next => contradiction

private theorem sub_one_add (a b : ℕ) (pos : 0<a) : a+b-1=(a-1)+b := by omega

/-- Step 100 minimizes both affine coefficients on the whole 104-step phase. -/
theorem trace8571 (q : ℕ) :
    (∀ i ≤ 104, 11+(16*3^57)*q ≤ shortcutStep^[i] (3^21*(8571+2^104*q)-1)) ∧
    shortcutStep^[100] (3^21*(8571+2^104*q)-1) = 11+(16*3^57)*q ∧
    shortcutStep^[104] (3^21*(8571+2^104*q)-1) = 20+3^60*q := by
  have form : 3^21*(8571+2^104*q)-1=(3^21*8571-1)+(3^21*2^104)*q := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact sub_one_add _ _ (by decide)
  rw [form]
  have all := trace_sound (lo:=11) (gain:=16*3^57) (h:=104) (x:=3^21*8571-1)
    (s:=3^21*2^104) (y:=20) (t:=3^60) (by decide +kernel) q
  have at100 := trace_sound (lo:=11) (gain:=16*3^57) (h:=100) (x:=3^21*8571-1)
    (s:=3^21*2^104) (y:=11) (t:=16*3^57) (by decide +kernel) q
  exact ⟨all.1,at100.2,all.2⟩

/-- The minimum clears 109 times the positive coordinate 4F. -/
theorem clearance109 {u q : ℕ} (phase : 3^64*u = 8571+2^104*q) :
    109*(2^85*u) < 11+(16*3^57)*q := by
  have base : 109*2^85*8571 < 3^64*11 := by decide
  have slope : 109*2^85*2^104 ≤ 3^64*(16*3^57) := by decide
  apply Nat.lt_of_mul_lt_mul_left (a:=3^64)
  calc
    3^64*(109*(2^85*u)) = 109*2^85*(8571+2^104*q) := by rw [←phase]; ring
    _ = 109*2^85*8571+(109*2^85*2^104)*q := by ring
    _ < 3^64*11+(3^64*(16*3^57))*q :=
      Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right q slope)
    _ = _ := by ring

private theorem climb {u : ℕ} (hu : 0<u) (i : ℕ) (hi : i≤85) :
    2^85*u-1 ≤ shortcutStep^[i] (2^85*u-1) := by
  have fac : 2^85*u=2^i*(2^(85-i)*u) := by
    rw [←Nat.mul_assoc,←pow_add,show i+(85-i)=85 by omega]
  rw [fac,odd_run _ _ (by positivity)]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) i)) 1

/-- The 85 odd steps and the 104 certified steps retain the starting height. -/
theorem receiver_block {F u q : ℕ} (shape : F=2^83*u)
    (phase : 3^64*u=8571+2^104*q) :
    (∀ i ≤ 189, 4*F-1 ≤ shortcutStep^[i] (4*F-1)) ∧
    shortcutStep^[189] (4*F-1) = 20+3^60*q := by
  have hu : 0<u := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    have pos : 0<8571+2^104*q := Nat.add_pos_left (by decide) _
    rw [←phase,Nat.mul_zero] at pos
    exact Nat.lt_irrefl 0 pos
  have head : 4*F-1=2^85*u-1 := by rw [shape,←Nat.mul_assoc]; rfl
  have middle : shortcutStep^[85] (4*F-1)=3^21*(8571+2^104*q)-1 := by
    rw [head,odd_run _ _ hu,←phase,←Nat.mul_assoc]
    rfl
  have safe := trace8571 q
  have room : 4*F-1 ≤ 11+(16*3^57)*q := by
    rw [head]
    have one : 2^85*u-1 ≤ 2^85*u := Nat.sub_le _ _
    have more : 2^85*u ≤ 109*(2^85*u) := Nat.le_mul_of_pos_left _ (by decide)
    exact one.trans (more.trans (Nat.le_of_lt (clearance109 phase)))
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases early : i≤85
    · rw [head]
      exact climb hu i early
    · rw [show i=(i-85)+85 by clear * - early; omega,iterate_add_apply,middle]
      exact room.trans (safe.1 (i-85) (by clear * - hi; omega))
  · rw [show 189=104+85 by decide,iterate_add_apply,middle]
    exact safe.2.2

/-- Append the receiver to any actual ordinary prefix safe for its original source. -/
theorem source_prefix {n m F u q : ℕ} (shape : F=2^83*u)
    (phase : 3^64*u=8571+2^104*q) (reach : shortcutStep^[m] n=4*F-1)
    (safe : ∀ i ≤ m, n ≤ shortcutStep^[i] n) :
    (∀ i ≤ m+189, n ≤ shortcutStep^[i] n) ∧
    shortcutStep^[m+189] n=20+3^60*q := by
  have block := receiver_block shape phase
  have start := safe m le_rfl
  rw [reach] at start
  refine ⟨?_,?_⟩
  · intro i hi
    by_cases early : i ≤ m
    · exact safe i early
    · rw [show i=(i-m)+m by clear * - early; omega,iterate_add_apply,reach]
      exact start.trans (block.1 (i-m) (by clear * - hi; omega))
  · rw [Nat.add_comm m 189,iterate_add_apply,reach]
    exact block.2

private theorem phase_coordinate {u : ℕ} (phase : 3^64*u ≡ 8571 [MOD 2^104]) :
    ∃ q, 3^64*u=8571+2^104*q := by
  change (3^64*u)%(2^104)=8571%(2^104) at phase
  rw [show 8571%(2^104)=8571 by decide] at phase
  refine ⟨(3^64*u)/(2^104),?_⟩
  calc
    3^64*u = (3^64*u)%(2^104)+2^104*((3^64*u)/(2^104)) :=
      (Nat.mod_add_div (3^64*u) (2^104)).symm
    _ = _ := by rw [phase]

private theorem odd_pos {s : ℕ} (odd : Odd s) : 0<s := by
  obtain ⟨w,hw⟩:=odd
  omega

/-- A fixed odd residue stride supplies a binary period for the landed long-odd extension. -/
private theorem period_of_odd {s : ℕ} (odd : Odd s) :
    ∃ p z : ℕ, 0<p ∧ 2^p=1+s*z := by
  have pos := odd_pos odd
  have cop : Nat.Coprime 2 s := Nat.coprime_two_left.mpr odd
  have period : 2^(Nat.totient s) ≡ 1 [MOD s] := Nat.ModEq.pow_totient cop
  have lower : 1 ≤ (2:ℕ)^(Nat.totient s) := by
    change 0 < (2:ℕ)^(Nat.totient s)
    exact Nat.pow_pos (by decide : 0 < (2:ℕ))
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' lower).mp period.symm
  exact ⟨_,z,Nat.totient_pos.mpr pos,by clear * - hz lower; omega⟩

/-- Arbitrarily large common cofactors make every source with a safe prefix to
the same receiver survive through its own binary length. The base and stride
of the incoming source may differ between sources. -/
theorem cofinal_sources {u s : ℕ} (phase : 3^64*u ≡ 8571 [MOD 2^104])
    (odd : Odd s) : ∀ N, ∃ v, N≤v ∧ ∀ n m : ℕ,
      shortcutStep^[m] n = 4*(2^83*(u+2^104*s*v))-1 →
      (∀ i ≤ m, n ≤ shortcutStep^[i] n) → Survives n := by
  obtain ⟨q,hq⟩ := phase_coordinate phase
  let x := 20+3^60*q
  let stride := 3^124*s
  have sd : Odd stride := (show Odd (3^124 : ℕ) by decide).mul odd
  have positive := odd_pos sd
  obtain ⟨p,z,pp,period⟩ := period_of_odd sd
  have many : ∀ N, ∃ v, N≤v ∧ Survives (x+stride*v) := by
    apply infinitely_many (a:=x) (b:=stride) (m:=0) (u:=x) (v:=stride)
      (start:=0) positive pp period
    · intro v; rfl
    · intro v _ i hi
      have step : i=0 := by clear * - hi; omega
      subst i; rfl
  intro N
  obtain ⟨v,large,live⟩ := many N
  refine ⟨v,large,?_⟩
  intro n m reach safe
  have shifted : 3^64*(u+2^104*s*v)=8571+2^104*(q+3^64*s*v) := by
    rw [Nat.mul_add,hq]
    ring
  have whole := source_prefix rfl shifted reach safe
  have endpoint : 20+3^60*(q+3^64*s*v)=x+stride*v := by
    dsimp only [x,stride]
    ring
  exact survives_predecessor (whole.2.trans endpoint) whole.1 live

private theorem row13_head (c : ℕ) : 1039+972*c=4*(260+243*c)-1 := by omega

/-- Check original row-13 indices a+A*v and c+C*v (the positive physical
indices are one larger). The incoming source must reach the receiver without
falling, and the receiver coordinate must have the stated base and stride. -/
def checkRow13Pair (a A c C u s m : ℕ) : Bool :=
  decide (3^64*u % (2^104)=8571 ∧ s%2=1 ∧ 260+243*c=2^83*u ∧
    243*C=2^187*s ∧ trace (615+576*a) (576*A) m (615+576*a) (576*A) =
      some (1039+972*c,972*C))

/-- The literal original row-13 occurrence and a checked pair give simultaneous
original survival and support at arbitrarily large common parameters. -/
theorem cofinal_row13_pair {useAt : ℕ → ℕ → Prop}
    (record : ∀ r : ℕ, useAt (615+576*r) (154+144*r))
    {a A c C u s m : ℕ} (checked : checkRow13Pair a A c C u s m=true) :
    ∀ N, ∃ v, N≤v ∧ ∀ r, r=a+A*v ∨ r=c+C*v →
      Survives (615+576*r) ∧
      TriplingOneFamilySourceExcision.Needed useAt (fun n => ¬Survives n) (154+144*r) := by
  obtain ⟨modulus,odd,base,stride,path⟩ := of_decide_eq_true checked
  have phase : 3^64*u ≡ 8571 [MOD 2^104] := modulus
  have os : Odd s := ⟨s/2,by clear * - odd; omega⟩
  intro N
  obtain ⟨v,large,all⟩ := cofinal_sources phase os N
  have F : 260+243*(c+C*v)=2^83*(u+2^104*s*v) := by
    calc
      260+243*(c+C*v) = (260+243*c)+(243*C)*v := by ring
      _ = _ := by rw [base,stride]; ring
  have source : (615+576*a)+576*A*v=615+576*(a+A*v) := by ring
  have upper : (1039+972*c)+(972*C)*v=4*(2^83*(u+2^104*s*v))-1 := by
    calc
      (1039+972*c)+(972*C)*v = 1039+972*(c+C*v) := by ring
      _ = 4*(260+243*(c+C*v))-1 := row13_head _
      _ = _ := by rw [F]
  have incoming := trace_sound path v
  rw [source,upper] at incoming
  have first := all _ _ incoming.2 incoming.1
  have direct := trace_sound (lo:=615) (gain:=576) (h:=4) (x:=615) (s:=576)
    (y:=1039) (t:=972) (by decide +kernel) (c+C*v)
  have head : 1039+972*(c+C*v)=4*(2^83*(u+2^104*s*v))-1 := by rw [←F]; exact row13_head _
  have second := all _ _ (direct.2.trans head) direct.1
  refine ⟨v,large,?_⟩
  intro r choice
  have live : Survives (615+576*r) := by
    rcases choice with rfl|rfl
    · exact first
    · exact second
  exact ⟨live,_,(by decide : 1<615).trans_le (Nat.le_add_right _ _),record r,fun fail => fail live⟩

/-- The first positive cell of the publisher's rich-cells construction (b=98, m=8).
Each pair records the original row-13 parameter and its affine increment. -/
def firstSourceRay : ℕ × ℕ := (0x17e190b364009180848a723efb3fa62cf7ad861b7ed95f8e3abe3914397011e7f3ef49ea7cf0f0797ffb501933118ca33ff6c082e35741761085e037d5dc2e5a99cf8a021b6414,0x19a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

def firstReceiverRay : ℕ × ℕ := (0x1160b764be214b9f584a51f648a0232b092bda80d44af3fbb617cfb916b1c118b2d2c081265c65cf8703dde0b9c5f22b92a9e976523e12095b859d8a9ddc2e5a99cf8a021b6414,0x12a64e35a92f57adc2c543f47a11163b1e2b64c863e156b7c4114e7ca6be79c399d9adfea213d0a76e6b8c54141c27c80000000000000000000000000000000000000000000000)

private def firstOddCoordinate : ℕ × ℕ := (0x20fd9c2940f33590819d17998de002c3b36940d093064b2fdbb1345961157494e37c19752ed36947fa515738a0adc9beb86e9136a021d63dc3bfa91527b,0x2367b879df2fe073dfc27f021fbc70343b4661546d9dcaa0de38db00a48d9b295613405167b19e1ddba02c679e2d7385b)

/-- Both literal row-13 source orbits survive on an unbounded common sequence
in the first rich cell. Only the original table occurrence is a hypothesis. -/
theorem first_cell {useAt : ℕ → ℕ → Prop}
    (record : ∀ r : ℕ, useAt (615+576*r) (154+144*r)) :
    ∀ N, ∃ v, N≤v ∧ ∀ r, r=firstSourceRay.1+firstSourceRay.2*v ∨
      r=firstReceiverRay.1+firstReceiverRay.2*v →
      Survives (615+576*r) ∧
      TriplingOneFamilySourceExcision.Needed useAt (fun n => ¬Survives n) (154+144*r) :=
  cofinal_row13_pair record (u:=firstOddCoordinate.1) (s:=firstOddCoordinate.2) (m:=369)
    (by decide +kernel)

/-- The two literal source orbits in the first cell satisfy the original
binary-horizon test on a common unbounded sequence, independently of useAt. -/
theorem first_cell_survival : ∀ N, ∃ v, N≤v ∧
    Survives (615+576*(firstSourceRay.1+firstSourceRay.2*v)) ∧
    Survives (615+576*(firstReceiverRay.1+firstReceiverRay.2*v)) := by
  intro N
  obtain ⟨v,large,live⟩ := first_cell (useAt:=fun _ _ => True) (fun _ => trivial) N
  exact ⟨v,large,(live _ (Or.inl rfl)).1,(live _ (Or.inr rfl)).1⟩

#print axioms trace8571
#print axioms clearance109
#print axioms receiver_block
#print axioms source_prefix
#print axioms cofinal_sources
#print axioms cofinal_row13_pair
#print axioms first_cell
#print axioms first_cell_survival

end CollatzConjecture.TriplingOriginal214Receiver83Source
