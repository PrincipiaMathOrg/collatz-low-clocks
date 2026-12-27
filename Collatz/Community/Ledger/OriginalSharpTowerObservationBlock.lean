import Collatz.Community.Ledger.OriginalOddTowerObservationBlock
import Collatz.Community.Ledger.OriginalSharpTowerReference

/-! # Complete dyadic blocks at the first excluded fee

The upper ternary address can be imposed at every index while preserving
the full odd run, original sparse source and binary observation horizon.
-/
namespace CollatzConjecture.OriginalSharpTowerObservationBlock

open OriginalSharpTowerReference (Pulse initialNum)
open OriginalOddTowerObservationBlock (anchor depth precision head_line)
open OriginalSinglePairReduction (upper)
open OriginalSharedTowerInputs (Physical)
open OriginalRowZeroInheritedCallback (rowSource)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private source_live lower_live from Collatz.Community.Ledger.OriginalSharedTowerInputs
open private anchor_eq from Collatz.Community.Ledger.OriginalOddTowerObservationBlock
local notation "T" => shortcutStep
set_option Elab.async false

private theorem choose_phase (d : ℕ) : ∃ a, Pulse d a := by
  obtain ⟨a,_,choose⟩:=linear_class (p:=3^d) (a:=2^82) (b:=25*2^69) (t:=1048579*3^50)
    (by positivity) ((by decide : Nat.Coprime 3 2).pow d 82)
  refine ⟨a,?_⟩
  unfold Pulse
  rw [show 2^69*(8192*a+25)=25*2^69+2^82*a by ring]
  exact (choose a).mpr Nat.ModEq.rfl

private theorem move {a d B : ℕ} (h : Pulse d a) (near : B ≡ a [MOD 3^d]) : Pulse d B :=
  (((near.mul_left 8192).add_right 25).mul_left (2^69)).trans h

private theorem nine {a d : ℕ} (h : Pulse d a) (deep : 2 ≤ d) : a%9=1 := by
  have low : 2^69*(8192*a+25) ≡ 0 [MOD 9] := (h.of_dvd (pow_dvd_pow 3 deep)).trans (by decide +kernel)
  have dv:=(by decide +kernel : Nat.Coprime 9 (2^69)).dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp low)
  omega

private theorem initial {B d : ℕ} (h : Pulse d B) (pos : 0<B) :
    2^82*upper B ≡ initialNum [MOD 3^(d+2)] := by
  have lifted:=h.mul_left' 9
  have line : 9*(2^69*(8192*B+25))=2^82*upper B+8417*2^69 := by unfold upper;omega
  rw [show 9*3^d=3^(d+2) by rw [pow_add];ring,line,
    show 9*(1048579*3^50)=initialNum+8417*2^69 by decide +kernel] at lifted
  exact Nat.ModEq.add_right_cancel' _ lifted

structure Placed (m B : ℕ) : Prop where
  scale : 200 ≤ m
  floor : 2^(1000*m) ≤ B
  bits : B.log2+1 ≤ 1251*m
  physical : Physical B
  pulse : Pulse (precision m) B
  tail : 2^(depth m)∣anchor B+1

theorem Placed.mass {m B : ℕ} (p : Placed m B) : 3^50∣8192*B+25 ∧ ¬3^51∣8192*B+25 := by
  have scale:=p.scale
  have deep : 51 ≤ precision m := by dsimp only [precision];omega
  have h:=p.pulse.of_dvd (pow_dvd_pow 3 deep)
  have lo:=Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (pow_dvd_pow 3 (by decide : 50 ≤ 51))).trans
    (by decide +kernel : 1048579*3^50 ≡ 0 [MOD 3^50]))
  refine ⟨((by decide : Nat.Coprime 3 2).pow 50 69).dvd_of_dvd_mul_left lo,?_⟩
  intro more
  have impossible:=h.symm.trans (Nat.modEq_zero_iff_dvd.mpr (more.mul_left (2^69)))
  exact (by decide +kernel : ¬3^51∣1048579*3^50) (Nat.modEq_zero_iff_dvd.mp impossible)

theorem Placed.aligned {m B : ℕ} (p : Placed m B) : 2^14∣729*B+166 := by
  rw [←head_line p.physical.binary]
  exact (((pow_dvd_pow 2 (by dsimp only [depth];omega : 14 ≤ depth m)).trans p.tail).mul_left 128)

structure Block (m A : ℕ) : Prop where
  large : 2^(1000*m) ≤ A
  initial : 2^82*upper A ≡ initialNum [MOD 3^(10*m+1)]
  points : ∀ t<count m, Placed m (A+stride m*t)

/-- The binary placement is independent of the ternary origin. -/
theorem block {m : ℕ} (big : 200 ≤ m) : ∃ A, Block m A := by
  obtain ⟨a,pulse⟩:=choose_phase (precision m)
  have deep : 2 ≤ precision m := by dsimp only [precision];omega
  obtain ⟨A,floor,near,positions⟩:=OriginalVariableBinaryTerminalBlock.arrange 7 106 a m
    (by decide) (by decide) (by omega) (by omega)
  refine ⟨A,floor,?_,?_⟩
  · rw [show 10*m+1=precision m+2 by dsimp only [precision];omega]
    exact initial (move pulse near) ((by positivity : 0<2^(1000*m)).trans_le floor)
  · intro t ht
    let B:=A+stride m*t
    obtain ⟨size,phase,address,tail⟩:=positions t ht
    have base : 2^(1000*m) ≤ B := floor.trans (Nat.le_add_right ..)
    have low : 154 ≤ B := (by decide : 154 ≤ 2^8).trans
      ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 8 ≤ 1000*m)).trans base)
    have binary : B%128=106 := phase
    have profile : B%144=10 := by
      have nines : B%9=1 := Eq.trans (address.of_dvd (pow_dvd_pow 3 deep)) (nine pulse deep)
      omega
    have cap : B.log2+1 ≤ 1251*m := (Nat.log2_lt (by omega : B≠0)).mpr size
    have run : 2^(1000*m+102)∣T^[9] (rowSource B)+1 := by
      simpa only [show 1000*m+109-7=1000*m+102 by omega] using tail
    refine ⟨big,base,cap,⟨low,binary,profile,source_live low binary size run,lower_live binary cap run⟩,
      move pulse address,?_⟩
    simpa only [anchor_eq,depth] using run

noncomputable def origin (m : ℕ) := if h : 200 ≤ m then Classical.choose (block h) else 0

theorem spec {m : ℕ} (big : 200 ≤ m) : Block m (origin m) := by
  simpa only [origin,dite_eq_left big] using Classical.choose_spec (block big)

#print axioms spec
end CollatzConjecture.OriginalSharpTowerObservationBlock
