import Collatz.Community.Ledger.OriginalDyadicFiftyPlacement
import Collatz.Community.Ledger.OriginalOddTowerContactWindow

/-! # Full binary alignment on the physical height-50 blocks

The parent simultaneously carries the upper ternary address and over a
thousand times the block scale in ordinary odd steps after clock seven.
-/
namespace CollatzConjecture.OriginalOddTowerObservationBlock
open Function
open OriginalSinglePairReduction (upper)
open OriginalDyadicFiftyPlacement (Pulse)
open OriginalDyadicFourthPriceBarrier (initialNum)
open OriginalSharedTowerInputs (Physical)
open OriginalRowZeroInheritedCallback (rowSource source_upper)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private source_live lower_live raw_line from Collatz.Community.Ledger.OriginalSharedTowerInputs
open private residue nine transport initial height from Collatz.Community.Ledger.OriginalDyadicFiftyPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 1600000

abbrev anchor (B : ℕ) := T^[7] (upper B)
abbrev depth (m : ℕ) := 1000*m+102
abbrev precision (m : ℕ) := 10*m-1

private theorem anchor_eq (B : ℕ) : anchor B=T^[9] (rowSource B) := by
  unfold anchor;rw [←source_upper B,←iterate_add_apply]

theorem head_line {B : ℕ} (phase : B%128=106) : 128*(anchor B+1)=729*B+166 := by
  rw [anchor_eq,raw_line phase]

theorem head_odds {B : ℕ} (phase : B%128=106) : shortcutOddCount 7 (upper B)=4 := by
  let t:=B/128
  have line : upper B=953+2^7*(9*t) := by dsimp only [upper,t];omega
  rw [line,shortcutOddCount_add_pow];decide +kernel

theorem tail_line {B h : ℕ} (phase : B%128=106) (bits : 2^h∣anchor B+1) :
    2^(7+h)*(T^[h] (anchor B)+1)=3^h*(729*B+166) := by
  obtain ⟨u,up,start,top⟩:=OriginalOddTowerContactWindow.tower bits
  have pos : 0<3^h*u := by positivity
  have extent : anchor B+1=2^h*u := by
    rw [start,Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))]
  rw [top,Nat.sub_add_cancel pos,←head_line phase,extent,pow_add];ring

structure Placed (m B : ℕ) : Prop where
  scale : 200 ≤ m
  floor : 2^(1000*m) ≤ B
  bits : B.log2+1 ≤ 1251*m
  physical : Physical B
  pulse : Pulse (precision m) B
  tail : 2^(depth m)∣anchor B+1

theorem Placed.mass {m B : ℕ} (p : Placed m B) : 3^50∣8192*B+25 ∧ ¬3^51∣8192*B+25 := by
  have scale:=p.scale
  exact height p.pulse (by dsimp only [precision];omega)

theorem Placed.aligned {m B : ℕ} (p : Placed m B) : 2^14∣729*B+166 := by
  rw [←head_line p.physical.binary]
  exact (((pow_dvd_pow 2 (by dsimp only [depth];omega : 14 ≤ depth m)).trans p.tail).mul_left 128)

structure Block (m A : ℕ) : Prop where
  large : 2^(1000*m) ≤ A
  initial : 2^66*upper A ≡ initialNum [MOD 3^(10*m+1)]
  points : ∀ t<count m, Placed m (A+stride m*t)

theorem block {m : ℕ} (big : 200 ≤ m) : ∃ A, Block m A := by
  obtain ⟨a,pulse⟩:=residue (precision m)
  have deep : 2 ≤ precision m := by dsimp only [precision];omega
  have admit:=nine pulse deep
  obtain ⟨A,floor,near,positions⟩:=OriginalVariableBinaryTerminalBlock.arrange 7 106 a m
    (by decide) (by decide) (by omega) (by omega)
  refine ⟨A,floor,?_,?_⟩
  · rw [show 10*m+1=precision m+2 by dsimp only [precision];omega]
    exact initial (transport pulse near) ((by positivity : 0<2^(1000*m)).trans_le floor)
  · intro t ht
    let B:=A+stride m*t
    obtain ⟨size,phase,address,tail⟩:=positions t ht
    have base : 2^(1000*m) ≤ B := floor.trans (Nat.le_add_right ..)
    have low : 154 ≤ B := (by decide : 154 ≤ 2^8).trans
      ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 8 ≤ 1000*m)).trans base)
    have binary : B%128=106 := phase
    have profile : B%144=10 := by
      have nines : B%9=1 := Eq.trans (address.of_dvd (pow_dvd_pow 3 deep)) admit
      omega
    have cap : B.log2+1 ≤ 1251*m := (Nat.log2_lt (by omega : B≠0)).mpr size
    have run : 2^(1000*m+102)∣T^[9] (rowSource B)+1 := by
      simpa only [show 1000*m+109-7=1000*m+102 by omega] using tail
    refine ⟨big,base,cap,⟨low,binary,profile,source_live low binary size run,lower_live binary cap run⟩,
      transport pulse address,?_⟩
    simpa only [anchor_eq,depth] using run

noncomputable def origin (m : ℕ) := if h : 200 ≤ m then Classical.choose (block h) else 0

theorem spec {m : ℕ} (big : 200 ≤ m) : Block m (origin m) := by
  simpa only [origin,dite_eq_left big] using Classical.choose_spec (block big)

#print axioms tail_line
#print axioms spec
end CollatzConjecture.OriginalOddTowerObservationBlock
