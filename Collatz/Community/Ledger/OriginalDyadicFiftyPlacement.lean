import Collatz.Community.Ledger.OriginalDyadicPaidBlock
import Collatz.Community.Ledger.OriginalDyadicFourthPriceBarrier

/-! # Complete physical blocks with simultaneous upper price exclusion

The congruence fixes the exact common-tower height at 50. It leaves
two extra ternary digits at the initial upper and five at its fourth
iterate. Every paid incoming contact with any of these first five
states must use more than ten times the scale in odd steps.
-/
namespace CollatzConjecture.OriginalDyadicFiftyPlacement

open Function
open OriginalSinglePairReduction (upper)
open OriginalSharedTowerInputs (Physical)
open OriginalDyadicFourthPriceBarrier (initialNum fourthNum anchor fee)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 1800000

def Pulse (d B : ℕ) : Prop := 2^53*(8192*B+25) ≡ 19*3^50 [MOD 3^d]

private theorem residue (d : ℕ) : ∃ a,Pulse d a := by
  obtain ⟨r,_,sol⟩:=linear_class (p:=3^d) (a:=2^66) (b:=25*2^53) (t:=19*3^50)
    (by positivity) ((by decide : Nat.Coprime 3 2).pow d 66)
  refine ⟨r,?_⟩
  unfold Pulse
  rw [show 2^53*(8192*r+25)=25*2^53+2^66*r by ring]
  exact (sol r).mpr Nat.ModEq.rfl

private theorem nine {d B : ℕ} (h : Pulse d B) (deep : 2≤d) : B%9=1 := by
  have zero : 2^53*(8192*B+25) ≡ 0 [MOD 9] :=
    (h.of_dvd (pow_dvd_pow 3 deep)).trans (by decide +kernel)
  have div : 9∣8192*B+25 :=
    (by decide +kernel : Nat.Coprime 9 (2^53)).dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp zero)
  clear h zero deep
  omega

private theorem transport {a d B : ℕ} (root : Pulse d a) (near : B ≡ a [MOD 3^d]) : Pulse d B :=
  (((near.mul_left 8192).add_right 25).mul_left (2^53)).trans root

private theorem height {d B : ℕ} (h : Pulse d B) (deep : 51≤d) :
    3^50∣8192*B+25 ∧ ¬3^51∣8192*B+25 := by
  have phase:=h.of_dvd (pow_dvd_pow 3 deep)
  have low:=Nat.modEq_zero_iff_dvd.mp ((phase.of_dvd (pow_dvd_pow 3 (by decide : 50≤51))).trans
    (by decide +kernel : 19*3^50 ≡ 0 [MOD 3^50]))
  refine ⟨((by decide : Nat.Coprime 3 2).pow 50 53).dvd_of_dvd_mul_left low,?_⟩
  intro more
  have bad:=phase.symm.trans (Nat.modEq_zero_iff_dvd.mpr (more.mul_left (2^53)))
  exact (by decide +kernel : ¬3^51∣19*3^50) (Nat.modEq_zero_iff_dvd.mp bad)

private theorem initial {d B : ℕ} (h : Pulse d B) (pos : 0<B) :
    2^66*upper B ≡ initialNum [MOD 3^(d+2)] := by
  have lifted:=h.mul_left' 9
  have mult : 9*3^d=3^(d+2) := by rw [pow_add];ring
  have line : upper B+1=9*B := by unfold upper;omega
  have lhs : 9*(2^53*(8192*B+25))=2^66*upper B+8417*2^53 := by
    clear h lifted mult
    omega
  rw [mult,lhs,show 9*(19*3^50)=initialNum+8417*2^53 by decide +kernel] at lifted
  exact Nat.ModEq.add_right_cancel' _ lifted

private theorem fourth {d B : ℕ} (h : Pulse d B) (binary : B%128=106) :
    2^70*T^[4] (upper B) ≡ fourthNum [MOD 3^(d+5)] := by
  have lifted:=(h.mul_left' 243).add_right (10309*2^53)
  have mult : 243*3^d=3^(d+5) := by rw [pow_add];ring
  have eqn:=OriginalDyadicFourthPriceBarrier.fourth_line binary
  have lhs : 243*(2^53*(8192*B+25))+10309*2^53=2^70*T^[4] (upper B) := by
    clear h lifted mult
    omega
  rwa [mult,lhs] at lifted

def Expensive (m B : ℕ) : Prop := ∀ {y j s : ℕ}, s≤4 → 0<y → fee*y≤B →
  T^[j] y=T^[s] (upper B) → 10*m<shortcutOddCount j y

structure Block (m A : ℕ) : Prop where
  large : 2^(1000*m)≤A
  initial : 2^66*upper A ≡ initialNum [MOD 3^(10*m+1)]
  points : ∀ t<count m, let B:=A+stride m*t
    B.log2+1≤1251*m ∧ Physical B ∧ 2^14∣729*B+166 ∧
    (3^50∣8192*B+25 ∧ ¬3^51∣8192*B+25) ∧ Expensive m B

theorem block {m : ℕ} (big : 200 ≤ m) : ∃ A,Block m A := by
  let d:=10*m-1
  obtain ⟨a,pulse⟩:=residue d
  have deep : 72≤d := by dsimp only [d];omega
  obtain ⟨A,floor,near,points⟩:=OriginalDyadicPaidBlock.place a m (nine pulse (by omega)) big
  refine ⟨A,floor,?_,?_⟩
  · rw [show 10*m+1=d+2 by dsimp only [d];omega]
    exact initial (transport pulse near) ((by positivity : 0<2^(1000*m)).trans_le floor)
  · intro t ht
    obtain ⟨size,ph,binary,tern⟩:=points t ht
    let B:=A+stride m*t
    have hp : Pulse d B := transport pulse tern
    have addr:=fourth hp ph.binary
    rw [show d+5=10*m+4 by dsimp only [d];omega] at addr
    have wide : anchor≤B :=
      (by decide +kernel : anchor≤2^113).trans
        ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 113≤1000*m)).trans
          (floor.trans (Nat.le_add_right ..)))
    refine ⟨size,ph,binary,height hp (by omega),?_⟩
    exact fun scope yp price hit=>OriginalDyadicFourthPriceBarrier.first_five wide ph.binary
      (by omega) addr scope yp price hit

noncomputable def origin (m : ℕ) := if h : 200 ≤ m then Classical.choose (block h) else 0

theorem spec {m : ℕ} (h : 200 ≤ m) : Block m (origin m) := by
  simpa only [origin,dite_eq_left h] using Classical.choose_spec (block h)

#print axioms spec
end CollatzConjecture.OriginalDyadicFiftyPlacement
