import Collatz.Community.Ledger.OriginalSharedTowerInputs
import Collatz.Community.Ledger.OriginalDyadicWordClearance

/-! # A complete physical block at the positive dyadic upper reference

The parent residue may depend on the scale. Every index retains the two
original bit-horizon bounds, the exact shared-tower height 51, and the
upper congruence used by the short-word count.
-/
namespace CollatzConjecture.OriginalDyadicPaidBlock
open Function Filter
open OriginalSinglePairReduction (upper)
open OriginalSharedTowerInputs (Physical)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalDyadicWordClearance (numerator)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private source_live lower_live raw_line from Collatz.Community.Ledger.OriginalSharedTowerInputs
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 1600000

def Pulse (d P : ℕ) : Prop := 2^51*(8192*P+25) ≡ 3^51 [MOD 3^d]

private theorem choose_residue (d : ℕ) : ∃ a,Pulse d a := by
  obtain ⟨r,_,choose⟩:=linear_class (p:=3^d) (a:=2^64) (b:=25*2^51) (t:=3^51)
    (by positivity) ((by decide : Nat.Coprime 3 2).pow d 64)
  refine ⟨r,?_⟩
  have form : 2^51*(8192*r+25)=25*2^51+2^64*r := by ring
  unfold Pulse
  rw [form]
  exact (choose r).mpr Nat.ModEq.rfl

theorem Pulse.nine {d P : ℕ} (h : Pulse d P) (deep : 2 ≤ d) : P%9=1 := by
  have zero : 2^51*(8192*P+25) ≡ 0 [MOD 9] :=
    (h.of_dvd (pow_dvd_pow 3 deep)).trans (by decide +kernel)
  have div : 9 ∣ 8192*P+25 :=
    (by decide +kernel : Nat.Coprime 9 (2^51)).dvd_of_dvd_mul_left (Nat.modEq_zero_iff_dvd.mp zero)
  clear zero h deep
  omega

theorem Pulse.transport {a d P : ℕ} (h : Pulse d a) (near : P ≡ a [MOD 3^d]) : Pulse d P :=
  ((((near.mul_left 8192).add_right 25).mul_left (2^51))).trans h

theorem Pulse.upper_phase {d P : ℕ} (h : Pulse d P) (pos : 0<P) :
    2^64*upper P ≡ numerator [MOD 3^(d+2)] := by
  have nine:=h.mul_left' 9
  have m : 9*3^d=3^(d+2) := by rw [pow_add];ring
  have u : upper P+1=9*P := by unfold upper;omega
  have balanced : 9*(2^51*(8192*P+25))=2^64*upper P+8417*2^51 := by
    clear nine h m
    omega
  rw [m,balanced,show 9*(3:ℕ)^51=numerator+8417*2^51 by decide +kernel] at nine
  exact Nat.ModEq.add_right_cancel' _ nine

theorem Pulse.exact {d P : ℕ} (h : Pulse d P) (deep : 52 ≤ d) :
    3^51∣8192*P+25 ∧ ¬3^52∣8192*P+25 := by
  have phase:=h.of_dvd (pow_dvd_pow 3 deep)
  have low:=Nat.modEq_zero_iff_dvd.mp ((phase.of_dvd (pow_dvd_pow 3 (by decide : 51≤52))).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (3^51))))
  refine ⟨((by decide : Nat.Coprime 3 2).pow 51 51).dvd_of_dvd_mul_left low,?_⟩
  intro more
  have impossible:=phase.symm.trans (Nat.modEq_zero_iff_dvd.mpr (more.mul_left (2^51)))
  exact (by decide +kernel : ¬3^52∣3^51) (Nat.modEq_zero_iff_dvd.mp impossible)

/-- A scale-uniform choice of intercept, valid for every ternary
residue admitted by row zero. -/
theorem place (a m : ℕ) (admit : a%9=1) (big : 200 ≤ m) :
    ∃ A,2^(1000*m) ≤ A ∧ A ≡ a [MOD 3^(10*m-1)] ∧ ∀ t<count m, let B:=A+stride m*t
      B.log2+1 ≤ 1251*m ∧ Physical B ∧ 2^14∣729*B+166 ∧ B ≡ a [MOD 3^(10*m-1)] := by
  obtain ⟨A,floor,near,positions⟩:=OriginalVariableBinaryTerminalBlock.arrange 7 106 a m
    (by decide) (by decide) (by omega) (by omega)
  refine ⟨A,floor,near,?_⟩
  intro t ht
  let B:=A+stride m*t
  obtain ⟨size,phase,address,tail⟩:=positions t ht
  have lb : 154 ≤ B := (by decide : 154 ≤ 2^8).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 8 ≤ 1000*m)).trans (floor.trans (Nat.le_add_right ..)))
  have bin : B%128=106 := phase
  have profile : B%144=10 := by
    have nine : B%9=1 := Eq.trans (address.of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ 10*m-1))) admit
    omega
  have cap : B.log2+1 ≤ 1251*m := (Nat.log2_lt (by omega : B≠0)).mpr size
  have run : 2^(1000*m+102)∣T^[9] (rowSource B)+1 := by
    simpa only [show 1000*m+109-7=1000*m+102 by omega] using tail
  have dyadic : 2^14∣729*B+166 := by
    rw [←raw_line bin]
    exact (((pow_dvd_pow 2 (by omega : 14 ≤ 1000*m+102)).trans run).mul_left 128)
  exact ⟨cap,⟨lb,bin,profile,source_live lb bin size run,lower_live bin cap run⟩,dyadic,address⟩

def Block (m A : ℕ) := 2^(1000*m) ≤ A ∧
  2^64*upper A ≡ numerator [MOD 3^(10*m+1)] ∧ ∀ t<count m, let P:=A+stride m*t
    P.log2+1 ≤ 1251*m ∧ Physical P ∧ 2^14∣729*P+166 ∧
    2^64*upper P ≡ numerator [MOD 3^(10*m+1)] ∧ 3^51∣8192*P+25 ∧ ¬3^52∣8192*P+25

theorem block {m : ℕ} (big : 200 ≤ m) : ∃ A,Block m A := by
  let d:=10*m-1
  obtain ⟨a,pulse⟩:=choose_residue d
  have deep : 52 ≤ d := by dsimp only [d];omega
  have digits : d+2=10*m+1 := by dsimp only [d];omega
  obtain ⟨A,floor,near,positions⟩:=place a m (Pulse.nine pulse (by omega)) big
  have pos : 0<A := (by positivity : 0<2^(1000*m)).trans_le floor
  refine ⟨A,floor,?_,?_⟩
  · rw [←digits]
    exact Pulse.upper_phase (Pulse.transport pulse near) pos
  intro t ht
  obtain ⟨cap,physical,dyadic,tern⟩:=positions t ht
  have actual:=Pulse.transport pulse tern
  refine ⟨cap,physical,dyadic,?_,Pulse.exact actual deep⟩
  rw [←digits]
  exact Pulse.upper_phase actual ((by decide : 0<154).trans_le physical.large)

noncomputable def origin (m : ℕ) : ℕ := if h : 200 ≤ m then Classical.choose (block h) else 0

theorem spec {m : ℕ} (big : 200 ≤ m) : Block m (origin m) := by
  simpa only [origin,dite_eq_left big] using Classical.choose_spec (block big)

#print axioms place
#print axioms spec
end CollatzConjecture.OriginalDyadicPaidBlock
