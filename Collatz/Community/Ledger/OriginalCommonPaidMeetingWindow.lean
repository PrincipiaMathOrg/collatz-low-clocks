import Collatz.Community.Ledger.OriginalMeetingHalvingExtension
import Collatz.Community.Ledger.OriginalSharedCrestDiscount

/-! # A single smaller start for both arms at a prescribed first meeting time

The normalized common state is between four and eight times the parent.
Its long odd run can therefore finance a smaller representative at any
fixed price. The cofactor phase may vary with the meeting word and with
the scale. Uniform exclusion of upper arrivals leaves an admissible index.
-/
namespace CollatzConjecture.OriginalCommonPaidMeetingWindow

open Function Filter FullHorizonOccupancy
open OriginalExactClockRealization (WordAt)
open OriginalRelativeMeetingWindow (Exact)
open OriginalSharedCrestDiscount (Gap)
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalSinglePairReduction (upper)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidDiophantine (CZRational23)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 380000
set_option maxRecDepth 10000

def Common (F H q B r : ℕ) : Prop :=
  ∃ y > 0, ∃ i j, F*y ≤ B ∧ 2^q ∣ y+1 ∧ q ≤ j ∧ j+r+H ≤ i ∧
    T^[i] B=T^[j] y ∧ T^[i] (upper B)=T^[j] y

private theorem reserve {h m : ℕ} (enough : 441*m ≤ h) : 2^(h+252*m) ≤ 3^h := by
  let w:=h-441*m
  have split : h=7*(63*m)+w := by dsimp only [w];omega
  have exp : h+252*m=11*(63*m)+w := by dsimp only [w];omega
  calc
    2^(h+252*m)= (2^11)^(63*m)*2^w := by rw [exp,pow_add,pow_mul]
    _ ≤ (3^7)^(63*m)*3^w := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide : 2^11 ≤ 3^7) _) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
    _ = 3^h := by rw [←pow_mul,←pow_add,←split]

theorem at_scale {m r F H q s : ℕ} (g : Gap s)
    (good : OriginalUniformResidualClass.Good (2^g.clock) m) (big : 2000+s+q+g.start ≤ m)
    (lo : 314*m ≤ r) (hi : r < 314*(m+1)) (fund : 8*F ≤ 2^s) (adv : H ≤ s) (word : WordAt r) :
    ∃ B, S B ∧ Residual4 B ∧ Exact B r ∧ Common F H q B r := by
  obtain ⟨b,bp,bs,mod16,words⟩:=word
  let e:=OriginalMeetingHalvingExtension.extra r b
  let f:=r+e
  let h:=1000*m+109-f
  obtain ⟨c,cp,cs,cb,width,sites,_⟩:=OriginalMeetingHalvingExtension.cylinder bp bs words
  change 3*(f+2) ≤ 5*r at width
  have bound : f ≤ 530*m := by clear * - width hi big;omega
  have split : f+h=1000*m+109 := by dsimp only [h];omega
  have height : 441*m ≤ h := by clear * - split bound;omega
  have room : s < h := by clear * - big height;omega
  have huge:=OriginalExactClockRealization.clock_bound (by omega) lo hi
  obtain ⟨A,floor,near,rows⟩:=OriginalVariableBinaryTerminalBlock.arrange f c 10 m cp cs
    (by omega) (by omega)
  have ap : 0 < A := (by positivity : 0 < (2:ℕ)^(1000*m)).trans_le floor
  have many : 0 < count m := (by positivity : 0 < (2:ℕ)^(200*m)).trans_le
    (WidePaidEnumeration.count_lower (by omega))
  have div : 2^h ∣ T^[f+2] (rowSource A)+1 := by
    simpa only [Nat.mul_zero,Nat.add_zero] using (rows 0 many).2.2.2
  obtain ⟨v,K,unit,cofactor⟩:=OriginalSharedCrestDiscount.cofactors ap split div
  obtain ⟨a,small,phase⟩:=OriginalSharedCrestDiscount.select g h v K unit
  obtain ⟨t,inside,address,no⟩:=good A floor near a small
  let B:=A+stride m*t
  let w:=v+K*t
  obtain ⟨maxval,binary,ternary,tail⟩:=rows t inside
  have p:=sites B binary
  have baseB : 2^(1000*m) ≤ B := floor.trans (Nat.le_add_right ..)
  have large : 154 ≤ B := (by decide : 154 ≤ 2^8).trans
    ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 8 ≤ 1000*m)).trans baseB)
  have pos : 0 < B := (by decide : 0 < 154).trans_le large
  have cap : B.log2+1 ≤ 1251*m := (Nat.log2_lt pos.ne').mpr maxval
  have lb : 1000*m ≤ B.log2 := (Nat.le_log2 pos.ne').mpr baseB
  have four : 4 ≤ r := by clear * - lo big;omega
  have binary0 : B ≡ b [MOD 2^r] := (binary.of_dvd (pow_dvd_pow 2 (Nat.le_add_right r e))).trans cb
  have digits : B%16=10 := Eq.trans (binary0.of_dvd (pow_dvd_pow 2 four)) mod16
  have trits : B%9=1 := ternary.of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ 10*m-1))
  have profile : B%144=10 := by clear * - trits digits;omega
  have raw : 0 < rowSource B := by unfold rowSource;omega
  have maxRaw : rowSource B < 2^(1251*m+2) := by
    rw [pow_add 2 (1251*m) 2];unfold rowSource
    change B < 2^(1251*m) at maxval
    omega
  have bits := (Nat.log2_lt raw.ne').mpr maxRaw
  have live : Live (rowSource B) := ⟨raw,full_horizon_of_odd_tail (C:=252*m)
    raw p.head tail (by clear * - bits split;omega) (reserve height)⟩
  have old:=(live_iff_drops raw).mp live
  rw [←size_pos raw] at old
  have hugeB:=huge.trans_le baseB
  have exactTime : Exact B r := ⟨⟨by clear * - lb big hi;omega,by clear * - cap lo;omega⟩,
    OriginalRelativeMeetingWindow.first hugeB p.original⟩
  refine ⟨B,membership large profile old,
    OriginalJointReturnResidual.scaled large le_rfl profile old cap (D:=0) (by omega) rfl no,exactTime,?_⟩
  have head : T^[f] B+1=2^h*w := by
    rw [←show T^[f+2] (rowSource B)=T^[f] B from p.raw]
    exact cofactor t
  have wp : 0 < w := by
    by_contra! z
    rw [show w=0 by omega,Nat.mul_zero] at head
    omega
  have start : g.start ≤ 3^(h-s)*w := calc
    g.start ≤ h-s := by clear * - big height;omega
    _ ≤ 2^(h-s) := Nat.lt_two_pow_self.le
    _ ≤ 3^(h-s) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.le_mul_of_pos_right _ wp
  have modest : 3^r ≤ B := (Nat.pow_le_pow_right (by decide : 0 < 3) (show r ≤ 2*r by omega)).trans
    (by clear * - hugeB;omega)
  obtain ⟨y,yp,price,form,hit⟩:=OriginalSharedCrestDiscount.payer g wp room fund head (p.ceiling modest) (phase t address) start
  have wideq : q ≤ h-s := by clear * - big height;omega
  have divq : 2^q ∣ y+1 := form ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 wideq) w
  refine ⟨y,yp,g.clock+h+f,g.clock+(h-s),price,divq,by omega,by dsimp only [f];clear * - adv room;omega,?_,?_⟩
  · rw [iterate_add_apply T (g.clock+h) f];exact hit.symm
  · rw [iterate_add_apply T (g.clock+h) f,←show T^[f] B=T^[f] (upper B) from p.upper]
    exact hit.symm

theorem eventually_paid (cz : CZRational23) (F H q : ℕ) :
    ∀ᶠ r in atTop, WordAt r → ∃ B, S B ∧ Residual4 B ∧ Exact B r ∧ Common F H q B r := by
  let s:=F+H+3
  obtain ⟨g⟩:=OriginalSharedCrestDiscount.exists_gap s
  obtain ⟨N,late⟩:=eventually_atTop.1 (OriginalUniformResidualClass.uniform cz (2^g.clock) (by positivity))
  filter_upwards [eventually_ge_atTop (314*(N+2000+s+q+g.start))] with r after
  intro word
  let m:=r/314
  have big : 2000+s+q+g.start ≤ m := by dsimp only [m];omega
  have ready : N ≤ m := by dsimp only [m];omega
  have fund : 8*F ≤ 2^s := calc
    8*F ≤ 2^3*2^F := Nat.mul_le_mul_left 8 Nat.lt_two_pow_self.le
    _ = 2^(3+F) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [s];omega)
  exact at_scale g (late m ready) big (Nat.mul_div_le r 314)
    (by dsimp only [m];omega) fund (by dsimp only [s];omega) word

#print axioms at_scale
#print axioms eventually_paid
end CollatzConjecture.OriginalCommonPaidMeetingWindow
