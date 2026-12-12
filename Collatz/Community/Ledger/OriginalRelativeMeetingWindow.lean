import Collatz.Community.Ledger.OriginalRepeatingMeetingResidual
import Collatz.Community.Ledger.OriginalRepeatingMeetingExact
import Collatz.Community.Ledger.OriginalVariableBinaryTerminalBlock

/-! # Placing a growing first meeting at a fixed fraction of input length

A live binary word of length 328k+301 can be placed at scales with
k=floor(23m/24). On the resulting physical parents its meeting clock
lies between one quarter and one third of the bit length. A power
bound rules out every competing pair of independent clocks of smaller
or equal total length.
-/
namespace CollatzConjecture.OriginalRelativeMeetingWindow

open Filter Function FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalSinglePairReduction (upper)
open OriginalCenteredReturnFamily (Block)
open OriginalTwelveJointResidual (NoUpper)
open WidePaidDiophantine (CZRational23)
open WidePaidProgression (stride)
open TriplingMersenneSupport (S)
open TriplingFullHorizonResidual (Residual4)
open private gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
open private transient free from Collatz.Community.Ledger.OriginalRepeatingMeetingResidual
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

structure Prefix (r B : ℕ) : Prop where
  head : ∀ i≤r+2,rowSource B≤T^[i] (rowSource B)
  meet : T^[r] B=T^[r] (upper B)
  apart : T^[r-1] B≠T^[r-1] (upper B)

def Words : Prop := ∀ k : ℕ, let r:=328*k+301
  ∃ b>0,b<2^r ∧ b%16=10 ∧ ∀ B, B ≡ b [MOD 2^r] → Prefix r B

structure Exact (B r : ℕ) : Prop where
  length : 3*r ≤ B.log2+1 ∧ B.log2+1 ≤ 4*r
  best : ∀ i j, i+j≤2*r → (T^[i] B=T^[j] (upper B) ↔ i=r ∧ j=r)

abbrev index (m : ℕ) := 23*m/24
abbrev time (m : ℕ) := 328*index m+301

private theorem limits {m : ℕ} (big : 2000 ≤ m) :
    4≤time m ∧ time m≤400*m ∧ 3*time m≤1000*m ∧ 1251*m≤4*time m ∧ 2*3^(2*time m)<2^(1000*m) := by
  have num : 27*((2*time m)/17+1)+2≤1000*m := by dsimp only [time,index];omega
  refine ⟨by dsimp only [time];omega,by dsimp only [time,index];omega,
    by clear * - big;dsimp only [time,index];omega,by clear * - big;dsimp only [time,index];omega,?_⟩
  let j:=(2*time m)/17+1
  have a : 2*time m ≤ 17*j := by clear * -;dsimp only [j];omega
  have p : 3^(2*time m) ≤ 2^(27*j) := calc
    _ ≤ 3^(17*j) := Nat.pow_le_pow_right (by decide) a
    _ = (3^17)^j := pow_mul ..
    _ ≤ (2^27)^j := Nat.pow_le_pow_left (by decide +kernel : 3^17≤2^27) j
    _ = _ := (pow_mul ..).symm
  calc
    2*3^(2*time m) ≤ 2*2^(27*j) := Nat.mul_le_mul_left 2 p
    _ = 2^(27*j+1) := by rw [pow_succ];ring
    _ < 2^(1000*m) := Nat.pow_lt_pow_right (by decide) (by change 27*j+2≤1000*m at num;omega)

theorem first {B r : ℕ} (large : 2*3^(2*r)<B) (word : Prefix r B) :
    ∀ i j, i+j≤2*r → (T^[i] B=T^[j] (upper B) ↔ i=r ∧ j=r) := by
  intro i j total
  constructor
  · intro hit
    have room : max i j≤2*r := by omega
    have cap := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<3) room)).trans_lt large
    obtain ⟨rfl,_,_⟩:=OriginalMeetingClockDichotomy.short_meeting cap hit
    have low : r ≤ i := by
      by_contra! early
      have d : (r-1-i)+i=r-1 := by omega
      have later:=congrArg (T^[r-1-i]) hit
      rw [←iterate_add_apply,←iterate_add_apply,d] at later
      exact word.apart later
    omega
  · rintro ⟨rfl,rfl⟩
    exact word.meet

structure Admitted (B : ℕ) : Prop where
  large : 154≤B
  profile : B%144=10
  live : RowLive B
  exact_time : ∃ r, Exact B r

theorem word_block {m r b : ℕ} (big : 2000 ≤ m) (four : 4≤r) (upperTime : r≤400*m)
    (lowerBits : 3*r≤1000*m) (upperBits : 1251*m≤4*r) (huge : 2*3^(2*r)<2^(1000*m))
    (bp : 0<b) (bs : b<2^r) (mod16 : b%16=10) (word : ∀ B, B ≡ b [MOD 2^r] → Prefix r B) :
    Block 10 (fun B=>Admitted B ∧ Exact B r) m := by
  obtain ⟨A,floor,near,rows⟩:=OriginalVariableBinaryTerminalBlock.arrange r b 10 m bp bs
    (by omega) (by omega)
  refine ⟨A,floor,near,?_⟩
  intro t inside
  let B:=A+stride m*t
  obtain ⟨maxval,address,ternary,tail⟩:=rows t inside
  have floorB : 2^(1000*m) ≤ B := floor.trans (Nat.le_add_right ..)
  have wide : 154≤B := (by decide : 154≤2^8).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 8≤1000*m)).trans floorB)
  have positive : 0<B := (by decide : 0<154).trans_le wide
  have cap : B.log2+1 ≤ 1251*m := (Nat.log2_lt positive.ne').mpr maxval
  have lb : 1000*m≤B.log2 := (Nat.le_log2 positive.ne').mpr floorB
  have digits : B%16=10 := Eq.trans (address.of_dvd (pow_dvd_pow 2 four)) mod16
  have trits : B%9=1 := ternary.of_dvd (pow_dvd_pow 3 (by omega : 2≤10*m-1))
  have profile : B%144=10 := by omega
  have raw : 0<rowSource B := by unfold rowSource;omega
  have maxRaw : rowSource B<2^(1251*m+2) := by
    rw [pow_add 2 (1251*m) 2]
    unfold rowSource
    change B<2^(1251*m) at maxval
    omega
  have bits := (Nat.log2_lt raw.ne').mpr maxRaw
  have head : Prefix r B := word B address
  have live : Live (rowSource B) := ⟨raw,full_horizon_of_odd_tail (C:=300*m)
    raw head.head tail (by clear * - bits upperTime;omega)
    (gain (by clear * - upperTime;omega))⟩
  have old:=(live_iff_drops raw).mp live
  rw [←size_pos raw] at old
  have exactTime : Exact B r := ⟨⟨lowerBits.trans (lb.trans (Nat.le_succ _)),cap.trans upperBits⟩,
    first (huge.trans_le floorB) head⟩
  exact ⟨cap,⟨wide,profile,old,r,exactTime⟩,exactTime⟩

theorem blocks (words : Words) : ∀ᶠ m in atTop, Block 10 Admitted m := by
  filter_upwards [eventually_ge_atTop (2000:ℕ)] with m big
  obtain ⟨four,upperTime,lowerBits,upperBits,huge⟩:=limits big
  obtain ⟨b,bp,bs,mod16,word⟩:=words (index m)
  obtain ⟨A,floor,near,sites⟩:=word_block big four upperTime lowerBits upperBits huge bp bs mod16 word
  exact ⟨A,floor,near,fun t ht=>⟨(sites t ht).1,(sites t ht).2.1⟩⟩

theorem cofinal (words : Words) (cz : CZRational23) (L : ℕ) :
    ∃ B>L,S B ∧ Residual4 B ∧ ∃ r,Exact B r := by
  let G (B : ℕ) := S B ∧ Residual4 B ∧ ∃ r,Exact B r
  have rule : ∀ᶠ m in atTop,∀ B : ℕ,B.log2+1 ≤ 1251*m → Admitted B → NoUpper B (2000*m) → G B := by
    filter_upwards with m B cap adm no
    exact ⟨membership adm.large adm.profile adm.live,
      OriginalJointReturnResidual.scaled adm.large le_rfl adm.profile adm.live cap (D:=0) (by omega) rfl no,
      adm.exact_time⟩
  exact OriginalCenteredReturnFamily.cofinal cz (by decide : 0<10) transient free (blocks words) rule L

#print axioms limits
#print axioms first
#print axioms cofinal
end CollatzConjecture.OriginalRelativeMeetingWindow
