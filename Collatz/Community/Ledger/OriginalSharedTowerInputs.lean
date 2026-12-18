import Collatz.Community.Ledger.OriginalVariableBinaryTerminalBlock
import Collatz.Community.Ledger.OriginalPrimitiveTwoMeetingBarrier
import Collatz.Community.Ledger.OriginalFourthUpperResidualBlock

/-! # Full-horizon inputs for the two partners with a common ternary cofactor

On the binary address 106 modulo 128 the ninth raw value plus one equals
(729B+166)/128. Forcing a long odd run there also puts the lower orbit
near one at clock fourteen. Through the parent's entire binary horizon
the lower arm stays at most B and the upper arm stays at least 4B−1.
The same complete blocks accept any prescribed ternary precision.
-/
namespace CollatzConjecture.OriginalSharedTowerInputs

open Function Filter FullHorizonOccupancy
open OriginalSinglePairReduction (upper)
open OriginalRowZeroInheritedCallback (rowSource upper_floor)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalCenteredReturnFamily (Block members)
open OriginalTwelveJointResidual (NoUpper)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open WidePaidDiophantine (CZRational23)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private gain from Collatz.Community.Ledger.OriginalRowZeroTwelvePaidBlock
open private membership from Collatz.Community.Ledger.OriginalRowZeroInheritedCallback
open private size_pos from Collatz.Community.Ledger.OriginalPairSparseInheritance
open private head_bound from Collatz.Community.Ledger.OriginalPrimitiveTwoMeetingBarrier
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

structure Physical (B : ℕ) : Prop where
  large : 154 ≤ B
  binary : B%128=106
  profile : B%144=10
  live : RowLive B
  lower_stays : ∀ i ≤ B.log2+1,T^[i] B ≤ B

theorem Physical.sparse {B : ℕ} (h : Physical B) : S B := membership h.large h.profile h.live

theorem Physical.separated {B : ℕ} (h : Physical B) {i j : ℕ}
    (clock : i ≤ B.log2+1) (other : j ≤ B.log2+1) : T^[i] B<T^[j] (upper B) := by
  have floor:=upper_floor h.large h.profile h.live other
  have price : B<rowSource B := by have := h.large;unfold rowSource;omega
  exact (h.lower_stays i clock).trans_lt (price.trans_le floor)

private theorem raw_line {B : ℕ} (phase : B%128=106) :
    128*(T^[9] (rowSource B)+1)=729*B+166 := by
  let t:=B/128
  have p : B=106+128*t := by dsimp only [t];omega
  have n : rowSource B=423+2^9*t := by unfold rowSource;omega
  rw [n,shortcutIterate_add_pow,show T^[9] 423=604 by decide +kernel,
    show shortcutSlope 9 423=729 by decide +kernel,p]
  ring

private theorem source_live {B m : ℕ} (low : 154 ≤ B) (phase : B%128=106)
    (size : B<2^(1251*m)) (tail : 2^(1000*m+102)∣T^[9] (rowSource B)+1) : RowLive B := by
  have pos : 0<rowSource B := by unfold rowSource;omega
  have congr : rowSource B ≡ 423 [MOD 2^9] := by change (4*B-1)%512=423;omega
  have rates : ∀ j : Fin 10, 2^j.val ≤ shortcutSlope j.val 423 := by decide +kernel
  have head (i : ℕ) (hi : i ≤ 9) : rowSource B ≤ T^[i] (rowSource B) :=
    prefix_no_drop (congr.of_dvd (pow_dvd_pow 2 hi)) (rates ⟨i,by omega⟩)
  have short : rowSource B<2^(1251*m+2) := by
    rw [pow_add];unfold rowSource;omega
  have radius:=(Nat.log2_lt pos.ne').mpr short
  have hl : Live (rowSource B) := ⟨pos,full_horizon_of_odd_tail (C:=400*m) pos head tail
    (by omega) (gain (by omega))⟩
  have cert:=(live_iff_drops pos).mp hl
  rwa [←size_pos pos] at cert

/-- The same odd run used by the upper source supplies a long visit to
the positive 1,2 cycle on the lower side. -/
private theorem lower_live {B m : ℕ} (phase : B%128=106)
    (cap : B.log2+1 ≤ 1251*m) (tail : 2^(1000*m+102)∣T^[9] (rowSource B)+1)
    (i : ℕ) (clock : i ≤ B.log2+1) : T^[i] B ≤ B := by
  obtain ⟨v,pulse⟩:=tail
  have vp : 0<v := by by_contra! bad;rw [show v=0 by omega,Nat.mul_zero] at pulse;omega
  have link:=raw_line phase
  rw [pulse] at link
  have align : 729*B+166=2^(1000*m+109)*v := by
    rw [show 1000*m+109=7+(1000*m+102) by omega,pow_add,Nat.mul_assoc]
    exact link.symm
  have zero : 729*B+166 ≡ 0 [MOD 16384] := Nat.modEq_zero_iff_dvd.mpr
    ((pow_dvd_pow 2 (by omega : 14 ≤ 1000*m+109)).trans (Dvd.intro v align.symm))
  have modB : B ≡ 11754 [MOD 16384] := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 16384 729)
    (Nat.ModEq.add_right_cancel' 166 (zero.trans (by decide : 0 ≡ 729*11754+166 [MOD 16384])))
  let t:=B/16384
  have repr : B=11754+2^14*t := by change B%16384=11754 at modB;dsimp only [t];omega
  have head : ∀ k : Fin 15, T^[k.val] 11754 ≤ 11754 ∧ shortcutSlope k.val 11754 ≤ 2^k.val := by decide +kernel
  by_cases early : i ≤ 14
  · rw [repr];exact head_bound head t i early
  have low : T^[14] B=524+729*t := by
    rw [repr,shortcutIterate_add_pow];rfl
  have small : 3*T^[14] B ≤ B := by rw [low,repr];omega
  have raw : 2^14*(T^[14] B-1)=729*B+166 := by rw [low,repr];omega
  let q:=160*m
  let w:=2^(1000*m+95-6*q)*v
  have wp : 0<w := by dsimp only [w];positivity
  have mass : T^[14] B=1+2^(6*q)*w := by
    have exp : 14+6*q+(1000*m+95-6*q)=1000*m+109 := by dsimp only [q];omega
    have prod : 2^14*(T^[14] B-1)=2^14*(2^(6*q)*w) := by
      calc _ = 2^(1000*m+109)*v := raw.trans align
           _ = _ := by rw [←exp];dsimp only [w];rw [pow_add,pow_add];ring
    have eq:=Nat.eq_of_mul_eq_mul_left (by decide : 0<2^14) prod
    omega
  have rem:=OriginalPrimitiveTwoMeetingBarrier.one_reserve q w wp (i:=i-14)
    (by dsimp only [q];omega)
  rw [←mass,←iterate_add_apply,show i-14+14=i by omega] at rem
  exact rem.trans small

def Family (a s B : ℕ) : Prop := Physical B ∧ B ≡ a [MOD 3^s]

theorem block {a : ℕ} (admit : a%9=1) (s : ℕ) : ∀ᶠ m in atTop, Block a (Family a s) m := by
  filter_upwards [eventually_ge_atTop (s+200)] with m big
  obtain ⟨A,floor,tern,positions⟩:=OriginalVariableBinaryTerminalBlock.arrange 7 106 a m
    (by decide) (by decide) (by omega) (by omega)
  refine ⟨A,floor,tern,?_⟩
  intro t ht
  let B:=A+stride m*t
  obtain ⟨size,bit,address,tail⟩:=positions t ht
  have lb : 154 ≤ B := (by decide : 154 ≤ 2^8).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 8 ≤ 1000*m)).trans
      (floor.trans (Nat.le_add_right ..)))
  have bin : B%128=106 := bit
  have profile : B%144=10 := by
    have nine : B%9=1 := Eq.trans (address.of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ 10*m-1))) admit
    omega
  have bits : B.log2+1 ≤ 1251*m := (Nat.log2_lt (by omega : B≠0)).mpr size
  have run : 2^(1000*m+102)∣T^[9] (rowSource B)+1 := by
    simpa only [show 1000*m+109-7=1000*m+102 by omega] using tail
  exact ⟨bits,⟨lb,bin,profile,source_live lb bin size run,lower_live bin bits run⟩,
    address.of_dvd (pow_dvd_pow 3 (by omega : s ≤ 10*m-1))⟩

theorem cofinal_address {a : ℕ} (admit : a%9=1) (s L : ℕ) : ∃ B>L, Family a s B := by
  obtain ⟨N,enough⟩:=Filter.eventually_atTop.mp (block admit s)
  let m:=N+L+1
  obtain ⟨A,floor,_,positions⟩:=enough m (by dsimp only [m];omega)
  have h:=positions 0 (Nat.zero_lt_succ _)
  simp only [Nat.mul_zero,Nat.add_zero] at h
  have height := (Nat.lt_two_pow_self (n:=L)).trans_le
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp only [m];omega : L ≤ 1000*m)).trans floor)
  exact ⟨A,height,h.2⟩

/-- Every prescribed exact height occurs beyond every cutoff with both
physical arms separated throughout the full bit horizon. -/
theorem exact_height (a L : ℕ) (depth : 2 ≤ a) :
    ∃ B>L, Physical B ∧ 3^a∣8192*B+25 ∧ ¬3^(a+1)∣8192*B+25 := by
  obtain ⟨c,_,select⟩:=linear_class (p:=3^(a+1)) (a:=8192) (b:=25) (t:=3^a)
    (by positivity) ((by decide : Nat.Coprime 3 8192).pow_left _)
  have pick : 8192*c+25 ≡ 3^a [MOD 3^(a+1)] := by simpa only [Nat.add_comm] using (select c).mpr Nat.ModEq.rfl
  have d9 : 9∣3^a := pow_dvd_pow 3 depth
  have nine : 8192*c+25 ≡ 0 [MOD 9] :=
    (pick.of_dvd (d9.trans (pow_dvd_pow 3 (by omega)))).trans (Nat.modEq_zero_iff_dvd.mpr d9)
  have admit : c%9=1 := by change (8192*c+25)%9=0 at nine;omega
  obtain ⟨B,big,site,near⟩:=cofinal_address admit (a+1) L
  have eqn:=((near.mul_left 8192).add_right 25).trans pick
  have yes : 3^a∣8192*B+25 := Nat.modEq_zero_iff_dvd.mp
    ((eqn.of_dvd (pow_dvd_pow 3 (by omega : a ≤ a+1))).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  refine ⟨B,big,site,yes,?_⟩
  intro more
  have bad:=Nat.modEq_zero_iff_dvd.mp (eqn.symm.trans (Nat.modEq_zero_iff_dvd.mpr more))
  exact (Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega : a<a+1))) bad

abbrev center := OriginalFourthUpperResidualBlock.center
def ResidualFamily (a s B : ℕ) := Family a s B ∧ Residual4 B
abbrev Joint (s B : ℕ) := ResidualFamily center s B

private theorem rule (a s : ℕ) : ∀ᶠ m in atTop, ∀ B : ℕ,
    B.log2+1 ≤ 1251*m → Family a s B → NoUpper B (2000*m) → ResidualFamily a s B := by
  filter_upwards with m B cap family no
  exact ⟨family,OriginalJointReturnResidual.scaled family.1.large le_rfl family.1.profile family.1.live
    cap (D:=0) (by omega) rfl no⟩

theorem share_at (cz : CZRational23) {a : ℕ} (admit : a%9=1)
    (trans : OriginalTransientShortPath.Transient (9*a-1)) (free : OriginalTransientShortPath.SeedFree (9*a-1)) (s : ℕ) :
    Tendsto (fun m=>((members a (Family a s) (ResidualFamily a s) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  OriginalCenteredReturnFamily.share cz (by omega) trans free (block admit s) (rule a s)

theorem residual_at (cz : CZRational23) {a : ℕ} (admit : a%9=1)
    (trans : OriginalTransientShortPath.Transient (9*a-1)) (free : OriginalTransientShortPath.SeedFree (9*a-1))
    (s L : ℕ) : ∃ B>L, ResidualFamily a s B :=
  OriginalCenteredReturnFamily.cofinal cz (by omega) trans free (block admit s) (rule a s) L

theorem share (cz : CZRational23) (s : ℕ) :
    Tendsto (fun m=>((members center (Family center s) (Joint s) m).card:ℝ)/(count m:ℝ)) atTop (nhds 1) :=
  share_at cz (by decide) OriginalFourthUpperResidualBlock.transient OriginalFourthUpperResidualBlock.seed_free s

theorem residual (cz : CZRational23) (s L : ℕ) : ∃ B>L, Joint s B :=
  residual_at cz (by decide) OriginalFourthUpperResidualBlock.transient OriginalFourthUpperResidualBlock.seed_free s L

#print axioms exact_height
#print axioms share
#print axioms residual
end CollatzConjecture.OriginalSharedTowerInputs
