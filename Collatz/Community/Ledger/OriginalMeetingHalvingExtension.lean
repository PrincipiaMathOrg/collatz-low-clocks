import Collatz.Community.Ledger.OriginalRelativeMeetingWindow

/-! # Normalizing the height of a common meeting while preserving its raw prefix

An entire live meeting word forces its lower-arm slope to be at least
four times its binary period. Choose just enough subsequent halvings to
leave a normalized slope between four and eight. The original first
meeting is retained, the raw orbit stays above its own source throughout,
and the new common endpoint has an odd affine stride.
-/
namespace CollatzConjecture.OriginalMeetingHalvingExtension

open Function
open OriginalRelativeMeetingWindow (Prefix)
open OriginalRowZeroInheritedCallback (rowSource source_upper)
open OriginalSinglePairReduction (upper)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement
open private line from Collatz.Community.Ledger.OriginalRepeatingMeetingChart
local notation "T" => shortcutStep
set_option Elab.async false

def extra (r b : ℕ) := (shortcutSlope r b).log2-(r+2)

structure Extended (r e B : ℕ) : Prop where
  original : Prefix r B
  head : ∀ i≤r+e+2, rowSource B≤T^[i] (rowSource B)
  raw : T^[r+e+2] (rowSource B)=T^[r+e] B
  upper : T^[r+e] B=T^[r+e] (OriginalSinglePairReduction.upper B)
  halves : T^[r] B=2^e*T^[r+e] B
  lower : 4*B≤T^[r+e] B
  ceiling : 3^r≤B → T^[r+e] B<8*B

/-- On arbitrarily large translates the nonfalling raw endpoint is the
lower meeting endpoint. Comparing the two affine slopes cancels offsets. -/
theorem forced_slope {r b : ℕ} (bp : 0<b)
    (word : ∀ B, B≡b [MOD 2^r] → Prefix r B) : 4*2^r ≤ shortcutSlope r b := by
  let t:=T^[r] b+1
  let B:=b+2^r*t
  have work:=word B (Nat.add_mul_mod_self_left ..)
  have bound:=work.head (r+2) le_rfl
  rw [iterate_add_apply,source_upper,←work.meet] at bound
  change 4*(b+2^r*t)-1≤T^[r] (b+2^r*t) at bound
  rw [shortcutIterate_add_pow,show 4*(b+2^r*t)=4*b+(4*2^r)*t by ring] at bound
  by_contra! short
  have cost:=Nat.mul_le_mul_right t (show shortcutSlope r b+1≤4*2^r from short)
  rw [Nat.add_mul,Nat.one_mul] at cost
  have ample : T^[r] b<t := Nat.lt_succ_self _
  omega

private theorem halves (e z : ℕ) : T^[e] (2^e*z)=z := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [iterate_succ_apply,show 2^(e+1)*z=2*(2^e*z) by ring,shortcutStep,
      ite_eq_left (show Even (2*(2^e*z)) from ⟨2^e*z,by ring⟩),
      show 2*(2^e*z)/2=2^e*z by omega,ih]

private theorem part {d e : ℕ} (early : d≤e) (z : ℕ) :
    T^[d] (2^e*z)=2^(e-d)*z := by
  have form : 2^e*z=2^d*(2^(e-d)*z) := by
    rw [←Nat.mul_assoc,←pow_add];congr 2;omega
  rw [form,halves]

/-- The binary width and the exact interval for the normalized
coefficient are fixed by the original meeting word. -/
theorem slope_band {r b : ℕ} (floor : 4*2^r ≤ shortcutSlope r b) :
    let e:=extra r b
    3*(r+e+2)≤5*r ∧
      4*2^(r+e) ≤ shortcutSlope r b ∧ shortcutSlope r b<8*2^(r+e) := by
  let S:=shortcutSlope r b
  have sp : 0<S := shortcutSlope_pos r b
  have base : 2^(r+2)≤S := by
    rw [pow_add,show 2^2=4 by decide,Nat.mul_comm];exact floor
  have budget := (Nat.le_log2 sp.ne').mpr base
  let f:=r+extra r b
  have position : f+2=S.log2 := by change r+(S.log2-(r+2))+2=S.log2;omega
  have low : 2^(f+2)≤S := by rw [position];exact (Nat.le_log2 sp.ne').mp le_rfl
  have high : S<2^(f+2+1) := by rw [position];exact (Nat.log2_lt sp.ne').mp (Nat.lt_succ_self _)
  have cube : 2^(3*(f+2)) ≤ 2^(5*r) := calc
    2^(3*(f+2)) = (2^(f+2))^3 := by rw [←pow_mul];ring
    _ ≤ S^3 := Nat.pow_le_pow_left low 3
    _ ≤ (3^r)^3 := Nat.pow_le_pow_left (shortcutSlope_le_three_pow r b) 3
    _ = ((3:ℕ)^3)^r := by rw [←pow_mul,←pow_mul];ring
    _ ≤ ((2:ℕ)^5)^r := Nat.pow_le_pow_left (by decide) r
    _ = 2^(5*r) := (pow_mul ..).symm
  refine ⟨?_,?_,?_⟩
  · by_contra! too
    exact (Nat.not_lt_of_ge cube) (Nat.pow_lt_pow_right (by decide : 1<2) too)
  · change 4*2^f ≤ S
    simpa only [pow_add,Nat.reducePow,Nat.mul_comm (2^f)] using low
  · change S<8*2^f
    rw [show 8*2^f=2^(f+2+1) by rw [pow_add,pow_add];ring]
    exact high

/-- A normalized extension remembers the original binary address. Its
new common endpoint has affine stride exactly the old odd slope. -/
theorem cylinder {r b : ℕ} (bp : 0<b) (bs : b<2^r)
    (word : ∀ B, B≡b [MOD 2^r] → Prefix r B) :
    let e:=extra r b
    ∃ c, 0<c ∧ c<2^(r+e) ∧ c≡b [MOD 2^r] ∧ 3*(r+e+2)≤5*r ∧
      (∀ B, B≡c [MOD 2^(r+e)] → Extended r e B) ∧
      ∀ t, T^[r+e] (c+2^(r+e)*t)=T^[r+e] c+shortcutSlope r b*t := by
  let e:=extra r b
  let f:=r+e
  let S:=shortcutSlope r b
  have odd : Odd S := by dsimp only [S];rw [shortcutSlope_eq_three_pow];exact (by decide : Odd (3:ℕ)).pow
  obtain ⟨width,lo,hi⟩:=slope_band (forced_slope bp word)
  obtain ⟨z,small,sel⟩:=linear_class (p:=2^e) (a:=S) (b:=T^[r] b) (t:=0)
    (by positivity) (odd.coprime_two_left.pow_left e)
  let c:=b+2^r*z
  have cp : 0<c := Nat.add_pos_left bp _
  have cs : c<2^f := calc
    c < 2^r+2^r*z := Nat.add_lt_add_right bs _
    _ = 2^r*(z+1) := by ring
    _ ≤ 2^r*2^e := Nat.mul_le_mul_left _ small
    _ = _ := (pow_add ..).symm
  have cb : c≡b [MOD 2^r] := Nat.add_mul_mod_self_left ..
  have slopeC : shortcutSlope r c=S := shortcutSlope_add_pow r b z
  obtain ⟨q,dvd⟩:=Nat.modEq_zero_iff_dvd.mp ((sel z).mpr Nat.ModEq.rfl)
  have crest : T^[r] c=2^e*q := (shortcutIterate_add_pow r b z).trans dvd
  have high (t : ℕ) : T^[r] (c+2^f*t)=2^e*(q+S*t) := by
    rw [show 2^f*t=2^r*(2^e*t) by dsimp only [f];rw [pow_add];ring,
      shortcutIterate_add_pow,crest,slopeC];ring
  have terminal (t : ℕ) : T^[f] (c+2^f*t)=q+S*t := by
    rw [show f=e+r by dsimp only [f];omega,iterate_add_apply,show e+r=f by dsimp only [f];omega,high,halves]
  have base : T^[f] c=q := by simpa only [Nat.mul_zero,Nat.add_zero] using terminal 0
  refine ⟨c,cp,cs,cb,width,?_,fun t=>?_⟩
  · intro B near
    let t:=B/2^f
    have form : B=c+2^f*t := line cs near
    have old:=word B ((near.of_dvd (pow_dvd_pow 2 (Nat.le_add_right r e))).trans cb)
    have amount : T^[f] B=q+S*t := (congrArg (T^[f]) form).trans (terminal t)
    have split : T^[r] B=2^e*T^[f] B := by rw [amount,form,high]
    have slopeB : shortcutSlope r B=S := by
      rw [form,show 2^f*t=2^r*(2^e*t) by dsimp only [f];rw [pow_add];ring,
        shortcutSlope_add_pow,slopeC]
    obtain ⟨off,bound,eqn⟩:=OriginalMeetingClockDichotomy.intercept r B
    have money : 2^f*T^[f] B=S*B+off := by
      calc _ = 2^r*(2^e*T^[f] B) := by dsimp only [f];rw [pow_add];ring
           _ = _ := by rw [←split,eqn,slopeB]
    have floor : 4*B≤T^[f] B := by
      have scaled:=Nat.mul_le_mul_right B lo
      apply Nat.le_of_mul_le_mul_left (c:=2^f) _ (by positivity)
      calc _ = (4*2^f)*B := by ring
           _ ≤ S*B := scaled
           _ ≤ _ := (Nat.le_add_right ..).trans_eq money.symm
    have same : T^[f] B=T^[f] (upper B) := by
      rw [show f=e+r by dsimp only [f];omega,iterate_add_apply,iterate_add_apply,old.meet]
    refine ⟨old,?_,?_,same,split,floor,?_⟩
    · intro i before
      by_cases early : i≤r+2
      · exact old.head i early
      · let d:=i-(r+2)
        have lift : i=d+(r+2) := by dsimp only [d];omega
        have left : d≤e := by dsimp only [d,e] at *;omega
        rw [lift,iterate_add_apply,iterate_add_apply,source_upper,←old.meet,split,part left]
        exact (Nat.sub_le (4*B) 1).trans (floor.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    · rw [iterate_add_apply,source_upper,←same]
    · intro large
      have ob : off<B := by
        have pos : 0<2^r := by positivity
        omega
      have larger:=Nat.mul_le_mul_right B (show S+1≤8*2^f from hi)
      apply Nat.lt_of_mul_lt_mul_left (a:=2^f)
      rw [money,show 2^f*(8*B)=(8*2^f)*B by ring]
      exact (Nat.add_lt_add_left ob (S*B)).trans_le (by simpa only [Nat.add_mul,Nat.one_mul] using larger)
  · change T^[f] (c+2^f*t)=T^[f] c+S*t
    rw [terminal,base]

#print axioms forced_slope
#print axioms slope_band
#print axioms cylinder
end CollatzConjecture.OriginalMeetingHalvingExtension
