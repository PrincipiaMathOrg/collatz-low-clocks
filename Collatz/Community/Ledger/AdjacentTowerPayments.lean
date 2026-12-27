import Collatz.Community.Ledger.PhysicalBinaryRank
import Collatz.Community.Ledger.TriplingOneFamilyMixedLowerArmBase
import Collatz.Community.Ledger.WidePaidMixedClocks
import Collatz.Community.Ledger.FirstBinaryOrientation
import Collatz.Ledger.SignedShortcutClock

/-!
# Adjacent towers at the original ranks, with synchronized ordinary payments

For odd ternary units w the comparison joins 3^(s+2)w−1 to 3^(s+3)w−1
at price u=2^s w. The original sparse cutoff is B/2 on S∩Residual4.
The three original bottom rows 224, 303 and 314 use B/4, 2B and B/2
through every height. Either remaining test in ranked_payments is
equivalent to positive Collatz convergence; the unpaid cases are open.

When 3^(s+4)w=1+32·4^q t the same 2q+5 ordinary steps reach
1+3^q t on the lower side and t on the upper. Once q≥2s+60 both
donors fit the actual numerical wallet in either rank. In the top
half of every sufficiently large original price window one can choose
an uncovered unit tower of grade proportional to the parent's bit length.
Forward purchases have mandatory linear time, lower purchases have
mandatory linear odd count, and affordable donors to either early
target have mandatory linear odd count. These results pay selected
queries at every large parent. The full sparse and Three gates remain open.
-/

namespace CollatzConjecture.AdjacentTowerPayments

open Function
open PhysicalBinaryRank (Tower)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V label_iterate)

set_option maxHeartbeats 1000000

/-- The common grade and cofactor of the two towers are recorded before
running the ordinary clocks. -/
def Receipt (s q w t : ℕ) : Prop :=
  0<t ∧ w%3≠0 ∧ 3^(s+4)*w=1+32*(4^q*t)

private theorem lower_five {a H : ℕ} (h : 9*a=1+32*H) :
    shortcutStep^[5] (a-1)=1+H := by
  let x:=(a-1)/8
  have form : a-1=2^3*x := by dsimp [x];omega
  have odd : x%4=3 := by dsimp [x];omega
  have mass : 9*x+1=4*H := by dsimp [x]; omega
  rw [show 5=2+3 by decide,iterate_add_apply,form,SecondaryComparisonForms.halvings]
  change shortcutStep (shortcutStep x)=_
  rw [TowerJumpIsCollatz.ss_odd x (by omega),
    TowerJumpIsCollatz.ss_odd ((3*x+1)/2) (by omega)]
  omega

private theorem upper_two {a H : ℕ} (h : 3*a=1+32*H) :
    shortcutStep^[2] (a-1)=8*H := by
  change shortcutStep (shortcutStep (a-1))=_
  rw [TowerJumpIsCollatz.ss_even (a-1) (by omega),
    TowerJumpIsCollatz.ss_odd ((a-1)/2) (by omega)]
  omega

/-- At precisely the same time the lower and upper towers reach their
respective affordable donor candidates. -/
theorem synchronized {s q w t : ℕ} (h : Receipt s q w t) :
    shortcutStep^[2*q+5] (3^(s+2)*w-1)=1+3^q*t ∧
    shortcutStep^[2*q+5] (3^(s+3)*w-1)=t := by
  have lo : 9*(3^(s+2)*w)=1+32*(4^q*t) := by rw [←h.2.2];ring
  have hi : 3*(3^(s+3)*w)=1+32*(4^q*t) := by rw [←h.2.2];ring
  constructor
  · rw [iterate_add_apply,lower_five lo,TriplingOneFamilyMixedLowerArm.cycle_iterate]
  · rw [show 2*q+5=(2*q+3)+2 by omega,iterate_add_apply,upper_two hi]
    have dy : 8*(4^q*t)=2^(2*q+3)*t := by rw [pow_add,pow_mul];norm_num;ring
    rw [dy,SecondaryComparisonForms.halvings]

private theorem base_price (s : ℕ) :
    4*196609*3^(s+4)*3^(2*s+60)<2^s*32*4^(2*s+60) := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    have ex : 2*(s+1)+60=(2*s+60)+2 := by omega
    have ea : s+1+4=(s+4)+1 := by omega
    calc 4*196609*3^(s+1+4)*3^(2*(s+1)+60)
        = 27*(4*196609*3^(s+4)*3^(2*s+60)) := by rw [ex,ea,pow_add,pow_succ];ring
      _ < 32*(2^s*32*4^(2*s+60)) := by omega
      _ = 2^(s+1)*32*4^(2*(s+1)+60) := by rw [ex,pow_add,pow_succ];ring

private theorem scales {s q : ℕ} (enough : 2*s+60≤q) :
    4*196609*3^(s+4)*3^q<2^s*32*4^q := by
  induction q, enough using Nat.le_induction with
  | base => exact base_price _
  | succ q _ ih =>
    calc 4*196609*3^(s+4)*3^(q+1)=3*(4*196609*3^(s+4)*3^q) := by ring
      _ < 4*(2^s*32*4^q) := by omega
      _ = 2^s*32*4^(q+1) := by ring

/-- Both donors cost strictly less than half the binary price even at the
larger original tariff 196609. -/
theorem terminal_price {s q w t : ℕ} (h : Receipt s q w t) (enough : 2*s+60≤q) :
    2*196609*(1+3^q*t)<2^s*w := by
  have tp:=h.1
  have pt : 0<3^q*t := Nat.mul_pos (by positivity) tp
  have step := Nat.mul_lt_mul_of_pos_right (scales enough) tp
  have total : 3^(s+4)*(2*196609*(1+3^q*t)) < 3^(s+4)*(2^s*w) := by
    calc 3^(s+4)*(2*196609*(1+3^q*t))
        ≤ 3^(s+4)*(2*196609*(2*(3^q*t))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = (4*196609*3^(s+4)*3^q)*t := by ring
      _ < (2^s*32*4^q)*t := step
      _ ≤ 2^s*(1+32*(4^q*t)) := by
        calc (2^s*32*4^q)*t = 2^s*(32*(4^q*t)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      _ = 3^(s+4)*(2^s*w) := by rw [←h.2.2];ring
  exact Nat.lt_of_mul_lt_mul_left total

/-- The receipt is a nonfree adjacent tower with an odd ternary-unit cofactor.
It is never the named index of an earlier sparse parent. -/
theorem canonical {s q w t : ℕ} (h : Receipt s q w t) :
    Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧ ¬S (2*(2^s*w)) := by
  have eqn : 81*(3^s*w)=1+32*(4^q*t) := by rw [←h.2.2];ring
  have crest : (3^s*w)%4=1 := by omega
  have odd : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra neg
    have even : w%2=0 := by omega
    have mod : (3^s*w)%2=0 := by rw [Nat.mul_mod,even];simp
    omega
  refine ⟨odd,by have unit:=h.2.1;omega,crest,?_⟩
  intro old
  have prof := TriplingSparsePivotWallet.sparse_index old
  change 2*(2^s*w)=10+144*(2*(2^s*w)/144) at prof
  cases s with
  | zero => simp only [pow_zero,one_mul] at eqn prof;omega
  | succ s =>
    rw [show 2^(s+1)*w=2*(2^s*w) by ring] at prof
    omega

variable {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem of_paid {s q w t : ℕ} (h : Receipt s q w t)
    (lo : P (1+3^q*t) ↔ P 1) (hi : P t ↔ P 1) : Tower P s w := by
  obtain ⟨a,b⟩ := synchronized h
  have x := label_iterate hp (2*q+5) (3^(s+2)*w-1)
  have y := label_iterate hp (2*q+5) (3^(s+3)*w-1)
  rw [a] at x
  rw [b] at y
  exact (x.trans lo).trans (y.trans hi).symm

/-- The literal sparse Below pays the named receipt whenever its price is
in the sparse window. -/
theorem sparse_paid {s q w t B : ℕ} (h : Receipt s q w t) (enough : 2*s+60≤q)
    (cap : 2*(2^s*w)≤B) (live : S B) (below : TriplingAgreementBelowWith V P B) :
    Tower P s w := by
  have cost:=terminal_price h enough
  have tlo : t≤3^q*t := Nat.le_mul_of_pos_left _ (by positivity)
  apply of_paid hp h
  · exact OneFamilyStepBridge.labels_of_sparse_below hp live below (by omega) (by omega)
  · exact OneFamilyStepBridge.labels_of_sparse_below hp live below h.1 (by omega)

/-- The original Three Below pays the same instance on each row throughout
its price window, including the larger row-303 window. -/
theorem three_paid {s q w t B : ℕ} (h : Receipt s q w t) (enough : 2*s+60≤q)
    (cap : 2^s*w≤2*B) (bot : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B) : Tower P s w := by
  have cost:=terminal_price h enough
  have tlo : t≤3^q*t := Nat.le_mul_of_pos_left _ (by positivity)
  have price:=ThreeOriginalPrices.rank_bottom B bot
  apply of_paid hp h
  · exact NativeBottom1024.native_interval hp below (by omega) (by omega)
  · exact NativeBottom1024.native_interval hp below h.1 (by omega)

/-- Consecutive prices on one certified ternary-unit progression differ by
this amount. -/
def stride (s q : ℕ) : ℕ := 2^s*(3*2^(2*q+5))

omit hp in
private theorem progression (s q : ℕ) : ∃ a, 0<a ∧ a<3*2^(2*q+5) ∧
    ∀ k, ∃ t, Receipt s q (a+3*2^(2*q+5)*k) t := by
  let M:=(2:ℕ)^(2*q+5)
  let A:=(3:ℕ)^(s+4)
  have dy : M=32*4^q := by dsimp [M];rw [pow_add,pow_mul];norm_num;ring
  have mp : 1<M := by
    rw [dy]
    have p : 0<4^q := by positivity
    omega
  have ap : 1<A := by dsimp [A];exact Nat.one_lt_pow (by omega) (by decide)
  have cop : A.Coprime M := ((by decide : Nat.Coprime 3 2).pow_left (s+4)).pow_right (2*q+5)
  obtain ⟨i,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop mp
  have cm : M.Coprime 3 := (by decide : Nat.Coprime 2 3).pow_left (2*q+5)
  let a:=Nat.chineseRemainder cm i 1
  have au : a.val%3=1 := a.prop.2
  have bound := Nat.chineseRemainder_lt_mul cm i 1 (by omega) (by decide)
  change a.val<M*3 at bound
  refine ⟨a.val,by omega,by change a.val<3*M;omega,?_⟩
  intro k
  let w:=a.val+3*M*k
  have unit : w%3=1 := by dsimp [w];rw [show 3*M*k=M*k*3 by ring];simpa
  have same : w ≡ a.val [MOD M] := by
    change a.val+3*M*k ≡ a.val [MOD M]
    rw [show 3*M*k=(3*k)*M by ring]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have congr : A*w ≡ 1 [MOD M] :=
    ((same.trans a.prop.1).mul_left A).trans (by change A*i%M=1%M; rwa [Nat.mod_eq_of_lt mp])
  have residue : A*w%M=1 := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt mp] using congr
  let t:=A*w/M
  have hm : 1+M*t=A*w := by
    have eqn:=Nat.mod_add_div (A*w) M
    rwa [residue] at eqn
  have big : 1<A*w := ap.trans_le (Nat.le_mul_of_pos_right A (by omega))
  have tp : 0<t := by
    by_contra! z
    have zero : t=0 := Nat.eq_zero_of_le_zero z
    rw [zero,mul_zero] at hm
    omega
  refine ⟨t,tp,by change w%3≠0;omega,?_⟩
  change A*w=1+32*(4^q*t)
  rw [←hm,dy]
  ring

omit hp in
/-- Every sufficiently large price cutoff has a named canonical receipt
within one explicit stride below it, at any prescribed grade and clock. -/
theorem near_cutoff {s q N : ℕ} (wide : stride s q≤N) :
    ∃ w t, Receipt s q w t ∧ 2^s*w≤N ∧ N<2^s*w+stride s q := by
  obtain ⟨a,_,small,family⟩ := progression s q
  let d:=stride s q
  let p:=2^s*a
  have dp : 0<d := by dsimp [d,stride];positivity
  have pd : p<d := Nat.mul_lt_mul_of_pos_left small (by positivity)
  let k:=(N-p)/d
  obtain ⟨t,h⟩ := family k
  let w:=a+3*2^(2*q+5)*k
  have price : 2^s*w=p+d*k := by dsimp [w,p,d,stride];ring
  have split : (N-p)%d+d*k=N-p := Nat.mod_add_div _ _
  have rem := Nat.mod_lt (N-p) dp
  change d≤N at wide
  exact ⟨w,t,h,by rw [price];omega,by rw [price];change N<p+d*k+d;omega⟩

/-- A specific price near the physical cutoff, with its two clock parameters
and a lower price bound relative to the original parent. -/
structure AtCutoff (s q B N w t : ℕ) : Prop where
  receipt : Receipt s q w t
  cap : 2^s*w≤N
  close : N<2^s*w+stride s q
  scale : B≤8*(2^s*w)

omit hp in
private theorem locate {s q B N : ℕ} (wide : 8*stride s q+8≤B) (ratio : B≤4*N+3) :
    ∃ w t, AtCutoff s q B N w t := by
  obtain ⟨w,t,h,small,close⟩ := near_cutoff (s:=s) (q:=q) (N:=N) (by omega)
  exact ⟨w,t,h,small,close,by omega⟩

omit hp in
/-- These are still queries in the nonfree, uncovered part of the original
unit windows, including after the earlier-sparse-center deletion. -/
theorem genuinely_uncovered {s q B N w t : ℕ} (h : AtCutoff s q B N w t) :
    Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧ ¬S (2*(2^s*w)) ∧
      B<196609*(8*(2^s*w)-1) ∧ B≤1024*(8*(2^s*w)-1) := by
  obtain ⟨odd,unit,crest,off⟩ := canonical h.receipt
  have wp : 0<w := by obtain ⟨k,hk⟩:=odd;omega
  have up : 0<2^s*w := Nat.mul_pos (by positivity) wp
  have scale:=h.scale
  exact ⟨odd,unit,crest,off,by omega,by omega⟩

omit hp in
theorem every_sparse {s q B : ℕ} (enough : 2*s+60≤q)
    (wide : 8*stride s q+8≤B) (live : S B) :
    ∃ w t, AtCutoff s q B (B/2) w t ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → Tower P s w := by
  obtain ⟨w,t,h⟩ := locate (N:=B/2) wide (by omega)
  have fee:=h.cap
  exact ⟨w,t,h,fun _ inv below => sparse_paid inv h.receipt enough (by omega) live below⟩

omit hp in
theorem every_three {s q B : ℕ} (enough : 2*s+60≤q)
    (wide : 8*stride s q+8≤B) (bot : TriplingNineStackedThree.Bottom B) :
    let N:=PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B
    ∃ w t, AtCutoff s q B N w t ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith TriplingNineStackedThree.rank P B → Tower P s w := by
  let N:=PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B
  have sizes : B≤4*N+3 ∧ N≤2*B := by
    dsimp [N,PhysicalBinaryRank.threeCap,PhysicalBinaryRank.threeDen]
    by_cases first : B%144=91
    · simp [first] <;> omega
    · by_cases second : B%288=244 <;> simp [first,second] <;> omega
  obtain ⟨w,t,h⟩ := locate (N:=N) wide sizes.1
  exact ⟨w,t,h,fun _ inv below => three_paid inv h.receipt enough (h.cap.trans sizes.2) bot below⟩

omit hp in
private theorem drop_bound (j x : ℕ) : x≤2^j*shortcutStep^[j] x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have one : x≤2*shortcutStep x := by
      rcases Nat.mod_two_eq_zero_or_one x with e|o
      · rw [TowerJumpIsCollatz.ss_even x e];omega
      · rw [TowerJumpIsCollatz.ss_odd x o];omega
    calc x ≤ 2*shortcutStep x := one
      _ ≤ 2*(2^j*shortcutStep^[j] (shortcutStep x)) := Nat.mul_le_mul_left _ (ih _)
      _ = 2^(j+1)*shortcutStep^[j+1] x := by rw [iterate_succ_apply];ring

omit hp in
private theorem raw_scale {s j : ℕ} (early : 2*j ≤ s) : 2^j*2^s≤3^s := by
  obtain ⟨r,form⟩:=Nat.exists_eq_add_of_le early
  rw [form]
  calc 2^j*2^(2*j+r) = (2^j*4^j)*2^r := by rw [pow_add,pow_mul];norm_num <;> ring
    _ = 8^j*2^r := by rw [←mul_pow];rfl
    _ ≤ 9^j*3^r := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) j) (Nat.pow_le_pow_left (by decide) r)
    _ = 3^(2*j+r) := by rw [pow_add,pow_mul];norm_num

open private iterate_positive from Collatz.Community.Ledger.PhysicalBinaryRank

omit hp in
private theorem grade_floor {s w B x j : ℕ} (wp : 0<w) (scale : B≤8*(2^s*w))
    (side : x=3^(s+2)*w-1 ∨ x=3^(s+3)*w-1) (early : 2*j ≤ s) : 2^j*B≤x := by
  have pos : 0<3^s*w := Nat.mul_pos (by positivity) wp
  have start : 8*(3^s*w)≤x := by
    rcases side with rfl|rfl
    · rw [show 3^(s+2)*w=9*(3^s*w) by ring];omega
    · rw [show 3^(s+3)*w=27*(3^s*w) by ring];omega
  calc 2^j*B ≤ 2^j*(8*(2^s*w)) := Nat.mul_le_mul_left _ scale
    _ = 8*((2^j*2^s)*w) := by ring
    _ ≤ 8*(3^s*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (raw_scale early))
    _ ≤ x := start

omit hp in
/-- The lower bound on a forward purchase uses only the grade and the
physical scale, so it applies to every mechanism at that scale. -/
theorem forward_cost_of_scale {s B w x j : ℕ} (wp : 0<w) (scale : B≤8*(2^s*w))
    (side : x=3^(s+2)*w-1 ∨ x=3^(s+3)*w-1)
    (paid : 1024*shortcutStep^[j] x≤B) : s<2*j := by
  by_contra! early
  have price:=grade_floor wp scale side early
  have atLeast : B ≤ shortcutStep^[j] x :=
    Nat.le_of_mul_le_mul_left (price.trans (drop_bound j x)) (by positivity)
  have pos : 0<3^s*w := Nat.mul_pos (by positivity) wp
  have xp : 0<x := by
    rcases side with rfl|rfl
    · rw [show 3^(s+2)*w=9*(3^s*w) by ring];omega
    · rw [show 3^(s+3)*w=27*(3^s*w) by ring];omega
  have positive:=iterate_positive j x xp
  omega

omit hp in
/-- Starting from either named tower, every ordinary forward entry into
even the cheaper original wallet requires strictly more than s/2 steps. -/
theorem forward_cost {s q B N w t x j : ℕ} (h : AtCutoff s q B N w t)
    (side : x=3^(s+2)*w-1 ∨ x=3^(s+3)*w-1)
    (paid : 1024*shortcutStep^[j] x≤B) : s<2*j := by
  have wp : 0<w := by obtain ⟨k,hk⟩:=(canonical h.receipt).1;omega
  exact forward_cost_of_scale wp h.scale side paid

omit hp in
/-- Cancelling all further factors of four gives another synchronized clock
with a no-larger lower terminal. -/
theorem final_receipt {s q w t : ℕ} (h : Receipt s q w t) :
    ∃ r z, t=4^r*z ∧ ¬4 ∣ z ∧ Receipt s (q+r) w z ∧
      1+3^(q+r)*z≤1+3^q*t := by
  obtain ⟨r,z,last,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.1.ne' 4 (by decide)
  have zp : 0<z := by
    by_contra! small
    have z0 : z=0 := by omega
    have tp:=h.1
    rw [eqn,z0,mul_zero] at tp
    omega
  have form : 3^(s+4)*w=1+32*(4^(q+r)*z) := by rw [h.2.2,eqn,pow_add];ring
  refine ⟨r,z,eqn,last,⟨zp,h.2.1,form⟩,?_⟩
  rw [eqn,pow_add,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) r))) _

omit hp in
/-- After all factors of four have been used, this single receipt minimizes
both donor values among all synchronized receipts on the same tower. -/
theorem terminal_minimum {s q p w t z : ℕ} (final : Receipt s q w t) (last : ¬4 ∣ t)
    (other : Receipt s p w z) : p≤q ∧ t≤z ∧ 1+3^q*t≤1+3^p*z := by
  have e : 4^q*t=4^p*z := by have x:=final.2.2;have y:=other.2.2;omega
  have le : p≤q := by
    by_contra! lt
    let r:=p-(q+1)
    have f : p=q+(r+1) := by dsimp [r];omega
    have cancel : 4^q*t=4^q*(4*(4^r*z)) := by rw [e,f,pow_add,pow_succ];ring
    exact last ⟨4^r*z,Nat.eq_of_mul_eq_mul_left (by positivity) cancel⟩
  obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le le
  have cancel : 4^p*(4^r*t)=4^p*z := by rw [←Nat.mul_assoc,←pow_add,←f];exact e
  have eqn := Nat.eq_of_mul_eq_mul_left (by positivity) cancel
  refine ⟨le,eqn ▸ Nat.le_mul_of_pos_left _ (by positivity),?_⟩
  rw [f,pow_add,Nat.mul_assoc,←eqn]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) r))) _

/-- Use the final cofactor to test the original numerical wallet once. -/
def Funded (pay : ℕ→Prop) (s w : ℕ) : Prop :=
  ∃ q t, Receipt s q w t ∧ ¬4 ∣ t ∧ pay (1+3^q*t)

omit hp in
theorem funded_iff {pay : ℕ→Prop} (down : ∀ x y, x≤y → pay y → pay x) (s w : ℕ) :
    Funded pay s w ↔ ∃ q t, Receipt s q w t ∧ pay (1+3^q*t) := by
  constructor
  · rintro ⟨q,t,h,_,cash⟩
    exact ⟨q,t,h,cash⟩
  · rintro ⟨q,t,h,cash⟩
    obtain ⟨r,z,_,last,fin,le⟩ := final_receipt h
    exact ⟨q+r,z,fin,last,down _ _ le cash⟩

/-- The canonical physical-window test after paying synchronized receipts. -/
def Remaining (P : ℕ→Prop) (d cap : ℕ) (covered pay : ℕ→Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → d*(2^s*w)≤cap →
    ¬covered (2^s*w) → ¬Funded pay s w → Tower P s w

def SparseRemainder : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B →
    TriplingFullHorizonResidual.Residual4 B → TriplingAgreementBelowWith V P B →
    Remaining P 2 B (fun u => 196609*(8*u-1)≤B ∨ PhysicalBinaryRank.EarlierSparse B u)
      (fun n => 196609*n≤B)

def ThreeRemainder : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    Remaining P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B) (fun n => 1024*n<B)

omit hp in
/-- At the original sparse rank it suffices to handle the remaining
canonical towers after exact synchronized payments. -/
theorem collatz_iff_sparse_remainder : (∀ n, 0<n → ReachesOne n) ↔ SparseRemainder := by
  rw [PhysicalBinaryRank.collatz_iff_sparse_units]
  constructor
  · intro test P inv B bp live r4 below s w odd unit near fee off _
    exact test P inv B bp live r4 below s w odd unit near fee off
  · intro test P inv B bp live r4 below s w odd unit near fee off
    by_cases paid : Funded (fun n => 196609*n≤B) s w
    · obtain ⟨q,t,h,_,cash⟩:=paid
      have tlo : t≤3^q*t := Nat.le_mul_of_pos_left _ (by positivity)
      apply of_paid inv h
      · exact OneFamilyStepBridge.labels_of_sparse_below inv live below (by omega) cash
      · exact OneFamilyStepBridge.labels_of_sparse_below inv live below h.1 (by omega)
    · exact test P inv B bp live r4 below s w odd unit near fee off paid

omit hp in
/-- The same remaining comparison is independently sufficient under the
native Three Below, with its strict numerical wallet. -/
theorem collatz_iff_three_remainder : (∀ n, 0<n → ReachesOne n) ↔ ThreeRemainder := by
  rw [PhysicalBinaryRank.collatz_iff_three_units]
  constructor
  · intro test P inv B bot below s w odd unit near fee off _
    exact test P inv B bot below s w odd unit near fee off
  · intro test P inv B bot below s w odd unit near fee off
    by_cases paid : Funded (fun n => 1024*n<B) s w
    · obtain ⟨q,t,h,_,cash⟩:=paid
      have tlo : t≤3^q*t := Nat.le_mul_of_pos_left _ (by positivity)
      have price:=ThreeOriginalPrices.rank_bottom B bot
      apply of_paid inv h
      · exact NativeBottom1024.native_interval inv below (by omega) (by omega)
      · exact NativeBottom1024.native_interval inv below h.1 (by omega)
    · exact test P inv B bot below s w odd unit near fee off paid

/-- The grade increases with the original parent's binary length. -/
def grade (B : ℕ) : ℕ := (B.log2-131)/5

def pairs (B : ℕ) : ℕ := 2*grade B+60

omit hp in
theorem grade_budget {B : ℕ} (large : 262≤B.log2) :
    8*stride (grade B) (pairs B)+8≤B ∧ 2*pairs B+5≤B.log2 ∧ B.log2<5*grade B+136 := by
  let s:=grade B
  have ex : 5*s+131≤B.log2 := by dsimp [s,grade];omega
  have last : B.log2<5*s+136 := by dsimp [s,grade];omega
  have bn : B≠0 := by rintro rfl; norm_num at large
  have phys : 2^(5*s+131)≤B := (Nat.le_log2 bn).mp ex
  have pow : 2^(5*s+131)=64*2^(5*s+125) := by
    rw [show 5*s+131=(5*s+125)+6 by omega,pow_add];ring
  have per : stride s (2*s+60)=3*2^(5*s+125) := by
    unfold stride
    calc 2^s*(3*2^(2*(2*s+60)+5))=3*(2^s*2^(2*(2*s+60)+5)) := by ring
      _ = _ := by rw [←pow_add,show s+(2*(2*s+60)+5)=5*s+125 by omega]
  have pos : 0<2^(5*s+125) := by positivity
  change 8*stride s (2*s+60)+8≤B ∧ 2*(2*s+60)+5≤B.log2 ∧ B.log2<5*s+136
  rw [pow] at phys
  rw [per]
  omega

/-- The ordinary routes into both numerical wallets have a common upper
clock within the parent bit horizon. Every forward purchase from either
tower costs more than one twentieth of that horizon. -/
def Horizon (B N w t : ℕ) : Prop :=
  AtCutoff (grade B) (pairs B) B N w t ∧ 2*pairs B+5≤B.log2 ∧
  N<2*(2^(grade B)*w) ∧
  (∀ x j, (x=3^(grade B+2)*w-1 ∨ x=3^(grade B+3)*w-1) →
    1024*shortcutStep^[j] x≤B → B.log2+1<20*j)

omit hp in
private theorem horizon_of {B N w t : ℕ} (large : 262≤B.log2) (ratio : B≤4*N+3)
    (h : AtCutoff (grade B) (pairs B) B N w t) : Horizon B N w t := by
  obtain ⟨wide,clock,gradeHigh⟩ := grade_budget large
  have close:=h.close
  refine ⟨h,clock,by omega,?_⟩
  intro x j side affordable
  have cost:=forward_cost h side affordable
  omega

omit hp in
/-- Every large original sparse parent, in particular every such member of
historical Residual4, pays a nonfree high-grade tower in the top half of
its original binary-price window, with a linear necessary forward clock. -/
theorem sparse_horizon {B : ℕ} (large : 262≤B.log2) (live : S B) :
    ∃ w t, Horizon B (B/2) w t ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → Tower P (grade B) w := by
  obtain ⟨w,t,h,paid⟩ := every_sparse (s:=grade B) (q:=pairs B) le_rfl (grade_budget large).1 live
  exact ⟨w,t,horizon_of large (by omega) h,paid⟩

omit hp in
/-- Every large Three parent pays the same kind of high-grade tower inside
the top half of its own row's actual window, including every walled height. -/
theorem three_horizon {B : ℕ} (large : 262≤B.log2) (bot : TriplingNineStackedThree.Bottom B) :
    let N:=PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B
    ∃ w t, Horizon B N w t ∧ ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P B → Tower P (grade B) w := by
  let N:=PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B
  have ratio : B≤4*N+3 := by
    dsimp [N,PhysicalBinaryRank.threeCap,PhysicalBinaryRank.threeDen]
    by_cases first : B%144=91
    · simp [first] <;> omega
    · by_cases sec : B%288=244 <;> simp [first,sec] <;> omega
  obtain ⟨w,t,h,paid⟩ := every_three (s:=grade B) (q:=pairs B) le_rfl (grade_budget large).1 bot
  exact ⟨w,t,horizon_of large ratio h,paid⟩

omit hp in
private theorem halvings_odds (j t : ℕ) : shortcutOddCount j (2^j*t)=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let z:=2^j*t
    have form : 2^(j+1)*t=2*z := by dsimp [z];ring
    have even : Even (2*z) := ⟨z,by omega⟩
    have next : shortcutStep (2*z)=z := by rw [TowerJumpIsCollatz.ss_even _ (by omega)];omega
    rw [form,shortcutOddCount,if_pos even,next]
    simpa only [Nat.add_zero] using ih

omit hp in
private theorem ladder_pair (b : ℕ) :
    shortcutOddCount 2 (1+4*b)=1 ∧ shortcutStep^[2] (1+4*b)=1+3*b := by
  have first : shortcutStep (1+4*b)=2+6*b := by rw [TowerJumpIsCollatz.ss_odd _ (by omega)];omega
  have odd : ¬Even (1+4*b) := by rw [Nat.even_iff];omega
  have even : Even (2+6*b) := by rw [Nat.even_iff];omega
  constructor
  · simp [shortcutOddCount,first,odd,even]
  · change shortcutStep (shortcutStep (1+4*b))=_
    rw [first,TowerJumpIsCollatz.ss_even (2+6*b) (by omega)]
    omega

omit hp in
private theorem ladder_odds (i t : ℕ) : shortcutOddCount (2*i) (1+4^i*t)=i := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    let b:=4^i*t
    rw [show 2*(i+1)=2+(2*i) by omega,show 1+4^(i+1)*t=1+4*b by dsimp [b];ring,
      shortcutOddCount_add,(ladder_pair b).1,(ladder_pair b).2,
      show 1+3*b=1+4^i*(3*t) by dsimp [b];ring,ih]
    omega

omit hp in
private theorem lower_head_count {a H : ℕ} (h : 9*a=1+32*H) :
    shortcutOddCount 5 (a-1)=2 := by
  let x:=(a-1)/8
  have form : a-1=2^3*x := by dsimp [x];omega
  have odd : x%4=3 := by dsimp [x];omega
  have fst : shortcutStep x=(3*x+1)/2 := TowerJumpIsCollatz.ss_odd _ (by omega)
  have odd1 : ¬Even x := by rw [Nat.even_iff];omega
  have odd2 : ¬Even ((3*x+1)/2) := by rw [Nat.even_iff];omega
  rw [show 5=3+2 by decide,shortcutOddCount_add,form,halvings_odds,SecondaryComparisonForms.halvings]
  simp [shortcutOddCount,fst,odd1,odd2]

omit hp in
private theorem upper_head_count {a H : ℕ} (h : 3*a=1+32*H) :
    shortcutOddCount 2 (a-1)=1 := by
  have ev : Even (a-1) := by rw [Nat.even_iff];omega
  have od : ¬Even ((a-1)/2) := by rw [Nat.even_iff];omega
  have step := TowerJumpIsCollatz.ss_even (a-1) (by omega)
  simp [shortcutOddCount,step,ev,od]

omit hp in
/-- The common clock contains exactly q+2 odd inputs on the lower arm and
one on the upper arm. -/
theorem synchronized_odd_counts {s q w t : ℕ} (h : Receipt s q w t) :
    shortcutOddCount (2*q+5) (3^(s+2)*w-1)=q+2 ∧
      shortcutOddCount (2*q+5) (3^(s+3)*w-1)=1 := by
  have lo : 9*(3^(s+2)*w)=1+32*(4^q*t) := by rw [←h.2.2];ring
  have hi : 3*(3^(s+3)*w)=1+32*(4^q*t) := by rw [←h.2.2];ring
  constructor
  · rw [Nat.add_comm (2*q) 5,shortcutOddCount_add,lower_head_count lo,lower_five lo,ladder_odds]
    omega
  · rw [show 2*q+5=2+(2*q+3) by omega,shortcutOddCount_add,upper_head_count hi,upper_two hi]
    have dy : 8*(4^q*t)=2^(2*q+3)*t := by rw [pow_add,pow_mul];norm_num;ring
    rw [dy,halvings_odds]

omit hp in
private theorem count_mono {a b x : ℕ} (small : a≤b) : shortcutOddCount a x ≤ shortcutOddCount b x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le small
  rw [shortcutOddCount_add]
  omega

omit hp in
/-- A purchase of the lower arm at any time, including after the displayed
receipt, has an odd count that grows with its grade. -/
theorem lower_odd_cost {s q B N w t j : ℕ} (h : AtCutoff s q B N w t)
    (enough : 2*s+60≤q) (paid : 1024*shortcutStep^[j] (3^(s+2)*w-1)≤B) :
    s<4*shortcutOddCount j (3^(s+2)*w-1)+4 := by
  let x:=3^(s+2)*w-1
  have time:=forward_cost h (Or.inl rfl) paid
  by_cases tiny : s<4
  · omega
  by_cases short : j<5
  · have big : 0<3^s*w := by
      have wp : 0<w := by obtain ⟨k,hk⟩:=(canonical h.receipt).1;omega
      exact Nat.mul_pos (by positivity) wp
    have raw : 8*(3^s*w)≤x := by dsimp [x];rw [show 3^(s+2)*w=9*(3^s*w) by ring];omega
    have pow : 2^j≤16 := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : j≤4))
    have wallet:=h.scale
    have grade : 2^s*w≤3^s*w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) s)
    have drop:=drop_bound j x
    have weakened:=Nat.mul_le_mul_right (shortcutStep^[j] x) pow
    change 1024*shortcutStep^[j] x≤B at paid
    omega
  let i:=(s-8)/4
  have fits : 5+2*i≤j := by dsimp [i];omega
  have rem : i≤q := by dsimp [i];omega
  obtain ⟨r,form⟩ := Nat.exists_eq_add_of_le rem
  have scale : 4^q*t=4^i*(4^r*t) := by rw [form,pow_add];ring
  have lo : 9*(3^(s+2)*w)=1+32*(4^q*t) := by rw [←h.receipt.2.2];ring
  have pref : shortcutOddCount (5+2*i) x=2+i := by
    dsimp [x]
    rw [shortcutOddCount_add,lower_head_count lo,lower_five lo,scale,ladder_odds]
  have count : 2+i ≤ shortcutOddCount j x := pref ▸ count_mono (x:=x) fits
  change s<4*shortcutOddCount j x+4
  dsimp [i] at count
  omega

omit hp in
/-- At the grade selected by the physical parent's size, any forward
purchase of the lower tower has linear odd-step cost. -/
theorem horizon_odd_cost {B N w t j : ℕ} (large : 330≤B.log2) (h : Horizon B N w t)
    (paid : 1024*shortcutStep^[j] (3^(grade B+2)*w-1)≤B) :
    B.log2+1<40*shortcutOddCount j (3^(grade B+2)*w-1) := by
  have charge:=lower_odd_cost h.1 (show 2*grade B+60≤pairs B from le_rfl) paid
  have high:=(grade_budget (show 262≤B.log2 by omega)).2.2
  omega

/-- Receipts bought by strictly smaller binary comparisons at the current
parent can be used even when both donors are outside its numerical wallet. -/
def EarlierFunded (s w : ℕ) : Prop :=
  Funded (fun n => 8*(n+1)<9*(2^s*w)) s w

/-- The smaller-index bank pays the larger of the two synchronized donors. -/
theorem funded_by_earlier {s w : ℕ} (funded : EarlierFunded s w)
    (small : SparseBinaryDiagonal.Earlier P (2^s*w)) : Tower P s w := by
  obtain ⟨q,t,h,_,fee⟩:=funded
  let n:=1+3^q*t
  have cash : PhysicalBinaryWindow.Window P 9 (8*(n+1)) := by
    intro z zp le
    exact small z zp (by change 8*(n+1)<9*(2^s*w) at fee;omega)
  have labels:=PhysicalBinaryWindow.labels_through hp n cash
  have tlo : t≤3^q*t := Nat.le_mul_of_pos_left _ (by positivity)
  exact of_paid hp h (labels n (by dsimp [n];omega) le_rfl) (labels t h.1 (by dsimp [n];omega))

omit hp in
private theorem initial_earlier_scale (s : ℕ) :
    8*3^(s+4)*(2+3^(2*s+4))<288*2^s*4^(2*s+4) := by
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    have ex : 2*(s+1)+4=(2*s+4)+2 := by omega
    have ea : s+1+4=(s+4)+1 := by omega
    calc 8*3^(s+1+4)*(2+3^(2*(s+1)+4))
        = 24*3^(s+4)*(2+9*3^(2*s+4)) := by rw [ex,ea,pow_add,pow_succ];ring
      _ ≤ 24*3^(s+4)*(9*(2+3^(2*s+4))) := Nat.mul_le_mul_left _ (by omega)
      _ = 27*(8*3^(s+4)*(2+3^(2*s+4))) := by ring
      _ < 32*(288*2^s*4^(2*s+4)) := by omega
      _ = 288*2^(s+1)*4^(2*(s+1)+4) := by rw [ex,pow_add,pow_succ];ring

omit hp in
private theorem earlier_scale {s q : ℕ} (enough : 2*s+4≤q) :
    8*3^(s+4)*(2+3^q)<288*2^s*4^q := by
  induction q, enough using Nat.le_induction with
  | base => exact initial_earlier_scale _
  | succ q _ ih =>
    calc 8*3^(s+4)*(2+3^(q+1))
        ≤ 8*3^(s+4)*(3*(2+3^q)) := by apply Nat.mul_le_mul_left;rw [pow_succ];omega
      _ = 3*(8*3^(s+4)*(2+3^q)) := by ring
      _ < 4*(288*2^s*4^q) := by omega
      _ = 288*2^s*4^(q+1) := by ring

omit hp in
/-- With strictly earlier binary comparisons the same two-arm clock is
affordable from pair 2s+4 onwards. -/
theorem earlier_funded_of_clock {s q w t : ℕ} (h : Receipt s q w t) (enough : 2*s+4≤q) :
    EarlierFunded s w := by
  apply (funded_iff (pay:=fun n => 8*(n+1)<9*(2^s*w)) (fun x y le fee => by omega) s w).mpr
  refine ⟨q,t,h,?_⟩
  have double : 2≤2*t := by have tp:=h.1;omega
  have fee : 3^(s+4)*(8*((1+3^q*t)+1)) < 3^(s+4)*(9*(2^s*w)) := by
    calc 3^(s+4)*(8*((1+3^q*t)+1))
        ≤ 3^(s+4)*(8*((2+3^q)*t)) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          rw [Nat.add_mul];omega
      _ = (8*3^(s+4)*(2+3^q))*t := by ring
      _ < (288*2^s*4^q)*t := Nat.mul_lt_mul_of_pos_right (earlier_scale enough) h.1
      _ ≤ (9*2^s)*(1+32*(4^q*t)) := by
        calc (288*2^s*4^q)*t = (9*2^s)*(32*(4^q*t)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      _ = 3^(s+4)*(9*(2^s*w)) := by rw [←h.2.2];ring
  exact Nat.lt_of_mul_lt_mul_left fee

omit hp in
/-- A purely arithmetic exclusion on the common canonical tower. -/
theorem earlier_funded_of_congruence {s w : ℕ} (unit : w%3≠0)
    (wall : 2^(4*s+13) ∣ 3^(s+4)*w-1) : EarlierFunded s w := by
  obtain ⟨t,f⟩:=wall
  have wp : 0<w := by omega
  have ap : 1<3^(s+4) := Nat.one_lt_pow (by omega) (by decide)
  have big : 1<3^(s+4)*w := ap.trans_le (Nat.le_mul_of_pos_right _ wp)
  have tp : 0<t := by
    by_contra! le
    have z : t=0 := Nat.eq_zero_of_le_zero le
    rw [z,mul_zero] at f
    omega
  let q:=2*s+4
  have dy : 2^(4*s+13)=32*4^q := by
    rw [show 4*s+13=2*q+5 by dsimp [q];omega,pow_add,pow_mul];norm_num;ring
  have eqn : 3^(s+4)*w=1+32*(4^q*t) := by rw [dy] at f; rw [←Nat.mul_assoc];omega
  exact earlier_funded_of_clock ⟨tp,unit,eqn⟩ le_rfl

/-- A hypothetical first failed comparison must avoid the high dyadic
agreement with the synchronized center, at every grade. -/
theorem first_edge_residue {u : ℕ} (first : PhysicalBinaryRank.FirstEdge P u) :
    ∃ s w, u=2^s*w ∧ Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧
      ¬2^(4*s+13) ∣ 3^(s+4)*w-1 ∧ ¬EarlierFunded s w ∧ ¬Tower P s w := by
  obtain ⟨_,s,w,form,odd,unit,near,miss⟩ := PhysicalBinaryRank.first_edge_canonical hp first
  have unpaid : ¬EarlierFunded s w := fun paid =>
    miss (funded_by_earlier hp paid (form ▸ first.2.2))
  exact ⟨s,w,form,odd,unit,near,fun hit => unpaid (earlier_funded_of_congruence unit hit),unpaid,miss⟩

open TriplingPhysicalBitHorizonWords (Route odds)
open private route_gain from Collatz.Community.Ledger.WidePaidMixedClocks

omit hp in
/-- A two-clock lower bound for any physical tower whose binary index is
at least one eighth of the parent. -/
theorem donor_tradeoff_of_scale {s B w x i z : ℕ} {W : List Bool}
    (wp : 0<w) (scale : B≤8*(2^s*w)) (side : x=3^(s+2)*w-1 ∨ x=3^(s+3)*w-1)
    (zp : 0<z) (paid : 1024*z≤B)
    (route : Route W z (shortcutStep^[i] x)) : s<2*(i+odds W) := by
  by_contra! early
  have physical:=grade_floor wp scale side early
  have gain:=route_gain route
  have smaller : z+1<B := by omega
  have under : x<2^(i+odds W)*B := by
    calc x ≤ 2^i*shortcutStep^[i] x := drop_bound i x
      _ ≤ 2^i*(2^(odds W)*(z+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2^(i+odds W)*(z+1) := by rw [pow_add];ring
      _ < _ := Nat.mul_lt_mul_of_pos_left smaller (by positivity)
  omega

omit hp in
/-- A positive paid donor that joins either tower after i steps must spend
enough odd moves to cover the remaining grade. Its own time is unrestricted. -/
theorem donor_tradeoff {s q B N w t x i z : ℕ} {W : List Bool}
    (h : AtCutoff s q B N w t) (side : x=3^(s+2)*w-1 ∨ x=3^(s+3)*w-1)
    (zp : 0<z) (paid : 1024*z≤B)
    (route : Route W z (shortcutStep^[i] x)) : s<2*(i+odds W) := by
  have wp : 0<w := by obtain ⟨k,hk⟩:=(canonical h.receipt).1;omega
  exact donor_tradeoff_of_scale wp h.scale side zp paid route

omit hp in
/-- For the first fortieth of a large parent's bit horizon, all ordinary
routes from any affordable positive donor to either tower need more than
one fortieth of the horizon in odd steps. -/
theorem initial_donor_cost {B N w t x i z : ℕ} {W : List Bool} (large : 262≤B.log2)
    (h : Horizon B N w t) (side : x=3^(grade B+2)*w-1 ∨ x=3^(grade B+3)*w-1)
    (initial : 40*i≤B.log2+1) (zp : 0<z) (paid : 1024*z≤B)
    (route : Route W z (shortcutStep^[i] x)) : B.log2+1<40*odds W := by
  have fee:=donor_tradeoff h.1 side zp paid route
  have gradeHigh:=(grade_budget large).2.2
  omega

/-- The last test can assume the genuinely earlier binary comparisons.
Both available limits apply to the same minimum synchronized donor. -/
def LastWindow (P : ℕ→Prop) (d cap : ℕ) (covered pay : ℕ→Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → ¬2^(4*s+13) ∣ 3^(s+4)*w-1 →
    d*(2^s*w)≤cap → ¬covered (2^s*w) → SparseBinaryDiagonal.Earlier P (2^s*w) →
    ¬Funded (fun n => pay n ∨ 8*(n+1)<9*(2^s*w)) s w → Tower P s w

private theorem local_bank {d cap : ℕ} {covered pay : ℕ→Prop}
    (recover : ∀ u, 0<u → covered u → SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (buy : ∀ s w, Funded pay s w → Tower P s w)
    (test : LastWindow P d cap covered pay) : PhysicalBinaryWindow.Window P d cap := by
  classical
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro up fee
    have small : SparseBinaryDiagonal.Earlier P u := fun z zp lt =>
      ih z lt zp ((Nat.mul_le_mul_left d lt.le).trans fee)
    by_contra fail
    by_cases known : covered u
    · exact fail (recover u up known small)
    obtain ⟨s,w,form,odd,unit,near,res,fresh,miss⟩:=first_edge_residue hp ⟨up,fail,small⟩
    have empty : ¬Funded (fun n => pay n ∨ 8*(n+1)<9*(2^s*w)) s w := by
      rintro ⟨q,t,h,last,paid|cheap⟩
      · exact miss (buy _ _ ⟨q,t,h,last,paid⟩)
      · exact fresh ⟨q,t,h,last,cheap⟩
    exact miss (test s w odd unit near res (by rwa [←form]) (by rwa [←form])
      (by rwa [←form]) empty)

def SparseLast : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B →
    TriplingFullHorizonResidual.Residual4 B → TriplingAgreementBelowWith V P B →
    LastWindow P 2 B (fun u => 196609*(8*u-1)≤B ∨ PhysicalBinaryRank.EarlierSparse B u)
      (fun n => 196609*n≤B)

def ThreeLast : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    LastWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B) (fun n => 1024*n<B)

open private profile_of_double from Collatz.Community.Ledger.PhysicalBinaryRank

/-- Single-parent reconstruction at the sparse rank. -/
theorem sparse_last_bank {B : ℕ} (live : S B) (below : TriplingAgreementBelowWith V P B)
    (test : LastWindow P 2 B (fun u => 196609*(8*u-1)≤B ∨ PhysicalBinaryRank.EarlierSparse B u)
      (fun n => 196609*n≤B)) : PhysicalBinaryWindow.Window P 2 B := by
  apply local_bank hp _ _ test
  · intro u up known small
    rcases known with cash|⟨old,lt⟩
    · exact (OneFamilyStepBridge.labels_of_sparse_below hp live below (by omega : 0<4*u-1)
        (by omega)).trans (OneFamilyStepBridge.labels_of_sparse_below hp live below
        (by omega : 0<8*u-1) cash).symm
    · have rC : V (2*u)=2*u := TriplingOneFamilySparseRequests.rank_at_sparse old
      have rB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse live
      have prof:=profile_of_double old
      have q : TriplingOneFamilySparseRequests.Q P (2*u) := below _ (by omega) (by omega) (by rwa [rC,rB])
      exact (PhysicalBinaryRank.physical_substitution hp prof small).mp q
  · rintro s w ⟨q,t,h,_,cash⟩
    have tlo : t≤3^q*t := Nat.le_mul_of_pos_left _ (by positivity)
    apply of_paid hp h
    · exact OneFamilyStepBridge.labels_of_sparse_below hp live below (by omega) cash
    · exact OneFamilyStepBridge.labels_of_sparse_below hp live below h.1 (by omega)

/-- Single-parent reconstruction on the entire native Three bottom. -/
theorem three_last_bank {B : ℕ} (bot : TriplingNineStackedThree.Bottom B)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P B)
    (test : LastWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B) (fun n => 1024*n<B)) :
    PhysicalBinaryWindow.Window P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B) := by
  apply local_bank hp _ _ test
  · intro u up covered _
    have price:=ThreeOriginalPrices.rank_bottom B bot
    change 1024*(8*u-1)<B at covered
    exact (NativeBottom1024.native_interval hp below (by omega : 0<4*u-1) (by omega)).trans
      (NativeBottom1024.native_interval hp below (by omega : 0<8*u-1) (by omega)).symm
  · rintro s w ⟨q,t,h,_,cash⟩
    have tlo : t≤3^q*t := Nat.le_mul_of_pos_left _ (by positivity)
    have price:=ThreeOriginalPrices.rank_bottom B bot
    apply of_paid hp h
    · exact NativeBottom1024.native_interval hp below (by omega) (by omega)
    · exact NativeBottom1024.native_interval hp below h.1 (by omega)

omit hp in
theorem collatz_iff_sparse_last : (∀ n, 0<n → ReachesOne n) ↔ SparseLast := by
  rw [PhysicalBinaryRank.collatz_iff_sparse_units]
  constructor
  · intro test P inv B bp live r4 below s w odd unit near _ fee off _ _
    exact test P inv B bp live r4 below s w odd unit near fee off
  · intro test P inv B bp live r4 below s w odd _ _ fee _
    have wp : 0<w := by obtain ⟨i,hi⟩:=odd;omega
    exact (PhysicalBinaryRank.edge_iff_tower inv wp rfl).mp
      (sparse_last_bank inv live below (test P inv B bp live r4 below) _ (Nat.mul_pos (by positivity) wp) fee)

omit hp in
theorem collatz_iff_three_last : (∀ n, 0<n → ReachesOne n) ↔ ThreeLast := by
  rw [PhysicalBinaryRank.collatz_iff_three_units]
  constructor
  · intro test P inv B bot below s w odd unit near _ fee off _ _
    exact test P inv B bot below s w odd unit near fee off
  · intro test P inv B bot below s w odd _ _ fee _
    have wp : 0<w := by obtain ⟨i,hi⟩:=odd;omega
    exact (PhysicalBinaryRank.edge_iff_tower inv wp rfl).mp
      (three_last_bank inv bot below (test P inv B bot below) _ (Nat.mul_pos (by positivity) wp) fee)

/-- Grades whose lower endpoint is paid by the strictly earlier binary
comparisons throughout the indicated unit domain. -/
def Oriented (s w : ℕ) : Prop := 2 ≤ s ∨ (s=0 ∧ w%72≠53)

open private F swapFactors from Collatz.Community.Ledger.DeepTowerBinaryBudget

theorem oriented_lower {s w : ℕ} (odd : Odd w) (unit : w%3≠0) (near : (3^s*w)%4=1)
    (side : Oriented s w) (small : SparseBinaryDiagonal.Earlier P (2^s*w)) :
    P (3^(s+2)*w-1) ↔ P 1 := by
  have wp : 0<w := by obtain ⟨k,eqn⟩:=odd;omega
  have raw : P (4*(2^s*w)-1) ↔ P 1 := by
    rcases side with high|⟨rfl,res⟩
    · let d:=s-2
      have eqn : s=d+2 := by dsimp [d];omega
      rw [eqn] at small ⊢
      exact FirstBinaryOrientation.high_grade hp d w wp small
    · simp only [pow_zero,one_mul] at small near ⊢
      exact FirstBinaryOrientation.odd_unit_except hp near unit res small
  have swap := swapFactors (P:=P) hp (s+2) w wp
  rw [show 2^(s+2)*w=4*(2^s*w) by ring] at swap
  exact swap.symm.trans raw

omit hp in
private theorem odd_exit {s h w r : ℕ} (two : 2≤h) (eqn : 3^(s+4)*w=1+2^h*r) :
    shortcutStep^[h] (3^(s+3)*w-1)=r := by
  let d:=h-2
  let a:=3^(s+3)*w
  let z:=2^d*r
  have ex : h=d+2 := by dsimp [d];omega
  have mass : 3*a=1+4*z := by
    calc 3*a=3^(s+4)*w := by dsimp [a];ring
      _ = 1+2^h*r := eqn
      _ = 1+4*z := by rw [ex,pow_add];dsimp [z];ring
  have head : shortcutStep^[2] (a-1)=z := by
    change shortcutStep (shortcutStep (a-1))=_
    rw [TowerJumpIsCollatz.ss_even (a-1) (by omega),TowerJumpIsCollatz.ss_odd ((a-1)/2) (by omega)]
    omega
  change shortcutStep^[h] (a-1)=r
  rw [ex,iterate_add_apply,head]
  exact SecondaryComparisonForms.halvings _ _

omit hp in
/-- The odd part of the next ternary mass is an ordinary representative of
the upper tower at every nonfree crest. -/
theorem upper_odd_rep {s w : ℕ} (odd : Odd w) (near : (3^s*w)%4=1) :
    ∃ h r, 2≤h ∧ Odd r ∧ 3^(s+4)*w=1+2^h*r ∧ shortcutStep^[h] (3^(s+3)*w-1)=r := by
  have wp : 0<w := by obtain ⟨i,hi⟩:=odd;omega
  have ap : 1<3^(s+4) := Nat.one_lt_pow (by omega) (by decide)
  have big : 1<3^(s+4)*w := ap.trans_le (Nat.le_mul_of_pos_right _ wp)
  have mass : 3^(s+4)*w=81*(3^s*w) := by ring
  obtain ⟨h,r,orr,form⟩:=Nat.exists_eq_two_pow_mul_odd (n:=3^(s+4)*w-1) (by omega)
  have eqn : 3^(s+4)*w=1+2^h*r := by omega
  have par:=Nat.odd_iff.mp orr
  have two : 2≤h := by
    by_contra! low
    interval_cases h <;> norm_num at form <;> omega
  exact ⟨h,r,two,orr,eqn,odd_exit two eqn⟩

/-- At an oriented grade the initial tower comparison is exactly the
ordinary odd representative's agreement with one. -/
theorem oriented_iff_odd {s h w r : ℕ} (odd : Odd w) (unit : w%3≠0) (near : (3^s*w)%4=1)
    (side : Oriented s w) (small : SparseBinaryDiagonal.Earlier P (2^s*w))
    (two : 2≤h) (form : 3^(s+4)*w=1+2^h*r) :
    Tower P s w ↔ (P r ↔ P 1) := by
  have low:=oriented_lower hp odd unit near side small
  have trace:=label_iterate hp h (3^(s+3)*w-1)
  rw [odd_exit two form] at trace
  exact ⟨fun tower => trace.symm.trans (tower.symm.trans low),
    fun paid => low.trans (trace.trans paid).symm⟩

omit hp in
private theorem power_cutoff {s h : ℕ} (enough : 2*s+20≤3*h) : 81*3^s≤2^h*2^s := by
  have cube : (81*3^s)^3≤(2^h*2^s)^3 := by
    calc
      (81*3^s)^3 = 81^3*27^s := by
        rw [mul_pow,←pow_mul,mul_comm s 3,pow_mul];norm_num
      _ ≤ 2^20*32^s := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) s)
      _ = 2^(20+5*s) := by rw [pow_add,pow_mul];norm_num
      _ ≤ 2^(3*h+3*s) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^h*2^s)^3 := by rw [pow_add,mul_pow,←pow_mul,←pow_mul,mul_comm h 3,mul_comm s 3]
  by_contra! lt
  nlinarith only [cube, Nat.pow_lt_pow_left lt (by decide : 3≠0)]

/-- For every oriented hypothetical first failure the odd part cannot be
cheap enough for earlier comparisons. This bounds its dyadic valuation in
terms of the tower grade, at every grade at least two. -/
theorem first_oriented_cutoff {u s w : ℕ} (first : PhysicalBinaryRank.FirstEdge P u)
    (form : u=2^s*w) (odd : Odd w) (unit : w%3≠0) (near : (3^s*w)%4=1) (side : Oriented s w) :
    ∃ h r, 2≤h ∧ Odd r ∧ 3^(s+4)*w=1+2^h*r ∧ ¬(P r ↔ P 1) ∧
      9*u≤8*(r+1) ∧ 2^h*2^s<81*3^s ∧ 3*h<2*s+20 := by
  obtain ⟨h,r,two,orr,mass,_⟩:=upper_odd_rep odd near
  have wp : 0<w := by obtain ⟨k,eqn⟩:=odd;omega
  have rp : 0<r := by obtain ⟨k,eqn⟩:=orr;omega
  have miss : ¬Tower P s w := fun t => first.2.1 ((PhysicalBinaryRank.edge_iff_tower hp wp form).mpr t)
  have earlier := first.2.2
  have bad : ¬(P r ↔ P 1) := fun paid =>
    miss ((oriented_iff_odd hp odd unit near side (form ▸ earlier) two mass).mpr paid)
  have expensive : 9*u≤8*(r+1) := by
    by_contra! fee
    exact bad (PhysicalBinaryWindow.labels_through hp r
      (fun z zp cost => earlier z zp (by omega)) r rp le_rfl)
  have ur : u≤r := by omega
  have upper : 2^h*2^s<81*3^s := by
    by_contra! le
    have left := Nat.mul_le_mul_right w le
    have right := Nat.mul_le_mul_left (2^h) ur
    rw [form] at right
    rw [Nat.mul_assoc,Nat.mul_assoc] at left
    have ex : 81*(3^s*w)=1+2^h*r := by rw [←mass];ring
    omega
  exact ⟨h,r,two,orr,mass,bad,expensive,upper,by by_contra! high;exact upper.not_ge (power_cutoff high)⟩

/-- A remaining oriented comparison has a unique odd cofactor to test.
The parameter restrictions record what a first failure would require.
Grades with undetermined orientation retain the general adjacent tower. -/
def UpperUnpaid (pay : ℕ→Prop) (s w : ℕ) : Prop :=
  Oriented s w → ∃ h r, 2≤h ∧ Odd r ∧ 3^(s+4)*w=1+2^h*r ∧
    9*(2^s*w)≤8*(r+1) ∧ ¬pay r ∧ 2^h*2^s<81*3^s ∧ 3*h<2*s+20

def OddWindow (P : ℕ→Prop) (d cap : ℕ) (covered pay : ℕ→Prop) : Prop :=
  ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → ¬2^(4*s+13) ∣ 3^(s+4)*w-1 →
    d*(2^s*w)≤cap → ¬covered (2^s*w) → SparseBinaryDiagonal.Earlier P (2^s*w) →
    ¬Funded (fun n => pay n ∨ 8*(n+1)<9*(2^s*w)) s w →
    UpperUnpaid pay s w → Tower P s w

theorem last_of_odd_window {d cap : ℕ} {covered pay : ℕ→Prop}
    (labels : ∀ r, 0<r → pay r → (P r ↔ P 1)) (test : OddWindow P d cap covered pay) :
    LastWindow P d cap covered pay := by
  classical
  intro s w odd unit near res fee off small fresh
  by_contra miss
  have wp : 0<w := by obtain ⟨k,eqn⟩:=odd;omega
  have first : PhysicalBinaryRank.FirstEdge P (2^s*w) :=
    ⟨Nat.mul_pos (by positivity) wp,fun edge => miss ((PhysicalBinaryRank.edge_iff_tower hp wp rfl).mp edge),small⟩
  apply miss (test s w odd unit near res fee off small fresh _)
  intro side
  obtain ⟨h,r,two,orr,form,bad,exp,bound,valuation⟩:=
    first_oriented_cutoff hp first rfl odd unit near side
  have rp : 0<r := by obtain ⟨k,eqn⟩:=orr;omega
  exact ⟨h,r,two,orr,form,exp,fun payr => bad (labels r rp payr),bound,valuation⟩

def SparseOddTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0<B → S B →
    TriplingFullHorizonResidual.Residual4 B → TriplingAgreementBelowWith V P B →
    OddWindow P 2 B (fun u => 196609*(8*u-1)≤B ∨ PhysicalBinaryRank.EarlierSparse B u)
      (fun n => 196609*n≤B)

def ThreeOddTest : Prop :=
  ∀ (P : ℕ→Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, TriplingNineStackedThree.Bottom B →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P B →
    OddWindow P (PhysicalBinaryRank.threeDen B) (PhysicalBinaryRank.threeCap B)
      (PhysicalBinaryRank.threeCovered B) (fun n => 1024*n<B)

omit hp in
/-- The original sparse comparison can additionally discard all oriented
grades whose ordinary upper odd part would be paid. -/
theorem collatz_iff_sparse_odd : (∀ n, 0<n → ReachesOne n) ↔ SparseOddTest := by
  rw [collatz_iff_sparse_last]
  constructor
  · intro test P inv B bp live r4 below s w odd unit near res fee off small fresh _
    exact test P inv B bp live r4 below s w odd unit near res fee off small fresh
  · intro test P inv B bp live r4 below
    exact last_of_odd_window inv (fun _ pos cash => OneFamilyStepBridge.labels_of_sparse_below inv live below pos cash)
      (test P inv B bp live r4 below)

omit hp in
/-- The identical odd-part restriction uses the native Three wallet and all
three complete physical rows. -/
theorem collatz_iff_three_odd : (∀ n, 0<n → ReachesOne n) ↔ ThreeOddTest := by
  rw [collatz_iff_three_last]
  constructor
  · intro test P inv B bot below s w odd unit near res fee off small fresh _
    exact test P inv B bot below s w odd unit near res fee off small fresh
  · intro test P inv B bot below
    have price:=ThreeOriginalPrices.rank_bottom B bot
    exact last_of_odd_window inv (fun r pos (cash : 1024*r<B) => NativeBottom1024.native_interval inv below pos (by omega))
      (test P inv B bot below)

omit hp in
/-- The common remaining statement and the two positive physical payments,
at the original ranks and on the complete physical rows. -/
theorem ranked_payments :
    ((∀ n, 0<n → ReachesOne n) ↔ SparseOddTest) ∧
    ((∀ n, 0<n → ReachesOne n) ↔ ThreeOddTest) ∧
    (∀ B, 262≤B.log2 → S B → ∃ w t, Horizon B (B/2) w t ∧
      ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith V P B → Tower P (grade B) w) ∧
    (∀ B, 262≤B.log2 → TriplingNineStackedThree.Bottom B →
      ∃ w t, Horizon B (PhysicalBinaryRank.threeCap B / PhysicalBinaryRank.threeDen B) w t ∧
        ∀ P : ℕ→Prop, (∀ n, P n ↔ P (shortcutStep n)) →
          TriplingAgreementBelowWith TriplingNineStackedThree.rank P B → Tower P (grade B) w) :=
  ⟨collatz_iff_sparse_odd,collatz_iff_three_odd,fun _ high live => sparse_horizon high live,
    fun _ high bot => three_horizon high bot⟩

#print axioms ranked_payments
#print axioms last_of_odd_window
#print axioms collatz_iff_sparse_odd
#print axioms collatz_iff_three_odd
#print axioms oriented_iff_odd
#print axioms first_oriented_cutoff
#print axioms sparse_last_bank
#print axioms three_last_bank
#print axioms collatz_iff_sparse_last
#print axioms collatz_iff_three_last
#print axioms donor_tradeoff
#print axioms initial_donor_cost
#print axioms funded_by_earlier
#print axioms earlier_funded_of_congruence
#print axioms first_edge_residue
#print axioms synchronized_odd_counts
#print axioms lower_odd_cost
#print axioms horizon_odd_cost
#print axioms grade_budget
#print axioms sparse_horizon
#print axioms three_horizon
#print axioms funded_iff
#print axioms terminal_minimum
#print axioms collatz_iff_sparse_remainder
#print axioms collatz_iff_three_remainder
#print axioms near_cutoff
#print axioms every_sparse
#print axioms every_three
#print axioms genuinely_uncovered
#print axioms forward_cost
#print axioms synchronized
#print axioms terminal_price
#print axioms canonical
#print axioms sparse_paid
#print axioms three_paid

end CollatzConjecture.AdjacentTowerPayments
