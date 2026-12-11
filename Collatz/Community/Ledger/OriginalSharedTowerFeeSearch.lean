import Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
import Collatz.Community.Ledger.OriginalUniformIncomingWord
import Collatz.Community.Ledger.WidePaidShortPaths
import Collatz.Ledger.ShortcutOddCountMoment

/-! # The optimal affine incoming price through the fourth upper iterate at height 50

On the full shared-tower class the maximum reciprocal donor slope equals
`3^50 / 2^62`. A finite exact inverse tree bounds every word allowed by
the ternary stride. The ordinary 66-step upper tower attains equality at
upper clock four throughout the progression.
-/
namespace CollatzConjecture.OriginalSharedTowerFeeSearch

open Function
open TriplingPhysicalBitHorizonWords (Route odds odds_le offset offset_bound route_iff itinerary)
open private route_append odds_append from Collatz.Community.Ledger.DeepMersenneMixedPurchase
open private words from Collatz.Community.Ledger.OriginalPairSimultaneousHalvings
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000

abbrev base : ℕ := 83316916396995709800983914
abbrev stride : ℕ := 128*3^50
abbrev p (s : ℕ) := shortcutOddCount s 953
abbrev H (s : ℕ) := 50+2+p s
abbrev target (s : ℕ) := T^[s] (9*base-1)
abbrev targetStride (s : ℕ) := 2^(7-s)*3^(H s)

/-- The positive parents in the height-50 cylinder have precisely this
single progression, including its least nonnegative representative. -/
theorem class_iff (P : ℕ) : (P%128=106 ∧ 3^50∣8192*P+25) ↔ ∃ t, P=base+stride*t := by
  constructor
  · rintro ⟨bits,trits⟩
    have row : P ≡ base [MOD 128] := bits.trans (by decide)
    have tern : P ≡ base [MOD 3^50] := by
      apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 8192).pow_left 50)
      apply Nat.ModEq.add_right_cancel' 25
      exact (Nat.modEq_zero_iff_dvd.mpr trits).trans
        (Nat.modEq_zero_iff_dvd.mpr (by decide +kernel : 3^50∣8192*base+25)).symm
    have both:=(Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 128 3).pow_right 50)).mp ⟨row,tern⟩
    have rem : P%stride=base := Eq.trans both (Nat.mod_eq_of_lt (by decide +kernel))
    exact ⟨P/stride,by simpa only [rem] using (Nat.mod_add_div P stride).symm⟩
  · rintro ⟨t,rfl⟩
    have baseBits : base%128=106 := by decide +kernel
    have baseTrits : 3^50∣8192*base+25 := by decide +kernel
    constructor
    · rw [stride,Nat.mul_assoc,Nat.add_mul_mod_self_left,baseBits]
    · rw [show 8192*(base+stride*t)+25=(8192*base+25)+3^50*(8192*128*t) by dsimp only [stride];ring]
      exact dvd_add baseTrits (dvd_mul_right ..)

/-- The physical original upper at each of the first five clocks. -/
theorem target_line (s t : ℕ) (early : s ≤ 4) :
    T^[s] (9*(base+stride*t)-1)=target s+targetStride s*t := by
  have binary : 2^s*2^(7-s)=2^7 := by rw [←pow_add,show s+(7-s)=7 by omega]
  have coeff : 9*stride=2^s*(2^(7-s)*3^52) := by rw [←Nat.mul_assoc (2^s),binary];decide +kernel
  have original : 9*(base+stride*t)-1=(9*base-1)+2^s*(2^(7-s)*3^52*t) := by
    rw [Nat.mul_add,←Nat.mul_assoc,coeff,Nat.mul_assoc]
    have pos : 0<9*base := by decide +kernel
    omega
  have counts : ∀ i : Fin 5, shortcutOddCount i.val (9*base-1)=p i.val := by decide +kernel
  rw [original,shortcutIterate_add_pow,shortcutSlope_eq_three_pow,counts ⟨s,by omega⟩]
  have form : H s=p s+52 := by dsimp only [H];omega
  dsimp only [target,targetStride]
  rw [form,pow_add]
  ring

/-- Every further step has numerator at least two in the normalized
price bound. If the binary demand fits inside the remaining odd budget,
all paths at that node satisfy it. -/
private theorem enough {d h : ℕ} (small : d ≤ h) {w : List Bool} (budget : odds w ≤ h) :
    2^d ≤ 2^w.length*3^(h-odds w) := calc
  _ ≤ (2:ℕ)^h := Nat.pow_le_pow_right (by decide) small
  _ = 2^(odds w)*2^(h-odds w) := by rw [←pow_add,Nat.add_sub_of_le budget]
  _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (odds_le w)) (Nat.pow_le_pow_left (by decide) _)

/-- The reverse even predecessor is always available. The odd one is
available exactly at residue two modulo three and consumes an odd digit. -/
private def inspect : ℕ→ℕ→ℕ→Bool
  | 0,_,_ => true
  | d+1,h,x => if d+1 ≤ h then true else
      decide (2^(d+1) ≤ 3^h) && (inspect d h (2*x) &&
        (if 0 < h ∧ x%3=2 then inspect d (h-1) ((2*x-1)/3) else true))

private theorem sound {d h x : ℕ} (cert : inspect d h x=true) {w : List Bool} {y : ℕ}
    (route : Route w y x) (budget : odds w ≤ h) : 2^d ≤ 2^w.length*3^(h-odds w) := by
  induction d generalizing h x w with
  | zero => exact enough (Nat.zero_le _) budget
  | succ d ih =>
    by_cases safe : d+1 ≤ h
    · exact enough safe budget
    simp only [inspect,ite_eq_right safe,Bool.and_eq_true,decide_eq_true_eq] at cert
    rcases w.eq_nil_or_concat with rfl|⟨v,b,rfl⟩
    · simpa [odds] using cert.1
    · rw [List.concat_eq_append] at route budget ⊢
      obtain ⟨z,pre,last⟩:=(route_append v [b] y x).mp route
      have size : (v++[b]).length=v.length+1 := by simp
      cases b with
      | false =>
        obtain ⟨r,even,final⟩:=last
        change r=x at final
        subst r
        rw [even] at pre
        have number : odds (v++[false])=odds v := by rw [odds_append];rfl
        rw [number] at budget ⊢
        rw [size,pow_succ',pow_succ' (2:ℕ) v.length,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (ih cert.2.1 pre budget)
      | true =>
        obtain ⟨r,odd,final⟩:=last
        change r=x at final
        subst r
        have number : odds (v++[true])=odds v+1 := by rw [odds_append];rfl
        rw [number] at budget ⊢
        have allow : 0 < h ∧ x%3=2 := by omega
        have original : (2*x-1)/3=z := by omega
        have child:=cert.2.2
        rw [ite_eq_left allow,original] at child
        have rem : odds v ≤ h-1 := by omega
        have diff : h-(odds v+1)=(h-1)-odds v := by omega
        rw [size,pow_succ',pow_succ' (2:ℕ) v.length,Nat.mul_assoc,diff]
        exact Nat.mul_le_mul_left _ (ih child pre rem)

private theorem trees : ∀ s : Fin 5, inspect (62+s.val) (H s.val) (target s.val)=true := by decide +kernel

/-- Sharp rational bound on the incoming slope, for every length and every
word permitting the odd budget of the entire height-50 progression. -/
theorem sharp_bound {s y : ℕ} (early : s ≤ 4) {w : List Bool}
    (path : Route w y (target s)) (budget : odds w ≤ H s) :
    2^(62+s)*3^(odds w) ≤ 3^(H s)*2^w.length := by
  have bound:=sound (trees ⟨s,by omega⟩) path budget
  calc
    _ ≤ (2^w.length*3^(H s-odds w))*3^(odds w) := Nat.mul_le_mul_right _ bound
    _ = _ := by rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel budget,Nat.mul_comm]

/-- The paper fee exceeds the sharp maximum and excludes the proposed
uniform word. -/
theorem excludes {s y : ℕ} (early : s ≤ 4) {w : List Bool}
    (path : Route w y (target s)) (budget : odds w ≤ H s) :
    2^s*3^(odds w) < 196609*2^w.length*3^(p s+2) := by
  have b:=sharp_bound early path budget
  have rate : 3^50 < 196609*2^62 := by decide +kernel
  have ahead:=Nat.mul_lt_mul_of_pos_right rate (by positivity : 0 < 3^(p s+2)*2^w.length)
  apply Nat.lt_of_mul_lt_mul_left (a:=2^62)
  calc
    _ = 2^(62+s)*3^(odds w) := by rw [pow_add,Nat.mul_assoc]
    _ ≤ 3^(H s)*2^w.length := b
    _ = 3^50*(3^(p s+2)*2^w.length) := by rw [show H s=50+(p s+2) by dsimp only [H];omega,pow_add,Nat.mul_assoc]
    _ < _ := ahead
    _ = _ := by ring

/-- Direct adapter from whole-progression integrality and the proposed
paper price. Only one actual base route is needed. -/
theorem stride_excludes {s y : ℕ} (early : s ≤ 4) {w : List Bool}
    (path : Route w y (target s)) (consistent : 3^(odds w)∣2^w.length*targetStride s)
    (paid : 196609*(2^w.length*targetStride s) ≤ 3^(odds w)*stride) : False := by
  have div : 3^(odds w) ∣ 2^(w.length+(7-s))*3^(H s) := by
    simpa only [targetStride,pow_add,Nat.mul_assoc] using consistent
  have capD:=((by decide : Nat.Coprime 3 2).pow (odds w) (w.length+(7-s))).dvd_of_dvd_mul_left div
  have cap : odds w ≤ H s := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp
    (Nat.le_of_dvd (by positivity) capD)
  have formG : 3^(H s)=3^50*3^(p s+2) := by rw [show H s=50+(p s+2) by dsimp only [H];omega,pow_add]
  have formD : 128=2^s*2^(7-s) := by rw [←pow_add,show s+(7-s)=7 by omega];decide
  apply (excludes early path cap).not_ge
  apply Nat.le_of_mul_le_mul_right (c:=2^(7-s)*3^50) _ (by positivity)
  calc
    _ = 196609*(2^w.length*targetStride s) := by dsimp only [targetStride];rw [formG];ring
    _ ≤ 3^(odds w)*stride := paid
    _ = _ := by dsimp only [stride];rw [formD];ring

abbrev best : ℕ := 535217349865917906943

/-- The extremal upper word is realized on every parent in the full
progression, including its intercept. The maximal integer fee is 155669. -/
theorem attained (t : ℕ) : let P:=base+stride*t; let y:=best+2^69*t
    T^[66] y=T^[4] (9*P-1) ∧ shortcutOddCount 66 y=55 ∧ 155669*y ≤ P := by
  dsimp only
  have upperLine : 9*(base+stride*t)-1=(9*base-1)+2^4*((9*(stride/16))*t) := by
    have scale : 9*stride=2^4*(9*(stride/16)) := by decide +kernel
    rw [Nat.mul_add,←Nat.mul_assoc,scale,Nat.mul_assoc]
    have pos : 0 < 9*base := by decide +kernel
    omega
  have donorLine : best+2^69*t=best+2^66*(8*t) := by rw [←Nat.mul_assoc];rfl
  refine ⟨?_,?_,?_⟩
  · rw [donorLine,upperLine,shortcutIterate_add_pow,shortcutIterate_add_pow,
      show T^[66] best=T^[4] (9*base-1) by decide +kernel,
      show shortcutSlope 66 best=3^55 by decide +kernel,
      show shortcutSlope 4 (9*base-1)=27 by decide +kernel,←Nat.mul_assoc,←Nat.mul_assoc]
    rfl
  · rw [donorLine,shortcutOddCount_add_pow];decide +kernel
  · have intercept : 155669*best ≤ base := by decide +kernel
    have rate : 155669*2^69 ≤ stride := by decide +kernel
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add intercept (Nat.mul_le_mul_right t rate)

/-- Any single word funded on the entire physical affine progression has
fee at most the sharp rational reciprocal slope. -/
theorem optimal_uniform {s F : ℕ} (early : s ≤ 4) {w : List Bool}
    (all : OriginalUniformIncomingWord.Uniform w F base stride (target s) (targetStride s)) :
    2^62*F ≤ 3^50 := by
  obtain ⟨budget,paid,y,_,path⟩:=OriginalUniformIncomingWord.bounds all
  have b:=sharp_bound early path budget
  have split : 128=2^s*2^(7-s) := by rw [←pow_add,show s+(7-s)=7 by omega];decide
  have rate : F*(2^w.length*3^(H s)) ≤ 3^(odds w)*(2^s*3^50) := by
    apply Nat.le_of_mul_le_mul_right (c:=2^(7-s)) _ (by positivity)
    calc
      _ = F*(2^w.length*targetStride s) := by dsimp only [targetStride];ring
      _ ≤ 3^(odds w)*stride := paid
      _ = _ := by dsimp only [stride];rw [split];ring
  apply Nat.le_of_mul_le_mul_right (c:=2^w.length*3^(H s)) _ (by positivity)
  calc
    _ = 2^62*(F*(2^w.length*3^(H s))) := by ring
    _ ≤ 2^62*(3^(odds w)*(2^s*3^50)) := Nat.mul_le_mul_left _ rate
    _ = (2^(62+s)*3^(odds w))*3^50 := by rw [pow_add];ring
    _ ≤ (3^(H s)*2^w.length)*3^50 := Nat.mul_le_mul_right _ b
    _ = _ := by ring

/-- Literal characterization by the largest integer fee, quantifying over
the original congruence conditions and requiring one word for all parents. -/
theorem full_class_iff (F : ℕ) :
    (∃ s ≤ 4, ∃ w : List Bool, ∀ P : ℕ, P%128=106 → 3^50∣8192*P+25 →
      ∃ y>0, F*y ≤ P ∧ Route w y (T^[s] (9*P-1))) ↔ F ≤ 155669 := by
  constructor
  · rintro ⟨s,early,w,all⟩
    have uniform : OriginalUniformIncomingWord.Uniform w F base stride (target s) (targetStride s) := by
      intro t
      obtain ⟨phase,mass⟩:=(class_iff (base+stride*t)).mpr ⟨t,rfl⟩
      simpa only [target_line s t early] using all _ phase mass
    have next : 2^62*155670 > 3^50 := by decide +kernel
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left ((optimal_uniform early uniform).trans_lt next))
  · intro Fcap
    obtain ⟨w,length,path⟩:=words 66 best
    rw [show T^[66] best=target 4 by decide +kernel] at path
    have count : odds w=55 := by
      have count:=(itinerary path).2.symm
      rwa [length,show shortcutOddCount 66 best=55 by decide +kernel] at count
    have uniform : OriginalUniformIncomingWord.Uniform w F base stride (target 4) (targetStride 4) := by
      apply (OriginalUniformIncomingWord.uniform_iff ..).mpr
      refine ⟨best,2^69,by decide +kernel,?_,path,?_,?_⟩
      · exact (Nat.mul_le_mul_right best Fcap).trans (by decide +kernel)
      · rw [length,count];decide +kernel
      · exact (Nat.mul_le_mul_right (2^69) Fcap).trans (by decide +kernel)
    refine ⟨4,by decide,w,?_⟩
    intro P phase mass
    obtain ⟨t,rfl⟩:=(class_iff P).mp ⟨phase,mass⟩
    rw [target_line 4 t (by decide)]
    exact uniform t

private theorem margins : ∀ s : Fin 5,
    3^(H s)*base+155670*2^(62+s.val)*2^(H s) < 155670*2^(62+s.val)*target s ∧
    3^(H s)*stride ≤ 155670*2^(62+s.val)*targetStride s := by decide +kernel

/-- This bound also applies to a donor chosen just for one parent. Its
word need only use at most the odd digits supplied by the full cylinder.
The clock and all intermediate values are unrestricted. -/
theorem pointwise_fee {P s j y F : ℕ} (phase : P%128=106) (mass : 3^50∣8192*P+25)
    (early : s ≤ 4) (hit : T^[j] y=T^[s] (9*P-1))
    (budget : shortcutOddCount j y ≤ H s) (paid : F*y ≤ P) : F ≤ 155669 := by
  obtain ⟨t,rfl⟩:=(class_iff P).mp ⟨phase,mass⟩
  rw [target_line _ _ early] at hit
  let h:=shortcutOddCount j y
  let K:=2^(62+s)
  let D:=3^(H s)
  let X:=target s+targetStride s*t
  have centerPos : ∀ i : Fin 5, 0<target i := by decide +kernel
  have factor : X=target s+3^h*(2^(7-s)*3^(H s-h)*t) := by
    dsimp only [X,targetStride]
    have eqn : 3^(H s)=3^h*3^(H s-h) := by rw [←pow_add,Nat.add_sub_of_le budget]
    rw [eqn];ring
  obtain ⟨z,_,center,_,cz,_⟩:=WidePaidShortPaths.lift_from_center
    (centerPos ⟨s,by omega⟩) (rfl : shortcutOddCount j y=h) (hit.trans factor)
  obtain ⟨w,wlen,path⟩:=words j z
  rw [center] at path
  have num : odds w=h := by
    have eqn:=(itinerary path).2.symm
    rwa [wlen,cz] at eqn
  have gain : K*3^h ≤ D*2^j := by
    have g:=sharp_bound early path (num ▸ budget)
    rwa [num,wlen] at g
  have hlen : h ≤ j := shortcutOddCount_le j y
  have shift : 3^h*2^(j-h) ≤ 2^j*2^(H s) := calc
    _ ≤ (2^h*2^h)*2^(j-h) := Nat.mul_le_mul_right _ (by
      rw [←mul_pow];exact Nat.pow_le_pow_left (by decide) _)
    _ = 2^h*2^j := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le hlen]
    _ ≤ _ := by rw [Nat.mul_comm (2^j)];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) budget)
  have form:=TriplingMixedInverseWalletSlope.mixed_affine_bound j y
  change 2^j*(T^[j] y+1) ≤ 3^h*y+3^h*2^(j-h) at form
  rw [hit] at form
  have app : 2^j*X ≤ 3^h*y+2^j*2^(H s) :=
    (Nat.mul_le_mul_left (2^j) (Nat.le_succ X)).trans (form.trans (Nat.add_le_add_left shift _))
  have upper : K*X ≤ D*y+K*2^(H s) := by
    apply Nat.le_of_mul_le_mul_left (c:=2^j) _ (by positivity)
    calc
      _ = K*(2^j*X) := by ring
      _ ≤ K*(3^h*y+2^j*2^(H s)) := Nat.mul_le_mul_left _ app
      _ = (K*3^h)*y+K*(2^j*2^(H s)) := by ring
      _ ≤ (D*2^j)*y+K*(2^j*2^(H s)) := Nat.add_le_add_right (Nat.mul_le_mul_right _ gain) _
      _ = _ := by ring
  obtain ⟨baseGap,stepGap⟩:=margins ⟨s,by omega⟩
  have gap : D*(base+stride*t)+155670*K*2^(H s)<155670*K*X := calc
    _ = (D*base+155670*K*2^(H s))+(D*stride)*t := by ring
    _ < (155670*K*target s)+(155670*K*targetStride s)*t :=
      Nat.add_lt_add_of_lt_of_le baseGap (Nat.mul_le_mul_right t stepGap)
    _ = _ := by dsimp only [X];ring
  by_contra! bad
  have cost : 155670*y ≤ base+stride*t :=
    (Nat.mul_le_mul_right y (show 155670 ≤ F by omega)).trans paid
  apply gap.not_ge
  calc
    _ = 155670*(K*X) := by ring
    _ ≤ 155670*(D*y+K*2^(H s)) := Nat.mul_le_mul_left _ upper
    _ = D*(155670*y)+155670*K*2^(H s) := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ cost) _

/-- An actual paper-funded path anywhere in the complete class must
consume at least one ternary digit beyond its uniform inverse address. -/
theorem paid_needs_more {P s j y : ℕ} (phase : P%128=106) (mass : 3^50∣8192*P+25)
    (early : s ≤ 4) (hit : T^[j] y=T^[s] (9*P-1)) (paid : 196609*y ≤ P) :
    H s < shortcutOddCount j y := by
  by_contra! budget
  exact (by decide : ¬196609 ≤ 155669) (pointwise_fee phase mass early hit budget paid)

/-- For each individual parent, the same integer fee is exactly
attainable under the first five clocks' respective odd budgets. -/
theorem pointwise_iff {P F : ℕ} (phase : P%128=106) (mass : 3^50∣8192*P+25) :
    (∃ s ≤ 4, ∃ j y, 0<y ∧ F*y ≤ P ∧ shortcutOddCount j y ≤ H s ∧
      T^[j] y=T^[s] (9*P-1)) ↔ F ≤ 155669 := by
  constructor
  · rintro ⟨s,early,j,y,_,paid,budget,hit⟩
    exact pointwise_fee phase mass early hit budget paid
  · intro fee
    obtain ⟨t,rfl⟩:=(class_iff P).mp ⟨phase,mass⟩
    obtain ⟨hit,count,paid⟩:=attained t
    refine ⟨4,by decide,66,best+2^69*t,?_,(Nat.mul_le_mul_right _ fee).trans paid,?_,hit⟩
    · exact (by decide +kernel : 0<best).trans_le (Nat.le_add_right ..)
    · rw [count];decide +kernel

#print axioms sharp_bound
#print axioms stride_excludes
#print axioms attained
#print axioms full_class_iff
#print axioms paid_needs_more
#print axioms pointwise_iff
end CollatzConjecture.OriginalSharedTowerFeeSearch
