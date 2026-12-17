import Collatz.Community.Ledger.AffineSourceEscapeTree
import Collatz.Community.Ledger.TriplingFullHorizonProgression
import Mathlib.Data.Nat.Size


/-!
For every K, arbitrarily large live row-zero parents have a finite least ordinary
source-wallet height above K*C. The specific threshold is characterized by
`TiedSourceUnboundedHeight.peak_iff`. The liveness and original sparse-set
counting conclusions are `unbounded` and `high_share` in the same namespace.
-/

/-! Capped ancestors of the row-zero source. At the last dyadic denominator,
    the second evaluation becomes a positive ordinary integer. A bounded number
    of odd inverse steps can consume its agreement modulo a power of three. -/
namespace CollatzConjecture.TiedSourceInverseBarrier
open Function

/-- Bounds for the offset of every affine shortcut word, with its actual multiplier. -/
theorem word_bounds (k z : ℕ) : ∃ o e : ℕ, o+e=k ∧
    3^o*(z+1) ≤ 2^k*(shortcutStep^[k] z+1) ∧
    2^k*(shortcutStep^[k] z+1) ≤ 3^o*z+3^k := by
  obtain ⟨lo,hi⟩ := shortcutIterate_add_one_bounds k z
  rw [shortcutSlope_eq_three_pow] at lo hi
  exact ⟨shortcutOddCount k z, k-shortcutOddCount k z, by have := shortcutOddCount_le k z; omega,lo,hi⟩

/-- At reverse depth j+2 the shadow b is an integer ≥ 3 and the coefficient of
    d=C−1 is at least nine. This packages all inverse words of that length. -/
theorem integral_layer {j r z d : ℕ} (root : 2^(j+2)*(r+1)=3^j*(27*d+29))
    (hit : shortcutStep^[j+2] z=r) :
    ∃ b m : ℕ, z=b+m*d ∧ 3 ≤ b ∧ 9 ≤ m ∧ 27*(b+1) ≤ 29*m := by
  obtain ⟨o,e,oe,lo,hi⟩ := word_bounds (j+2) z
  rw [hit,root] at lo hi
  let m := 3*3^e
  have prod : 3^o*m=27*3^j := by
    calc
      3^o*m=3*(3^o*3^e) := by dsimp [m]; ring
      _ = _ := by rw [←pow_add,oe,pow_add]; ring
  have top : (3:ℕ)^(j+2)=9*3^j := by rw [pow_add]; ring
  have oLe : (3:ℕ)^o ≤ 9*3^j := top ▸ Nat.pow_le_pow_right (by decide) (by omega)
  rw [top] at hi
  have p : 0 < (3:ℕ)^j := by positivity
  have gt : 3^o*(m*d+2) < 3^o*z := by nlinarith only [hi,oLe,p,congrArg (fun a => a*d) prod]
  have cut : m*d+2 < z := Nat.lt_of_mul_lt_mul_left gt
  let b := z-m*d
  have split : z=b+m*d := by dsimp [b]; omega
  have bb : 3 ≤ b := by omega
  have l : 3^o*(b+1) ≤ 29*3^j := by
    rw [split] at lo
    nlinarith only [lo,congrArg (fun a => a*d) prod]
  have l' : 3^o*(27*(b+1)) ≤ 3^o*(29*m) := by nlinarith only [l,prod]
  have rat : 27*(b+1) ≤ 29*m := Nat.le_of_mul_le_mul_left l' (by positivity)
  refine ⟨b,m,split,bb,?_,rat⟩
  cases e with
  | zero => dsimp [m] at rat; omega
  | succ e =>
    dsimp [m]
    rw [pow_succ]
    have : 0 < (3:ℕ)^e := by positivity
    omega

private theorem bounded_growth {k h y : ℕ} (le : k ≤ h) :
    2^h*(shortcutStep^[k] y+1) ≤ 3^h*(y+1) := by
  obtain ⟨o,e,oe,_,hi⟩ := word_bounds k y
  have po : (3:ℕ)^o ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
  have start : 2^k*(shortcutStep^[k] y+1) ≤ 3^k*(y+1) := by
    nlinarith [Nat.mul_le_mul_right y po]
  induction h, le using Nat.le_induction with
  | base => exact start
  | succ h _ ih =>
    calc
      _ = 2*(2^h*(shortcutStep^[k] y+1)) := by rw [pow_succ]; ring
      _ ≤ 3*(3^h*(y+1)) := Nat.mul_le_mul (by decide : 2 ≤ 3) ih
      _ = _ := by rw [pow_succ]; ring

private theorem short_path {j r d k y : ℕ}
    (root : 2^(j+2)*(r+1)=3^j*(27*d+29))
    (hit : shortcutStep^[k] y=r) (short : k < j+2) : 4*d+3 ≤ y := by
  have h := bounded_growth (y:=y) (by omega : k ≤ j+1)
  rw [hit] at h
  have main : 3^j*(27*d+29) ≤ 3^j*(6*(y+1)) := calc
    _ = 2*(2^(j+1)*(r+1)) := by rw [←root,pow_succ 2 (j+1)]; ring
    _ ≤ 2*(3^(j+1)*(y+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [pow_succ 3]; ring
  have := Nat.le_of_mul_le_mul_left main (by positivity)
  omega

private def lowFloors (b w d : ℕ) : Prop :=
  (b=3 → 4*d ≤ w) ∧ (b=5 → 6*d ≤ w) ∧ (b=8 → 9*d ≤ w) ∧ (b=4 → 9*d ≤ 2*w)

/-- At most 4UB odd inverse steps fit below Bd. On a doubling the ratio w/b
    stays fixed. On an odd inverse it gains enough to increase the integer
    counter c in (2U+c)db ≤ 4Uw. -/
private structure Shadow (d B U N x : ℕ) : Prop where
  data : ∃ b w c : ℕ, x=b+w ∧ 3 ≤ b ∧ 27*(b+1)*d ≤ 29*w ∧
    lowFloors b w d ∧ 3^(N-c) ∣ w ∧ c ≤ N ∧ (2*U+c)*d*b ≤ 4*U*w

private theorem shadow_step {d B U N x y : ℕ} (dp : 0 < d) (uEq : U=2*B+1)
    (nEq : N=4*U*B+1) (cap : x ≤ B*d) (edge : shortcutStep y=x)
    (sh : Shadow d B U N x) : Shadow d B U N y := by
  obtain ⟨⟨b,w,c,eq,bb,ratio,low,div,cn,credit⟩⟩ := sh
  have wc : w ≤ B*d := by omega
  have bc : b ≤ U := by
    have prod : b*d ≤ (2*B+1)*d := by nlinarith
    rw [uEq]; exact Nat.le_of_mul_le_mul_right prod dp
  have csmall : c < N := by
    have pc : c*d ≤ (4*U*B)*d := calc
      c*d ≤ (2*U+c)*d*b := by nlinarith [Nat.mul_le_mul_left (c*d) (by omega : 1 ≤ b)]
      _ ≤ 4*U*w := credit
      _ ≤ (4*U*B)*d := by nlinarith [Nat.mul_le_mul_left (4*U) wc]
    have := Nat.le_of_mul_le_mul_right pc dp
    omega
  by_cases ev : Even y
  · have yy : y=2*x := by rw [shortcutStep,ite_eq_left ev] at edge; have := Nat.even_iff.mp ev; omega
    refine ⟨2*b,2*w,c,by omega,by omega,?_,?_,dvd_mul_of_dvd_right div 2,cn,?_⟩
    · nlinarith
    · obtain ⟨h3,h5,h8,h4⟩ := low
      unfold lowFloors; constructor
      · omega
      constructor
      · omega
      constructor <;> omega
    · nlinarith
  · have yy : 3*y+1=2*x := by rw [shortcutStep,ite_eq_right ev] at edge; rw [Nat.even_iff] at ev; omega
    have d3 : 3 ∣ w := dvd_trans (dvd_pow_self 3 (by omega : N-c ≠ 0)) div
    let b' := (2*b-1)/3
    let w' := 2*w/3
    have wb : 3*w'=2*w := by dsimp [w']; omega
    have br : 3*b'+1=2*b := by dsimp [b']; omega
    have dvd' : 3^(N-(c+1)) ∣ w' := by
      have pow : 3^(N-c)=3*3^(N-(c+1)) := by rw [show N-c=N-(c+1)+1 by omega,pow_succ]; ring
      rw [pow] at div
      obtain ⟨k,hk⟩ := div
      refine ⟨2*k,?_⟩
      dsimp [w']; rw [hk]; exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
    refine ⟨b',w',c+1,by omega,by omega,?_,?_,dvd',by omega,?_⟩
    · nlinarith [congrArg (fun a => a*d) br]
    · obtain ⟨h3,h5,h8,h4⟩ := low
      unfold lowFloors; exact ⟨by omega,by omega,by omega,by omega⟩
    · have diff : 3*b' ≤ 2*U := by omega
      have pay : d*(3*b') ≤ (2*U+c)*d :=
        by nlinarith [Nat.mul_le_mul_right d diff]
      nlinarith [congrArg (fun a => (2*U+c)*d*a) br,
        congrArg (fun a => 4*U*a) wb,congrArg (fun a => d*a) br]

private theorem shadow_high {d B U N y : ℕ} (dp : 0 < d) (sh : Shadow d B U N y) :
    4*d+3 ≤ y := by
  obtain ⟨⟨b,w,c,eq,bb,ratio,low,rest⟩⟩ := sh
  by_cases b3 : b=3
  · have := low.1 b3; omega
  · have bd := Nat.mul_le_mul_right d (by omega : 5 ≤ b+1)
    nlinarith

/-- An ordinary ancestor obstruction for every clock k and every starting value y.
    The root is the vertex after OOOE and j further odd steps from 4d+3. -/
theorem all_ancestors {j r d B k y : ℕ} (dp : 0 < d)
    (root : 2^(j+2)*(r+1)=3^j*(27*d+29))
    (deep : 3^(4*(2*B+1)*B+1) ∣ d) (hit : shortcutStep^[k] y=r)
    (cap : ∀ i ≤ k, shortcutStep^[i] y ≤ B*d) : 4*d+3 ≤ y := by
  by_cases short : k < j+2
  · exact short_path root hit short
  let s := k-(j+2)
  let z := shortcutStep^[s] y
  have kEq : k=j+2+s := by dsimp [s]; omega
  have last : shortcutStep^[j+2] z=r := by simpa only [kEq,iterate_add_apply] using hit
  obtain ⟨b,m,zEq,bb,mm,ratio⟩ := integral_layer root last
  let U := 2*B+1
  let N := 4*U*B+1
  have initial : Shadow d B U N z := by
    refine ⟨b,m*d,0,zEq,bb,?_,?_,by simpa only [Nat.sub_zero] using dvd_mul_of_dvd_right deep m,by omega,?_⟩
    · nlinarith [Nat.mul_le_mul_right d ratio]
    · unfold lowFloors; have ge := Nat.mul_le_mul_right d mm; exact ⟨by omega,by omega,by omega,by omega⟩
    · have h : b ≤ 2*m := by omega
      simpa only [Nat.add_zero] using (show (2*U)*d*b ≤ 4*U*(m*d) by nlinarith [Nat.mul_le_mul_left (2*U*d) h])
  have back {a k' : ℕ} (reach : shortcutStep^[k'] a=z)
      (within : ∀ i ≤ k', shortcutStep^[i] a ≤ B*d) : Shadow d B U N a := by
    induction k' generalizing a with
    | zero => change a=z at reach; exact reach ▸ initial
    | succ k' ih =>
      rw [iterate_succ_apply] at reach
      have tail (i : ℕ) (hi : i ≤ k') : shortcutStep^[i] (shortcutStep a) ≤ B*d := by
        simpa only [iterate_succ_apply] using within (i+1) (by omega)
      exact shadow_step dp rfl rfl (tail 0 (by omega)) rfl (ih reach tail)
  exact shadow_high dp (back (a:=y) (k':=s) rfl (fun i hi => cap i (by omega)))

#print axioms integral_layer
#print axioms all_ancestors
end CollatzConjecture.TiedSourceInverseBarrier

/-! Construct a physical progression with a high odd-run peak and a strictly
    smaller side predecessor after an even number of halvings. -/
namespace CollatzConjecture.TiedSourcePeakProgression
open Function FullHorizonOccupancy
open private small_dyadic_solution from Collatz.Community.Ledger.TriplingFullHorizonProgression

abbrev input (d : ℕ) := 4*d+3
abbrev top (L d : ℕ) := shortcutStep^[L+4] (input d)
abbrev pretop (L d : ℕ) := shortcutStep^[(L-1)+4] (input d)
abbrev denom (L e : ℕ) := 2^(L+2)*2^(2*e)
abbrev budget (L : ℕ) := 56*3^L

structure Window (L e : ℕ) : Prop where
  long : 4 ≤ L
  wide : 4 ≤ e
  lower : 4*denom L e ≤ 27*3^L
  upper : 27*3^L < 6*denom L e

/-- The first power of 3/2 across the chosen 4-adic threshold. -/
theorem window_exists (e : ℕ) (big : 4 ≤ e) : ∃ L, Window L e := by
  let P := fun l => 4*denom l e ≤ 27*3^l
  have existsP : ∃ l, P l := by
    obtain ⟨l,_,h⟩ := exists_odd_tail_length (2*e+4) 0
    refine ⟨l,?_⟩
    change 4*(2^(l+2)*2^(2*e)) ≤ _
    rw [pow_add 2 l 2]
    rw [pow_add 2 l (2*e+4),pow_add 2 (2*e) 4] at h
    norm_num at h ⊢
    calc
      _ = 2^l*(2^(2*e)*16) := by ring
      _ ≤ 3^l := h
      _ ≤ 27*3^l := by omega
  let l := Nat.find existsP
  have good : 4*denom l e ≤ 27*3^l := Nat.find_spec existsP
  have long : 4 ≤ l := by
    by_contra! h
    have a := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : l ≤ 3)
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 2*e)
    have c : 4 ≤ (2:ℕ)^(l+2) := le_trans (by decide : 4 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
    unfold denom at good
    norm_num at a b
    nlinarith [Nat.mul_le_mul c b]
  refine ⟨l,long,big,good,?_⟩
  have bad := Nat.find_min existsP (m:=l-1) (by omega : l-1 < l)
  change ¬4*(2^((l-1)+2)*2^(2*e)) ≤ 27*3^(l-1) at bad
  have p : 3^l = 3^(l-1)*3 := by rw [←pow_succ]; congr 1; omega
  have q : 2^(l+2) = 2^((l-1)+2)*2 := by rw [←pow_succ]; congr 1; omega
  unfold denom; rw [p,q]; nlinarith

/-- The last equation fixes both the top and its successive halvings. -/
structure Data (L e d : ℕ) : Prop where
  large : 100*3^L ≤ d
  lands : ∃ z : ℕ, 3^L*(27*d+29) = 2^(L+2)*(2^(2*e)*z+1)

private theorem shifting {a b k : ℕ} (div : 2^k ∣ b) (t : ℕ) :
    shortcutStep^[k] (a+b*t) = shortcutStep^[k] a+shortcutSlope k a*(b/2^k)*t := by
  have eq : b*t = 2^k*((b/2^k)*t) := by rw [←Nat.mul_assoc,Nat.mul_div_cancel' div]
  rw [eq,shortcutIterate_add_pow]; ring

private theorem four {d : ℕ} (res : d%16=9) :
    4*(shortcutStep^[4] (input d)+1)=27*d+29 ∧
    shortcutStep^[2] (input d)=9*d+8 ∧
    ∀ j ≤ 4, input d ≤ shortcutStep^[j] (input d) ∧ shortcutStep^[j] (input d) ≤ 4*input d := by
  let k := d/16
  have nEq : input d=39+64*k := by dsimp [input,k]; omega
  have atClock (j : ℕ) (le : j ≤ 4) : shortcutStep^[j] (input d) =
      shortcutStep^[j] 39+shortcutSlope j 39*(64/2^j)*k := by
    rw [nEq]; exact shifting ((Nat.pow_dvd_pow 2 le).trans (by decide : 2^4 ∣ 64)) k
  have dEq : d=16*k+9 := by dsimp [k]; omega
  constructor
  · rw [atClock 4 (by decide)]
    change 4*(67+108*k+1)=27*d+29
    omega
  constructor
  · rw [atClock 2 (by decide)]
    change 89+144*k=9*d+8
    omega
  · intro j hj
    rw [atClock j hj,nEq]
    interval_cases j <;> norm_num [shortcutStep,shortcutSlope,Function.iterate_succ_apply',Nat.even_iff] <;> omega

private theorem even_block (x h j : ℕ) (le : j ≤ h) :
    shortcutStep^[j] (2^h*x)=2^(h-j)*x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',ih (by omega),show h-j=h-(j+1)+1 by omega,pow_succ]
    rw [show 2^(h-(j+1))*2*x=2*(2^(h-(j+1))*x) by ring]
    rw [shortcutStep,ite_eq_left (by exact ⟨2^(h-(j+1))*x,by omega⟩)]
    omega

structure Shape (L e d : ℕ) : Prop where
  row : d%16=9
  two : shortcutStep^[2] (input d)=9*d+8
  root : 2^((L-1)+2)*(pretop L d+1)=3^(L-1)*(27*d+29)
  exits : shortcutStep (pretop L d)=top L d
  first : ∀ j ≤ (L-1)+4, shortcutStep^[j] (input d) < top L d
  affordable : top L d ≤ budget L*d
  peak : 2^(L+2)*(top L d+1)=3^L*(27*d+29)
  tall : 2^(2*e)*(d+1) < top L d
  noDrop : ∀ j ≤ (L+4)+2*e, input d ≤ shortcutStep^[j] (input d)
  receipt : ∃ y z : ℕ, 0 < y ∧ y < input d ∧ y ≤ top L d ∧ z ≤ top L d ∧
    shortcutStep y=z ∧ shortcutStep^[(L+4)+2*e] (input d)=z ∧
    ∀ j ≤ (L+4)+2*e, shortcutStep^[j] (input d) ≤ top L d

private theorem two_bound (L : ℕ) : (2:ℕ)^(L+2) ≤ 4*3^L := calc
  _ = 4*2^L := by rw [pow_add]; ring
  _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by decide : 2 ≤ 3) L)

theorem shape {L e d : ℕ} (win : Window L e) (data : Data L e d) : Shape L e d := by
  obtain ⟨large,z,land⟩ := data
  have long := win.long
  have dp : 0 < d := by
    have p : 0 < (3:ℕ)^L := by positivity
    omega
  have cop : (2^(L+2)).Coprime (3^L) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have div : 2^(L+2) ∣ 27*d+29 := cop.dvd_of_dvd_mul_left ⟨_,land⟩
  have by16 : 16 ∣ 27*d+29 := dvd_trans (show 2^4 ∣ 2^(L+2) from Nat.pow_dvd_pow 2 (by omega)) div
  have row : d%16=9 := by omega
  obtain ⟨start,two,early⟩ := four row
  let u := shortcutStep^[4] (input d)
  have uEq : 4*(u+1)=27*d+29 := start
  have ud : 2^L ∣ u+1 := by
    obtain ⟨a,ha⟩ := div
    refine ⟨a,?_⟩
    rw [pow_add] at ha
    norm_num at ha; nlinarith only [uEq,ha]
  have parity := allOddShortcutPrefix_of_dvd_add_one ud
  have form (j : ℕ) (hj : j ≤ L) : 2^(j+2)*(shortcutStep^[j] u+1)=3^j*(27*d+29) := by
    have h := shortcutIterate_add_one_of_allOdd (f:=j) (n:=u) (fun k hk => parity k (by omega))
    rw [←uEq,pow_add]
    norm_num; nlinarith only [h]
  have topEq : top L d=shortcutStep^[L] u := by unfold top u; rw [iterate_add_apply]
  have rootEq : pretop L d=shortcutStep^[L-1] u := by unfold pretop u; rw [iterate_add_apply]
  have peak := form L le_rfl
  rw [←topEq] at peak
  have zEq : top L d=2^(2*e)*z := by
    have eq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^(L+2)) (peak.trans land)
    omega
  have small (i : ℕ) (hi : i < L) : shortcutStep^[i] u < shortcutStep^[i+1] u := by
    rw [iterate_succ_apply',shortcutStep,ite_eq_right (parity i hi)]
    have hn := parity i hi; rw [Nat.even_iff] at hn; omega
  have up {i j : ℕ} (ij : i ≤ j) (jl : j ≤ L) : shortcutStep^[i] u ≤ shortcutStep^[j] u := by
    induction j, ij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (ih (by omega)).trans (small j (by omega)).le
  have p2 : 0 < (2:ℕ)^(L+2) := by positivity
  have p3 : 0 < (3:ℕ)^L := by positivity
  have Qpos : 0 < denom L e := by unfold denom; positivity
  have twoLe : (2:ℕ)^(L+2) ≤ 4*3^L := two_bound L
  have zcalc : denom L e*z+2^(L+2)=3^L*(27*d+29) := by unfold denom; nlinarith only [land]
  have zlo : input d ≤ z := by
    apply Nat.le_of_mul_le_mul_left (c:=denom L e) _ Qpos
    dsimp [input]
    nlinarith only [zcalc,win.lower,twoLe, Nat.mul_le_mul_right d win.lower, p3]
  have zhi : 2*z < 3*input d := by
    have slack : 27*3^L+1 ≤ 6*denom L e := win.upper
    apply Nat.lt_of_mul_lt_mul_left (a:=denom L e)
    dsimp [input]
    nlinarith only [zcalc,slack,Nat.mul_le_mul_right d slack,large,Qpos,p2,p3]
  have pow4 : 4 ≤ (2:ℕ)^(2*e) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by have := win.wide; omega : 2 ≤ 2*e)
  have first (j : ℕ) (hj : j ≤ (L-1)+4) : shortcutStep^[j] (input d) < top L d := by
    by_cases earlyJ : j ≤ 4
    · have peakLarge : 4*input d < top L d := by
        have pow5 : 5 ≤ (2:ℕ)^(2*e) := (by decide : 5 ≤ 2^3).trans
          (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by have := win.wide; omega))
        have pos : 0 < input d := by dsimp [input]; omega
        nlinarith only [Nat.mul_le_mul pow5 zlo,zEq,pos]
      exact (early j earlyJ).2.trans_lt peakLarge
    · let i := j-4
      have ji : j=i+4 := by dsimp [i]; omega
      rw [ji,iterate_add_apply,topEq]
      exact (small i (by omega)).trans_le (up (by omega) le_rfl)
  have rootStep : shortcutStep (pretop L d)=top L d := by
    rw [rootEq,topEq,←iterate_succ_apply' shortcutStep (L-1) u,show (L-1).succ=L by omega]
  have cap : top L d ≤ budget L*d := by
    have lo : top L d+1 ≤ 2^(L+2)*(top L d+1) :=
      by simpa only [one_mul] using Nat.mul_le_mul_right (top L d+1) (show 1 ≤ 2^(L+2) from p2)
    dsimp [budget]; nlinarith only [lo,peak,Nat.mul_le_mul_left (3^L) (by omega : 27*d+29 ≤ 56*d)]
  have tall : 2^(2*e)*(d+1) < top L d := by
    rw [zEq]; apply Nat.mul_lt_mul_of_pos_left _ (by positivity); dsimp [input] at zlo; omega
  have atEnd (j : ℕ) (hj : j ≤ 2*e) : shortcutStep^[j+(L+4)] (input d)=2^(2*e-j)*z := by
    rw [iterate_add_apply,←show top L d=shortcutStep^[L+4] (input d) from rfl,zEq]
    exact even_block _ _ _ hj
  have both (j : ℕ) (hj : j ≤ (L+4)+2*e) :
      input d ≤ shortcutStep^[j] (input d) ∧ shortcutStep^[j] (input d) ≤ top L d := by
    by_cases h0 : j ≤ 4
    · exact ⟨(early _ h0).1,(first _ (by omega)).le⟩
    by_cases h1 : j ≤ L+4
    · let k := j-4
      have eq : j=k+4 := by dsimp [k]; omega
      rw [eq,iterate_add_apply,topEq]
      exact ⟨(early 4 le_rfl).1.trans (up (i:=0) (by omega) (by omega)),up (by omega) le_rfl⟩
    · let k := j-(L+4)
      have eq : j=k+(L+4) := by dsimp [k]; omega
      rw [eq,atEnd _ (by omega),zEq]
      have lower : 1 ≤ (2:ℕ)^(2*e-k) := pow_pos (by decide : 0 < (2:ℕ)) (2*e-k)
      exact ⟨zlo.trans (by simpa only [one_mul] using Nat.mul_le_mul_right z lower),
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have three : 3 ∣ top L d+1 := by
    have h : 3 ∣ 2^(L+2)*(top L d+1) := by
      rw [peak]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : L ≠ 0)) _
    exact (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left h)
  have mod4 : 2^(2*e) % 3=1 := by
    rw [pow_mul, Nat.pow_mod]; norm_num
  have modZ : z%3=2 := by
    rw [zEq] at three
    have h : (2^(2*e)*z)%3=2 := by omega
    rw [Nat.mul_mod,mod4] at h; omega
  let y := (2*z-1)/3
  have yy : 3*y+1=2*z := by dsimp [y]; omega
  have stepY : shortcutStep y=z := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  refine ⟨row,two,by rw [rootEq]; exact form _ (by omega),rootStep,first,cap,peak,tall,
    fun j hj => (both j hj).1,y,z,by omega,by omega,?_,?_,stepY,?_,fun j hj => (both j hj).2⟩
  · have := (both 0 (by omega)).2
    change input d ≤ top L d at this; omega
  · rw [zEq]; nlinarith [Nat.mul_le_mul_right z pow4]
  · simpa only [Nat.sub_self,pow_zero,one_mul,Nat.add_comm] using atEnd (2*e) le_rfl

end CollatzConjecture.TiedSourcePeakProgression

namespace CollatzConjecture.TiedSourcePeakProgression
open Function FullHorizonOccupancy
open private small_dyadic_solution from Collatz.Community.Ledger.TriplingFullHorizonProgression

abbrev depth (L : ℕ) := 4*(2*budget L+1)*budget L+1
abbrev period (L e : ℕ) := 2^((L+2)+2*e)*3^depth L
abbrev length (L e : ℕ) := (L+4)+2*e

/-- Fix all ternary digits needed for the inverse obstruction, independently
    of the binary word. The base can be shifted to make every member physical. -/
theorem progression {L e : ℕ} (_win : Window L e) : ∃ d₀ : ℕ,
    ∀ t, Data L e (d₀+period L e*t) ∧ 3^depth L ∣ d₀+period L e*t := by
  let Q := 2^((L+2)+2*e)
  let V := 3^depth L
  let A := 3^L*27*V
  let b := 29*3^L - 2^(L+2)
  have oa : Odd A := (((by decide : Odd (3:ℕ)).pow (n:=L)).mul (by decide : Odd (27:ℕ))).mul
    ((by decide : Odd (3:ℕ)).pow)
  obtain ⟨s,_,z,hz⟩ := small_dyadic_solution A b ((L+2)+2*e) oa
  have p : 2^(L+2) ≤ 29*3^L :=
    (two_bound L).trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 29))
  have bs : b+2^(L+2)=29*3^L := by dsimp [b]; omega
  have identity : 3^L*(27*(V*s)+29)=Q*z+2^(L+2) := by
    change b+(3^L*27*V)*s=Q*z at hz; nlinarith
  let g := 100*3^L+154
  let base := V*(s+Q*g)
  refine ⟨base,fun t => ?_⟩
  have D : period L e=Q*V := rfl
  have newD : base+period L e*t=V*s+(Q*V)*(g+t) := by dsimp [base]; rw [D]; ring
  have Qp : 0 < Q := by dsimp [Q]; positivity
  have Vp : 0 < V := by dsimp [V]; positivity
  have big : 100*3^L ≤ base+period L e*t := by
    rw [newD]; have m : 1 ≤ Q*V := Nat.mul_pos Qp Vp
    have := Nat.mul_le_mul_right (g+t) m
    simp only [one_mul] at this; dsimp [g] at this ⊢; omega
  refine ⟨⟨big,z+A*(g+t),?_⟩,?_⟩
  · rw [newD]
    have q : Q=2^(L+2)*2^(2*e) := pow_add .. 
    dsimp [A]
    calc
      _ = 3^L*(27*(V*s)+29) + Q*(3^L*27*V*(g+t)) := by ring
      _ = _ := by rw [identity,q]; ring
  · rw [newD]; exact ⟨s+Q*(g+t),by ring⟩

theorem source_stride (L e : ℕ) : 4*period L e=2^length L e*3^depth L := by
  change 4*(2^((L+2)+2*e)*3^depth L)=2^((L+4)+2*e)*3^depth L
  rw [show (L+4)+2*e = ((L+2)+2*e)+2 by omega,pow_add 2 ((L+2)+2*e) 2]
  ring

theorem source_eq (L e d₀ t : ℕ) : input (d₀+period L e*t)=
    input d₀+(2^length L e*3^depth L)*t := by
  rw [←source_stride]; unfold input; ring

/-- A whole progression with no drop through h forces every one of its first h
    slopes to be noncontracting. This recovers the ballot-window hypotheses. -/
theorem slopes {L e d₀ : ℕ} (win : Window L e)
    (fam : ∀ t, Data L e (d₀+period L e*t)) :
    ∀ j ≤ length L e, 2^j ≤ shortcutSlope j (input d₀) := by
  intro j hj
  let q := 2^length L e*3^depth L
  have qpos : 0 < q := by dsimp [q]; positivity
  have div : 2^j ∣ q := (Nat.pow_dvd_pow 2 hj).trans (dvd_mul_right _ _)
  have qEq : 2^j*(q/2^j)=q := Nat.mul_div_cancel' div
  have fac : 0 < q/2^j := Nat.div_pos (Nat.le_of_dvd qpos div) (by positivity)
  by_contra! short
  let t := shortcutStep^[j] (input d₀)+1
  have nodrop := (shape win (fam t)).noDrop j hj
  rw [source_eq,shifting (b:=q) div] at nodrop
  have lost : shortcutSlope j (input d₀)*(q/2^j)+1 ≤ q := by
    exact (Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right short fac)).trans_eq qEq
  have rate := Nat.mul_le_mul_right t lost
  dsimp [t] at rate nodrop
  change input d₀+q*(shortcutStep^[j] (input d₀)+1) ≤ _ at nodrop
  nlinarith only [rate,nodrop]

#print axioms shape
#print axioms window_exists
#print axioms progression
#print axioms slopes
end CollatzConjecture.TiedSourcePeakProgression

/-! A finite, attained first accepting height above every constant multiple of
    the physical parent, on cofinally many actual live sources of row zero. -/
namespace CollatzConjecture.TiedSourceUnboundedHeight
open Function FullHorizonOccupancy TriplingOrbitComponentResidual TriplingMersenneSupport
open TriplingOneFamilySparseRequests SourceWalletOrbit MarkedBandSources TiedSourcePeakProgression
open AffineSourceEscapeTree (BelowTo reject_before_escape)

/-- The exact opening height when both mates may take arbitrary ordinary paths. -/
theorem peak_iff {L e d : ℕ} (win : Window L e) (data : Data L e d)
    (deep : 3^depth L ∣ d) (M : ℕ) :
    Accept (input d) (d+1) M ↔ top L d ≤ M := by
  have s := shape win data
  have dp : 0 < d := by
    have h := data.large
    have p : 0 < (3:ℕ)^L := by positivity
    omega
  have long := win.long
  have tie : shortcutStep^[2] (input d)=upper (d+1) := by rw [s.two]; unfold upper; omega
  have prefixEq (k : ℕ) : shortcutStep^[k] (upper (d+1))=shortcutStep^[k+2] (input d) := by
    rw [iterate_add_apply,tie]
  have cheap : d+1 < input d := by unfold input; omega
  constructor
  · intro yes
    by_contra! miss
    refine reject_before_escape cheap s.exits.ge (r:=pretop L d) (H:=top L d) ?_ ?_ miss yes
    · refine ⟨(L-1)+2,by rw [prefixEq],fun i hi => ?_⟩
      rw [prefixEq]
      exact s.first _ (by omega)
    · rintro y ⟨k,hit,cap⟩
      exact TiedSourceInverseBarrier.all_ancestors dp s.root deep hit
        (fun i hi => (cap i hi).le.trans s.affordable)
  · intro cap
    obtain ⟨y,z,yp,small,ycap,zcap,meetY,meetU,below⟩ := s.receipt
    let k := ((L+4)+2*e)-2
    have eq : k+2=(L+4)+2*e := by dsimp [k]; omega
    have endU : shortcutStep^[k] (upper (d+1))=z := by rw [prefixEq,eq,meetU]
    have ub : ∀ i ≤ k, shortcutStep^[i] (upper (d+1)) ≤ M := by
      intro i hi; rw [prefixEq]; exact (below _ (by omega)).trans cap
    have yb : ∀ i ≤ 1, shortcutStep^[i] y ≤ M := by
      intro i hi; interval_cases i
      · exact ycap.trans cap
      · change shortcutStep y ≤ M
        rw [meetY]; exact zcap.trans cap
    have pu : 0 < upper (d+1) := by unfold upper; omega
    obtain ⟨b,c,bv,cv,path⟩ := AffineSourceWalletShare.capped_ordinary pu yp ub yb
      (show shortcutStep^[k] (upper (d+1))=shortcutStep^[1] y from endU.trans meetY.symm)
    have hu : upper (d+1) ≤ M := ub 0 (by omega)
    have dc : d+1 ≤ M := by unfold upper at hu; omega
    let a : Fin M := vertex (d+1) (by omega) dc
    have av : value a=d+1 := value_vertex .. 
    exact ⟨a,b,av,bv,Or.inr ⟨⟨a,by simpa only [av] using cheap,SimpleGraph.Reachable.refl _⟩,
      c,by simpa only [cv] using small,path⟩⟩

/-- A live row-zero occurrence together with an attained least height above KC. -/
def High (K C : ℕ) : Prop := (∃ t, C=154+144*t) ∧
  LiveAt paperRequests (4*C-1) C ∧ ∃ H, K*C < H ∧ ∀ M, Accept (4*C-1) C M ↔ H ≤ M

theorem high_sparse {K C : ℕ} (paid : High K C) : TriplingMersenneSupport.S C :=
  (MarkedBandSources.sparse_iff_live_source C).mpr ⟨4*C-1,paid.2.1⟩

theorem high_of_live {K L e d : ℕ} (big : K ≤ 2^(2*e)) (win : Window L e) (data : Data L e d)
    (deep : 3^depth L ∣ d) (live : Live (input d)) : High K (d+1) := by
  have s := shape win data
  have dep : 2 ≤ depth L := by
    have p : 0 < budget L := by unfold budget; positivity
    unfold depth; nlinarith
  have nine : 9 ∣ d := (show 3^2 ∣ 3^depth L from Nat.pow_dvd_pow 3 dep).trans deep
  have row := s.row
  have bound : 154 ≤ d+1 := by
    have p : 3 ≤ (3:ℕ)^L := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by have := win.long; omega : 1 ≤ L)
    have := data.large; omega
  let t := (d+1-154)/144
  have phys : d+1=154+144*t := by dsimp [t]; omega
  have src : input d=615+576*t := by unfold input; omega
  have tied : 4*(d+1)-1=input d := by unfold input; omega
  have size : (input d).size=(input d).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))
  refine ⟨⟨t,phys⟩,?_,top L d,(Nat.mul_le_mul_right _ big).trans_lt s.tall,?_⟩
  · rw [tied]
    refine ⟨TiedPaperSourceResidue.rowZero,TiedPaperSourceResidue.row_zero_paper,t,src.symm,phys.symm,?_⟩
    rw [size]; exact (live_iff_drops live.1).mp live
  · rw [tied]; exact peak_iff win data deep

/-- Arbitrarily far along the *original* row, finite least prices exceed any supplied K. -/
theorem unbounded (K R : ℕ) : ∃ C, R < C ∧ High K C := by
  let e := K+4
  obtain ⟨L,win⟩ := window_exists e (by dsimp [e]; omega)
  obtain ⟨d₀,fam⟩ := progression win
  let h := length L e
  let v := 3^depth L
  let q := 2^h*v
  have qpos : 0 < q := by dsimp [q,v]; positivity
  have fv : q.factorization 2=h := by
    dsimp [q,v]
    rw [Nat.factorization_mul (by positivity) (by positivity)]
    simp [Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  have ballot := slopes win (fun t => (fam t).1)
  have good : ∀ i ≤ q.factorization 2, 2^i ≤ shortcutSlope i (input d₀) := by rw [fv]; exact ballot
  obtain ⟨k,far,grow⟩ := exists_odd_tail_length ((input d₀+2*q).log2+1) R
  obtain ⟨t,late,_,live⟩ := witness_window (input d₀) q k qpos good grow
  have src := source_eq L e d₀ t
  change input (d₀+period L e*t)=input d₀+q*t at src
  rw [←src] at live
  have large : K ≤ 2^(2*e) := (Nat.lt_two_pow_self (n:=K)).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by dsimp [e]; omega))
  have p : 1 ≤ period L e := by change 0 < period L e; unfold period; positivity
  have before : t ≤ period L e*t := by simpa only [one_mul] using Nat.mul_le_mul_right t p
  exact ⟨d₀+period L e*t+1,by have := Nat.lt_two_pow_self (n:=k); omega,high_of_live large win (fam t).1 (fam t).2 live⟩

theorem no_linear_policy : ¬∃ K : ℕ, ∀ t, let C := 154+144*t
    LiveAt paperRequests (4*C-1) C → Accept (4*C-1) C (K*C) := by
  rintro ⟨K,cover⟩
  obtain ⟨C,_,⟨⟨t,rfl⟩,live,H,gt,least⟩⟩ := unbounded K 0
  exact gt.not_ge ((least _).mp (cover t live))

/-- The share relative to all original sparse parents may depend on K. -/
theorem high_share (K : ℕ) : ∃ shift : ℕ, ∀ X, 2^shift ≤ X → 51208120046 ≤ X →
    (SymmetricShare.sparseUpTo X).card ≤ 
      18822*24*2^(shift+5)*(AffinePhysicalShare.upTo (High K) X).card := by
  let e := K+4
  obtain ⟨L,win⟩ := window_exists e (by dsimp [e]; omega)
  obtain ⟨d₀,fam⟩ := progression win
  let h := length L e
  let v := 3^depth L
  let N := input d₀
  let q := 2^h*v
  let overheadBits := (N+2*q).log2+1
  obtain ⟨k,kpos,g⟩ := exists_odd_tail_length overheadBits 0
  let r := k-1
  have ke : r+1=k := by dsimp [r]; omega
  let shift := (d₀+1+2*period L e*2^(r+1)).log2+1
  have b : AffinePhysicalShare.Bounds N h v overheadBits r (d₀+1) (period L e) shift := by
    refine ⟨(by decide : Odd (3:ℕ)).pow,slopes win (fun t => (fam t).1),?_,?_,?_,?_⟩
    · exact (Nat.lt_log2_self (n:=N+2*q)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [ke]; exact g
    · unfold period; positivity
    · exact (Nat.lt_log2_self).le
  have large : K ≤ 2^(2*e) := (Nat.lt_two_pow_self (n:=K)).le.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by dsimp [e]; omega))
  refine ⟨shift,fun X first paper => AffinePhysicalShare.sparse_share b _ ?_ first paper⟩
  intro t alive
  have src := source_eq L e d₀ t
  change input (d₀+period L e*t)=N+2^h*v*t at src
  rw [←src] at alive
  simpa only [Nat.add_right_comm] using high_of_live large win (fam t).1 (fam t).2 alive

#print axioms peak_iff
#print axioms unbounded
#print axioms no_linear_policy
#print axioms high_share
end CollatzConjecture.TiedSourceUnboundedHeight
