import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.TriplingJoint224225SevenInterval

namespace CollatzConjecture.Row314NegativeCycleExits

namespace BatchChildShadow
private def caller (l : ℕ) := 19168884946+880602513408*l
private def low (l : ℕ) := 75900044+3486784401*l
private def high (l : ℕ) := 55331131666+2541865828329*l

/-- Both endpoints use the original clock on the actual parent. -/
private theorem prefix27 (l : ℕ) : shortcutStep^[27] (caller l) = low l ∧
    shortcutStep^[27] (9*caller l-1) = high l := by
  have lo := shortcutIterate_add_pow 27 19168884946 (6561*l)
  have hi := shortcutIterate_add_pow 27 172519964513 (59049*l)
  rw [show shortcutStep^[27] 19168884946=75900044 by decide +kernel,
      show shortcutSlope 27 19168884946=531441 by decide +kernel] at lo
  rw [show shortcutStep^[27] 172519964513=55331131666 by decide +kernel,
      show shortcutSlope 27 172519964513=43046721 by decide +kernel] at hi
  constructor
  · rw [show caller l = 19168884946+2^27*(6561*l) by unfold caller; omega,lo]
    unfold low
    omega
  · rw [show 9*caller l-1 = 172519964513+2^27*(59049*l) by unfold caller; omega,hi]
    unfold high
    omega
end BatchChildShadow

namespace BatchSecondCenter
private theorem upper_meeting (k : ℕ) :
    shortcutStep^[10] (729*(1023+1024*k)-410) = shortcutStep^[11] (2043+2048*k) := by
  have a := shortcutIterate_add_pow 10 745357 (729*k)
  have b := shortcutIterate_add_pow 11 2043 k
  rw [show shortcutStep^[10] 745357=6551 by decide,show shortcutSlope 10 745357=9 by decide] at a
  rw [show shortcutStep^[11] 2043=6551 by decide,show shortcutSlope 11 2043=6561 by decide] at b
  rw [show 729*(1023+1024*k)-410=745357+2^10*(729*k) by omega,a,
      show 2043+2048*k=2043+2^11*k by omega,b]
  omega
end BatchSecondCenter

namespace BatchExitDynamics
open BatchChildShadow (caller low high)

private theorem negative_run (d v : ℕ) (hv : 0<v) :
    shortcutStep^[d] (2^d*v-1)=3^d*v-1 := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    have pos : 0<2^d*v := Nat.mul_pos (pow_pos (by decide) _) hv
    have step : shortcutStep (2*(2^d*v)-1)=3*(2^d*v)-1 := by
      rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    rw [Function.iterate_succ_apply,show 2^(d+1)*v=2*(2^d*v) by rw [pow_succ]; ring,
        step,show 3*(2^d*v)=2^d*(3*v) by ring,ih (3*v) (by omega),
        show 3^d*(3*v)=3^(d+1)*v by rw [pow_succ]; ring]

private def A (m u : ℕ) := (9^(3*m+1)*u-1)/2
private def B (m u : ℕ) := (9^(2*m+1)*u-5)/2

/-- At the smallest possible v=1 the three terms are 3,5,8 and the output is 4. -/
private theorem lap (v : ℕ) (pos : 0<v) : shortcutStep^[3] (8*v-5)=9*v-5 := by
  have h := shortcutIterate_add_pow 3 3 (v-1)
  rw [show shortcutStep^[3] 3=4 by decide,show shortcutSlope 3 3=9 by decide] at h
  rw [show 8*v-5=3+2^3*(v-1) by omega,h]
  omega

private theorem laps (k u : ℕ) (pos : 0<u) :
    shortcutStep^[3*k] (8^k*u-5)=9^k*u-5 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1)=3*k+3 by omega,Function.iterate_add_apply,
      show 8^(k+1)*u=8*(8^k*u) by rw [pow_succ]; ring,
      lap _ (Nat.mul_pos (by positivity) pos),show 9*(8^k*u)=8^k*(9*u) by ring,
      ih (9*u) (by omega),pow_succ]
    ring_nf

private theorem residue (k u : ℕ) (hu : u%4=3) : (9^k*u)%4=3 := by
  rw [Nat.mul_mod,Nat.pow_mod]
  simp [hu]

private theorem lower_power (m : ℕ) : 3^(6*m+2)=9^(3*m+1) := by
  rw [show 6*m+2=2*(3*m+1) by omega,pow_mul]
  rfl

private theorem upper_power (m : ℕ) : 2^(6*m+3)=8^(2*m+1) := by
  rw [show 6*m+3=3*(2*m+1) by omega,pow_mul]
  rfl

private theorem before_halves (m u : ℕ) (hu : u%4=3) :
    shortcutStep^[6*m+2] (2^(6*m+2)*u-1)=9^(3*m+1)*u-1 ∧
    shortcutStep^[6*m+3] (2^(6*m+3)*u-5)=9^(2*m+1)*u-5 := by
  constructor
  · rw [negative_run _ _ (by omega),lower_power]
  · rw [upper_power,show 6*m+3=3*(2*m+1) by omega,laps _ _ (by omega)]

/-- Both displayed halves are the odd parts of their respective positive inputs. -/
private theorem exit_arithmetic (m u : ℕ) (hu : u%4=3) :
    (9^(3*m+1)*u-1)%4=2 ∧ (9^(2*m+1)*u-5)%4=2 ∧
    A m u%2=1 ∧ B m u%2=1 ∧
    2*A m u+1=9^(3*m+1)*u ∧ 2*B m u+5=9^(2*m+1)*u ∧
    2*A m u+1=9^m*(2*B m u+5) := by
  have lo := residue (3*m+1) u hu
  have hi := residue (2*m+1) u hu
  have upper_pos : 5≤9^(2*m+1)*u := by
    have t : 0<9^(2*m)*u := Nat.mul_pos (by positivity) (by omega)
    rw [pow_succ,show 9^(2*m)*9*u=9*(9^(2*m)*u) by ring];omega
  have ha : 2*A m u+1=9^(3*m+1)*u := by unfold A; omega
  have hb : 2*B m u+5=9^(2*m+1)*u := by unfold B; omega
  refine ⟨by omega,by omega,by unfold A;omega,by unfold B;omega,ha,hb,?_⟩
  rw [ha,hb,show 3*m+1=m+(2*m+1) by omega,pow_add]
  ring

private theorem exits (m u : ℕ) (hu : u%4=3) :
    shortcutStep^[6*m+3] (2^(6*m+2)*u-1)=A m u ∧
    shortcutStep^[6*m+4] (2^(6*m+3)*u-5)=B m u := by
  obtain ⟨lo,hi⟩ := before_halves m u hu
  obtain ⟨lr,hr,_⟩ := exit_arithmetic m u hu
  constructor
  · rw [show 6*m+3=(6*m+2)+1 by omega,Function.iterate_succ_apply',lo,
      shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega))]
    rfl
  · rw [show 6*m+4=(6*m+3)+1 by omega,Function.iterate_succ_apply',hi,
      shortcutStep,ite_eq_left (Nat.even_iff.mpr (by omega))]
    rfl

private theorem address {l m u : ℕ} (depth : 2 ≤ m) (hu : u%4=3)
    (shape : low l=2^(6*m+2)*u-1) : ∃ k, low l=1023+1024*k := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 10≤6*m+2 by omega)
  have h : 2^(6*m+2)*u=1024*(2^r*u) := by rw [hr,pow_add];ring
  have pos : 0<2^r*u := Nat.mul_pos (by positivity) (by omega)
  exact ⟨2^r*u-1,by omega⟩

private theorem shift {l m u : ℕ} (hu : u%4=3) (shape : low l=2^(6*m+2)*u-1) :
    2*low l-3=2^(6*m+3)*u-5 := by
  have pos : 0<2^(6*m+2)*u := Nat.mul_pos (by positivity) (by omega)
  have expand : 2^(6*m+3)*u=2*(2^(6*m+2)*u) := by
    rw [show 6*m+3=(6*m+2)+1 by omega,pow_succ (2:ℕ) (6*m+2)]
    ring
  rw [shape,expand]
  omega

/-- The one-clock difference at the upper representative cancels its extra exit step. -/
private theorem original_clocks {l m u : ℕ} (depth : 2 ≤ m) (hu : u%4=3)
    (shape : low l=2^(6*m+2)*u-1) :
    shortcutStep^[6*m+30] (caller l)=A m u ∧
    shortcutStep^[6*m+30] (9*caller l-1)=B m u := by
  obtain ⟨pc,ph⟩ := BatchChildShadow.prefix27 l
  obtain ⟨lo,hi⟩ := exits m u hu
  obtain ⟨k,hk⟩ := address depth hu shape
  have meet : shortcutStep^[10] (high l)=shortcutStep^[11] (2*low l-3) := by
    rw [show high l=729*low l-410 by unfold low high;omega,hk,
        show 2*(1023+1024*k)-3=2043+2048*k by omega]
    exact BatchSecondCenter.upper_meeting k
  rw [show 6*m+30=(6*m+3)+27 by omega]
  simp only [Function.iterate_add_apply _ (6*m+3) 27,pc,ph]
  refine ⟨by rw [shape,lo],?_⟩
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 10≤6*m+3 by omega)
  have H : 6*m+3=s+10 := by omega
  have z : 6*m+4=s+11 := by omega
  rw [H,Function.iterate_add_apply,meet,←Function.iterate_add_apply,←z,shift hu shape,hi]

private theorem original_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {l m u : ℕ} (depth : 2 ≤ m) (hu : u%4=3) (shape : low l=2^(6*m+2)*u-1) :
    (P (caller l) ↔ P (9*caller l-1)) ↔ (P (A m u) ↔ P (B m u)) := by
  have label (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  obtain ⟨lo,hi⟩ := original_clocks depth hu shape
  have left := label (6*m+30) (caller l)
  have right := label (6*m+30) (9*caller l-1)
  rw [lo] at left
  rw [hi] at right
  rw [left,right]

end BatchExitDynamics

namespace DirectShadow

/-- A concrete parameter residue on which a+b*t vanishes modulo 2^m. -/
private def zeroResidue (a b : Nat) : Nat → Nat
  | 0 => 0
  | m+1 =>
    let t := zeroResidue a b m
    if (a+b*t)%2^(m+1)=0 then t else t+2^m

private theorem residue_spec (a b m : Nat) (odd : b%2=1) :
    zeroResidue a b m < 2^m ∧ 2^m ∣ a+b*zeroResidue a b m := by
  induction m with
  | zero => exact ⟨by simp [zeroResidue],Nat.one_dvd _⟩
  | succ m ih =>
    obtain ⟨lt,⟨k,hk⟩⟩ := ih
    rw [zeroResidue]
    split
    next h => exact ⟨by rw [Nat.pow_succ]; omega,Nat.dvd_of_mod_eq_zero h⟩
    next h =>
      have ko : k%2≠0 := by
        intro h0
        apply h
        apply Nat.mod_eq_zero_of_dvd
        refine ⟨k/2,?_⟩
        rw [hk,Nat.pow_succ,Nat.mul_assoc]
        exact congrArg (fun n => 2^m*n) (show k=2*(k/2) by omega)
      refine ⟨by rw [Nat.pow_succ]; omega,(k+b)/2,?_⟩
      calc a+b*(zeroResidue a b m+2^m) = 2^m*k+2^m*b := by
             rw [Nat.mul_add,←Nat.add_assoc,hk,Nat.mul_comm b]
           _ = 2^(m+1)*((k+b)/2) := by
             rw [←Nat.mul_add,Nat.pow_succ,Nat.mul_assoc]
             exact congrArg (fun n => 2^m*n) (show k+b=2*((k+b)/2) by omega)
end DirectShadow

namespace ExitAddresses

/-- The extra 2^d changes the requested residue 3*2^d into zero modulo 4*2^d. -/
private def residue (d : ℕ) : ℕ :=
  DirectShadow.zeroResidue (75900045+2^d) 3486784401 (d+2)

private def firstCofactor (d : ℕ) := (75900045+3486784401*residue d)/2^d

private theorem residue_lt (d : ℕ) : residue d < 2^(d+2) :=
  (DirectShadow.residue_spec (75900045+2^d) 3486784401 (d+2) (by decide)).1

private theorem progression (d k : ℕ) :
    let l := residue d + 2^(d+2)*k
    let u := firstCofactor d + 13947137604*k
    75900045+3486784401*l=2^d*u ∧ u%4=3 := by
  let p : ℕ := 2^d
  have hp : 0<p := Nat.pow_pos (by decide)
  obtain ⟨q,hq⟩ := (DirectShadow.residue_spec (75900045+2^d) 3486784401
    (d+2) (by decide)).2
  change 75900045+p+3486784401*residue d=2^(d+2)*q at hq
  have width : 2^(d+2)=p*4 := by rw [Nat.pow_add]
  rw [width] at hq
  have positive : 0<q := by
    by_contra h
    have hz : q=0 := by omega
    rw [hz,Nat.mul_zero] at hq
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  rw [hv,Nat.mul_succ,Nat.mul_assoc] at hq
  have prod : 75900045+3486784401*residue d = p*(4*v+3) := by
    rw [Nat.mul_add]
    omega
  have first : firstCofactor d=4*v+3 := by
    unfold firstCofactor
    change (75900045+3486784401*residue d)/p=_
    rw [prod,Nat.mul_div_cancel_left _ hp]
  intro l u
  constructor
  · change 75900045+3486784401*(residue d+2^(d+2)*k)=p*(firstCofactor d+13947137604*k)
    rw [first,width,Nat.mul_add,←Nat.add_assoc,prod]
    ring
  · change (firstCofactor d+13947137604*k)%4=3
    rw [first]
    omega

/-- Both the original parameter and the cofactor can exceed independently chosen bounds. -/
private theorem cofinal (m L U : ℕ) : ∃ l u : ℕ, L≤l ∧ U≤u ∧
    75900045+3486784401*l=2^(6*m+2)*u ∧ u%4=3 := by
  let d := 6*m+2
  let k := max L U
  have lk : k≤2^(d+2)*k := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have lo : L≤k := Nat.le_max_left L U
  have uo : U≤k := Nat.le_max_right L U
  exact ⟨residue d+2^(d+2)*k, firstCofactor d+13947137604*k,
    by omega,by omega,progression d k⟩

end ExitAddresses

namespace ExitGrowth
open BatchChildShadow (caller low)

private theorem reserve (n : ℕ) : 2^n*64^(4*n) ≤ 81^(4*n) := by
  rw [pow_mul,pow_mul,←mul_pow]
  exact Nat.pow_le_pow_left (by decide : 2*64^4≤81^4) n

/-- The upper normalized exit alone exceeds the wallet by any prescribed
binary factor. The parameter m may grow with the required factor. -/
private theorem high_exit (J l u m : ℕ) (depth : m=4*(J+9)) (pos : 0<u)
    (physical : low l+1=2^(6*m+2)*u) :
    2^J*caller l < (9^(2*m+1)*u-5)/2 := by
  have geometric : 2^(J+9)*64^m ≤ 81^m := by rw [depth]; exact reserve _
  have hp : caller l < 253*low l := by unfold caller low; omega
  have factor : 2^(6*m+2)=4*64^m := by rw [pow_add,pow_mul]; ring
  rw [factor,Nat.mul_assoc] at physical
  have cost : caller l < 1012*(64^m*u) := by omega
  have base : 0 < 81^m*u := Nat.mul_pos (pow_pos (by decide) _) pos
  have pow9 : 9^(2*m+1)*u = 9*(81^m*u) := by rw [pow_succ,pow_mul]; ring
  have surplus : 2*(2^(J+9)*64^m*u) ≤ 2*(81^m*u) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ geometric)
  calc 2^J*caller l < 2^J*(1012*(64^m*u)) := Nat.mul_lt_mul_of_pos_left cost (Nat.two_pow_pos _)
       _ ≤ 2*(2^(J+9)*64^m*u) := by
         rw [pow_add]
         have h := Nat.mul_le_mul_left (2^J*(64^m*u)) (by decide : 1012≤2*2^9)
         linear_combination h
       _ ≤ 2*(81^m*u) := surplus
       _ ≤ (9^(2*m+1)*u-5)/2 := by rw [pow9]; omega
end ExitGrowth

namespace OriginalSeven
open TriplingJoint224225Seven (Free rank)

private theorem free_eq {d : ℕ} (h : Free d) : rank d=d :=
  TriplingChargedClassRank.rank_free h

private theorem charged_eq {d : ℕ} (h : ¬Free d) : rank d=152*d :=
  TriplingChargedClassRank.rank_charged h

private theorem free_of_off {a : ℕ} (off : a%9≠1) : Free a := by
  intro slot hit
  change slot ∈ [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),
    (288,262),(288,136),(576,172),(576,280),(288,244),(288,28)] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    dsimp <;> omega

/-- A Seven caller immediately above the interval cutoff, with no eligible
rank in the gap when 38*n+1 happens to be charged. -/
private theorem caller (n : ℕ) :
    ∃ a, 38*n < rank a ∧ ∀ d, rank d < rank a → rank d ≤ 38*n := by
  by_cases free : Free (38*n+1)
  · refine ⟨38*n+1,?_,?_⟩
    all_goals rw [free_eq free]
    · omega
    · intro d small
      omega
  · have congr : (38*n+1)%9=1 := by by_contra h; exact free (free_of_off h)
    have next : Free (38*n+2) := free_of_off (by omega)
    refine ⟨38*n+2,?_,?_⟩
    all_goals rw [free_eq next]
    · omega
    · intro d small
      by_cases df : Free d
      · rw [free_eq df] at small ⊢
        have : d≠38*n+1 := by rintro rfl; exact free df
        omega
      · rw [charged_eq df] at small ⊢
        omega

/-- The finite rank window is sufficient; Below is always used at the caller c. -/
private theorem label_of_local {P : ℕ → Prop} {W : ℕ → ℕ} {c n : ℕ}
    (inv : ∀ b, P b ↔ P (shortcutStep b))
    (below : TriplingAgreementBelowWith W P c) (pos : 0<n)
    (affordable : ∀ d, 0<d → d%9=1 → rank d≤38*n → W d<W c) : P n ↔ P 1 := by
  obtain ⟨a,wallet,gap⟩ := caller n
  apply TriplingJoint224225SevenInterval.original_interval inv (B:=a) _ pos wallet
  intro d dp dr smaller
  exact below d dp dr (affordable d dp dr (gap d smaller))

private theorem label_of_cap {P : ℕ → Prop} {W : ℕ → ℕ} {c n C : ℕ}
    (inv : ∀ b, P b ↔ P (shortcutStep b)) (below : TriplingAgreementBelowWith W P c)
    (pos : 0<n) (cap : ∀ d, W d≤C*rank d) (budget : C*(38*n)<W c) : P n ↔ P 1 :=
  label_of_local inv below pos (fun d _ _ small =>
    (cap d).trans_lt ((Nat.mul_le_mul_left C small).trans_lt budget))
end OriginalSeven

namespace BatchExitInterval
open BatchExitDynamics (A B)
open BatchChildShadow (caller low)
open TriplingJoint224225Seven (rank)
private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

private theorem positive_step (x : ℕ) (pos : 0<x) : 0<shortcutStep x := by
  unfold shortcutStep
  split
  · rename_i even
    have h := Nat.even_iff.mp even
    omega
  · omega

private theorem positive_iter (i x : ℕ) (pos : 0<x) : 0<shortcutStep^[i] x := by
  induction i with
  | zero => exact pos
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact positive_step _ ih

/-- Each exit may enter the interval at its own time. Both labels use Below
at the original caller, and positivity follows from the physical exit equations. -/
private theorem two_hits {P : ℕ → Prop} {W : ℕ → ℕ} {C l m u : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (cap : ∀ d, W d≤C*rank d) (below : TriplingAgreementBelowWith W P (caller l))
    (depth : 2 ≤ m) (hu : u%4=3) (shape : low l=2^(6*m+2)*u-1)
    (lo : ∃ i : ℕ, C*(38*shortcutStep^[i] (A m u))<W (caller l))
    (hi : ∃ j : ℕ, C*(38*shortcutStep^[j] (B m u))<W (caller l)) :
    P (caller l) ↔ P (9*caller l-1) := by
  obtain ⟨i,li⟩ := lo
  obtain ⟨j,hj⟩ := hi
  obtain ⟨_,_,oddA,oddB,_⟩ := BatchExitDynamics.exit_arithmetic m u hu
  apply (BatchExitDynamics.original_labels inv depth hu shape).mpr
  have a := OriginalSeven.label_of_cap inv below (positive_iter i _ (by omega : 0<A m u)) cap li
  have b := OriginalSeven.label_of_cap inv below (positive_iter j _ (by omega : 0<B m u)) cap hj
  exact ((label inv i _).trans a).trans ((label inv j _).trans b).symm
end BatchExitInterval

/-- At every prescribed horizon there are arbitrarily large physical callers
whose two simultaneous exits exceed the caller and are separated in size. -/
theorem cofinal_separated_exits (J L : ℕ) :
    let m := 4*(J+9)
    ∃ l u : ℕ, L < l ∧ u%4=3 ∧ 75900045+3486784401*l=2^(6*m+2)*u ∧
      let c := 19168884946+880602513408*l
      let a := (9^(3*m+1)*u-1)/2
      let b := (9^(2*m+1)*u-5)/2
      shortcutStep^[6*m+30] c=a ∧ shortcutStep^[6*m+30] (9*c-1)=b ∧
      2*a+1=9^m*(2*b+5) ∧ 2^J*c<b ∧ 9*2^(2*J)*b<a := by
  let m := 4*(J+9)
  obtain ⟨l,u,hl,hu,addr,res⟩ := ExitAddresses.cofinal m (L+1) 1
  have physical : BatchChildShadow.low l+1=2^(6*m+2)*u := by
    unfold BatchChildShadow.low; omega
  have depth : 2 ≤ m := by dsimp [m]; omega
  obtain ⟨lo,hi⟩ := BatchExitDynamics.original_clocks depth res
    (by omega : BatchChildShadow.low l=2^(6*m+2)*u-1)
  obtain ⟨_,_,_,_,_,_,ratio⟩ := BatchExitDynamics.exit_arithmetic m u res
  have big := ExitGrowth.high_exit J l u m rfl hu physical
  have salt : 1 ≤ 9^m := Nat.one_le_pow _ _ (by decide)
  have far : 9^m*BatchExitDynamics.B m u < BatchExitDynamics.A m u := by
    rw [Nat.mul_add,show 9^m*(2*BatchExitDynamics.B m u)=2*(9^m*BatchExitDynamics.B m u) by ring] at ratio
    omega
  have enough : 2*J+1 ≤ m := by dsimp [m]; omega
  have scale : 9*2^(2*J) ≤ 9^m := calc
    _ ≤ 9*9^(2*J) := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (by decide) _)
    _ = 9^(2*J+1) := by rw [pow_succ]; ring
    _ ≤ 9^m := Nat.pow_le_pow_right (by decide) enough
  exact ⟨l,u,by omega,res,addr,lo,hi,ratio,big,(Nat.mul_le_mul_right _ scale).trans_lt far⟩

/-- Two interval visits at independently chosen clocks buy the comparison
using the induction hypothesis at the original caller. -/
theorem paid_of_exit_returns {P : ℕ → Prop} {W : ℕ → ℕ} {C l m u : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (cap : ∀ d, W d ≤ C*TriplingJoint224225Seven.rank d)
    (depth : 2 ≤ m) (res : u%4=3) (addr : 75900045+3486784401*l=2^(6*m+2)*u) :
    let c := 19168884946+880602513408*l
    let a := (9^(3*m+1)*u-1)/2
    let b := (9^(2*m+1)*u-5)/2
    TriplingAgreementBelowWith W P c →
    (∃ i : ℕ, C*(38*shortcutStep^[i] a)<W c) →
    (∃ j : ℕ, C*(38*shortcutStep^[j] b)<W c) →
    (P c ↔ P (9*c-1)) := by
  dsimp only
  intro below left right
  have shape : BatchChildShadow.low l=2^(6*m+2)*u-1 := by
    unfold BatchChildShadow.low; omega
  exact BatchExitInterval.two_hits inv cap below depth res shape left right

#print axioms cofinal_separated_exits
#print axioms paid_of_exit_returns
end CollatzConjecture.Row314NegativeCycleExits
