import Collatz.Community.Ledger.Profile214GapThreeTower
import Collatz.Community.Ledger.Profile214SameCofactorTariff

/-! A direct entrance at the original sparse rank must use more odd
steps than the tower grade. Its signed terminal has a corresponding
height-dependent lower bound. -/
namespace CollatzConjecture.OriginalGapThreeSignedTerminals

open Function
open OneFamilyChainEndToEnd (V)
open OriginalSparseFirstFailure (Sparse)
open TriplingOneFamilySparseRequests (rank rank_at_sparse)
open Profile214GapThreeTower (parent)
open Profile214SameCofactorTariff (candidate exclude_paid_helper)
open ThreeXMinusOneFiniteCheck (C)
open TriplingSignedEvenBudget (evens evens_le dyadic_bound of_signed_clock offset_le)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

private theorem gap_parameters {h k w : ℕ} (phase : 4+27*k=2^(h+9)*w) :
    0<w ∧ ¬3 ∣ w ∧ (2^h*w)%27=23 ∧ 3*parent k+34=8192*(2^h*w) := by
  rw [show 2^(h+9)*w=512*(2^h*w) by rw [pow_add]; ring] at phase
  have wp : 0<w := by
    by_contra! no
    simp [show w=0 by omega] at phase
  refine ⟨wp,?_,by omega,?_⟩
  · rintro ⟨v,eq⟩
    rw [eq,show 2^h*(3*v)=3*(2^h*v) by ring] at phase
    omega
  · dsimp [parent]
    omega

private theorem parent_lower (c : ℕ) : c ≤ V c := by
  unfold V rank
  split_ifs <;> omega

private theorem sparse_residue {c : ℕ} (s : Sparse c) : c%144=10 := by
  have phase := TriplingSparsePivotWallet.sparse_index s
  change c=10+144*(c/144) at phase
  omega

private theorem below_arm {k c y : ℕ} (sB : Sparse (parent k))
    (paid : V c<V (parent k)) (arm : y=c ∨ y=9*c-1) :
    y<9*parent k := by
  have rankB : V (parent k)=parent k := rank_at_sparse sB
  rw [rankB] at paid
  have csmall := (parent_lower c).trans_lt paid
  rcases arm with rfl|rfl <;> omega

private theorem nonsparse_small {h k w c y : ℕ} (phase : 4+27*k=2^(h+9)*w)
    (sB : Sparse (parent k)) (paid : V c<V (parent k))
    (arm : y=c ∨ y=9*c-1) (ns : ¬Sparse c) : y<2^h*w := by
  have rankB : V (parent k)=parent k := rank_at_sparse sB
  have tariff : V c=1769481*c := by
    unfold V rank
    exact ite_eq_right ns
  rw [rankB,tariff] at paid
  have mass := (gap_parameters phase).2.2.2
  rcases arm with rfl|rfl <;> omega

private theorem signed_parameters {a z m o W g w : ℕ} (wp : 0<w) (gpos : 0<g)
    (lift : a<2^m*W) (cert : TriplingSignedClock a z m o)
    (reaches : shortcutStep^[m] (2^m*W-a)=3^g*w-1) :
    o ≤ m ∧ a ≤ 2^(m-o)*z ∧ 3^o*W+1=3^g*w+z := by
  obtain ⟨endpoint,oddCount⟩ := of_signed_clock cert
  have le := evens_le m a
  have result := triplingSignedClock_replay cert lift
  have bound := dyadic_bound m a
  have mass : 1<3^g*w := by
    have pow : 3^1 ≤ (3:ℕ)^g := Nat.pow_le_pow_right (by decide) gpos
    have more := Nat.le_mul_of_pos_right ((3:ℕ)^g) wp
    omega
  rw [endpoint,show evens m a=m-o by omega] at bound
  exact ⟨by omega,bound,by omega⟩

private theorem magnitude_even {a : ℕ} (par : a%2=0) : C a=a/2 := by
  change (if a%2=0 then a/2 else (3*a-1)/2)=_
  rw [if_pos par]

private theorem magnitude_odd {a : ℕ} (par : a%2≠0) : C a=(3*a-1)/2 := by
  change (if a%2=0 then a/2 else (3*a-1)/2)=_
  rw [if_neg par]

private theorem magnitude_zero (m : ℕ) : C^[m] 0=0 ∧ evens m 0=m := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [iterate_succ_apply,evens,show C 0=0 by decide,ih.1,ih.2]
    norm_num [Nat.add_comm]

private theorem step_zero_only {a : ℕ} (h : C a=0) : a=0 := by
  by_cases even : a%2=0
  · rw [magnitude_even even] at h
    omega
  · rw [magnitude_odd even] at h
    omega

private theorem endpoint_zero_only {m a : ℕ} (h : C^[m] a=0) : a=0 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [iterate_succ_apply'] at h
    exact ih (step_zero_only h)

private theorem zero_unaffordable {h k w c y a m o W : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (odd : w%2=1) (sB : Sparse (parent k))
    (paid : V c<V (parent k)) (admit : c%9=1)
    (arm : y=c ∨ y=9*c-1) (form : y=2^m*W-a)
    (cert : TriplingSignedClock a 0 m o) (mass : 3^o*W+1=3^(h+5)*w) : False := by
  obtain ⟨endpoint,oddCount⟩ := of_signed_clock cert
  have az := endpoint_zero_only endpoint
  rw [az,(magnitude_zero m).2,Nat.sub_self] at oddCount
  have o0 : o=0 := oddCount.symm
  rw [o0,pow_zero,one_mul] at mass
  have powOdd : (3:ℕ)^(h+5)%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3))
  have prodOdd : (3^(h+5)*w)%2=1 := by rw [Nat.mul_mod,powOdd,odd]
  have even : W%2=0 := by omega
  have yEven : y%2=0 := by
    rw [form,az,Nat.sub_zero,Nat.mul_mod,even,mul_zero,Nat.zero_mod]
  have wp := (gap_parameters phase).1
  have tpos : 0<2^h*w := by positivity
  have large : 3^(h+5)*w ≥ 243*(2^h*w) := by
    have pw : (2:ℕ)^h ≤ 3^h := Nat.pow_le_pow_left (by decide) _
    rw [pow_add]
    norm_num
    nlinarith [Nat.mul_le_mul_right (243*w) pw]
  have ylarge : W ≤ y := by
    rw [form,az,Nat.sub_zero]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have sc : Sparse c := by
    by_contra no
    have small := nonsparse_small phase sB paid arm no
    omega
  have shape := sparse_residue sc
  rcases arm with lower | upper
  · have form' : c=2^m*W := by omega
    have big : 3 ≤ m := by
      have target : W%9=8 := by
        rw [pow_add,show (3:ℕ)^5=9*27 by decide] at mass
        have eq : 3^h*(9*27)*w=9*(3^h*27*w) := by ring
        omega
      rw [form',Nat.mul_mod,target] at admit
      by_contra! ht
      interval_cases m <;> norm_num at admit
    have four : 4 ∣ c := by
      rw [form']
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 2 ≤ m)) _
    obtain ⟨r,rfl⟩ := four
    omega
  · omega

private theorem evens_add (i j a : ℕ) :
    evens (i+j) a=evens i a+evens j (C^[i] a) := by
  induction i generalizing a with
  | zero => simp [evens]
  | succ i ih =>
    rw [show i+1+j=(i+j)+1 by omega]
    simp only [evens,iterate_succ_apply,ih]
    omega

private theorem magnitude_one (m : ℕ) : C^[m] 1=1 ∧ evens m 1=0 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [iterate_succ_apply,evens,show C 1=1 by decide,ih.1,ih.2]
    norm_num

private theorem count_after_one {a i j : ℕ} (ij : i ≤ j) (first : C^[i] a=1) :
    evens j a=evens i a ∧ C^[j] a=1 := by
  have clock : j=i+(j-i) := by omega
  have parity : evens j a=evens i a := by
    conv_lhs => rw [clock,evens_add,first,(magnitude_one (j-i)).2,add_zero]
  have hit : C^[j] a=1 := by
    conv_lhs => rw [clock,Nat.add_comm,iterate_add_apply,first,(magnitude_one (j-i)).1]
  exact ⟨parity,hit⟩

private theorem evens_mono {a i j : ℕ} (ij : i ≤ j) : evens i a ≤ evens j a := by
  conv_rhs => rw [show j=i+(j-i) by omega,evens_add]
  omega

private theorem reject_checkpoint {a i j e : ℕ}
    (checkpoint : C^[j] a≠1) (tooMany : e<evens j a)
    (lands : C^[i] a=1) (evenCount : evens i a=e) : False := by
  by_cases short : i ≤ j
  · exact checkpoint (count_after_one short lands).2
  · have le := evens_mono (a:=a) (by omega : j ≤ i)
    omega

private def exceptionalSlope (r e : ℕ) : ℕ := 3^r*2^(e+5-r)

private theorem exceptional_table : ∀ (r : Fin 2) (e : Fin 10)
    (a : Fin (2^e.val+1)), a.val%16=7 →
    (23*exceptionalSlope r.val e.val)%27=(89+a.val)%27 →
    (r.val=0 ∧ e.val=9 ∧ a.val=39) ∨ (r.val=0 ∧ e.val=9 ∧ a.val=471) ∨
      (r.val=1 ∧ e.val=8 ∧ a.val=7) ∨ (r.val=1 ∧ e.val=9 ∧ a.val=103) := by
  decide +kernel

private theorem exceptional_upper {h k w c a m o r W : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (sB : Sparse (parent k))
    (paid : V c<V (parent k)) (cp : 0<c)
    (lift : a<2^m*W) (form : 9*c-1=2^m*W-a)
    (oc : o ≤ m) (hro : o+r=h+5) (rr : r ≤ 1) (cofactor : W=3^r*w)
    (cert : TriplingSignedClock a 1 m o) : False := by
  let t := 2^h*w
  let e := m-o
  have tmod : t%27=23 := (gap_parameters phase).2.2.1
  have tlarge : 23 ≤ t := by omega
  have BF : 3*parent k+34=8192*t := (gap_parameters phase).2.2.2
  have aBound : a ≤ 2^e := offset_le cert
  have model : (9*c-1)+a=exceptionalSlope r e*t := by
    have add : m=h+(e+5-r) := by dsimp [e]; omega
    have start : (9*c-1)+a=2^m*W := by omega
    rw [start,cofactor,add,pow_add]
    dsimp [exceptionalSlope,t]
    ring
  have mult : 2^e*32 ≤ exceptionalSlope r e := by
    interval_cases r
    · dsimp [exceptionalSlope]; rw [pow_add]; norm_num
    · change 2^e*32 ≤ 3^1*2^(e+5-1)
      rw [show e+5-1=e+4 by omega,pow_add]
      norm_num
      omega
  have lower : 2^e*(32*t-1) ≤ 9*c-1 := by
    have z := Nat.mul_le_mul_right t mult
    rw [←model] at z
    have form' : (2^e*32)*t=2^e*(32*t) := by ring
    rw [form'] at z
    have exactSplit : 2^e*(32*t-1)+2^e=2^e*(32*t) := by
      calc
        _ = 2^e*((32*t-1)+1) := by rw [mul_add,mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 32*t)]
    omega
  have sc : Sparse c := by
    by_contra no
    have small := nonsparse_small phase sB paid (Or.inr rfl) no
    have v := (Nat.le_mul_of_pos_left (32*t-1) (show 0<2^e by positivity)).trans lower
    omega
  have shape := sparse_residue sc
  have paidY := below_arm sB paid (Or.inr (rfl : 9*c-1=9*c-1))
  have eb : e ≤ 9 := by
    by_contra! big
    have power : (2:ℕ)^10 ≤ 2^e := Nat.pow_le_pow_right (by decide) big
    have enough := Nat.mul_le_mul_right (32*t-1) power
    norm_num at enough
    omega
  have armMod : (9*c-1)%1296=89 := by
    have cd := Nat.mod_add_div c 144
    omega
  have sixteen : 16 ∣ exceptionalSlope r e := by
    have div : 16 ∣ 2^(e+5-r) := Nat.pow_dvd_pow 2 (by omega : 4 ≤ e+5-r)
    exact Nat.dvd_mul_left_of_dvd div _
  have rhs16 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd sixteen t)
  have amod : a%16=7 := by omega
  have congr : (23*exceptionalSlope r e)%27=(89+a)%27 := by
    have mod := (Nat.mod_modEq t 27).mul_left (exceptionalSlope r e)
    rw [tmod,show exceptionalSlope r e*23=23*exceptionalSlope r e by ring,←model] at mod
    change (23*exceptionalSlope r e)%27=((9*c-1)+a)%27 at mod
    omega
  have cases := exceptional_table ⟨r,by omega⟩ ⟨e,by omega⟩ ⟨a,Nat.lt_succ_of_le aBound⟩ amod congr
  obtain ⟨endpoint,odds⟩ := of_signed_clock cert
  have eReal : evens m a=e := by have := evens_le m a; dsimp [e]; omega
  change (r=0 ∧ e=9 ∧ a=39) ∨ (r=0 ∧ e=9 ∧ a=471) ∨
    (r=1 ∧ e=8 ∧ a=7) ∨ (r=1 ∧ e=9 ∧ a=103) at cases
  rcases cases with ⟨_,en,rfl⟩ | ⟨_,en,rfl⟩ | ⟨_,en,rfl⟩ | ⟨r1,en,rfl⟩
  · have c10 : C^[10] 39=1 := by decide +kernel
    have e10 : evens 10 39=7 := by decide +kernel
    by_cases short : m ≤ 10
    · have b := evens_mono (a:=39) short; omega
    · have b := (count_after_one (by omega : 10 ≤ m) c10).1
      omega
  · exact reject_checkpoint (j:=26) (by decide +kernel)
      (by rw [en]; decide +kernel) endpoint eReal
  · exact reject_checkpoint (j:=30) (by decide +kernel)
      (by rw [en]; decide +kernel) endpoint eReal
  · rw [r1,en] at model
    norm_num [exceptionalSlope] at model
    have rankB : V (parent k)=parent k := rank_at_sparse sB
    have cb : c<parent k := (parent_lower c).trans_lt (rankB ▸ paid)
    omega

private theorem one_unaffordable {h k w c y a m o W : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (sB : Sparse (parent k))
    (paid : V c<V (parent k)) (cp : 0<c) (admit : c%9=1)
    (arm : y=c ∨ y=9*c-1) (form : y=2^m*W-a)
    (lift : a<2^m*W) (cert : TriplingSignedClock a 1 m o)
    (reaches : shortcutStep^[m] y=3^(h+5)*w-1) (oc : o ≤ m)
    (mass : 3^o*W+1=3^(h+5)*w+1) : False := by
  have g : o ≤ h+5 := by
    by_contra! large
    have dvd : (3:ℕ)^(h+5+1) ∣ 3^o*W :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : h+5+1 ≤ o)) _
    have eq : 3^o*W=3^(h+5)*w := by omega
    rw [eq,pow_succ] at dvd
    exact (gap_parameters phase).2.1 (Nat.dvd_of_mul_dvd_mul_left (by positivity) dvd)
  let r := h+5-o
  have hr : o+r=h+5 := by dsimp [r]; omega
  have Wform : W=3^r*w := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<(3:ℕ)^o by positivity)
    have eq : 3^o*(3^r*w)=3^(h+5)*w := by rw [←Nat.mul_assoc,←pow_add,hr]
    omega
  rcases arm with lo|hi
  · have cf : c=candidate m r w a := by rw [←lo,form,Wform]; simp only [candidate,mul_assoc]
    rw [cf] at cp admit paid
    have no := (exclude_paid_helper phase sB cp admit paid).1
    refine no ⟨m,o,le_rfl,cert,?_⟩
    simpa only [←cf,←lo] using reaches
  · by_cases short : r ≤ 1
    · exact exceptional_upper phase sB paid cp lift (hi.symm.trans form) oc hr short Wform cert
    · have powForm : 2^m*W=9*(2^m*3^(r-2)*w) := by
        have e : 3^r=3^(r-2)*9 := by
          conv_lhs => rw [show r=(r-2)+2 by omega,pow_add]
          rfl
        rw [Wform,e]
        ring
      have yPlus : 9*c-1+a=2^m*W := by omega
      have amod : a%9=1 := by omega
      let A := a/9
      have Aform : a=9*A+1 := by dsimp [A]; omega
      have cf : c=candidate m (r-2) w A := by dsimp [candidate]; omega
      rw [cf] at cp admit paid
      have no := (exclude_paid_helper phase sB cp admit paid).2
      refine no ⟨m,o,le_rfl,?_,?_⟩
      · rw [←Aform]
        exact cert
      · simpa only [←cf,←hi] using reaches

private abbrev signedOffset (m y : ℕ) : ℕ := (2^m-y%2^m)%2^m

private theorem canonical_lift {m y : ℕ} (yp : 0<y) :
    ∃ W o : ℕ,
      y+signedOffset m y=2^m*W ∧ signedOffset m y<2^m*W ∧
      C^[m] (signedOffset m y)<3^o ∧ shortcutSlope m y=3^o ∧
      TriplingSignedClock (signedOffset m y) (C^[m] (signedOffset m y)) m o := by
  let b := (2:ℕ)^m
  let a := signedOffset m y
  let z := C^[m] a
  let o := m-evens m a
  have bp : 0<b := by dsimp [b]; positivity
  have lt : a<b := Nat.mod_lt _ bp
  have div : b ∣ y+a := by
    by_cases zero : y%b=0
    · have az : a=0 := by dsimp [a,signedOffset,b] at *; rw [zero,Nat.sub_zero,Nat.mod_self]
      rw [az,add_zero]
      exact Nat.dvd_of_mod_eq_zero zero
    · have rem := Nat.mod_lt y bp
      have aEq : a=b-y%b := by
        change (b-y%b)%b=b-y%b
        exact Nat.mod_eq_of_lt (by omega)
      use y/b+1
      rw [aEq,mul_add,mul_one]
      have div := Nat.mod_add_div y b
      omega
  obtain ⟨W,total⟩ := div
  change y+a=2^m*W at total
  have lift : a<2^m*W := by omega
  have form : y=2^m*W-a := by omega
  have canonical : a<2^m*(a/2^m+1) := by
    have div := Nat.mod_add_div a (2^m)
    have rem := Nat.mod_lt a (by positivity : 0<(2:ℕ)^m)
    rw [mul_add,mul_one]
    omega
  obtain ⟨baseBound,basePath,baseSlope⟩ := TriplingSignedEvenBudget.magnitude_replay canonical
  obtain ⟨minimal,_,_⟩ := TriplingSignedEvenBudget.magnitude_replay (u:=1)
    (show a<2^m*1 by simpa only [mul_one] using lt)
  obtain ⟨_,_,slope⟩ := TriplingSignedEvenBudget.magnitude_replay lift
  exact ⟨W,o,total,lift,by simpa only [mul_one] using minimal,by rwa [form],
    ⟨baseBound.le,basePath,baseSlope⟩⟩

private theorem depth_of_canonical {h k w c y a z m o W : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (odd : w%2=1) (sB : Sparse (parent k))
    (cp : 0<c) (admit : c%9=1) (paid : V c<V (parent k))
    (arm : y=c ∨ y=9*c-1) (form : y=2^m*W-a) (lift : a<2^m*W)
    (cert : TriplingSignedClock a z m o) (canonical : z<3^o)
    (reaches : shortcutStep^[m] y=3^(h+5)*w-1) :
    h+5<o ∧ 3^(h+5)+1 ≤ z ∧ 3^(h+5) ∣ z-1 ∧ ¬3^(h+6) ∣ z-1 := by
  have wp := (gap_parameters phase).1
  obtain ⟨om,_,mass⟩ := signed_parameters wp (by omega : 0<h+5) lift cert
    (by simpa only [←form] using reaches)
  have depth : h+5<o := by
    by_contra! sh
    by_cases oz : o=0
    · have zz : z=0 := by rw [oz,pow_zero] at canonical; omega
      subst z
      exact zero_unaffordable phase odd sB paid admit arm form cert (by simpa using mass)
    · have dv : 3^o ∣ 3^(h+5)*w :=
        Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 sh) _
      have residue : (3^o*W+1)%3^o=(3^(h+5)*w+z)%3^o := congrArg (·%3^o) mass
      have rhs := Nat.mod_eq_zero_of_dvd dv
      have lhs : (3^o*W)%3^o=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)
      rw [Nat.add_mod (3^o*W),lhs,zero_add,Nat.mod_mod,
        Nat.add_mod (3^(h+5)*w),rhs,zero_add,Nat.mod_mod] at residue
      have b : 1<3^o := by
        have b' : 3^1 ≤ (3:ℕ)^o := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have zz : z=1 := by rwa [Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt canonical,eq_comm] at residue
      subst z
      exact one_unaffordable phase sB paid cp admit arm form lift cert reaches om mass
  have leftDiv : 3^(h+6) ∣ 3^o*W :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : h+6 ≤ o)) _
  have leftSmall : 3^(h+5) ∣ 3^o*W :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : h+5 ≤ o)) _
  have rightSmall : 3^(h+5) ∣ 3^(h+5)*w := dvd_mul_right _ _
  have massPos : 0<z := by
    have dl : 3 ∣ 3^o*W :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : 1 ≤ o)) _
    have dr : 3 ∣ 3^(h+5)*w :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : 1 ≤ h+5)) _
    have ml := Nat.mod_eq_zero_of_dvd dl
    have mr := Nat.mod_eq_zero_of_dvd dr
    omega
  have massEq : 3^o*W=3^(h+5)*w+(z-1) := by omega
  have yes : 3^(h+5) ∣ z-1 := by
    have x := Nat.dvd_sub leftSmall rightSmall
    rwa [massEq,Nat.add_sub_cancel_left] at x
  have no : ¬ 3^(h+6) ∣ z-1 := by
    intro div
    have x := Nat.dvd_sub leftDiv div
    rw [massEq,Nat.add_sub_cancel,show h+6=(h+5)+1 by omega,pow_succ] at x
    exact (gap_parameters phase).2.1 (Nat.dvd_of_mul_dvd_mul_left (by positivity) x)
  have positive : 0<z-1 := by
    by_contra! none
    have zero : z-1=0 := by omega
    exact no (zero ▸ dvd_zero _)
  have le := Nat.le_of_dvd positive yes
  exact ⟨depth,by omega,yes,no⟩

/-- Any ordinary entrance paid at the original rank uses more odd
steps than the tower grade. Subtracting one from its canonical signed
terminal leaves exactly that ternary depth. -/
theorem ordinary_entrance_terminal_depth {h k w c y m : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (odd : w%2=1) (sB : Sparse (parent k))
    (cp : 0<c) (admit : c%9=1) (paid : V c<V (parent k))
    (arm : y=c ∨ y=9*c-1) (reach : shortcutStep^[m] y=3^(h+5)*w-1) :
    ∃ o : ℕ, shortcutSlope m y=3^o ∧ h+5<o ∧
      let z := C^[m] (signedOffset m y)
      z<3^o ∧ 3^(h+5)+1 ≤ z ∧ 3^(h+5) ∣ z-1 ∧ ¬3^(h+6) ∣ z-1 := by
  have pos : 0<y := by rcases arm with rfl|rfl <;> omega
  obtain ⟨W,o,total,lift,canonical,slope,cert⟩ := canonical_lift (m:=m) pos
  have form : y=2^m*W-signedOffset m y := by omega
  obtain ⟨deep,bound,yes,no⟩ := depth_of_canonical phase odd sB cp admit paid arm
    form lift cert canonical reach
  exact ⟨o,slope,deep,canonical,bound,yes,no⟩

/-- The normalized entrance and target have the same quotient below
their remaining binary and ternary precision, respectively. -/
theorem ordinary_entrance_scale {h k w c y m : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (odd : w%2=1) (sB : Sparse (parent k))
    (cp : 0<c) (admit : c%9=1) (paid : V c<V (parent k))
    (arm : y=c ∨ y=9*c-1) (reach : shortcutStep^[m] y=3^(h+5)*w-1) :
    ∃ o : ℕ, shortcutSlope m y=3^o ∧ h+5<o ∧
      (y-1)/2^m=(w-1)/3^(o-(h+5)) := by
  have pos : 0<y := by rcases arm with rfl|rfl <;> omega
  obtain ⟨W,o,total,lift,canonical,slope,cert⟩ := canonical_lift (m:=m) pos
  have form : y=2^m*W-signedOffset m y := by omega
  have wp := (gap_parameters phase).1
  have depth := (depth_of_canonical phase odd sB cp admit paid arm
    form lift cert canonical reach).1
  have Wp : 0<W := by
    by_contra! zero
    simp [show W=0 by omega] at total
    omega
  have aBound : signedOffset m y < 2^m := Nat.mod_lt _ (by positivity)
  have wSucc : W-1+1=W := Nat.sub_add_cancel Wp
  have stepY : (W-1)*2^m+2^m=2^m*W := by
    nth_rw 2 [←one_mul (2^m)]
    rw [←add_mul,wSucc,mul_comm]
  have Y : (y-1)/2^m=W-1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [wSucc,mul_comm]
      omega
  let z := C^[m] (signedOffset m y)
  let r := o-(h+5)
  let G := (3:ℕ)^(h+5)
  let A := (3:ℕ)^r
  have split : 3^o=G*A := by
    dsimp [G,A,r]
    rw [←pow_add, Nat.add_sub_of_le depth.le]
  have mass := (signed_parameters wp (by omega : 0<h+5) lift cert
    (by simpa only [←form] using reach)).2.2
  have exactMass : G*(A*W)+1=G*w+z := by
    rw [split,mul_assoc] at mass
    exact mass
  have zBound : z<G*A := by rw [←split]; exact canonical
  have gBound : 1<G := by
    dsimp [G]
    have power : (3:ℕ)^1 ≤ 3^(h+5) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have stepW : G*((W-1)*A)+G*A=G*(A*W) := calc
    _ = G*((W-1)*A+1*A) := by rw [mul_add,one_mul]
    _ = _ := by rw [←add_mul,wSucc]; ring
  have lower : (W-1)*A<w := Nat.lt_of_mul_lt_mul_left (by omega : G*((W-1)*A)<G*w)
  have upper : w ≤ A*W := by
    by_contra! large
    have more := Nat.mul_le_mul_left G (show A*W+1 ≤ w by omega)
    rw [mul_add,mul_one] at more
    omega
  have target : (w-1)/A=W-1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [wSucc,mul_comm]
      omega
  exact ⟨o,slope,depth,Y.trans target.symm⟩

/-- The height-dependent terminal bound holds for every positive
full-precision signed representation of the paid ordinary entrance. -/
theorem paid_terminal_bound {h k w c y a z m o W : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (odd : w%2=1) (sB : Sparse (parent k))
    (cp : 0<c) (admit : c%9=1) (paid : V c<V (parent k))
    (arm : y=c ∨ y=9*c-1) (form : y=2^m*W-a) (lift : a<2^m*W)
    (cert : TriplingSignedClock a z m o) (reach : shortcutStep^[m] y=3^(h+5)*w-1) :
    h+5<o ∧ 3^(h+5)+1 ≤ z := by
  have pos : 0<y := by rcases arm with rfl|rfl <;> omega
  obtain ⟨W₀,o₀,total,lift₀,canonical,counts,cert₀⟩ := canonical_lift (m:=m) pos
  have form₀ : y=2^m*W₀-signedOffset m y := by omega
  obtain ⟨depth,bound,_,_⟩ := depth_of_canonical phase odd sB cp admit paid arm
    form₀ lift₀ cert₀ canonical reach
  have actual : shortcutSlope m y=3^o := by
    obtain ⟨_,count⟩ := of_signed_clock cert
    have magnitude := (TriplingSignedEvenBudget.magnitude_replay lift).2.2
    rw [←form,count] at magnitude
    exact magnitude
  have same : o=o₀ := Nat.pow_right_injective (by decide : 2 ≤ 3) (actual.symm.trans counts)
  have bpos : 0<(2:ℕ)^m := by positivity
  have offset₀ : signedOffset m y < 2^m := Nat.mod_lt _ bpos
  have Wle : W₀ ≤ W := by
    by_contra! smaller
    have power := Nat.mul_le_mul_left (2^m) (show W+1 ≤ W₀ by omega)
    rw [mul_add,mul_one] at power
    omega
  have wp := (gap_parameters phase).1
  have mass := (signed_parameters wp (by omega : 0<h+5) lift cert
    (by simpa only [←form] using reach)).2.2
  have mass₀ := (signed_parameters wp (by omega : 0<h+5) lift₀ cert₀
    (by simpa only [←form₀] using reach)).2.2
  have order : 3^o₀*W₀ ≤ 3^o*W := by rw [same]; exact Nat.mul_le_mul_left _ Wle
  exact ⟨by omega,by omega⟩

theorem small_terminal_unaffordable {h k w c y a z m o W : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (odd : w%2=1) (sB : Sparse (parent k))
    (cp : 0<c) (admit : c%9=1) (paid : V c<V (parent k))
    (arm : y=c ∨ y=9*c-1) (form : y=2^m*W-a) (lift : a<2^m*W)
    (cert : TriplingSignedClock a z m o) (small : z ≤ 136)
    (reach : shortcutStep^[m] y=3^(h+5)*w-1) : False := by
  have bound := (paid_terminal_bound phase odd sB cp admit paid arm form lift cert reach).2
  have size : (3:ℕ)^5 ≤ 3^(h+5) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Specializing the canonical terminal bound to the magnitude of
the largest state of the known negative cycles. -/
theorem ordinary_entrance_large_terminal {h k w c y m : ℕ}
    (phase : 4+27*k=2^(h+9)*w) (odd : w%2=1) (sB : Sparse (parent k))
    (cp : 0<c) (admit : c%9=1) (paid : V c<V (parent k))
    (arm : y=c ∨ y=9*c-1) (reach : shortcutStep^[m] y=3^(h+5)*w-1) :
    136 < C^[m] ((2^m-y%2^m)%2^m) := by
  obtain ⟨_,_,_,_,large,_,_⟩ :=
    ordinary_entrance_terminal_depth phase odd sB cp admit paid arm reach
  have size : (3:ℕ)^5 ≤ 3^(h+5) := Nat.pow_le_pow_right (by decide) (by omega)
  change 3^(h+5)+1 ≤ C^[m] ((2^m-y%2^m)%2^m) at large
  omega

#print axioms ordinary_entrance_terminal_depth
#print axioms ordinary_entrance_scale
#print axioms ordinary_entrance_large_terminal
#print axioms paid_terminal_bound
#print axioms small_terminal_unaffordable

end CollatzConjecture.OriginalGapThreeSignedTerminals
