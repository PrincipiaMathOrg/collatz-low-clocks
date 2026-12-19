import Collatz.Community.Ledger.PureDyadicZeroGrade
import Collatz.Community.Ledger.PurePeriodicPumpPurchases

namespace CollatzConjecture.PureJointZeroAffine
open Function TriplingNineStackedThree PureDyadicZeroGrade
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases

set_option exponentiation.threshold 1000
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def lower (t : ℕ) : ℕ := (3^(808+66*t)-1)/8
def upper (t : ℕ) : ℕ := (3^(518+42*t)-49)/8

private theorem oddPowerSum {K x y : ℕ} (h : K ∣ x+y) (n : ℕ) :
    K ∣ x^(2*n+1)+y^(2*n+1) := by
  have base : (K:ℤ) ∣ (x:ℤ)+(y:ℤ) := by exact_mod_cast h
  have all (j : ℕ) : (K:ℤ) ∣ (x:ℤ)^(2*j+1)+(y:ℤ)^(2*j+1) := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      have left := ih.mul_right ((x:ℤ)^2)
      have right := base.mul_left ((y:ℤ)^(2*j+1)*((y:ℤ)-x))
      have expand : (x:ℤ)^(2*j.succ+1)+(y:ℤ)^(2*j.succ+1) =
          ((x:ℤ)^(2*j+1)+(y:ℤ)^(2*j+1))*(x:ℤ)^2 +
          ((y:ℤ)^(2*j+1)*((y:ℤ)-x))*((x:ℤ)+y) := by
        rw [show 2*j.succ+1=(2*j+1)+2 by omega, pow_add, pow_add]
        ring
      rw [expand]
      exact dvd_add left right
  exact_mod_cast all n

private theorem lowerExpand (t : ℕ) :
    8*((3:ℕ)^72*lower t+71565895485425547387261385531963646582463695) =
      (2187*ray t)^11+11719^11 := by
  let X : ℕ := 3^(808+66*t)
  have rem : X%8=1 := by
    unfold X
    rw [show 808+66*t=2*(404+33*t) by omega, pow_mul]
    have h := (show Nat.ModEq 8 ((3:ℕ)^2) 1 by decide).pow (404+33*t)
    change ((3:ℕ)^2)^(404+33*t)%8 = (1:ℕ)^(404+33*t)%8 at h
    rw [one_pow] at h
    exact h.trans (by decide : (1:ℕ)%8=1)
  have split := Nat.mod_add_div X 8
  rw [rem] at split
  have h : 8*lower t+1=X := by
    change 8*((X-1)/8)+1=X
    omega
  have power : (3:ℕ)^72*X=(2187*ray t)^11 := by
    unfold X ray
    rw [mul_pow, ← pow_mul, show (2187:ℕ)^11=3^77 by decide +kernel, ←pow_add, ←pow_add]
    congr 1
    omega
  calc
    _ = (3:ℕ)^72*(8*lower t+1)+11719^11 := by
      have residue : (8:ℕ)*71565895485425547387261385531963646582463695=3^72+11719^11 := by
        decide +kernel
      rw [Nat.mul_add, residue]
      ring
    _ = _ := by rw [h,power]

private theorem upperExpand (t : ℕ) :
    8*((3:ℕ)^42*upper t+3794407495222336805455804610) =
      (2187*ray t)^7+11719^7 := by
  let X : ℕ := 3^(518+42*t)
  have rem : X%8=1 := by
    unfold X
    rw [show 518+42*t=2*(259+21*t) by omega, pow_mul]
    have h := (show Nat.ModEq 8 ((3:ℕ)^2) 1 by decide).pow (259+21*t)
    change ((3:ℕ)^2)^(259+21*t)%8 = (1:ℕ)^(259+21*t)%8 at h
    rw [one_pow] at h
    exact h.trans (by decide : (1:ℕ)%8=1)
  have large : 49≤X := by
    exact (show (49:ℕ)≤3^518 by decide +kernel).trans
      (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega))
  have split := Nat.mod_add_div X 8
  rw [rem] at split
  have h : 8*upper t+49=X := by
    change 8*((X-49)/8)+49=X
    omega
  have power : (3:ℕ)^42*X=(2187*ray t)^7 := by
    unfold X ray
    rw [mul_pow, ←pow_mul, show (2187:ℕ)^7=3^49 by decide +kernel, ←pow_add, ←pow_add]
    congr 1
    omega
  calc
    _ = (3:ℕ)^42*(8*upper t+49)+11719^7 := by
      have residue : (8:ℕ)*3794407495222336805455804610=49*3^42+11719^7 := by
        decide +kernel
      rw [Nat.mul_add, residue]
      ring
    _ = _ := by rw [h,power]

private theorem divHalf (m x : ℕ) (h : (2:ℕ)^(m+3) ∣ 8*x) : 2^m ∣ x := by
  obtain ⟨q,hq⟩ := h
  rw [pow_add, Nat.mul_comm (2^m) (2^3), Nat.mul_assoc] at hq
  exact ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0<2^3) hq⟩

private theorem lifts (n x d c r g : ℕ) (cop : Nat.Coprime 2 d)
    (small : r<2^144) (base : (d*r+c)%2^144=0)
    (check : 2^144*d*(shortcutStep^[144] r)=g*(d*r+c))
    (slope : shortcutSlope 144 r=g)
    (phase : (2:ℕ)^(144+n) ∣ d*x+c) : 2^n ∣ shortcutStep^[144] x := by
  have divisor : (2:ℕ)^144∣2^(144+n) := ⟨2^n,by rw [pow_add]⟩
  have same : Nat.ModEq (2^144) (d*x+c) (d*r+c) := by
    change (d*x+c)%2^144 = _
    rw [Nat.mod_eq_zero_of_dvd (divisor.trans phase),base]
  have initial := cancels (cop.pow_left 144) (Nat.ModEq.add_right_cancel' c same)
  change x%2^144=r%2^144 at initial
  rw [Nat.mod_eq_of_lt small] at initial
  let q := x/2^144
  have split := Nat.mod_add_div x (2^144)
  rw [initial] at split
  change r+2^144*q=x at split
  have affine := shortcutIterate_add_pow 144 r q
  rw [split,slope] at affine
  have eq : (2:ℕ)^144*d*(shortcutStep^[144] x)=g*(d*x+c) := calc
    _ = 2^144*d*(shortcutStep^[144] r)+(2^144*d)*(g*q) := by
      rw [affine,Nat.mul_add]
    _ = _ := by rw [check,←split]; ring
  obtain ⟨v,hv⟩ := phase
  have common : (2:ℕ)^144*(d*shortcutStep^[144] x)=2^144*(2^n*(g*v)) := by
    rw [←Nat.mul_assoc,eq,hv,pow_add]
    ring
  have div : (2:ℕ)^n ∣ d*shortcutStep^[144] x :=
    ⟨g*v,Nat.eq_of_mul_eq_mul_left (by positivity) common⟩
  exact (cop.pow_left n).dvd_of_dvd_mul_left div

theorem pairedHalving (n t : ℕ) (phase : (2:ℕ)^(144+n+3) ∣ mark t) :
    (2:ℕ)^n ∣ shortcutStep^[144] (lower t) ∧
    (2:ℕ)^n ∣ shortcutStep^[144] (upper t) := by
  have lowerDiv := oddPowerSum phase 5
  have upperDiv := oddPowerSum phase 3
  change (2:ℕ)^(144+n+3) ∣ (2187*ray t)^11+11719^11 at lowerDiv
  change (2:ℕ)^(144+n+3) ∣ (2187*ray t)^7+11719^7 at upperDiv
  rw [←lowerExpand] at lowerDiv
  rw [←upperExpand] at upperDiv
  exact ⟨lifts n (lower t) (3^72) 71565895485425547387261385531963646582463695
      14136853929898761129378525845838027093176977 (3^72)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (divHalf (144+n) _ lowerDiv),
    lifts n (upper t) (3^42) 3794407495222336805455804610
      14027360091176955418869304896950802366148366 (3^42)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (divHalf (144+n) _ upperDiv)⟩

theorem existsHalvingProgression (n : ℕ) :
    ∃ t < 2^(144+n+1), ∀ v : ℕ,
      let g := t+2^(144+n+1)*v
      (2:ℕ)^n ∣ shortcutStep^[144] (lower g) ∧
      (2:ℕ)^n ∣ shortcutStep^[144] (upper g) := by
  obtain ⟨t,ht,hp⟩ := exactProgression (144+n)
  refine ⟨t,ht,fun v => pairedHalving n _ ?_⟩
  have div : (2:ℕ)^(144+n+3)∣2^(144+n+4) := ⟨2,by rw [pow_succ]⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [←Nat.mod_mod_of_dvd _ div, hp v, Nat.mod_self]

private theorem choosePhase (Q D a t : ℕ) (pos : 0<Q) (small : t<Q)
    (cop : Nat.Coprime Q D) : ∃ i < Q, Nat.ModEq Q (a+D*i) t := by
  let f : Fin Q → Fin Q := fun i => ⟨(a+D*i.val)%Q, Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro i j he
    have u : Nat.ModEq Q (a+D*i.val) (a+D*j.val) := congrArg Fin.val he
    have compl : Nat.ModEq Q (D*i.val+a) (D*j.val+a) := by
      simpa only [add_comm] using u
    have v := cancels cop (Nat.ModEq.add_right_cancel' a compl)
    apply Fin.ext
    change i.val%Q=j.val%Q at v
    simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using v
  have onto : Function.Surjective f := Finite.surjective_of_injective inj
  obtain ⟨i,hi⟩ := onto ⟨t,small⟩
  refine ⟨i.val,i.isLt,?_⟩
  change (a+D*i.val)%Q=t%Q
  rw [Nat.mod_eq_of_lt small]
  exact congrArg Fin.val hi

/-- Any property uniform on a ternary progression survives an infinite halving subprogression. -/
theorem alongTernaryProgression (n p a : ℕ) {Good : ℕ → Prop}
    (paid : ∀ u : ℕ, Good (a+3^p*u)) :
    ∃ first, ∀ v : ℕ,
      let g := first+2^(144+n+1)*3^p*v
      Good g ∧ (2:ℕ)^n ∣ shortcutStep^[144] (lower g) ∧
        (2:ℕ)^n ∣ shortcutStep^[144] (upper g) := by
  let Q : ℕ := 2^(144+n+1)
  let D : ℕ := 3^p
  obtain ⟨t,ht,halves⟩ := existsHalvingProgression n
  change t<Q at ht
  have posQ : 0<Q := by unfold Q; positivity
  have posD : 0<D := by unfold D; positivity
  have cop : Nat.Coprime Q D :=
    ((by decide : Nat.Coprime 2 3).pow_left (144+n+1)).pow_right p
  obtain ⟨i,_,hi⟩ := choosePhase Q D a t posQ ht cop
  let first := a+D*(i+Q)
  refine ⟨first,fun v => ?_⟩
  let g := first+Q*D*v
  change Good g ∧ (2:ℕ)^n ∣ shortcutStep^[144] (lower g) ∧
    (2:ℕ)^n ∣ shortcutStep^[144] (upper g)
  have good : g=a+D*(i+Q*(1+v)) := by unfold g first; ring
  refine ⟨good.symm ▸ paid (i+Q*(1+v)),?_⟩
  have form : g=a+D*i+Q*(D+D*v) := by unfold g first; ring
  have hle : t≤g := by
    have h₁ : Q≤Q*(D+D*v) := by
      simpa using Nat.mul_le_mul_left Q (show 1≤D+D*v by omega)
    rw [form]
    exact ht.le.trans (h₁.trans (Nat.le_add_left _ _))
  have same : Nat.ModEq Q t g := by
    change t%Q=g%Q
    rw [form, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right Q _), Nat.add_zero, Nat.mod_mod]
    exact hi.symm
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' hle).1 same
  have eq : g=t+Q*w := by omega
  rw [eq]
  exact halves w

#print axioms pairedHalving
#print axioms existsHalvingProgression
#print axioms alongTernaryProgression
end CollatzConjecture.PureJointZeroAffine
