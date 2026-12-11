import Collatz.Community.Ledger.SignedOrbitRatio
import Collatz.Community.Ledger.MixedSecondTrajectory

namespace CollatzConjecture.MixedPhysicalOuterFloors
open Function SignedOrbitRatio
open MixedNamedEvenHelper (a B c)
open MixedSecondTrajectory (m d)
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option exponentiation.threshold 2000
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

private theorem shadow_floor {n z C p h : ℕ} (pos : 0<z)
    (lift : n+z=2^p*C) (good : ∀ j, h≤neg^[j] z) (j : ℕ) (lim : j≤p) :
    h*n≤z*shortcutStep^[j] n := by
  apply (Nat.mul_le_mul_left n (good j) |> fun eq => (Nat.mul_comm h n).le.trans eq).trans
  apply ratio pos
  refine ⟨2^(p-j)*C,?_⟩
  rw [lift,←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le lim]

private theorem at_precision {n p A s : ℕ} (lim : 723≤p) (positive : s≤A) (ps : 0<s)
    (at723 : shortcutStep^[723] n=A*2^(p-723)-s) (safe : ∀ j, s≤neg^[j] s) :
    shortcutStep^[723] n≤ shortcutStep^[p] n := by
  let x:=shortcutStep^[723] n
  have mult : s≤A*2^(p-723) := positive.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have eq : x+s=2^(p-723)*A := by change shortcutStep^[723] n+s=_;rw [at723,Nat.sub_add_cancel mult,Nat.mul_comm]
  have keep:=shadow_floor ps eq safe (p-723) le_rfl
  have same : shortcutStep^[p-723] x=shortcutStep^[p] n := by
    change shortcutStep^[p-723] (shortcutStep^[723] n)=_
    rw [←iterate_add_apply,Nat.sub_add_cancel lim]
  rw [same] at keep
  exact Nat.le_of_mul_le_mul_left keep ps

private theorem through {n p b : ℕ} (early : ∀ j≤p, b<196609*shortcutStep^[j] n)
    (later : 128*b<196609*shortcutStep^[p] n) (j : ℕ) (lim : j≤p+7) :
    b<196609*shortcutStep^[j] n := by
  by_cases e : j≤p
  · exact early j e
  let r:=j-p
  have short : r≤7 := by dsimp [r];omega
  have f:=minimum (shortcutStep^[p] n) r
  have eq : r+p=j := by dsimp [r];omega
  rw [←iterate_add_apply,eq] at f
  have cap:=Nat.mul_le_mul_right (shortcutStep^[j] n) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) short)
  omega

private theorem parent (t : ℕ) : B t=2*2^(m t)-12 := by
  unfold B;rw [show a t=m t+1 by unfold a m;omega,pow_succ];omega

private theorem first_form (t : ℕ) : c t=144*2^(m t)-854 := by
  unfold c;rw [show a t=m t+1 by unfold a m;omega,pow_succ];omega

private theorem first_anchor (t : ℕ) :
    shortcutStep^[723] (c t)=55616159172050759429615817846747818453026108626709434894168608822767454601536778312855229139787032536680480122842221171223838922628414907672776687086116972725356675507810985644210611210759229212956571897263729638484572897632989872*2^(m t-723)-5 := by
  let u:=(2:ℕ)^(m t-723)
  have pu : 0<u := Nat.two_pow_pos _
  have split : (2:ℕ)^(m t)=2^723*u := by change 2^(m t)=2^723*2^(m t-723);rw [←pow_add];congr 1;unfold m;omega
  let k:ℕ:=2^723-854
  have form : c t=k+2^723*(144*u-1) := by rw [first_form,split];dsimp [k];omega
  rw [form,shortcutIterate_add_pow,show shortcutStep^[723] k=3^477-5 by decide +kernel,
    show shortcutSlope 723 k=3^477 by decide +kernel]
  change 3^477-5+3^477*(144*u-1)=55616159172050759429615817846747818453026108626709434894168608822767454601536778312855229139787032536680480122842221171223838922628414907672776687086116972725356675507810985644210611210759229212956571897263729638484572897632989872*u-5;omega

theorem first (t j : ℕ) (lim : j≤ m t+7) :
    81000*B t<196609*shortcutStep^[j] (c t) := by
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤ m t by unfold m;omega)
  have form:=first_form t
  have original:=parent t
  have lift : (c t)+854=2^(m t)*144 := by omega
  apply through (p:=m t) _ _ j lim
  · intro k hk
    have f:=shadow_floor (by decide : 0<854) lift (SignedOrbitRatio.five (by exact Or.inl rfl)) k hk
    omega
  have h:=at_precision (p:=m t) (by unfold m;omega) (by decide) (by decide)
    (first_anchor t) (SignedOrbitRatio.five (by exact Or.inr (Or.inr rfl)))
  rw [first_anchor] at h
  have scale : (2:ℕ)^(m t)=2^723*2^(m t-723) := by rw [←pow_add];congr 1;unfold m;omega
  have p:=Nat.two_pow_pos (m t-723)
  omega

private theorem second_form (t : ℕ) : d t=243*2^(m t)-1430 := by
  rfl

private theorem second_anchor (t : ℕ) :
    shortcutStep^[723] (d t)=8972189254175383750421595837234459361064230625059532359646415219467047631019970770191898191622719090477762542077734105594735162972436214465540419424957957748421488929663156258013920375472067058925698025173322989650363603*2^(m t-723)-17 := by
  let u:=(2:ℕ)^(m t-723)
  have pu : 0<u := Nat.two_pow_pos _
  have split : (2:ℕ)^(m t)=2^723*u := by change 2^(m t)=2^723*2^(m t-723);rw [←pow_add];congr 1;unfold m;omega
  let k:ℕ:=2^723-1430
  have form : d t=k+2^723*(243*u-1) := by rw [second_form,split];dsimp [k];omega
  rw [form,shortcutIterate_add_pow,show shortcutStep^[723] k=3^456-17 by decide +kernel,
    show shortcutSlope 723 k=3^456 by decide +kernel]
  change 3^456-17+3^456*(243*u-1)=8972189254175383750421595837234459361064230625059532359646415219467047631019970770191898191622719090477762542077734105594735162972436214465540419424957957748421488929663156258013920375472067058925698025173322989650363603*u-17;omega

theorem second (t j : ℕ) (lim : j≤ m t+7) :
    81000*B t<196609*shortcutStep^[j] (d t) := by
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤ m t by unfold m;omega)
  have form:=second_form t
  have original:=parent t
  have lift : (d t)+1430=2^(m t)*243 := by omega
  apply through (p:=m t) _ _ j lim
  · intro k hk
    have f:=shadow_floor (by decide : 0<1430) lift (SignedOrbitRatio.seventeen (by exact Or.inl rfl)) k hk
    omega
  have h:=at_precision (p:=m t) (by unfold m;omega) (by decide) (by decide)
    (second_anchor t) (SignedOrbitRatio.seventeen (by exact Or.inr rfl))
  rw [second_anchor] at h
  have scale : (2:ℕ)^(m t)=2^723*2^(m t-723) := by rw [←pow_add];congr 1;unfold m;omega
  have p:=Nat.two_pow_pos (m t-723)
  omega

private theorem upper_form (t : ℕ) : 9*d t-1=2187*2^(m t)-12871 := by
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤ m t by unfold m;omega)
  unfold d;omega

private theorem upper_anchor (t : ℕ) :
    shortcutStep^[723] (9*d t-1)=31284089534278552179158897538795647879827186102524057127969842462806693213364437800981066391130205801882770069098749408813409393978483385565936886485940797158013129973143679424868468806052066432288071692210847921647572254918556803*2^(m t-723)-5 := by
  let u:=(2:ℕ)^(m t-723)
  have pu : 0<u := Nat.two_pow_pos _
  have split : (2:ℕ)^(m t)=2^723*u := by change 2^(m t)=2^723*2^(m t-723);rw [←pow_add];congr 1;unfold m;omega
  let k:ℕ:=2^723-12871
  have form : 9*d t-1=k+2^723*(2187*u-1) := by rw [upper_form,split];dsimp [k];omega
  rw [form,shortcutIterate_add_pow,show shortcutStep^[723] k=3^474-5 by decide +kernel,
    show shortcutSlope 723 k=3^474 by decide +kernel]
  change 3^474-5+3^474*(2187*u-1)=31284089534278552179158897538795647879827186102524057127969842462806693213364437800981066391130205801882770069098749408813409393978483385565936886485940797158013129973143679424868468806052066432288071692210847921647572254918556803*u-5;omega

theorem upper (t j : ℕ) (lim : j≤ m t+7) :
    81000*B t<196609*shortcutStep^[j] (9*d t-1) := by
  have pp:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤ m t by unfold m;omega)
  have form:=upper_form t
  have original:=parent t
  have lift : (9*d t-1)+12871=2^(m t)*2187 := by omega
  apply through (p:=m t) _ _ j lim
  · intro k hk
    have f:=shadow_floor (by decide : 0<12871) lift (SignedOrbitRatio.five (by exact Or.inr (Or.inl rfl))) k hk
    omega
  have h:=at_precision (p:=m t) (by unfold m;omega) (by decide) (by decide)
    (upper_anchor t) (SignedOrbitRatio.five (by exact Or.inr (Or.inr rfl)))
  rw [upper_anchor] at h
  have scale : (2:ℕ)^(m t)=2^723*2^(m t-723) := by rw [←pow_add];congr 1;unfold m;omega
  have p:=Nat.two_pow_pos (m t-723)
  omega

#print axioms first
#print axioms second
#print axioms upper
end CollatzConjecture.MixedPhysicalOuterFloors
