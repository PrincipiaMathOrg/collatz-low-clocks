import Collatz.Ledger.MixedResiduesMore
import Mathlib

/-! Pointwise odd-departure floors for affordable visits to the two low-4510
sites. A bounded inverse prefix reaches a positive integer center. The
remaining incoming clock is handled by transport of the actual trajectory
and the complete forward orbits of the possible affordable gate centers. -/


/- The signed word count and dyadic lifting identities are adapted from the
project's earlier TriplingSignedShadow source. Only denominator one is
needed for the physical origin transport below. -/
namespace CollatzConjecture.TwoSiteSignedTransport
open Function

/-- Numerator shortcut at the fixed odd denominator D. -/
private def scaledStep (D x : ℤ) := if x % 2 = 0 then x/2 else (3*x+D)/2

private def ones (D : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, x => (if x%2=0 then 0 else 1)+ones D n (scaledStep D x)

private theorem ones_le (D x : ℤ) (n : ℕ) : ones D n x ≤ n := by
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih =>
    have := ih (scaledStep D x)
    rw [ones]
    split <;> omega

private theorem ones_append (D x : ℤ) (m r : ℕ) :
    ones D (m+r) x=ones D m x+ones D r ((scaledStep D)^[m] x) := by
  induction m generalizing x with
  | zero => simp [ones]
  | succ m ih =>
    rw [Nat.succ_add,ones,ones,iterate_succ_apply,ih]
    omega

/-- The numerator lift follows exactly the initial word at the signed center. -/
private theorem scaled_affine_lift (D x t : ℤ) (m : ℕ) :
    (scaledStep D)^[m] (x+2^m*t) =
      (scaledStep D)^[m] x + 3^(ones D m x)*t := by
  induction m generalizing x t with
  | zero => simp [ones]
  | succ m ih =>
    rw [iterate_succ_apply,iterate_succ_apply,ones]
    have H : (x+2^(m+1)*t)%2=x%2 := by
      rw [show x+2^(m+1)*t=x+(2^m*t)*2 by ring]
      omega
    by_cases he : x%2=0
    · have Hs : scaledStep D (x+2^(m+1)*t)=scaledStep D x+2^m*t := by
        simp only [scaledStep,H,he,ite_true]
        rw [show x+2^(m+1)*t=x+2*(2^m*t) by ring]
        omega
      rw [Hs,ih]
      simp [he]
    · have Hs : scaledStep D (x+2^(m+1)*t)=scaledStep D x+2^m*(3*t) := by
        simp only [scaledStep,H,ite_eq_right he]
        rw [show 3*(x+2^(m+1)*t)+D=(3*x+D)+2*(2^m*(3*t)) by ring]
        omega
      rw [Hs,ih]
      simp [he,pow_add]
      ring

private theorem physical_iterate (a m : ℕ) : (scaledStep 1)^[m] (a:ℤ) = (shortcutStep^[m] a : ℕ) := by
  have step (b : ℕ) : scaledStep 1 (b:ℤ) = (shortcutStep b:ℕ) := by
    unfold scaledStep shortcutStep
    simp only [Nat.even_iff]
    by_cases hh : b%2=0
    · rw [ite_eq_left hh,ite_eq_left (by exact_mod_cast hh)]; omega
    · rw [ite_eq_right hh,ite_eq_right (by exact_mod_cast hh)]; omega
  induction m with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply',iterate_succ_apply',ih,step]

/-- A dyadic translation through the full clock leaves the odd count unchanged. -/
private theorem scaled_ones_lift (D x t : ℤ) (h : ℕ) :
    ones D h (x+2^h*t) = ones D h x := by
  induction h generalizing x t with
  | zero => simp [ones]
  | succ h ih =>
    have H : (x+2^(h+1)*t)%2=x%2 := by
      rw [show x+2^(h+1)*t=x+(2^h*t)*2 by ring]
      omega
    have Hs : scaledStep D (x+2^(h+1)*t) =
        scaledStep D x + 2^h*(3^(ones D 1 x)*t) := by
      have F := scaled_affine_lift D x (2^h*t) 1
      simp only [Function.iterate_one,pow_one] at F
      rw [show x+2^(h+1)*t=x+2*(2^h*t) by ring,F]; ring
    rw [ones,ones,H,Hs,ih]

private theorem origin_transport (z a M : ℤ) (h : ℕ) (ha : a=z-2^h*M) :
    ones 1 h a=ones 1 h z ∧
    (scaledStep 1)^[h] a=(scaledStep 1)^[h] z-3^(ones 1 h z)*M := by
  have lift : a=z+2^h*(-M) := by rw [ha]; ring
  rw [lift, scaled_ones_lift, scaled_affine_lift]
  exact ⟨rfl, by ring⟩

end CollatzConjecture.TwoSiteSignedTransport

namespace CollatzConjecture.TwoSiteCutCertificate
open Function TwoSiteSignedTransport

/-- At depth d the first coordinate has denominator 2^(q−d). -/
private def nodes (q : ℕ) (R : ℤ) : ℕ → List (ℤ × ℕ)
  | 0 => [(R, 0)]
  | d+1 => (nodes q R d).flatMap fun (x, p) =>
      let y := x - (2:ℤ)^(q-(d+1))
      (x,p) :: (if 3 ∣ y then [(y/3, p+1)] else [])

private theorem even_mem {q d p : ℕ} {R x : ℤ} (h : (x,p) ∈ nodes q R d) :
    (x,p) ∈ nodes q R (d+1) :=
  List.mem_flatMap.mpr ⟨(x,p),h,by simp⟩

private theorem odd_mem {q d p : ℕ} {R x y : ℤ} (h : (x,p) ∈ nodes q R d)
    (hy : 3*y=x-2^(q-(d+1))) : (y,p+1) ∈ nodes q R (d+1) := by
  apply List.mem_flatMap.mpr
  refine ⟨(x,p),h,?_⟩
  simp [←hy]

private def Site (q : ℕ) (R : ℤ) : Prop :=
  (q=7 ∧ R=2275) ∨ (q=8 ∧ R=7465)

private def GateResidue (q d : ℕ) (x : ℤ) (j : ℕ) : Prop :=
  (9*9^j : ℤ) ∣ x+(j:ℤ)*2^(q-d)-9^j*2^(q-d)

private def seed (j : ℕ) : ℕ := 10*9^j-j

private def NodeOK (q : ℕ) (R : ℤ) (d : ℕ) (v : ℤ × ℕ) : Prop :=
  0<v.1 ∧ v.1*3^v.2≤R ∧
  (d<q → ∀ j : Fin 2, GateResidue q d v.1 j →
     4*2^q*3^v.2*9^(j:ℕ) < 3^(q-1)*2^d) ∧
  (d=q → ∀ j : Fin 2, ∀ h : Fin 24, ((shortcutStep^[(h:ℕ)] (seed j) : ℕ) : ℤ)=v.1 →
     4*3^(v.2+ones 1 h (seed j))*9^(j:ℕ) ≤ 3^(q-1)*2^(h:ℕ))

private instance (q : ℕ) (R : ℤ) (d : ℕ) (v : ℤ × ℕ) : Decidable (NodeOK q R d v) := by
  unfold NodeOK GateResidue
  infer_instance

private def check (q : ℕ) (R : ℤ) : Bool :=
  (List.range (q+1)).all fun d => (nodes q R d).all fun v => decide (NodeOK q R d v)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem checked : check 7 2275 = true ∧ check 8 7465 = true := by
  decide +kernel

private theorem nodeOK_of_mem {q d : ℕ} {R : ℤ} {v : ℤ × ℕ}
    (hs : Site q R) (hd : d≤q) (hv : v ∈ nodes q R d) : NodeOK q R d v := by
  have h : check q R = true := by
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact checked.1
    · exact checked.2
  have H := List.all_eq_true.mp h d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp H v hv)

private theorem positive {q d p : ℕ} {R x : ℤ}
    (hs : Site q R) (hd : d≤q) (hv : (x,p) ∈ nodes q R d) :
    0<x ∧ x*3^p≤R := by
  have H := nodeOK_of_mem hs hd hv
  exact ⟨H.1,H.2.1⟩

private theorem shortGate {q d p j : ℕ} {R x : ℤ}
    (hs : Site q R) (hd : d<q) (hv : (x,p) ∈ nodes q R d) (hj : j≤1)
    (hr : GateResidue q d x j) :
    4*2^q*3^p*9^j < 3^(q-1)*2^d := by
  exact (nodeOK_of_mem hs hd.le hv).2.2.1 hd ⟨j,by omega⟩ hr

private theorem cycleAt (j : ℕ) (hj : j≤1) :
    shortcutStep^[24] (seed j)=shortcutStep^[22] (seed j) ∧
    ones 1 24 (seed j)=ones 1 22 (seed j)+1 := by
  interval_cases j <;> decide +kernel

private theorem longGate {q p j h : ℕ} {R x : ℤ}
    (hs : Site q R) (hv : (x,p) ∈ nodes q R q) (hj : j≤1)
    (hx : ((shortcutStep^[h] (seed j) : ℕ) : ℤ)=x) :
    4*3^(p+ones 1 h (seed j))*9^j ≤ 3^(q-1)*2^h := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases hh : h<24
    · exact (nodeOK_of_mem hs (by rfl) hv).2.2.2 rfl ⟨j,by omega⟩ ⟨h,hh⟩ hx
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : 24≤h)
    subst h
    have HC := cycleAt j hj
    have iter : shortcutStep^[24+a] (seed j) = shortcutStep^[22+a] (seed j) := by
      rw [Nat.add_comm 24 a,Nat.add_comm 22 a,iterate_add_apply,iterate_add_apply,HC.1]
    have IC : (scaledStep 1)^[24] (seed j) = (scaledStep 1)^[22] (seed j) := by
      rw [physical_iterate,physical_iterate,HC.1]
    have cnt : ones 1 (24+a) (seed j) = ones 1 (22+a) (seed j)+1 := by
      rw [ones_append,ones_append,IC,HC.2]
      omega
    have base := ih (22+a) (by omega) (by simpa only [←iter] using hx)
    rw [cnt,←Nat.add_assoc p (ones 1 (22+a) (seed j)) 1,pow_succ,
      show 24+a=(22+a)+2 by omega,pow_add (2:ℕ) (22+a) 2]
    nlinarith only [base,Nat.zero_le (4*3^(p+ones 1 (22+a) (seed j))*9^j)]


end CollatzConjecture.TwoSiteCutCertificate

namespace CollatzConjecture.TwoSiteOrigin
open Function TwoSiteSignedTransport

private theorem nonpositive_iterate {a : ℤ} (ha : a ≤ 0) (h : ℕ) :
    (scaledStep 1)^[h] a ≤ 0 := by
  induction h generalizing a with
  | zero => simpa using ha
  | succ h ih =>
    rw [iterate_succ_apply]
    apply ih
    unfold scaledStep
    split <;> omega

private theorem affine_lower (h : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    (3:ℤ)^(ones 1 h a) * a ≤ 2^h * (scaledStep 1)^[h] a := by
  induction h generalizing a with
  | zero => simp [ones]
  | succ h ih =>
    let b := scaledStep 1 a
    have hb : 0 ≤ b := by dsimp [b, scaledStep]; split <;> omega
    have hi := ih b hb
    have pp : 0 ≤ (3:ℤ)^(ones 1 h b) := by positivity
    rw [iterate_succ_apply, ones, pow_succ]
    change (3:ℤ)^((if a%2=0 then 0 else 1)+ones 1 h b)*a ≤
      2^h*2*(scaledStep 1)^[h] b
    by_cases he : a%2=0
    · have ab : a=2*b := by dsimp [b, scaledStep]; rw [ite_eq_left he]; omega
      simp only [he, ite_true, zero_add]
      nlinarith
    · have ab : 3*a+1=2*b := by dsimp [b, scaledStep]; rw [ite_eq_right he]; omega
      simp only [he, ite_false, pow_add, pow_one]
      nlinarith

/-- Remove a full dyadic lift from an actual trajectory. A positive terminal
center forces the transported integer origin to remain positive. -/
private theorem pullback (h z x M : ℕ) (hx : 0 < x) (_hM : 1 ≤ M)
    (hit : shortcutStep^[h] z = x + 3^(ones 1 h (z:ℤ))*M) :
    ∃ z0 : ℕ, 0 < z0 ∧ z=z0+2^h*M ∧ shortcutStep^[h] z0=x ∧
      ones 1 h (z0:ℤ)=ones 1 h (z:ℤ) ∧
      3^(ones 1 h (z:ℤ))*z0 ≤ 2^h*x := by
  let a : ℤ := (z:ℤ) - 2^h*(M:ℤ)
  obtain ⟨count, trans⟩ := origin_transport (z:ℤ) a (M:ℤ) h rfl
  have terminal : (scaledStep 1)^[h] a = (x:ℤ) := by
    rw [trans, physical_iterate, hit]
    push_cast
    ring
  have apos : 0 < a := by
    by_contra no
    have nonpos := nonpositive_iterate (show a≤0 by omega) h
    rw [terminal] at nonpos
    omega
  let z0 := a.toNat
  have za : (z0:ℤ)=a := Int.toNat_of_nonneg (le_of_lt apos)
  have pos : 0<z0 := by exact_mod_cast (show (0:ℤ)<(z0:ℤ) by rw [za]; exact apos)
  have shape : z=z0+2^h*M := by
    have hh : (z:ℤ)=(z0:ℤ)+2^h*(M:ℤ) := by rw [za]; dsimp [a]; ring
    exact_mod_cast hh
  have meet : shortcutStep^[h] z0=x := by
    have hh := terminal
    rw [←za, physical_iterate] at hh
    exact_mod_cast hh
  have same : ones 1 h (z0:ℤ)=ones 1 h (z:ℤ) := by simpa [za] using count
  have lower := affine_lower h (z0:ℤ) (by positivity)
  rw [same, physical_iterate, meet] at lower
  exact ⟨z0,pos,shape,meet,same,by exact_mod_cast lower⟩

end CollatzConjecture.TwoSiteOrigin

namespace CollatzConjecture.TwoSiteShell

private theorem dvd_of_valuation {B D : ℕ} (h : padicValNat 3 (B-10)=D) : 3^D ∣ B-10 := by
  rw [←h,Nat.padicValNat_def]
  exact pow_multiplicity_dvd 3 (B-10)

/-- Factor the physical parent using its two congruences. -/
private theorem shell (B D : ℕ) (hB : 10<B) (hD : 3^D ∣ B-10)
    (hA : 16384 ∣ 729*B+4370) :
    let A := (729*B+4370)/16384
    ∃ n : ℕ, 0<n ∧ B=10+4*3^D*n ∧
      2^7*(32*A-5)=2275+3^(D+6)*n ∧
      2^8*(48*A-5)=7465+3^(D+7)*n := by
  let A := (729*B+4370)/16384
  have ha : 16384*A=729*B+4370 := Nat.mul_div_cancel' hA
  have hfour : 4 ∣ B-10 := by omega
  have hcop : Nat.Coprime 4 (3^D) := (by decide : Nat.Coprime 4 3).pow_right D
  obtain ⟨n,hn⟩ := hcop.mul_dvd_of_dvd_of_dvd hfour hD
  rw [Nat.mul_assoc] at hn
  have hshape : B=10+4*(3^D*n) := by omega
  have pos : 0<n := by
    by_contra! hn0
    have := Nat.eq_zero_of_le_zero hn0
    simp_all
  have c6 : 3^(D+6)*n=729*(3^D*n) := by rw [pow_add]; ring
  have c7 : 3^(D+7)*n=2187*(3^D*n) := by rw [pow_add]; ring
  refine ⟨n,pos,by simpa only [Nat.mul_assoc] using hshape,?_,?_⟩
  · change 2^7*(32*A-5)=2275+3^(D+6)*n
    rw [c6]
    norm_num1
    omega
  · change 2^8*(48*A-5)=7465+3^(D+7)*n
    rw [c7]
    norm_num1
    omega


end CollatzConjecture.TwoSiteShell

namespace CollatzConjecture.TwoSiteCenter

/-- The two finite centers leave only the uncharged gate centered at ten. -/
private theorem classify {q R Z c j f : ℕ}
    (site : (q=7 ∧ R=2275) ∨ (q=8 ∧ R=7465)) (hj : j≤1)
    (hz : 0<Z) (size : f*3^(q-1)*Z ≤4*9^j*R)
    (cong : ∃ k : ℕ, 9^j*c = Z+j+3^16*k)
    (kind : (j=0 ∧ f=38) ∨
      (c%9=1 ∧ 0<f ∧ (c%4782969=1 → f=1048576))) :
    Z=10*9^j-j := by
  rcases kind with ⟨rfl,rfl⟩ | ⟨hadm,hf,hcharge⟩
  · rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num at size ⊢ <;> omega
  · obtain ⟨k,hk⟩ := cong
    have lower : 3^(q-1)*Z ≤ f*3^(q-1)*Z := by
      have h := Nat.mul_le_mul_right (3^(q-1)*Z) (show 1≤f by omega)
      simpa only [one_mul, Nat.mul_assoc] using h
    have bound := lower.trans size
    rcases site with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> interval_cases j <;>
      norm_num at size bound hk ⊢
    all_goals
      by_cases hc : c%4782969=1
      · have ff := hcharge hc
        rw [ff] at size
        omega
      · omega

end CollatzConjecture.TwoSiteCenter

namespace CollatzConjecture.TwoSiteVisitors
open Function TwoSiteSignedTransport TwoSiteCutCertificate

/-- Strip up to q actual steps from the target. Clearing the remaining dyadic denominator gives an integer center at every reverse step. -/
private theorem tailRep {q S : ℕ} {R : ℤ} {X n : ℕ}
    (H : (2:ℤ)^q * X = R+3^S*(n:ℤ)) (d z : ℕ)
    (hd : d≤q) (hp : ones 1 d (z:ℤ)≤S) (hit : shortcutStep^[d] z=X) :
    ∃ x : ℤ, (x,ones 1 d (z:ℤ))∈nodes q R d ∧
      (2:ℤ)^(q-d)*z=x+3^(S-ones 1 d (z:ℤ))*(n:ℤ) := by
  induction d generalizing z with
  | zero =>
    change z=X at hit
    subst z
    exact ⟨R, by simp [nodes,ones], by simpa [ones] using H⟩
  | succ d ih =>
    let y := shortcutStep z
    let p := ones 1 d (y:ℤ)
    have hy : scaledStep 1 (z:ℤ)=(y:ℤ) := by
      simpa [y] using (physical_iterate z 1)
    have hit' : shortcutStep^[d] y=X := by simpa [y, iterate_succ_apply] using hit
    have scale : (2:ℤ)^(q-d) = 2*(2:ℤ)^(q-(d+1)) := by
      rw [show q-d=q-(d+1)+1 by omega,pow_succ]; ring
    by_cases even : z%2=0
    · have oddEq : ones 1 (d+1) (z:ℤ)=p := by
        have he : (z:ℤ)%2=0 := by exact_mod_cast even
        simp [ones,he,hy,p]
      rw [oddEq] at hp ⊢
      obtain ⟨x,hx,eqn⟩ := ih y (by omega) hp hit'
      have zy : 2*(y:ℤ)=z := by
        have h : Even z := Nat.even_iff.mpr even
        dsimp [y]; rw [shortcutStep,ite_eq_left h]; omega
      refine ⟨x, List.mem_flatMap.mpr ⟨(x,p),hx,by simp⟩,?_⟩
      rw [scale] at eqn
      linear_combination eqn - (2:ℤ)^(q-(d+1))*zy
    · have oddEq : ones 1 (d+1) (z:ℤ)=p+1 := by
        have he : (z:ℤ)%2=1 := by omega
        simp [ones,he,hy,p,Nat.add_comm]
      rw [oddEq] at hp ⊢
      obtain ⟨x,hx,eqn⟩ := ih y (by omega) (by omega : p≤S) hit'
      have zy : 2*(y:ℤ)=3*z+1 := by
        dsimp [y]; rw [shortcutStep,ite_eq_right (fun h => even (Nat.even_iff.mp h))]; omega
      let b := (2:ℤ)^(q-(d+1))
      let x' := b*z-3^(S-(p+1))*(n:ℤ)
      have ep : (3:ℤ)^(S-p) = 3*3^(S-(p+1)) := by
        rw [show S-p=S-(p+1)+1 by omega,pow_succ]; ring
      change (2:ℤ)^(q-d)*y=x+3^(S-p)*(n:ℤ) at eqn
      rw [scale,ep] at eqn
      have back : x-b=3*x' := by
        dsimp [x',b]; linear_combination -eqn + (2:ℤ)^(q-(d+1))*zy
      refine ⟨x',List.mem_flatMap.mpr ⟨(x,p),hx,?_⟩,by dsimp [x',b];ring⟩
      dsimp only
      change (x',p+1) ∈ (x,p)::(if (3:ℤ) ∣ x-b then [((x-b)/3,p+1)] else [])
      simp [back]

/-- A unit gap between the two integral slope numerators, multiplied by J, already exceeds the constant available in the original budget. -/
private theorem price {c den e f base coeff K J : ℕ}
    (eqn : den*e*c=base+coeff*J) (budget : f*c<10+4*K*J)
    (margin : 10*(den*e)≤J) (positive : 0<den*e) :
    f*coeff≤4*K*(den*e) := by
  by_contra! ht
  have lo := Nat.mul_le_mul_right J (show 4*K*(den*e)+1≤f*coeff by omega)
  have hi := Nat.mul_lt_mul_of_pos_left budget positive
  have paid : f*coeff*J≤den*e*(f*c) := by nlinarith only [Nat.zero_le (f*base),congrArg (f*·) eqn]
  nlinarith only [lo,hi,paid,margin]

private theorem cancelPrice {f mult M R den e K p : ℕ}
    (h : f*(mult*M)≤4*K*(den*e)) (scale : M*3^p=K*R) (hK : 0<K) :
    f*mult*R ≤ 4*den*e*3^p := by
  apply Nat.le_of_mul_le_mul_right (c:=K) _ hK
  calc
    f*mult*R*K = f*mult*(M*3^p) := by rw [scale];ring
    _ ≤ 4*K*(den*e)*3^p := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (3^p) h
    _ = _ := by ring

private theorem shortOrdinary {q d p : ℕ} (hs : q=7 ∨ q=8)
    (hd : d<q) (hp : p≤d) : 4*2^(q-d)*3^p < 38*3^(q-1) := by
  have table : ∀ q d p : Fin 9, (q.val=7 ∨ q.val=8) → d.val<q.val → p.val≤d.val →
    4*2^(q.val-d.val)*3^p.val < 38*3^(q.val-1) := by decide +kernel
  exact table ⟨q,by omega⟩ ⟨d,by omega⟩ ⟨p,by omega⟩ hs hd hp

private theorem scale_eq {D a p : ℕ} (hD : 14≤D) (hp : p+14≤D+a) :
    3^(D+a-p-14)*3^p=(3:ℕ)^(D-14)*3^a := by
  rw [←pow_add,←pow_add]
  congr 1;omega

private theorem split_eq {D a p n : ℕ} (hp : p+14≤D+a) :
    (3:ℕ)^(D+a-p)*n=3^(D+a-p-14)*(3^14*n) := by
  rw [←Nat.mul_assoc,←pow_add]
  congr 2;omega

private theorem budget_eq {D n : ℕ} (hD : 14≤D) :
    10+4*3^D*n=10+4*3^(D-14)*(3^14*n) := by
  rw [show D=(D-14)+14 from by omega] at ⊢
  simp only [Nat.add_sub_cancel,pow_add]
  ring
end CollatzConjecture.TwoSiteVisitors

namespace CollatzConjecture.TwoSiteVisitors
open Function TwoSiteSignedTransport TwoSiteCutCertificate

/-- Eligible visitors are paid ordinary starts and the two arms of admitted gates below the specified price. -/
def Eligible (B z : ℕ) : Prop :=
  (0<z ∧ 38*z<B) ∨ ∃ c : ℕ, 0<c ∧ c%9=1 ∧ c<B ∧
     (c%3^14≠1 ∨ 2^20*c<B) ∧ (z=c ∨ z=9*c-1)

private theorem source {B z : ℕ} (el : Eligible B z) :
    ∃ c j f : ℕ, j≤1 ∧ 9^j*c=z+j ∧ f*c<B ∧
      ((j=0 ∧ f=38) ∨ (c%9=1 ∧ 0<f ∧ (c%4782969=1 → f=1048576))) := by
  rcases el with ⟨_,price⟩ | ⟨c,hc,adm,cap,charge,zform⟩
  · exact ⟨z,0,38,by decide,by simp,price,Or.inl ⟨rfl,rfl⟩⟩
  · have pick : ∃ f : ℕ, f*c<B ∧ 0<f ∧ (c%4782969=1 → f=1048576) := by
      by_cases ch : c%4782969=1
      · exact ⟨1048576,charge.resolve_left (by simpa using not_not_intro ch),by decide,fun _ =>rfl⟩
      · exact ⟨1,by simpa using cap,by decide,fun h => (ch h).elim⟩
    obtain ⟨f,pay,hf,fc⟩ := pick
    rcases zform with h|h <;> subst z
    · exact ⟨c,0,f,by decide,by simp,pay,Or.inr ⟨adm,hf,fc⟩⟩
    · exact ⟨c,1,f,by decide,by simp;omega,pay,Or.inr ⟨adm,hf,fc⟩⟩

private theorem gateResidue {q d j c M n : ℕ} {x : ℤ}
    (hj : j≤1) (hc : c%9=1)
    (eqn : (2:ℤ)^(q-d)*9^j*c=x+j*2^(q-d)+M*(3^14*(n:ℤ))) :
    GateResidue q d x j := by
  obtain ⟨b,hb⟩ : ∃ b : ℕ, c=1+9*b := ⟨c/9,by omega⟩
  rw [hb] at eqn
  push_cast at eqn
  unfold GateResidue
  interval_cases j
  · use (2:ℤ)^(q-d)*b-531441*M*n
    norm_num at eqn ⊢
    linear_combination -eqn
  · use (2:ℤ)^(q-d)*b-59049*M*n
    norm_num at eqn ⊢
    linear_combination -eqn

/-- Before the dyadic denominator clears, membership in the exact reverse layer and the physical budget give incompatible slope bounds. -/
private theorem shortImpossible {B D n q R t z X c j f : ℕ}
    (hs : Site q (R:ℤ)) (hD : 62≤D) (hn : 0<n)
    (sh : B=10+4*3^D*n) (root : 2^q*X=R+3^(D+(q-1))*n)
    (hj : j≤1) (arm : 9^j*c=z+j) (cap : f*c<B)
    (kind : (j=0 ∧ f=38) ∨ (c%9=1 ∧ 0<f ∧ (c%4782969=1 → f=1048576)))
    (ht : t<q) (hit : shortcutStep^[t] z=X)
    (small : ones 1 t (z:ℤ)+16≤D+(q-1)) : False := by
  let p := ones 1 t (z:ℤ)
  let a := q-1
  let M := 3^(D+a-p-14)
  let K := 3^(D-14)
  let den := 2^(q-t)
  have qs : q=7 ∨ q=8 := hs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have qp : q≤8 := by omega
  have sp : p+14≤D+a := by dsimp [p,a];omega
  have Ky : 0<K := by dsimp [K];positivity
  have sc : M*3^p=K*3^a := scale_eq (by omega) sp
  have denpos : 0<den := by dsimp [den];positivity
  have denbd : den≤256 := Nat.pow_le_pow_right (by decide) (show q-t≤8 by omega)
  have jbd : 9^j≤9 := Nat.pow_le_pow_right (by decide) (show j≤1 from hj)
  have B' : B=10+4*K*(3^14*n) := sh.trans (budget_eq (by omega))
  obtain ⟨x,mem,eqn⟩ := tailRep (q:=q) (R:=(R:ℤ)) (S:=D+a) (n:=n)
    (by exact_mod_cast root) t z ht.le (by omega) hit
  change (x,p)∈nodes q (R:ℤ) t at mem
  have xpos := (positive hs ht.le mem).1
  have xn : (x.toNat:ℤ)=x := Int.toNat_of_nonneg xpos.le
  have zeq : den*z=x.toNat+M*(3^14*n) := by
    change 2^(q-t)*z=x.toNat+3^(D+a-p-14)*(3^14*n)
    rw [←split_eq sp]
    have zz : (2:ℤ)^(q-t)*z=(x.toNat:ℤ)+3^(D+a-p)*(n:ℤ) := by rw [xn];exact eqn
    exact_mod_cast zz
  have eqn' : den*9^j*c=(x.toNat+j*den)+M*(3^14*n) := by
    rw [Nat.mul_assoc,arm];nlinarith only [zeq]
  have charged := price eqn' (by simpa only [B'] using cap)
    (show 10*(den*9^j)≤3^14*n by nlinarith only [Nat.mul_le_mul denbd jbd,hn])
    (by positivity)
  have fee := cancelPrice (mult:=1) (by simpa using charged) sc Ky
  simp only [Nat.mul_one] at fee
  rcases kind with ⟨rfl,rfl⟩|⟨adm,hf,_⟩
  · have impossible := shortOrdinary qs ht (ones_le 1 (z:ℤ) t)
    simp only [pow_zero,Nat.mul_one] at fee
    exact (not_lt_of_ge fee) impossible
  · have ga : GateResidue q t x j := by
      apply gateResidue hj adm (M:=M) (n:=n)
      have eq' : ((den*9^j*c:ℕ):ℤ)=((x.toNat+j*den+M*(3^14*n):ℕ):ℤ) := by exact_mod_cast eqn'
      push_cast at eq'; rw [xn] at eq';exact eq'
    have barrier := shortGate hs ht mem hj ga
    have denmul : den*2^t=2^q := by dsimp [den];rw [←pow_add];congr 1;omega
    have lim : 3^a≤4*den*9^j*3^p := le_trans (Nat.le_mul_of_pos_left _ hf) fee
    have big := Nat.mul_le_mul_right (2^t) lim
    change 4*2^q*3^p*9^j<3^a*2^t at barrier
    nlinarith only [big,barrier,congrArg (fun m : ℕ =>4*m*3^p*9^j) denmul]
end CollatzConjecture.TwoSiteVisitors

namespace CollatzConjecture.TwoSiteVisitors
open Function TwoSiteSignedTransport TwoSiteCutCertificate

set_option maxHeartbeats 1800000 in
private theorem longImpossible {B D n q R t z X c j f : ℕ}
    (hs : Site q (R:ℤ)) (hD : 62≤D) (hn : 0<n)
    (sh : B=10+4*3^D*n) (root : 2^q*X=R+3^(D+(q-1))*n)
    (hj : j≤1) (arm : 9^j*c=z+j) (cap : f*c<B)
    (kind : (j=0 ∧ f=38) ∨
      (c%9=1 ∧ 0<f ∧ (c%4782969=1 → f=1048576)))
    (ht : q≤t) (hit : shortcutStep^[t] z=X)
    (small : ones 1 t (z:ℤ)+16≤D+(q-1)) : False := by
  let h := t-q
  let y := shortcutStep^[h] z
  let r := ones 1 h (z:ℤ)
  let p := ones 1 q (y:ℤ)
  let S := D+(q-1)
  let total := r+p
  have time : t=h+q := by dsimp [h]; omega
  have count : ones 1 t (z:ℤ)=total := by
    rw [time,ones_append,physical_iterate]
  have grade : total+16≤S := by simpa only [count] using small
  have tail : shortcutStep^[q] y=X := by
    rw [time,Nat.add_comm h q,iterate_add_apply] at hit
    exact hit
  have ri : (2:ℤ)^q*X=(R:ℤ)+3^S*(n:ℤ) := by exact_mod_cast root
  obtain ⟨a,mem,ae⟩ := tailRep ri q y (by omega)
    (by dsimp [p,total] at grade ⊢; omega) tail
  change (a,p)∈nodes q (R:ℤ) q at mem
  obtain ⟨apos,alower⟩ := positive hs (by omega) mem
  let x := a.toNat
  have xa : (x:ℤ)=a := Int.toNat_of_nonneg apos.le
  have xp : 0<x := by exact_mod_cast (show (0:ℤ)<(x:ℤ) by rw [xa];exact apos)
  have ye : y=x+3^(S-p)*n := by
    simp only [Nat.sub_self,pow_zero,one_mul] at ae
    rw [←xa] at ae
    exact_mod_cast ae
  have xl : x*3^p≤R := by rw [←xa] at alower; exact_mod_cast alower
  let C := 3^(S-total)
  let M := C*n
  have lift : y=x+3^r*M := by
    rw [ye]
    dsimp [M,C]
    have ex : S-p=r+(S-total) := by dsimp [total] at grade ⊢; omega
    rw [ex,pow_add]
    ring
  have mp : 1≤M := by
    have : 0<M := by dsimp [M,C]; positivity
    omega
  obtain ⟨z0,zpos,zshape,zmeet,zcount,zlower⟩ :=
    TwoSiteOrigin.pullback h z x M xp mp lift
  have zcnt : ones 1 h (z0:ℤ)=r := zcount
  have zl : 3^r*z0≤2^h*x := zlower
  let K := 3^(D-14)
  let J := 3^14*n
  let N := 3^(S-total-14)
  have split : M=N*J := by
    dsimp [M,C,N,J,S]
    exact split_eq (by change total+14≤S;omega)
  have scale : N*3^total=K*3^(q-1) := by
    dsimp [N,K,S]
    exact scale_eq (by omega) (by change total+14≤S;omega)
  have equation : 1*9^j*c=(z0+j)+(2^h*N)*J := by
    rw [one_mul,arm,zshape,split]
    ring
  have fee : f*c<10+4*K*J := by
    rw [sh,budget_eq (by omega : 14≤D)] at cap
    exact cap
  have margin : 10*(1*9^j)≤J := by
    dsimp [J]
    interval_cases j <;> norm_num <;> omega
  have slope := price equation fee margin (by positivity : 0<1*9^j)
  have slope' : f*2^h*3^(q-1)≤4*9^j*3^total := by
    have H := cancelPrice slope scale (by dsimp [K]; positivity)
    simpa only [one_mul] using H
  have totalLower : 3^total*z0≤2^h*R := by
    calc
      3^total*z0 = 3^p*(3^r*z0) := by dsimp [total]; rw [pow_add]; ring
      _ ≤ 3^p*(2^h*x) := Nat.mul_le_mul_left _ zl
      _ = 2^h*(x*3^p) := by ring
      _ ≤ 2^h*R := Nat.mul_le_mul_left _ xl
  have size : f*3^(q-1)*z0≤4*9^j*R := by
    apply Nat.le_of_mul_le_mul_right (c:=3^total) _ (by positivity)
    calc
      (f*3^(q-1)*z0)*3^total = (f*3^(q-1))*(3^total*z0) := by ring
      _ ≤ (f*3^(q-1))*(2^h*R) := Nat.mul_le_mul_left _ totalLower
      _ = (f*2^h*3^(q-1))*R := by ring
      _ ≤ (4*9^j*3^total)*R := Nat.mul_le_mul_right R slope'
      _ = (4*9^j*R)*3^total := by ring
  have modulus : ∃ k : ℕ, 9^j*c=z0+j+3^16*k := by
    refine ⟨2^h*3^(S-total-16)*n,?_⟩
    rw [arm,zshape]
    have cp : C=3^16*3^(S-total-16) := by
      calc
        C = 3^(16+(S-total-16)) := by dsimp [C]; congr 1; omega
        _ = _ := pow_add _ _ _
    dsimp [M]; rw [cp]; ring
  have sites : (q=7 ∧ R=2275) ∨ (q=8 ∧ R=7465) := by
    rcases hs with ⟨hq,hr⟩ | ⟨hq,hr⟩
    · exact Or.inl ⟨hq,by exact_mod_cast hr⟩
    · exact Or.inr ⟨hq,by exact_mod_cast hr⟩
  have center := TwoSiteCenter.classify sites hj zpos size modulus kind
  have seedEq : z0=seed j := center
  have lowerSlope : 4*3^total*9^j≤3^(q-1)*2^h := by
    have visit : ((shortcutStep^[h] (seed j) : ℕ):ℤ)=a := by
      rw [←seedEq,zmeet,xa]
    have H := longGate hs mem hj visit
    rw [←seedEq,zcnt] at H
    simpa only [total,Nat.add_comm p r] using H
  have Cscale : C*3^total=3^D*3^(q-1) := by
    dsimp [C,S]
    rw [←pow_add,←pow_add]
    congr 1
    change total+16≤D+(q-1) at grade
    omega
  have growth : 4*9^j*3^D≤2^h*C := by
    apply Nat.le_of_mul_le_mul_right (c:=3^total) _ (by positivity)
    calc
      (4*9^j*3^D)*3^total = (4*3^total*9^j)*3^D := by ring
      _ ≤ (3^(q-1)*2^h)*3^D := Nat.mul_le_mul_right _ lowerSlope
      _ = (2^h*C)*3^total := by
        rw [show (2^h*C)*3^total=2^h*(C*3^total) by ring,Cscale]
        ring
  have seedplus : z0+j=10*9^j := by rw [center]; interval_cases j <;> simp
  have bc : B≤c := by
    apply Nat.le_of_mul_le_mul_left (c:=9^j) _ (by positivity)
    rw [sh,arm,zshape]
    calc
      9^j*(10+4*3^D*n) = (z0+j)+(4*9^j*3^D)*n := by rw [seedplus];ring
      _ ≤ (z0+j)+(2^h*C)*n := Nat.add_le_add_left (Nat.mul_le_mul_right _ growth) _
      _ = z0+2^h*M+j := by dsimp [M];ring
  have fpos : 1≤f := by rcases kind with ⟨_,rfl⟩ | ⟨_,hf,_⟩ <;> omega
  have cfee : c≤f*c := by simpa using Nat.mul_le_mul_right c fpos
  omega

end CollatzConjecture.TwoSiteVisitors

namespace CollatzConjecture.TwoSiteVisitors
open Function TwoSiteSignedTransport
/-- Number of odd departures among the first t ordinary shortcuts. -/
def oddCount (t z : ℕ) : ℕ :=
  ∑ r ∈ Finset.range t, if Odd (shortcutStep^[r] z) then 1 else 0

private theorem oddCount_eq (t z : ℕ) : oddCount t z=ones 1 t (z:ℤ) := by
  induction t with
  | zero => simp [oddCount,ones]
  | succ t ih =>
    rw [oddCount,Finset.sum_range_succ,←oddCount,ih,ones_append,physical_iterate]
    congr 1
    let y := shortcutStep^[t] z
    change (if Odd y then 1 else 0)=ones 1 1 (y:ℤ)
    have h : ∀ y : ℕ, Odd y ↔ y%2=1 := fun _ => Nat.odd_iff
    simp only [ones,h,Nat.add_zero]
    split <;> split <;> omega
end CollatzConjecture.TwoSiteVisitors

namespace CollatzConjecture.TwoSiteVisitors
open Function TwoSiteSignedTransport TwoSiteCutCertificate

private theorem visitFloor {B D n q R t z X : ℕ}
    (hs : Site q (R:ℤ)) (hD : 62≤D) (hn : 0<n)
    (sh : B=10+4*3^D*n) (root : 2^q*X=R+3^(D+(q-1))*n)
    (el : Eligible B z) (hit : shortcutStep^[t] z=X) :
    D+(q-1)<oddCount t z+16 := by
  by_contra! small
  rw [oddCount_eq] at small
  obtain ⟨c,j,f,hj,arm,cap,kind⟩ := source el
  by_cases ht : t<q
  · exact shortImpossible hs hD hn sh root hj arm cap kind ht hit small
  · exact longImpossible hs hD hn sh root hj arm cap kind (by omega) hit small

/-- Every eligible incoming trajectory to either low-4510 site has the
indicated number of odd departures. The incoming shortcut clock is arbitrary. -/
theorem affordable_visit_odd_floors (B D : ℕ) (hB : 10<B) (hD : 62≤D)
    (shell : padicValNat 3 (B-10)=D) (integral : 16384 ∣ 729*B+4370)
    (t z : ℕ) (el : Eligible B z) :
    let A := (729*B+4370)/16384
    (shortcutStep^[t] z=32*A-5 → D-9≤oddCount t z) ∧
    (shortcutStep^[t] z=48*A-5 → D-8≤oddCount t z) := by
  obtain ⟨n,hn,sh,first,second⟩ := TwoSiteShell.shell B D hB
    (TwoSiteShell.dvd_of_valuation shell) integral
  constructor
  · intro hit
    have bound := visitFloor (q:=7) (R:=2275) (Or.inl ⟨rfl,rfl⟩)
      hD hn sh first el hit
    omega
  · intro hit
    have bound := visitFloor (q:=8) (R:=7465) (Or.inr ⟨rfl,rfl⟩)
      hD hn sh second el hit
    omega

#print axioms affordable_visit_odd_floors
end CollatzConjecture.TwoSiteVisitors
