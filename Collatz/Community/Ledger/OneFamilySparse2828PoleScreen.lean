import Collatz.Community.Ledger.OneFamilySparseFiniteSurvivors

namespace CollatzConjecture.OneFamilySparse2828PoleScreen
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd OneFamilySparseDeadCylinder

/-- Each proposed inverse is checked by atClock before its use. -/
def inv64 (d m : ℕ) : ℕ :=
  let lift := fun u : ℕ => (u*(m+2-(d*u)%m))%m
  lift (lift (lift (lift (lift (lift (lift d))))))

private theorem reduce (a d t g : ℕ) (dv : g ∣ d) : (a+d*t)%g = a%g := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv t),Nat.add_zero,Nat.mod_mod]

private theorem resolve_cofactor {r : RequestRay} {D B g m v u t j : ℕ}
    (buyer : parent r t = B+D*j) (hg : 0<g) (prod : D=g*m)
    (inverse : (v*r.parentStride)%D=g%D) (check : (parent r u)%D=B%D) (least : u < m) :
    ∃ k, t=u+m*k := by
  have muls : r.parentStride*t ≡ r.parentStride*u [MOD D] := by
    apply Nat.ModEq.add_left_cancel' r.parentBase
    change (parent r t)%D = (parent r u)%D
    rw [buyer,reduce _ _ _ D (dvd_refl _),check]
  have cert : v*r.parentStride ≡ g [MOD D] := inverse
  have mulg : g*t ≡ g*u [MOD D] := by
    calc g*t ≡ (v*r.parentStride)*t [MOD D] := cert.symm.mul_right t
         _ ≡ (v*r.parentStride)*u [MOD D] := by
              simpa only [Nat.mul_assoc] using muls.mul_left v
         _ ≡ g*u [MOD D] := cert.mul_right u
  rw [prod] at mulg
  have modEq : t ≡ u [MOD m] := Nat.ModEq.mul_left_cancel' hg.ne' mulg
  have residue : t%m = u := (show t%m=u%m from modEq).trans (Nat.mod_eq_of_lt least)
  exact ⟨t/m,by simpa only [←residue] using (Nat.mod_add_div t m).symm⟩


set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private theorem outside {B : ℕ} (pos : 0<B) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P B) (off : ¬S B) : Q P B := by
  change ¬ sparse Nat.size paperRequests B = true at off
  have neg := Bool.eq_false_iff.mpr off
  have fee : V B = 9*196609*B := by simp [V,rank,neg]
  have lo := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos
      (show 196609*B≤V B by rw [fee]; omega)
  have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds inv below
      (show 0<9*B-1 by omega) (show 196609*(9*B-1)≤V B by rw [fee]; omega)
  exact lo.trans hi.symm


def atClock (limit B D : ℕ) (r : RequestRay) : Bool :=
  let d := r.parentStride
  let g := Nat.gcd D d
  if B%g ≠ r.parentBase%g then true else
  let m := D/g
  let v := inv64 (d/g) m
  let u := (((B%D + D - r.parentBase%D)%D / g)*v)%m
  let n := source r u
  let s := r.sourceStride*m
  decide (0<g ∧ D=g*m ∧ (v*d)%D=g%D ∧ (parent r u)%D=B%D ∧ u < m) &&
    contracts n s (min limit (Nat.size n)) n s

theorem soundAtClock {limit : ℕ} {r : RequestRay} {D B t j : ℕ} (raw : atClock limit B D r=true)
    (buyer : parent r t = B+D*j) :
    drops (source r t) (Nat.size (source r t)) (source r t)=true := by
  let g := Nat.gcd D r.parentStride
  have compatible : B%g=r.parentBase%g := by
    have eq := congrArg (·%g) buyer
    change (r.parentBase+r.parentStride*t)%g=(B+D*j)%g at eq
    rw [reduce _ _ _ _ (Nat.gcd_dvd_right _ _),reduce _ _ _ _ (Nat.gcd_dvd_left _ _)] at eq
    exact eq.symm
  let m := D/g
  let v := inv64 (r.parentStride/g) m
  let u := (((B%D+D-r.parentBase%D)%D/g)*v)%m
  let n := source r u
  let s := r.sourceStride*m
  simp only [atClock, show B%Nat.gcd D r.parentStride=r.parentBase%Nat.gcd D r.parentStride from compatible,
     ne_self_iff_false, if_false, Bool.and_eq_true, decide_eq_true_eq] at raw
  change (0<g ∧ D=g*m ∧ (v*r.parentStride)%D=g%D ∧ parent r u%D=B%D ∧ u < m) ∧
      contracts n s (min limit (Nat.size n)) n s=true at raw
  obtain ⟨⟨hg,prod,inverse,check,least⟩,co⟩ := raw
  obtain ⟨k,ht⟩ := resolve_cofactor buyer hg prod inverse check least
  have coord : source r t = n+s*k := by
    change r.sourceBase+r.sourceStride*t = (r.sourceBase+r.sourceStride*u)+(r.sourceStride*m)*k
    rw [ht,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [coord]
  apply drops_mono (n+s*k) _ (min limit (Nat.size n))
  · exact (min_le_right _ _).trans (Nat.size_le_size (Nat.le_add_right n _))
  · exact contracts_sound n s _ n s co k

 
def named : RequestRay := ⟨954111,497664,65207530,34012224⟩
def buyerRay : RequestRay := ⟨553831,497664,378082666,339738624⟩
def accepted (r : RequestRay) := decide (r=named) || atClock 45 4299770369386 5566277615616 r

theorem only_issuer (table : paperRequests.all accepted=true) (j : ℕ)
    (issued : S (4299770369386+5566277615616*j)) : (12655+16384*j)%6561 = 5958 := by
  obtain ⟨r,mem,t,_,filed,_,live⟩ := sparse_iff.mp issued
  have ok := List.all_eq_true.mp table r mem
  simp only [accepted,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dropped
  · change 65207530+34012224*t = 4299770369386+5566277615616*j at filed
    have eq : parent buyerRay (12655+16384*j) = 65207530+34012224*t := by
      change 378082666+339738624*(12655+16384*j) = _
      omega
    obtain ⟨i,h⟩ := resolve_cofactor (g:=5184) (m:=6561) (v:=6295) (u:=5958) eq
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    omega
  · have impossible := soundAtClock dropped filed
    simp_all

theorem original_of_table (table : paperRequests.all accepted=true) (j : ℕ)
    (off : (12655+16384*j)%6561 ≠ 5958)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (4299770369386+5566277615616*j)) : Q P (4299770369386+5566277615616*j) :=
  outside (by omega) inv below (fun sp => off (only_issuer table j sp))

#print axioms soundAtClock
#print axioms only_issuer
#print axioms original_of_table
end CollatzConjecture.OneFamilySparse2828PoleScreen
