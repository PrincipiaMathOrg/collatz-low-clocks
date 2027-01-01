import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
namespace CollatzConjecture.OneFamilySparseSingleSurvivor
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparseDeadCylinder OneFamilyChainEndToEnd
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

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k x, P x ↔ P (shortcutStep^[k] x)
  | 0, x => Iff.rfl
  | k+1, x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (along inv k _)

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

/-- Each compatible original issuer either always drops, or only its least lift can be retained. -/
def singleCheck (B D E : ℕ) (r : RequestRay) : Bool :=
  let d := r.parentStride
  let g := Nat.gcd D d
  if B%g ≠ r.parentBase%g then true else
  let m := D/g
  let v := inverseGuess (d/g) m
  let u := (((B%D+D-r.parentBase%D)%D/g)*v)%m
  let n := source r u
  let s := r.sourceStride*m
  let a := if parent r u = E then n+s else n
  decide (0<g ∧ D=g*m ∧ (v*d)%D=g%D ∧ parent r u%D=B%D ∧ u < m) &&
    contracts a s (min 40 (Nat.size a)) a s

private theorem violates (a s k : ℕ) (co : contracts a s (min 40 (Nat.size a)) a s = true) :
    drops (a+s*k) (Nat.size (a+s*k)) (a+s*k)=true := by
  apply drops_mono (a+s*k) _ (min 40 (Nat.size a))
  · exact (min_le_right _ _).trans (Nat.size_le_size (Nat.le_add_right a _))
  · exact contracts_sound a s _ a s co k

theorem retained {B D E : ℕ} (table : paperRequests.all (singleCheck B D E) = true) (j : ℕ)
    (issued : S (B+D*j)) : B+D*j=E := by
  obtain ⟨r,mem,t,_,buyer,_,live⟩ := sparse_iff.mp issued
  have raw := List.all_eq_true.mp table r mem
  let g := Nat.gcd D r.parentStride
  have compatible : B%g=r.parentBase%g := by
    have eq := congrArg (·%g) buyer
    change (r.parentBase+r.parentStride*t)%g=(B+D*j)%g at eq
    rw [reduce _ _ _ _ (Nat.gcd_dvd_right _ _),reduce _ _ _ _ (Nat.gcd_dvd_left _ _)] at eq
    exact eq.symm
  let m := D/g
  let v := inverseGuess (r.parentStride/g) m
  let u := (((B%D+D-r.parentBase%D)%D/g)*v)%m
  let n := source r u
  let s := r.sourceStride*m
  simp only [singleCheck,show B%Nat.gcd D r.parentStride=r.parentBase%Nat.gcd D r.parentStride from compatible,
     ne_self_iff_false,if_false,Bool.and_eq_true,decide_eq_true_eq] at raw
  let a := if parent r u = E then n+s else n
  change (0<g ∧ D=g*m ∧ (v*r.parentStride)%D=g%D ∧ parent r u%D=B%D ∧ u < m) ∧
      contracts a s (min 40 (Nat.size a)) a s=true at raw
  obtain ⟨⟨hg,prod,inverse,check,least⟩,co⟩ := raw
  obtain ⟨k,ht⟩ := resolve_cofactor buyer hg prod inverse check least
  have coord : source r t = n+s*k := by
    change r.sourceBase+r.sourceStride*t = (r.sourceBase+r.sourceStride*u)+(r.sourceStride*m)*k
    rw [ht,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  by_cases atFirst : parent r u = E
  · have co' : contracts (n+s) s (min 40 (Nat.size (n+s))) (n+s) s=true := by simpa only [a,atFirst,if_true] using co
    cases k with
    | zero => simpa only [ht,Nat.mul_zero,Nat.add_zero,atFirst] using buyer.symm
    | succ k =>
      have vcoord : source r t=(n+s)+s*k := by rw [coord,Nat.mul_succ]; omega
      have dead := violates (n+s) s k co'
      rw [vcoord] at live
      simp_all
  · have co' : contracts n s (min 40 (Nat.size n)) n s=true := by simpa only [a,atFirst,if_false] using co
    have dead := violates n s k co'
    rw [coord] at live
    simp_all

theorem original {B D E lo hi : ℕ} (table : paperRequests.all (singleCheck B D E) = true)
    (contact : shortcutStep^[lo] E = shortcutStep^[hi] (9*E-1)) (j : ℕ) (pos : 0<B+D*j)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (B+D*j)) : Q P (B+D*j) := by
  by_cases live : S (B+D*j)
  · rw [retained table j live]
    exact (along inv lo E).trans ((Iff.of_eq (congrArg P contact)).trans (along inv hi (9*E-1)).symm)
  · exact outside pos inv below live

#print axioms retained
#print axioms original
end CollatzConjecture.OneFamilySparseSingleSurvivor
