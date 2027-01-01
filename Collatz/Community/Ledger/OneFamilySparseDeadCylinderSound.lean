import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.OneFamilySparseDeadCylinder
namespace CollatzConjecture.OneFamilySparseDeadCylinder
open TriplingMersenneSupport TriplingOneFamilySparseRequests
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

/-- The executable screen removes all incidences on the entire parent
progression from the original unshortened survival predicate. -/
theorem sound {r : RequestRay} {D B t j : ℕ} (raw : rawCheck B D r=true)
    (buyer : parent r t = B+D*j) :
    drops (source r t) (Nat.size (source r t)) (source r t)=true := by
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
  simp only [rawCheck, show B%Nat.gcd D r.parentStride=r.parentBase%Nat.gcd D r.parentStride from compatible,
     ne_self_iff_false, if_false, Bool.and_eq_true, decide_eq_true_eq] at raw
  change (0<g ∧ D=g*m ∧ (v*r.parentStride)%D=g%D ∧ parent r u%D=B%D ∧ u < m) ∧
      contracts n s (min 31 (Nat.size n)) n s=true at raw
  obtain ⟨⟨hg,prod,inverse,check,least⟩,co⟩ := raw
  obtain ⟨k,ht⟩ := resolve_cofactor buyer hg prod inverse check least
  have coord : source r t = n+s*k := by
    change r.sourceBase+r.sourceStride*t = (r.sourceBase+r.sourceStride*u)+(r.sourceStride*m)*k
    rw [ht,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [coord]
  apply drops_mono (n+s*k) _ (min 31 (Nat.size n))
  · exact (min_le_right _ _).trans (Nat.size_le_size (Nat.le_add_right n _))
  · exact contracts_sound n s _ n s co k

theorem outside_of_all {B D : ℕ} (screen : paperRequests.all (rawCheck B D)=true) (j : ℕ) :
    ¬S (B+D*j) := by
  intro sp
  obtain ⟨r,mem,t,_,eq,_,live⟩ := sparse_iff.mp sp
  have dd := sound (List.all_eq_true.mp screen r mem) eq
  simp_all

/-- At a positive buyer screened out of S, the original two endpoint
intervals use the same original sparse rank and wallet. -/
theorem payment_of_all {B D : ℕ} (screen : paperRequests.all (rawCheck B D)=true)
    (j : ℕ) (pos : 0<B+D*j) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (B+D*j)) : Q P (B+D*j) := by
  have off := outside_of_all screen j
  change ¬ sparse Nat.size paperRequests (B+D*j) = true at off
  have neg := Bool.eq_false_iff.mpr off
  let b := B+D*j
  have fee : OneFamilyChainEndToEnd.V b = 9*196609*b := by simp [OneFamilyChainEndToEnd.V,rank,b,neg]
  have lower := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos
      (by change 196609*b ≤ OneFamilyChainEndToEnd.V b; rw [fee]; omega)
  have upper := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds inv below
      (show 0<9*b-1 by dsimp [b]; omega)
      (by change 196609*(9*b-1) ≤ OneFamilyChainEndToEnd.V b; rw [fee]; omega)
  exact lower.trans upper.symm

#print axioms payment_of_all
end CollatzConjecture.OneFamilySparseDeadCylinder
