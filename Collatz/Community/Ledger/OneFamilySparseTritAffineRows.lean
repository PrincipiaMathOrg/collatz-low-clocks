import Collatz.Community.Ledger.OneFamilySparseTritEveryParent
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.OneFamilySparseTritAffineRows
open OneFamilySparseTritUnitInverse (one)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open HeightOneJacobiChargeSeries (atCharge observed)

private theorem roots {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h x, P x ↔ P (shortcutStep^[h] x)
  | 0,_ => Iff.rfl
  | h+1,x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (roots inv h _)

/-- A common funded child of a positive affine row with ternary-unit least buyer.
The stride is recorded with its actual power-of-three factor. -/
theorem affine_child (p b d : ℕ) (bu : b%3≠0) (du : d%3≠0) :
    ∃ r m, r<3^m ∧ ∀ t (P : ℕ → Prop), (∀ x, P x ↔ P (shortcutStep x)) →
    TriplingAgreementBelowWith V P (b+3^p*d*(r+3^m*t)) → Q P (b+3^p*d*(r+3^m*t)) := by
  let s := 3^p*d
  have dp : 0<d := by omega
  have sp : 0<s := by dsimp [s]; positivity
  obtain ⟨r,m,hr,h,low⟩ := one p b d b s bu du (by omega) sp
  let c := b+s*r
  let step := s*3^m
  have cp : 0<c := by dsimp [c]; omega
  have ep : 0<step := by dsimp [step]; positivity
  have up : (9*c-1)%3≠0 := by omega
  obtain ⟨w,n,hw,g,upper⟩ := one (p+m+2) (9*c-1) d c step up du cp ep
  let R := r+3^m*w
  let L := m+n
  have rw0 : R<3^L := by
    have lim := Nat.mul_le_mul_left (3^m) (Nat.succ_le_of_lt hw)
    rw [Nat.mul_succ] at lim
    dsimp [R,L]; rw [pow_add]; omega
  refine ⟨R,L,rw0,fun t P inv below => ?_⟩
  let B := b+s*(R+3^L*t)
  have lower_eq : B=b+s*(r+3^m*(w+3^n*t)) := by dsimp [B,R,L]; rw [pow_add]; ring
  have upper_eq : B=c+step*(w+3^n*t) := by
    dsimp [B,R,L,c,step]; rw [pow_add]; ring
  obtain ⟨x,xp,xc,xt⟩ := low (w+3^n*t)
  obtain ⟨y,yp,yc,yt⟩ := upper t
  change TriplingAgreementBelowWith V P B at below
  change Q P B
  have rank : B≤V B := by unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  have xprice : 196609*x ≤ B := by rwa [lower_eq]
  have yprice : 196609*y ≤ B := by rwa [upper_eq]
  have xroot := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (xprice.trans rank)
  have yroot := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below yp (yprice.trans rank)
  have xl := roots inv h x
  have yl := roots inv g y
  have xat : shortcutStep^[h] x=B := by rw [lower_eq]; exact xt
  have yat : shortcutStep^[g] y=9*B-1 := by
    rw [yt,upper_eq]
    have co : 3^(p+m+2)*d=9*step := by dsimp [step,s]; simp only [pow_add]; ring
    rw [co]
    have bpos : 0<9*c := by omega
    have alg (q s u : ℕ) (qpos : 0<q) : 9*q-1+(9*s)*u=9*(q+s*u)-1 := by
      rw [Nat.mul_add 9 q (s*u),Nat.mul_assoc 9 s u]; omega
    exact alg c step _ cp
  rw [xat] at xl; rw [yat] at yl
  exact xl.symm.trans (xroot.trans (yroot.symm.trans yl))

/-- Every prescribed residue of a named ternary-unit buyer row contains a paid child.
The selected cofactor is read by the existing Jacobi cofactor charge series. -/
theorem every_affine_parent (p b d k a : ℕ) (bp : 0<p) (bu : b%3≠0) (du : d%3≠0)
    (ha : a<3^k) :
    ∃ R L, k≤L ∧ R<3^L ∧ R%3^k=a ∧ ∀ t,
      observed (PowerSeries.coeff t (atCharge R)) (3^L) →
      ∀ (P : ℕ → Prop), (∀ x, P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith V P (b+3^p*d*t) → Q P (b+3^p*d*t) := by
  let c := b+3^p*d*a
  have hd : 3 ∣ 3^p := dvd_pow_self _ (by omega)
  obtain ⟨q,hq⟩ := hd
  have u : c%3≠0 := by
    dsimp [c]; rw [hq,show 3*q*d*a=3*(q*d*a) by ring,Nat.add_mul_mod_self_left]; exact bu
  obtain ⟨r,m,hr,paid⟩ := affine_child (p+k) c d u du
  let R := a+3^k*r
  let L := k+m
  have lim := Nat.mul_le_mul_left (3^k) (Nat.succ_le_of_lt hr)
  rw [Nat.mul_succ] at lim
  have rlt : R<3^L := by dsimp [R,L]; rw [pow_add]; omega
  refine ⟨R,L,by dsimp [L]; omega,rlt,?_,fun t obs P inv below => ?_⟩
  · dsimp [R]; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · rw [HeightOneJacobiChargeSeries.observed_iff] at obs
    have tag : ∃ z, t=R+3^L*z := by
      simpa using (HeightOneBuyerCoefficient.selected_iff t R 0 L).mp (by simpa using obs)
    obtain ⟨z,rfl⟩ := tag
    have eq : b+3^p*d*(R+3^L*z)=c+3^(p+k)*d*(r+3^m*z) := by
      dsimp [R,L,c]; simp only [pow_add]; ring
    rw [eq] at below ⊢
    exact paid z P inv below

#print axioms affine_child
#print axioms every_affine_parent
end CollatzConjecture.OneFamilySparseTritAffineRows
