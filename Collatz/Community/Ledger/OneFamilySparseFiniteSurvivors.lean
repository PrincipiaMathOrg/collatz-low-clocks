import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
namespace CollatzConjecture.OneFamilySparseFiniteSurvivors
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

def owner9142 : RequestRay := ⟨647931,497664,1230058,944784⟩
def screen8542 (r : RequestRay) := decide (r=owner9142) || rawCheck 1230058 1327104 r

theorem retained8542_of_table (table : paperRequests.all screen8542=true) (j : ℕ)
    (issued : S (1230058+1327104*j)) : 1230058+1327104*j=1230058 := by
  obtain ⟨r,mem,t,_,filed,_,live⟩ := sparse_iff.mp issued
  have ok := List.all_eq_true.mp table r mem
  simp only [screen8542,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · obtain ⟨k,hk⟩ := resolve_cofactor (r:=owner9142) (D:=1327104) (B:=1230058) (t:=t) (j:=j)
        (g:=1296) (m:=1024) (v:=361) (u:=0) filed
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    subst t
    cases k with
    | zero =>
      change 1230058+944784*(0+1024*0)=1230058+1327104*j at filed
      omega
    | succ k =>
      have live' : drops (510255867+509607936*k) (Nat.size (510255867+509607936*k)) (510255867+509607936*k)=false := by
        change drops (647931+497664*(0+1024*(k+1))) (Nat.size (647931+497664*(0+1024*(k+1)))) (647931+497664*(0+1024*(k+1))) = false at live
        have eqn : 647931+497664*(0+1024*(k+1))=510255867+509607936*k := by omega
        simpa only [eqn] using live
      have dies := contracts_sound 510255867 509607936 21 510255867 509607936 (by decide +kernel) k
      have cap : 21 ≤ Nat.size (510255867+509607936*k) :=
        le_trans (by decide : 21≤Nat.size 510255867) (Nat.size_le_size (Nat.le_add_right _ _))
      have bad := drops_mono _ _ 21 _ cap dies
      simp_all
  · have bad := sound dead filed
    simp_all

theorem original8542_of_table (table : paperRequests.all screen8542=true) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (1230058+1327104*j)) : Q P (1230058+1327104*j) := by
  by_cases issued : S (1230058+1327104*j)
  · rw [retained8542_of_table table j issued]
    have eqn : shortcutStep^[57] 1230058 = shortcutStep^[133] (9*1230058-1) := by decide +kernel
    exact (along inv 57 1230058).trans ((Iff.of_eq (congrArg P eqn)).trans (along inv 133 (9*1230058-1)).symm)
  · exact outside (by omega) inv below issued
#print axioms retained8542_of_table
#print axioms original8542_of_table

def owner103 : RequestRay := ⟨135471,82944,1543114,944784⟩
def screen5823 (r : RequestRay) := decide (r=owner103) || rawCheck 838522 1769472 r

theorem retained5823_of_table (table : paperRequests.all screen5823=true) (j : ℕ)
    (issued : S (838522+1769472*j)) : 838522+1769472*j=4377466 := by
  obtain ⟨r,mem,t,_,filed,_,live⟩ := sparse_iff.mp issued
  have ok := List.all_eq_true.mp table r mem
  simp only [screen5823,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl | dead
  · obtain ⟨k,hk⟩ := resolve_cofactor (r:=owner103) (D:=1769472) (B:=838522) (t:=t) (j:=j)
        (g:=432) (m:=4096) (v:=3875) (u:=3) filed
        (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    subst t
    cases k with
    | zero =>
      change 1543114+944784*(3+4096*0)=838522+1769472*j at filed
      omega
    | succ k =>
      have live' : drops (340122927+339738624*k) (Nat.size (340122927+339738624*k)) (340122927+339738624*k)=false := by
        change drops (135471+82944*(3+4096*(k+1))) (Nat.size (135471+82944*(3+4096*(k+1)))) (135471+82944*(3+4096*(k+1))) = false at live
        have eqn : 135471+82944*(3+4096*(k+1))=340122927+339738624*k := by omega
        simpa only [eqn] using live
      have dies := contracts_sound 340122927 339738624 20 340122927 339738624 (by decide +kernel) k
      have cap : 20 ≤ Nat.size (340122927+339738624*k) :=
        le_trans (by decide : 20≤Nat.size 340122927) (Nat.size_le_size (Nat.le_add_right _ _))
      have bad := drops_mono _ _ 20 _ cap dies
      simp_all
  · have bad := sound dead filed
    simp_all

theorem original5823_of_table (table : paperRequests.all screen5823=true) (j : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (838522+1769472*j)) : Q P (838522+1769472*j) := by
  by_cases issued : S (838522+1769472*j)
  · rw [retained5823_of_table table j issued]
    have eqn : shortcutStep^[157] 4377466 = shortcutStep^[111] (9*4377466-1) := by decide +kernel
    exact (along inv 157 4377466).trans ((Iff.of_eq (congrArg P eqn)).trans (along inv 111 (9*4377466-1)).symm)
  · exact outside (by omega) inv below issued
#print axioms retained5823_of_table
#print axioms original5823_of_table
end CollatzConjecture.OneFamilySparseFiniteSurvivors
