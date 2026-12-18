import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound

namespace CollatzConjecture.OneFamilySparse16418Only
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseDeadCylinder

def owner : RequestRay := ⟨5178111,2985984,398128042,229582512⟩

/-- Preserve the real filing and its entire original bit horizon. -/
def Actual (B : ℕ) : Prop :=
  ∃ t, parent owner t = B ∧ drops (source owner t) (Nat.size (source owner t)) (source owner t) = false

def accepts (B D : ℕ) (r : RequestRay) := decide (r=owner) || rawCheck B D r

theorem actual_of_table {B D : ℕ} (table : paperRequests.all (accepts B D)=true)
    (j : ℕ) (live : S (B+D*j)) : Actual (B+D*j) := by
  obtain ⟨r, mem, t, _, filed, _, held⟩ := sparse_iff.mp live
  have good := List.all_eq_true.mp table r mem
  simp only [accepts, Bool.or_eq_true, decide_eq_true_eq] at good
  rcases good with rfl | ruled
  · exact ⟨t,filed,held⟩
  · have dead := OneFamilySparseDeadCylinder.sound ruled filed
    simp_all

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


/-- Original source-guard reduction on an entire raw binary class. -/
theorem reduction {B D : ℕ} (table : paperRequests.all (accepts B D)=true)
    (j : ℕ) (pos : 0 < B+D*j) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (B+D*j))
    (pay : Actual (B+D*j) → Q P (B+D*j)) : Q P (B+D*j) := by
  by_cases live : S (B+D*j)
  · exact pay (actual_of_table table j live)
  · exact outside pos inv below live

set_option maxRecDepth 20000
set_option maxHeartbeats 500000

/-- Every positive subsequent native source on this raw class drops by clock 70.
The one retained first has two literal ordinary paths to 1. -/
theorem named_of_actual (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (trueSource : Actual (790754366013269050+41505174165846491136*j)) :
    Q P (790754366013269050+41505174165846491136*j) := by
  obtain ⟨t,filed,held⟩ := trueSource
  obtain ⟨k,hk⟩ := resolve_cofactor (g:=144) (m:=288230376151711744) (v:=45161828585602139)
    (u:=3444314459) filed (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
  cases k with
  | zero =>
    have same : 790754366013269050+41505174165846491136*j = 790754366013269050 := by
      calc
        _ = parent owner 3444314459 := by simpa only [hk,Nat.mul_zero,Nat.add_zero] using filed.symm
        _ = _ := by decide +kernel
    rw [same]
    have eqn : shortcutStep^[288] 790754366013269050 = shortcutStep^[288] (9*790754366013269050-1) := by decide +kernel
    exact (along inv 288 _).trans ((Iff.of_eq (congrArg P eqn)).trans (along inv 288 _).symm)
  | succ k =>
    let n := 10284667870720767+860651291502992840196096
    let d := 860651291502992840196096
    have coord : source owner t=n+d*k := by
      dsimp [source,owner,n,d]; rw [hk,Nat.mul_succ]; omega
    rw [coord] at held
    have cmp : contracts n d 70 n d = true := by decide +kernel
    have span : 70 ≤ Nat.size (n+d*k) :=
      Nat.le_trans (show 70 ≤ Nat.size n by decide +kernel) (Nat.size_le_size (Nat.le_add_right n _))
    have dead := drops_mono (n+d*k) (Nat.size (n+d*k)) 70 (n+d*k) span (contracts_sound n d 70 n d cmp k)
    simp_all

#print axioms actual_of_table
#print axioms reduction
#print axioms named_of_actual
end CollatzConjecture.OneFamilySparse16418Only
