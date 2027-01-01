import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilySparse15063Direct

namespace CollatzConjecture.OneFamilySparseBinaryCharge
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def factor (n : ℕ) : ℕ := if Even n then 100 else 301

def product : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, n => factor n * product h (shortcutStep n)

private theorem translated_step (r t : ℕ) :
    shortcutStep (r+2*t) = shortcutStep r + (if Even r then 1 else 3)*t := by
  have parity : Even (r+2*t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep,parity]
  split_ifs <;> omega

theorem product_period (h n k : ℕ) : product h (n+2^h*k) = product h n := by
  induction h generalizing n k with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ, show n+2^h*2*k=n+2*(2^h*k) by ring,product,product,translated_step]
    have eqf : factor (n+2*(2^h*k)) = factor n := by
      simp [factor, Nat.even_iff, Nat.add_mod]
    rw [eqf, show (if Even n then 1 else 3)*(2^h*k)=2^h*((if Even n then 1 else 3)*k) by ring,ih]

private theorem positive_step {z : ℕ} (hz : 0<z) : 0<shortcutStep z := by
  unfold shortcutStep
  split <;> rename_i par <;> simp only [Nat.even_iff] at par <;> omega

private theorem one_step {n : ℕ} (large : 100≤n) : 200*shortcutStep n ≤ factor n*n := by
  unfold shortcutStep factor
  split <;> simp_all [Nat.even_iff] <;> omega

private theorem hit_or_bound (B : ℕ) (large : 19660900 ≤ B) (h z : ℕ) (positive : 0<z) :
    (∃ a, 0<a ∧ 196609*a ≤ B ∧ ∃ t ≤ h, shortcutStep^[t] z = a) ∨
    200^h*shortcutStep^[h] z ≤ product h z * z := by
  induction h generalizing z with
  | zero => right; simp [product]
  | succ h ih =>
    by_cases cheap : 196609*z ≤ B
    · exact Or.inl ⟨z,positive,cheap,0,Nat.zero_le _,rfl⟩
    have stepCap := one_step (n:=z) (by omega)
    rcases ih (shortcutStep z) (positive_step positive) with ⟨a,pa,fee,t,ht,eqn⟩ | tail
    · left
      exact ⟨a,pa,fee,t+1,Nat.succ_le_succ ht,by simpa only [Function.iterate_succ_apply] using eqn⟩
    · right
      rw [Function.iterate_succ_apply,product,pow_succ]
      calc
        200^h*200*shortcutStep^[h] (shortcutStep z) =
            200*(200^h*shortcutStep^[h] (shortcutStep z)) := by ring
        _ ≤ 200*(product h (shortcutStep z)*shortcutStep z) := Nat.mul_le_mul_left _ tail
        _ = product h (shortcutStep z)*(200*shortcutStep z) := by ring
        _ ≤ product h (shortcutStep z)*(factor z*z) := Nat.mul_le_mul_left _ stepCap
        _ = factor z*product h (shortcutStep z)*z := by ring

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h z : ℕ, P z ↔ P (shortcutStep^[h] z)
  | 0, _ => Iff.rfl
  | h+1, z => by rw [Function.iterate_succ_apply]; exact (inv z).trans (along inv h _)

theorem interval_of_product {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (large : 19660900 ≤ B) (below : TriplingAgreementBelowWith V P B)
    (h z : ℕ) (positive : 0<z) (small : 196609*product h z*z ≤ B*200^h) : P z ↔ P 1 := by
  have minimum : B ≤ V B := by unfold V rank; split <;> omega
  have use (a t : ℕ) (pa : 0<a) (fee : 196609*a ≤ B) (eqn : shortcutStep^[t] z=a) :
      P z ↔ P 1 := by
    have paid := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pa (fee.trans minimum)
    exact (along inv t z).trans (eqn ▸ paid)
  rcases hit_or_bound B large h z positive with ⟨a,pa,fee,t,_,eqn⟩ | bounded
  · exact use a t pa fee eqn
  · have cash : 200^h*(196609*shortcutStep^[h] z) ≤ 200^h*B := by
      calc
        _ = 196609*(200^h*shortcutStep^[h] z) := by ring
        _ ≤ 196609*(product h z*z) := Nat.mul_le_mul_left _ bounded
        _ = 196609*product h z*z := by ring
        _ ≤ _ := small.trans (le_of_eq (Nat.mul_comm _ _))
    have pos (k : ℕ) : 0 < shortcutStep^[k] z := by
      induction k with
      | zero => exact positive
      | succ k ih => rw [Function.iterate_succ_apply']; exact positive_step ih
    exact use _ h (pos h) (Nat.le_of_mul_le_mul_left cash (by positivity)) rfl

def Low (h r : ℕ) : Prop :=
  196609*product h (2+27*r) ≤ 5*200^h ∧
  16*196609*product h (152+2187*r) ≤ 200^h

/-- Fixed-charge coefficient at the actual original buyer degree. -/
def Selected (h B : ℕ) : Prop := 19660900 ≤ B ∧
  ∃ r < 2^h, Low h r ∧ Accepts B (10+144*r) (2^(h+4)*3^2)

theorem selected_original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h B : ℕ) (hit : Selected h B) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨large,r,_,⟨lo,hi⟩,coef⟩ := hit
  obtain ⟨j,eqn⟩ := (actual_membership B (10+144*r) (h+4) 2).mp coef
  let v := r+2^h*j
  have form : B=10+144*v := by rw [eqn,pow_add]; dsimp [v]; ring
  have lower : product h (2+27*v)=product h (2+27*r) := by
    rw [show 2+27*v=(2+27*r)+2^h*(27*j) by dsimp [v]; ring,product_period]
  have upper : product h (152+2187*v)=product h (152+2187*r) := by
    rw [show 152+2187*v=(152+2187*r)+2^h*(2187*j) by dsimp [v]; ring,product_period]
  have lobudget : 196609*product h (2+27*v)*(2+27*v) ≤ B*200^h := by
    rw [lower]
    calc
      _ ≤ (5*200^h)*(2+27*v) := Nat.mul_le_mul_right _ lo
      _ = (5*(2+27*v))*200^h := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hibudget : 196609*product h (152+2187*v)*(152+2187*v) ≤ B*200^h := by
    rw [upper]
    calc
      _ ≤ (196609*product h (152+2187*r))*(16*B) := Nat.mul_le_mul_left _ (by omega)
      _ = B*(16*196609*product h (152+2187*r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hi
  have paidL := interval_of_product inv large below h _ (by omega) lobudget
  have paidU := interval_of_product inv large below h _ (by omega) hibudget
  have l := row 10 144 4 2 27 v (by decide) (by decide +kernel)
  have u := row 89 1296 4 152 2187 v (by decide) (by decide +kernel)
  change P B ↔ P (9*B-1)
  rw [form,show 9*(10+144*v)-1=89+1296*v by omega]
  exact ((move (j:=0) inv l).trans paidL).trans (((move (j:=0) inv u).trans paidU).symm)

theorem residual : StepOn Residual4 ↔ StepOn (fun B => Residual4 B ∧ ¬ ∃ h, Selected h B) := by
  constructor
  · intro original P inv B pos src guard below
    exact original P inv B pos src guard.1 below
  · intro remaining P inv B pos src guard below
    by_cases accepted : ∃ h, Selected h B
    · obtain ⟨h,hit⟩ := accepted
      exact selected_original inv h B hit below
    · exact remaining P inv B pos src ⟨guard,accepted⟩ below

#print axioms product_period
#print axioms selected_original
#print axioms residual
end CollatzConjecture.OneFamilySparseBinaryCharge
