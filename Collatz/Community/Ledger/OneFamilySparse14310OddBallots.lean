import Collatz.Community.Ledger.OneFamilySparse14310SecondForms
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.OneFamilySparse14310OddBallots
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse14310SecondForms
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def factor (q n : ℕ) := if Even n then q else 3*q+1
def product (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, n => factor q n * product q h (shortcutStep n)
private theorem positive_step {z : ℕ} (hz : 0<z) : 0<shortcutStep z := by
  unfold shortcutStep
  split <;> rename_i par <;> simp only [Nat.even_iff] at par <;> omega

private theorem one_step {n q : ℕ} (large : q≤n) : (2*q)*shortcutStep n ≤ factor q n*n := by
  by_cases par : Even n
  · have eqn : 2*shortcutStep n=n := by unfold shortcutStep; rw [ite_eq_left par]; simp only [Nat.even_iff] at par; omega
    rw [factor,ite_eq_left par]
    calc
      _ = q*(2*shortcutStep n) := by ring
      _ ≤ q*n := by rw [eqn]
  · have eqn : 2*shortcutStep n=3*n+1 := by unfold shortcutStep; rw [ite_eq_right par]; simp only [Nat.even_iff] at par; omega
    rw [factor,ite_eq_right par]
    calc
      _ = q*(2*shortcutStep n) := by ring
      _ = 3*q*n+q := by rw [eqn]; ring
      _ ≤ 3*q*n+n := Nat.add_le_add_left large _
      _ = (3*q+1)*n := by ring

private theorem hit_or_bound (B q : ℕ) (large : 196609*q ≤ B) (h z : ℕ) (positive : 0<z) :
    (∃ a, 0<a ∧ 196609*a ≤ B ∧ ∃ t ≤ h, shortcutStep^[t] z = a) ∨
    (2*q)^h*shortcutStep^[h] z ≤ product q h z * z := by
  induction h generalizing z with
  | zero => right; simp [product]
  | succ h ih =>
    by_cases cheap : 196609*z ≤ B
    · exact Or.inl ⟨z,positive,cheap,0,Nat.zero_le _,rfl⟩
    have stepCap := one_step (n:=z) (q:=q) (by omega)
    rcases ih (shortcutStep z) (positive_step positive) with ⟨a,pa,fee,t,ht,eqn⟩ | tail
    · left
      exact ⟨a,pa,fee,t+1,Nat.succ_le_succ ht,by simpa only [Function.iterate_succ_apply] using eqn⟩
    · right
      rw [Function.iterate_succ_apply,product,pow_succ]
      calc
        (2*q)^h*(2*q)*shortcutStep^[h] (shortcutStep z) =
            (2*q)*((2*q)^h*shortcutStep^[h] (shortcutStep z)) := by ring
        _ ≤ (2*q)*(product q h (shortcutStep z)*shortcutStep z) := Nat.mul_le_mul_left _ tail
        _ = product q h (shortcutStep z)*((2*q)*shortcutStep z) := by ring
        _ ≤ product q h (shortcutStep z)*(factor q z*z) := Nat.mul_le_mul_left _ stepCap
        _ = factor q z*product q h (shortcutStep z)*z := by ring

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h z : ℕ, P z ↔ P (shortcutStep^[h] z)
  | 0, _ => Iff.rfl
  | h+1, z => by rw [Function.iterate_succ_apply]; exact (inv z).trans (along inv h _)

theorem interval_of_product {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B q : ℕ} (pq : 0<q) (large : 196609*q ≤ B) (below : TriplingAgreementBelowWith V P B)
    (h z : ℕ) (positive : 0<z) (small : 196609*product q h z*z ≤ B*(2*q)^h) : P z ↔ P 1 := by
  have minimum : B ≤ V B := by unfold V rank; split <;> omega
  have use (a t : ℕ) (pa : 0<a) (fee : 196609*a ≤ B) (eqn : shortcutStep^[t] z=a) :
      P z ↔ P 1 := by
    have paid := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pa (fee.trans minimum)
    exact (along inv t z).trans (eqn ▸ paid)
  rcases hit_or_bound B q large h z positive with ⟨a,pa,fee,t,_,eqn⟩ | bounded
  · exact use a t pa fee eqn
  · have cash : (2*q)^h*(196609*shortcutStep^[h] z) ≤ (2*q)^h*B := by
      calc
        _ = 196609*((2*q)^h*shortcutStep^[h] z) := by ring
        _ ≤ 196609*(product q h z*z) := Nat.mul_le_mul_left _ bounded
        _ = 196609*product q h z*z := by ring
        _ ≤ _ := small.trans (le_of_eq (Nat.mul_comm _ _))
    have pos (k : ℕ) : 0 < shortcutStep^[k] z := by
      induction k with
      | zero => exact positive
      | succ k ih => rw [Function.iterate_succ_apply']; exact positive_step ih
    exact use _ h (pos h) (Nat.le_of_mul_le_mul_left cash (by positivity)) rfl

def Cash (B z : ℕ) : Prop := ∃ q h : ℕ, 0<q ∧ 196609*q≤B ∧
  196609*product q h z*z≤B*(2*q)^h

theorem original (p : Phase) (mem : p∈phases) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (qbuyer p j))
    (first : Cash (qbuyer p j) (quotient p j)) (second : Cash (qbuyer p j) (other p.e (quotient p j))) :
    Q P (qbuyer p j) := by
  obtain ⟨q,h,pq,large,fee⟩ := first
  obtain ⟨r,k,pr,large',fee'⟩ := second
  have ok : Valid p := of_decide_eq_true (List.all_eq_true.mp all_valid p mem)
  have pos := (genuine_cost p ok j).1
  have pos' : 0<other p.e (quotient p j) := by unfold other; omega
  exact (OneFamilySparse14310SecondForms.original p mem j inv).mpr
    ((interval_of_product inv pq large below h _ pos fee).trans
    (interval_of_product inv pr large' below k _ pos' fee').symm)

def inPhase (p : Phase) (B : ℕ) := Row314CofactorCharge.reading 534757258 21 6 p.start (p.g+p.e+2) 0 B

theorem periods : phases.all (fun p => decide (p.period=2^(p.g+p.e+2)))=true := by decide +kernel

theorem decode (p : Phase) (mem : p∈phases) (u : ℕ) :
    inPhase p (OneFamilySparse14310Adjacent.buyer (3*u)) ↔ ∃ j, u=p.start+p.period*j := by
  have hp : p.period=2^(p.g+p.e+2) := of_decide_eq_true (List.all_eq_true.mp periods p mem)
  unfold inPhase
  rw [show OneFamilySparse14310Adjacent.buyer (3*u)=534757258+Row314CofactorCharge.stride 21 6*u by
    unfold OneFamilySparse14310Adjacent.buyer Row314CofactorCharge.stride; ring,
    Row314CofactorCharge.decode, hp]
  simp [Row314CofactorCharge.stride]

theorem charged_original (p : Phase) (mem : p∈phases) (u : ℕ)
    (reading : inPhase p (OneFamilySparse14310Adjacent.buyer (3*u)))
    (gates : ∀ j, u=p.start+p.period*j → Cash (qbuyer p j) (quotient p j) ∧
      Cash (qbuyer p j) (other p.e (quotient p j))) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (OneFamilySparse14310Adjacent.buyer (3*u))) :
    Q P (OneFamilySparse14310Adjacent.buyer (3*u)) := by
  obtain ⟨j,eqn⟩ := (decode p mem u).mp reading
  have ⟨first,second⟩ := gates j eqn
  subst u
  exact original p mem j inv below first second

#print axioms interval_of_product
#print axioms original
#print axioms decode
#print axioms charged_original
end CollatzConjecture.OneFamilySparse14310OddBallots
