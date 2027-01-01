import Collatz.Community.Ledger.SparseTernaryCheckerObstruction
import Collatz.Community.Ledger.OneFamilyTernaryGateReturn
import Collatz.Community.Ledger.OneFamilyResidual

/-! Reprice each gate actually used by an accepted affine certificate at the
original sparse rank of the given input. The ordinary checker still supplies
the uniform affine identities and numerical label bounds. -/
namespace CollatzConjecture.NativeTernaryReceipt

open OneFamilyTernaryGateReturn OneFamilyChainEndToEnd
private theorem parent_value (j : ℕ × ℕ) (t : ℕ) : val (gateLo j) t = 10 + 144 * val j t := by
  unfold val gateLo; simp only; ring

private theorem upper_value (j : ℕ × ℕ) (t : ℕ) : val (gateHi j) t = 9 * (10 + 144 * val j t) - 1 := by
  unfold val gateHi; simp only
  have e : 1296 * j.2 * t = 1296 * (j.2 * t) := by ring
  rw [e]
  generalize j.2 * t = m
  omega

private theorem label_of_paid {P : ℕ → Prop} {k x : ℕ × ℕ} (t : ℕ)
    (lab : ∀ x, 0 < x → 196609 * x ≤ 10 + 144 * val k t → (P x ↔ P 1))
    (h : isPaid k x) : P (val x t) ↔ P 1 := by
  obtain ⟨h0, h1, h2⟩ := h
  apply lab
  · unfold val; omega
  · unfold val
    have a := Nat.mul_le_mul_right t h2
    have e1 : 196609 * x.2 * t = 196609 * (x.2 * t) := by ring
    have e2 : 144 * k.2 * t = 144 * (k.2 * t) := by ring
    rw [e1, e2] at a
    generalize x.2 * t = m at a ⊢
    generalize k.2 * t = w at a ⊢
    omega

/-- Only a gate move purchases a comparison. -/
def moveAffordable (B t : Nat) : Move → Prop
  | .up j | .down j => V (10 + 144 * val j t) < V B
  | _ => True

def Affordable (B t : Nat) (ms : List Move) : Prop :=
  ∀ m ∈ ms, moveAffordable B t m

private theorem one_move {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : Nat × Nat) (t : Nat)
    (below : TriplingAgreementBelowWith V P (10+144*val k t))
    (lab : ∀ x, 0<x → 196609*x ≤ 10+144*val k t → (P x ↔ P 1))
    {x y : Nat × Nat} {m : Move} (aff : moveAffordable (10+144*val k t) t m)
    (hs : stepM k x m = some y) : P (val x t) ↔ P (val y t) := by
  cases m with
  | fwd n z =>
    simp only [stepM] at hs
    split at hs
    next h =>
      cases hs
      rw [← walk_sound n h t]
      exact label_iterate hp n _
    next => contradiction
  | back n z =>
    simp only [stepM] at hs
    split at hs
    next h =>
      cases hs
      rw [← walk_sound n h t]
      exact (label_iterate hp n _).symm
    next => contradiction
  | up j =>
    simp only [stepM] at hs
    split at hs
    next h =>
      cases hs
      rw [h.1,parent_value,upper_value]
      exact below _ (by omega) (by omega) aff
    next => contradiction
  | down j =>
    simp only [stepM] at hs
    split at hs
    next h =>
      cases hs
      rw [h.1,upper_value,parent_value]
      exact (below _ (by omega) (by omega) aff).symm
    next => contradiction
  | paid z =>
    simp only [stepM] at hs
    split at hs
    next h =>
      cases hs
      exact (label_of_paid t lab h.1).trans (label_of_paid t lab h.2).symm
    next => contradiction

private theorem native_run {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : Nat × Nat) (t : Nat)
    (below : TriplingAgreementBelowWith V P (10+144*val k t))
    (lab : ∀ x, 0<x → 196609*x ≤ 10+144*val k t → (P x ↔ P 1))
    (ms : List Move) (af : Affordable (10+144*val k t) t ms)
    {x y : Nat × Nat} (hs : run k ms x = some y) : P (val x t) ↔ P (val y t) := by
  induction ms generalizing x with
  | nil =>
    have hxy : x = y := by simpa [run] using hs
    rw [hxy]
  | cons m ms ih =>
    change (stepM k x m).bind (run k ms) = some y at hs
    cases hz : stepM k x m with
    | none => simp [hz] at hs
    | some z =>
      have htail : run k ms z = some y := by simpa [hz] using hs
      have hf : moveAffordable (10+144*val k t) t m := af m (by simp)
      have hr : Affordable (10+144*val k t) t ms :=
        fun a ha => af a (List.mem_cons_of_mem m ha)
      exact (one_move hp k t below lab hf hz).trans (ih hr htail)

/-- An accepted certificate under the original sparse wallet, at the scalar input t.
No price hypothesis is required for gates absent from the list. -/
theorem native_comparison {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : Nat × Nat) (t : Nat) (ms : List Move)
    (hs : run k ms (gateLo k) = some (gateHi k))
    (af : Affordable (10+144*val k t) t ms)
    (sparse : TriplingMersenneSupport.S (10+144*val k t))
    (below : TriplingAgreementBelowWith V P (10+144*val k t)) :
    TriplingOneFamilySparseRequests.Q P (10+144*val k t) := by
  have hV : V (10+144*val k t) = 10+144*val k t :=
    TriplingOneFamilySparseRequests.rank_at_sparse sparse
  have lab (x : Nat) (hx : 0<x) (hcash : 196609*x ≤ 10+144*val k t) : P x ↔ P 1 := by
    apply TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below hx
    change 196609*x ≤ V (10+144*val k t)
    rwa [hV]
  have h := native_run hp k t below lab ms af hs
  rwa [parent_value,upper_value] at h

/-- The canonical whole ternary ball and evaluation cofactor are recovered from k. -/
def Receipted (B : Nat) : Prop :=
  ∃ a d ms, B = 10+144*a ∧
    run (a % 3^d, 3^d) ms (gateLo (a % 3^d,3^d)) = some (gateHi (a % 3^d,3^d)) ∧
    Affordable B (a / 3^d) ms

def Residual (B : Nat) : Prop := ¬ Receipted B

theorem off_residual : OneFamilyResidual.StepOn (fun B => ¬ Residual B) := by
  intro P hp B _ hS h below
  have hrec : Receipted B := Classical.not_not.mp h
  obtain ⟨a,d,ms,rfl,hr,ha⟩ := hrec
  let k := (a % 3^d, 3^d)
  have hval : val k (a / 3^d) = a := Nat.mod_add_div a (3^d)
  have he := native_comparison hp k (a / 3^d) ms hr
  rw [hval] at he
  exact he ha hS below

theorem residual_iff :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual :=
  OneFamilyResidual.collatz_iff_stepOn_residual off_residual

#print axioms native_comparison
#print axioms residual_iff

end CollatzConjecture.NativeTernaryReceipt

namespace CollatzConjecture.NativeTernaryReceipt
open OneFamilyTernaryGateReturn

/-- Every parent on the gate-free cert49 progression has an original-wallet receipt. -/
theorem cert49_receipted (t : Nat) :
    Receipted (10 + 144 * (1682958084786444978 + 4052555153018976267 * t)) := by
  let a := 1682958084786444978 + 4052555153018976267 * t
  have hm : a % 3^39 = 1682958084786444978 := by
    change (1682958084786444978 + 4052555153018976267 * t) % 4052555153018976267 = _
    omega
  refine ⟨a,39,cert49,rfl,?_,?_⟩
  · rw [hm]
    exact cert49_ok
  · intro m hm'
    simp only [cert49, List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl | rfl | rfl | rfl <;> trivial

#print axioms cert49_receipted
end CollatzConjecture.NativeTernaryReceipt

namespace CollatzConjecture.NativeTernaryReceipt

/-- Arbitrarily large actual sparse parents in the gate-free column, with
any additional dyadic precision at the known sparse center. -/
theorem cofinal_native_receipts (h M : Nat) : ∃ k, M < k ∧
    TriplingMersenneSupport.S (10+144*k) ∧ 2^h ∣ 27*k+2 ∧ Receipted (10+144*k) := by
  obtain ⟨k,t,hk,he,hd,hS⟩ := TernaryCofinality.sparse_mixed_cofinal 39 1682958084786444978 h M
  refine ⟨k,hk,hS,hd,?_⟩
  rw [he]
  exact cert49_receipted t

/-- The residual really does contain an actual sparse parent. -/
theorem sparse_residual_at_154 : TriplingMersenneSupport.S 154 ∧ Residual 154 := by
  obtain ⟨hs,hn⟩ := TernaryCheckerProjection.no_certificate_at_one
  refine ⟨hs,?_⟩
  rintro ⟨a,d,ms,eq,hr,_⟩
  have ha : a = 1 := by omega
  subst a
  exact hn d ⟨ms,hr⟩

#print axioms cofinal_native_receipts
#print axioms sparse_residual_at_154
end CollatzConjecture.NativeTernaryReceipt
