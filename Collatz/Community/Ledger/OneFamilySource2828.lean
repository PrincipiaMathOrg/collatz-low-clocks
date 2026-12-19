import Collatz.Community.Ledger.OneFamily2828All
import Collatz.Community.Ledger.OneFamilySource2828Owners
namespace CollatzConjecture.OneFamilySource2828
open OneFamilySourcePathReduction (Live)


theorem original_incidence : Incidence :=
  OneFamilySourceClassifier.actual OneFamilySourceCandidate.accepts (by decide +kernel) OneFamily2828Special.all_pass

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (u : ℕ)
    (sel : u%59049≠52333 ∧ u%6561≠5958)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (buyer u)) :
    TriplingOneFamilySparseRequests.Q P (buyer u) :=
  pay_selected original_incidence inv u sel below

theorem residual (R : ℕ → Prop) : OneFamilyResidual.StepOn R ↔
    OneFamilyResidual.StepOn (fun c => R c ∧ ∀ u, Selected u → c≠buyer u) := by
  constructor
  · exact fun ready P inv c pc kept h low => ready P inv c pc kept h.1 low
  · intro remaining P inv c pos kept original below
    by_cases chart : ∃ u, Selected u ∧ c=buyer u
    · obtain ⟨u,sel,rfl⟩ := chart
      exact pay inv u sel below
    · exact remaining P inv c pos kept ⟨original,fun u sel eq => chart ⟨u,sel,eq⟩⟩ below

set_option maxRecDepth 8000
theorem retained_two : TriplingMersenneSupport.S 1057559914 :=
  OneFamilySourcePathReduction.kept_of_issued (issued_root 2) (by
    change TriplingOneFamilySparseRequests.drops 1549159 (1549159 : ℕ).size 1549159=false
    decide +kernel)

open TriplingShortAncestorResidual (search)
private theorem far_miss (B d x : ℕ)
    (far : 3^d*(B/196609+1) < 2^d*(x+1)) : search B d x = false := by
  induction d generalizing x with
  | zero =>
    change decide (0<x ∧ 196609*x≤B) = false
    simp only [pow_zero, one_mul] at far
    exact decide_eq_false (by omega)
  | succ d ih =>
    have unaff : ¬(0<x ∧ 196609*x≤B) := by
      intro hp
      have le : x+1 ≤ B/196609+1 := by omega
      have bad := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (d+1)) le
      omega
    change (decide (0<x ∧ 196609*x≤B) || search B d (2*x) ||
      (decide (x%3=2) && search B d ((2*x-1)/3))) = false
    have hf : 3*(3^d*(B/196609+1)) < 2^d*(2*(x+1)) := by
      convert far using 1 <;> rw [pow_succ] <;> ring
    have even : 3*(3^d*(B/196609+1)) < 3*(2^d*(2*x+1)) := by
      calc _ < _ := hf
           _ ≤ 2^d*(3*(2*x+1)) := Nat.mul_le_mul_left _ (by omega)
           _ = _ := by ring
    rw [decide_eq_false unaff, ih (2*x) (by omega)]
    by_cases e : x%3=2
    · have odd : 3*(3^d*(B/196609+1)) < 3*(2^d*((2*x-1)/3+1)) := by
        calc _ < _ := hf
             _ = _ := by rw [show 2*(x+1) = 3*((2*x-1)/3+1) by omega]; ring
      rw [ih ((2*x-1)/3) (by omega)]
      simp
    · rw [decide_eq_false e]
      rfl

set_option maxHeartbeats 2000000 in
theorem residual_two : TriplingFullHorizonResidual.Residual4 (buyer 2) := by
  let B : ℕ := 1057559914
  let k : ℕ := 7344166
  have choice : buyer 2 / 144 = k := by decide +kernel
  have bx : 10+144*k=B := by decide +kernel
  have ub : ResistantTwoBlockNative.forwardCheck B (9*B-1) = false := by decide +kernel
  have bank : TriplingExactWordDecision.bank B (6*B-1)=false := by decide +kernel
  have upper : search B (B.log2+1) (9*B-1)=false :=
    far_miss _ _ _ (by decide +kernel)
  have limited : TriplingSymmetricResidual.clock B = B.log2+1 := by decide +kernel
  have anc := TriplingShortAncestorResidual.reverse_search_eq B (9*B-1)
  rw [upper] at anc
  change TriplingFullHorizonResidual.test4 (buyer 2/144) = false
  rw [choice]
  change (((((_ || _) && (ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) ||
      TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1))) ||
      (_ && TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1))) ||
      (_ && search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (9*(10+144*k)-1))) ||
      (_ && search (10+144*k) ((10+144*k).log2+1) (9*(10+144*k)-1))) = false
  rw [bx,ub,bank,←anc,limited,upper]
  simp



#print axioms residual_two
#print axioms original_incidence
#print axioms pay
#print axioms residual
end CollatzConjecture.OneFamilySource2828
