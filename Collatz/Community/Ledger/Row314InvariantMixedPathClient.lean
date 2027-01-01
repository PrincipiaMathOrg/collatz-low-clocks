import Collatz.Community.Ledger.Row314InvariantMixedPath

namespace CollatzConjecture.Row314InvariantMixedPathClient
open Row314InvariantMixedPath (payers Low High)
open TriplingOneFamilySparseRequests (drops drops_mono)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)

private theorem drop_at_hit {m : ℕ} (large : 1 < m) (h x : ℕ)
    (hit : shortcutStep^[h] x=1) : drops m h x=true := by
  induction h generalizing x with
  | zero =>
    have eq : x=1 := hit
    subst x
    simp [drops,large]
  | succ h ih =>
    rw [Function.iterate_succ_apply] at hit
    simp only [drops,Bool.or_eq_true]
    exact Or.inr (ih _ hit)

private theorem uniform (N : ℕ) (roots : ∀ n, 0<n → n≤N → ReachesOne n) :
    ∃ H, ∀ m, 1 < m → m≤N → drops m H m=true := by
  induction N with
  | zero => exact ⟨0,fun _ h k => by omega⟩
  | succ N ih =>
    obtain ⟨H,prior⟩ := ih (fun k pk kn => roots k pk (by omega))
    obtain ⟨j,hit⟩ := (reachesOne_iff_shortcut (N+1)).mp (roots _ (by omega) le_rfl)
    refine ⟨max H j,?_⟩
    intro m large bound
    by_cases top : m=N+1
    · subst m
      exact drops_mono _ _ _ _ (Nat.le_max_right _ _) (drop_at_hit large j _ hit)
    · exact drops_mono _ _ _ _ (Nat.le_max_left _ _) (prior m large (by omega))

private theorem rooted_of_empty {N H : ℕ} {cut : ℕ → ℕ} (empty : payers N H cut=∅) :
    ∀ n, 0<n → n≤N → ReachesOne n := by
  intro n pn nn
  apply Row314InvariantMixedPath.rooted_through (H:=H) (cut:=cut) (N:=N) _ pn nn
  intro b hb
  simp [empty] at hb

/-- Exact finite-prefix test. The zero cutoff only checks original Sparse candidates
at their own possible first opposite and at one finite no-drop horizon. -/
theorem iff_zero_empty (N : ℕ) :
    (∀ n, 0<n → n≤N → ReachesOne n) ↔ ∃ H, payers N H (fun _ => 0)=∅ := by
  classical
  constructor
  · intro roots
    obtain ⟨H,allDrop⟩ := uniform N roots
    refine ⟨H,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro b hb
    obtain l|h := (Finset.mem_filter.mp (show b∈(Finset.range ((2^1029+196609)*N)).filter
      (fun c => Low N (fun _ => 0) c ∨ High N H (fun _ => 0) c) from hb)).2
    · obtain ⟨m,_,_,_,_,lt⟩ := l
      exact Nat.not_lt_zero _ lt
    · obtain ⟨m,pm,mn,_,⟨_,_,_,_,_,_,_,r,_,t,_,_,noDrop⟩,_⟩ := h
      rw [allDrop m pm mn] at noDrop
      exact Bool.noConfusion noDrop
  · rintro ⟨H,empty⟩
    exact rooted_of_empty empty

theorem iff_some_empty (N : ℕ) :
    (∀ n, 0<n → n≤N → ReachesOne n) ↔ ∃ H cut, payers N H cut=∅ := by
  constructor
  · intro h
    obtain ⟨H,e⟩ := (iff_zero_empty N).mp h
    exact ⟨H,fun _ => 0,e⟩
  · rintro ⟨H,cut,e⟩
    exact rooted_of_empty e

/-- Any exact issued Sparse buyer differs from the minimum by a whole 144-step
increment. The common least-opposite window bounds the number of those increments. -/
theorem issuer_gap {P : ℕ → Prop} {x s d m : ℕ} (p : Row314InvariantMinima.Pair P x s)
    (issued : S d) (order : s≤d) (window : m≤4*s-1) :
    ∃ j, d=s+144*j ∧ m+1+576*j≤4*d := by
  have ss := TriplingOneFamilySparseRequests.sparse_profile p.live
  have ds := TriplingOneFamilySparseRequests.sparse_profile issued
  have pos := p.sparse.fail.1
  refine ⟨d/144-s/144,?_,?_⟩ <;> omega

/-- A near issuer is exactly the attained Sparse minimizer and inherits its original Below. -/
theorem near_issuer {P : ℕ → Prop} {x s d m : ℕ} (p : Row314InvariantMinima.Pair P x s)
    (issued : S d) (order : s≤d) (window : m≤4*s-1) (near : 4*d ≤ m+576) :
    d=s ∧ TriplingAgreementBelowWith V P d := by
  obtain ⟨j,eqn,cap⟩ := issuer_gap p issued order window
  have eq : d=s := by omega
  exact ⟨eq,eq ▸ Row314InvariantMinima.below p.sparse⟩

#print axioms issuer_gap
#print axioms near_issuer
#print axioms iff_zero_empty
#print axioms iff_some_empty
end CollatzConjecture.Row314InvariantMixedPathClient
