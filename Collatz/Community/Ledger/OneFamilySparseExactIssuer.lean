import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OriginalSparseSharpSourcePrice

/-! The least positive failure itself issues a separating request in the original
fourth residual. The price cap comes from the physical row at its true cofactor. -/

namespace CollatzConjecture.OneFamilySparseExactIssuer

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (paperRequests S)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual
open private HasWalletLabel labels_of_old label_of_search from
  Collatz.Community.Ledger.TriplingFullHorizonResidual

/-- Off the fourth residual, each physical arm has an independent payable
anchor. Smaller-rootedness supplies both labels even without Below at B. -/
theorem residual_of_local_separation {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {m B : ℕ}
    (prior : ∀ y, 0 < y → y < m → P y) (hit : S B)
    (cap : B < 196609*m) (diff : ¬Q P B) : Residual4 B := by
  by_contra outside
  let k := B / 144
  have profile := sparse_profile (fuel := Nat.size) (rays := paperRequests) hit
  have form : B = 10+144*k := by dsimp [k]; omega
  have accept : test4 k = true := by
    cases flag : test4 k with
    | false => exact False.elim (outside flag)
    | true => rfl
  have both : HasWalletLabel P B B ∧ HasWalletLabel P B (9*B-1) := by
    rw [form]
    obtain old|full := Bool.or_eq_true_iff.mp accept
    · exact labels_of_old inv old
    · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp full
      exact ⟨label_of_search inv lo,label_of_search inv hi⟩
  obtain ⟨⟨y,py,payY,lo⟩,⟨z,pz,payZ,hi⟩⟩ := both
  exact diff ⟨fun _ => hi.mpr (prior z pz (by omega)),
               fun _ => lo.mpr (prior y py (by omega))⟩

/-- Every least positive failure originates a separating request at the same
ordinary input. The returned physical buyer is already in Residual4. -/
theorem request_at_least_failure {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (one : P 1)
    {m : ℕ} (pm : 0 < m) (bad : ¬P m) (prior : ∀ y, 0 < y → y < m → P y) :
    ∃ r ∈ paperRequests, ∃ t, source r t = m ∧
      (∀ h, drops m h m = false) ∧
      let B := parent r t
      0 < B ∧ S B ∧ Residual4 B ∧ V B = B ∧ B < 196609*m ∧
      B ≤ 196608*m+212362 ∧ ¬Q P B := by
  classical
  have large : 1 < m := by
    by_contra! h
    have eq : m=1 := by omega
    exact bad (eq ▸ one)
  have never (h : ℕ) : drops m h m=false := by
    cases flag : drops m h m with
    | false => rfl
    | true =>
      obtain ⟨y,py,lower,same⟩ := drops_sound inv m h m flag
      exact False.elim (bad (same.mpr (prior y py lower)))
  have sep : ∃ r ∈ paperRequests, ∃ t, source r t=m ∧ ¬ Q P (parent r t) := by
    by_contra no
    obtain ⟨y,py,lower,same⟩ := OneFamilyPaperSourceRule.sourceRule_paperRequests P inv m large (by
      intro r mem t eq
      by_contra problem
      exact no ⟨r,mem,t,eq,problem⟩)
    exact bad (same.mpr (prior y py lower))
  obtain ⟨r,mem,t,eq,fail⟩ := sep
  obtain ⟨stride,allBounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
  obtain ⟨pos,profile,price⟩ := allBounds t
  rw [eq] at price
  have hit : S (parent r t) := sparse_of_request mem stride profile (eq ▸ never (Nat.size m))
  have sharp := OriginalSparseSharpSourcePrice.paper_affine_bound mem t
  rw [eq] at sharp
  exact ⟨r,mem,t,eq,never,pos,hit,residual_of_local_separation inv prior hit price fail,
    rank_at_sparse hit,price,sharp,fail⟩

theorem request_from_missing_through {Z : ℕ}
    (missing : ∃ n, 0 < n ∧ n ≤ Z ∧ ¬ReachesOne n) :
    ∃ m, 0 < m ∧ m ≤ Z ∧ ¬ReachesOne m ∧
      (∀ y, 0 < y → y < m → ReachesOne y) ∧
      ∃ r ∈ paperRequests, ∃ t, source r t = m ∧
        (∀ h, drops m h m=false) ∧
        let B := parent r t
        0 < B ∧ S B ∧ Residual4 B ∧ V B=B ∧ B<196609*m ∧
        B≤196608*m+212362 ∧ ¬Q ReachesOne B := by
  classical
  obtain ⟨n,pn,bound,failed⟩ := missing
  have ex : ∃ y, 0 < y ∧ ¬ReachesOne y := ⟨n,pn,failed⟩
  let m := Nat.find ex
  obtain ⟨pm,bad⟩ := Nat.find_spec ex
  have cap : m ≤ Z := (Nat.find_min' ex ⟨pn,failed⟩).trans bound
  have prior (y : ℕ) (py : 0 < y) (lt : y < m) : ReachesOne y := by
    by_contra fail
    exact Nat.find_min ex lt ⟨py,fail⟩
  exact ⟨m,pm,cap,bad,prior,request_at_least_failure
    OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    (show ReachesOne 1 from ⟨0,rfl⟩) pm bad prior⟩

/-- The source prefix also gives Below at this same separating buyer whenever
the previous possible Sparse parent has its 4*d-1 representative below m. -/
theorem below_at_near_issuer {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {m B : ℕ}
    (prior : ∀ y, 0 < y → y < m → P y) (hit : S B)
    (cap : B < 196609*m) (near : 4*B ≤ m+576) :
    TriplingAgreementBelowWith V P B := by
  intro d pd _ cheaper
  have rB : V B=B := rank_at_sparse hit
  rw [rB] at cheaper
  by_cases sd : S d
  · have rd : V d=d := rank_at_sparse sd
    rw [rd] at cheaper
    have bmod := sparse_profile (fuel := Nat.size) (rays := paperRequests) hit
    have dmod := sparse_profile (fuel := Nat.size) (rays := paperRequests) sd
    have sep : d+144 ≤ B := by omega
    have small := prior d pd (by omega : d < m)
    have rep := prior (4*d-1) (by omega) (by omega)
    have f : shortcutStep (4*d-1) = 6*d-1 := by
      rw [shortcutStep,ite_eq_right (fun h => by have := Nat.even_iff.mp h; omega)]
      omega
    have g : shortcutStep (6*d-1) = 9*d-1 := by
      rw [shortcutStep,ite_eq_right (fun h => by have := Nat.even_iff.mp h; omega)]
      omega
    have l := inv (4*d-1)
    have u := inv (6*d-1)
    rw [f] at l
    rw [g] at u
    exact ⟨fun _ => (l.trans u).mp rep,fun _ => small⟩
  · have rd : V d=9*196609*d := by
      unfold V rank
      exact ite_eq_right sd
    rw [rd] at cheaper
    exact ⟨fun _ => prior _ (by omega) (by omega),fun _ => prior d pd (by omega)⟩

#print axioms below_at_near_issuer
#print axioms residual_of_local_separation
#print axioms request_at_least_failure
#print axioms request_from_missing_through
end CollatzConjecture.OneFamilySparseExactIssuer
