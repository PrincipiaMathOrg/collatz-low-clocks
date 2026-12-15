import Collatz.Community.Ledger.OneFamilyRowThreeRetainedVisitor

namespace CollatzConjecture.OneFamilyDoubleVisitorReturn
open Function OneFamilyRetainedSource
open private run safe from Collatz.Community.Ledger.OneFamilyRowThreeRetainedVisitor
open private Prefix prefix_ge survives row_member row_term from Collatz.Community.Ledger.OneFamilyCofinalRetainedSource
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

private def n (r : ℕ) := SparseOwnerReturns.source (53135+59049*(1208+2187*r))
private def v (r : ℕ) := 4489636623772414297720395163647 + 8122124597751379983613154033664*r
private def z (r : ℕ) := 4729822945208798601713667332895 + 8556641551540548460102746636288*r
private def endpoint (r : ℕ) := 17082221780342029685642103689885 + 30903154382632612361920641803529*r

private theorem n_form (r : ℕ) :
    n r = 6150638561521990320468070863519 + 11127014709364209671669544910848*r := by
  dsimp [n,SparseOwnerReturns.source]
  ring

private theorem clocks (r : ℕ) :
    shortcutStep^[98] (z r) = endpoint r ∧ shortcutStep^[90] (v r) = endpoint r ∧
    shortcutStep^[54] (n r) = endpoint r := by
  rw [n_form]
  unfold z v endpoint
  exact ⟨run 98 _ _ _ _ r (by decide +kernel) (by decide +kernel) (by decide +kernel),
         run 90 _ _ _ _ r (by decide +kernel) (by decide +kernel) (by decide +kernel),
         run 54 _ _ _ _ r (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

private theorem row_start_live (r : ℕ) (alive : live (n r)) : live (z r) := by
  have earlier : z r ≤ n r := by rw [n_form]; dsimp [z]; omega
  have pos : 0 < n r := by rw [n_form]; omega
  have size : Nat.size (z r) ≤ Nat.size (n r) :=
    Nat.size_le.mpr (earlier.trans_lt (Nat.size_le.mp (le_refl _)))
  have geometry : Prefix 98 4729822945208798601713667332895 8556641551540548460102746636288 :=
    by decide +kernel
  apply survives
  intro i hi
  by_cases early : i ≤ 98
  · exact prefix_ge geometry r i early
  · let k := i-98
    have clock : i=k+98 := by dsimp [k]; omega
    have within : k+54 ≤ Nat.size (n r) := by dsimp [k]; omega
    have lower := safe (n r) (Nat.size (n r)) (n r) pos alive (k+54) within
    rw [iterate_add_apply,(clocks r).2.2] at lower
    rw [clock,iterate_add_apply,(clocks r).1]
    exact earlier.trans lower

private theorem live_donor (r : ℕ) (alive : live (n r)) :
    0<v r ∧ v r<n r ∧ Keep (v r) ∧ shortcutStep^[90] (v r)=shortcutStep^[54] (n r) := by
  have row := row_start_live r alive
  have kept : Keep (v r) := by
    let t := 342145757031886472924889128 + 618970019642690137449562112*r
    refine Or.inr (Or.inr ⟨(28347,3399,3456),row_member,26031,13122,row_term,t,?_,?_,?_⟩)
    · dsimp [t,v]; omega
    · change live (27423+13824*t)
      rwa [show 27423+13824*t=z r by dsimp [z,t]; omega]
    · dsimp [start,stride,t,v]; omega
  exact ⟨by dsimp [v]; omega, by rw [n_form]; dsimp [v]; omega, kept,
    (clocks r).2.1.trans (clocks r).2.2.symm⟩

/-- The original retained induction hypothesis labels the owner on the entire progression. -/
theorem source_label {P : ℕ → Prop} (hp : ∀ x : ℕ, P x ↔ P (shortcutStep x)) (r : ℕ)
    (earlier : ∀ y : ℕ, 0 < y →
      y < SparseOwnerReturns.source (53135+59049*(1208+2187*r)) →
      OneFamilyRetainedSource.Keep y → (P y ↔ P 1)) :
    P (SparseOwnerReturns.source (53135+59049*(1208+2187*r))) ↔ P 1 := by
  let n := SparseOwnerReturns.source (53135+59049*(1208+2187*r))
  by_cases alive : OneFamilyRetainedSource.live n
  · obtain ⟨positive, smaller, kept, meet⟩ := live_donor r alive
    have meeting : shortcutStep^[90] (v r) = shortcutStep^[54] n := meet
    have fromOwner := OneFamilyChainEndToEnd.label_iterate hp 54 n
    rw [← meeting] at fromOwner
    exact fromOwner.trans ((OneFamilyChainEndToEnd.label_iterate hp 90 (v r)).symm.trans
      (earlier _ positive smaller kept))
  · have drop : TriplingOneFamilySparseRequests.drops n (Nat.size n) n = true := by
      unfold OneFamilyRetainedSource.live at alive
      simpa using alive
    have odd : n % 2 = 1 := by
      dsimp [n, SparseOwnerReturns.source]
      omega
    obtain ⟨y, positive, smaller, unit, lab⟩ := OneFamilyRetainedSource.odd_drop hp odd drop
    exact lab.trans (earlier y positive smaller (Or.inr (Or.inl unit)))

#print axioms source_label
end CollatzConjecture.OneFamilyDoubleVisitorReturn
