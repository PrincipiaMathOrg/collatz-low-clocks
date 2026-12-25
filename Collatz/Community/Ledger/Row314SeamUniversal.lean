import Collatz.Community.Ledger.Row314Ray29Seam

namespace CollatzConjecture.Row314SeamUniversal

open Row314RayFirstFailureCriteria (Goals)
open Row314Ray29Seam (buyerIndex donorIndex frontier)
open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (run)

/-- A cofactor progression with arbitrary binary and ternary precision. -/
def parameter (a b v n : ℕ) := a + 2^b * 3^v * n

private theorem unit_step (x : ℕ) (hx : x%3 ≠ 0) : shortcutStep x % 3 ≠ 0 := by
  change (if Even x then x/2 else (3*x+1)/2) % 3 ≠ 0
  split_ifs with he <;> rw [Nat.even_iff] at he <;> omega

private theorem unit_iter (h x : ℕ) (hx : x%3 ≠ 0) : shortcutStep^[h] x % 3 ≠ 0 := by
  induction h with
  | zero => exact hx
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact unit_step _ ih

private theorem slope_power (h x : ℕ) : ∃ o : ℕ, shortcutSlope h x = 3^o := by
  induction h generalizing x with
  | zero => exact ⟨0,rfl⟩
  | succ h ih =>
    obtain ⟨o,ho⟩ := ih (shortcutStep x)
    change ∃ o : ℕ, (if Even x then 1 else 3)*shortcutSlope h (shortcutStep x) = 3^o
    by_cases he : Even x
    · exact ⟨o,by rw [ite_eq_left he,ho,one_mul]⟩
    · exact ⟨o+1,by rw [ite_eq_right he,ho,pow_succ]; exact Nat.mul_comm _ _⟩

/-- The first b shortcut steps remove the binary factor of the stride. -/
theorem mixed_chart (a b v : ℕ) :
    ∃ w : ℕ, ∀ n, shortcutStep^[b] (parameter a b v n) = shortcutStep^[b] a + 3^w*n := by
  obtain ⟨o,ho⟩ := slope_power b a
  refine ⟨o+v,?_⟩
  intro n
  change shortcutStep^[b] (a+2^b*3^v*n) = _
  rw [Nat.mul_assoc,shortcutIterate_add_pow,ho,pow_add,Nat.mul_assoc]

/-- Every ternary unit is a directed image on arbitrarily late parameters. -/
theorem mixed_hits (a b v : ℕ) (ha : a%3≠0) (y R : ℕ) (hy : y%3≠0) :
    ∃ n h : ℕ, R<n ∧ shortcutStep^[h] (parameter a b v n) = y := by
  obtain ⟨w,chart⟩ := mixed_chart a b v
  obtain ⟨s,n,hn,hit⟩ := Row314FourPortComponent.synchronized
    (fun (_ : Unit) n => parameter a b v n) b (shortcutStep^[b] a) w
    (fun _ n => chart n) (unit_iter b a ha) y R hy
  exact ⟨n,s+b,hn,hit ()⟩

/-- The original goals are equivalent to convergence on a single complete
positive affine ray with unit intercept and 2,3-smooth stride. -/
theorem goals_iff_mixed (a b v : ℕ) (ha : a%3≠0) :
    Goals ↔ ∀ n, ReachesOne (parameter a b v n) := by
  rw [Row314RayFirstFailureCriteria.goals_iff]
  constructor
  · intro all n
    apply all
    change 0<a+_
    omega
  · obtain ⟨w,chart⟩ := mixed_chart a b v
    exact Row314Ray29Ordinary.all_positive (parameter a b v) b (shortcutStep^[b] a) w
      chart (unit_iter b a ha) ReachesOne OneFamilyChainEndToEnd.reachesOne_shortcut_invariant

private theorem frontier_form (a b v n : ℕ) :
    frontier (buyerIndex (parameter a b v n)) =
    parameter (frontier (buyerIndex a)) (b+7) (v+63) n := by
  change 751455903314+446308403328*(228101993079521905336+3^43*(a+2^b*3^v*n)) =
    (751455903314+446308403328*(228101993079521905336+3^43*a))+2^(b+7)*3^(v+63)*n
  rw [pow_add,pow_add]
  ring

private theorem frontier_unit (a : ℕ) : frontier (buyerIndex a)%3≠0 := by
  change (751455903314+446308403328*(228101993079521905336+3^43*a))%3≠0
  omega

private theorem iterate_run (h n : ℕ) : run h n = shortcutStep^[h] n := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change CoefficientForms.shortcut (run h n) = _
    rw [ih,Function.iterate_succ_apply']
    change (if _%2=0 then _ else _) = (if Even _ then _ else _)
    simp only [Nat.even_iff]

private theorem physical_clocks (k : ℕ) :
    shortcutStep^[17] (ray29 (buyerIndex k)) = frontier (buyerIndex k) ∧
    shortcutStep^[85] (ray29 (donorIndex k)) = frontier (buyerIndex k) ∧
    shortcutStep^[85] (9*ray29 (donorIndex k)-1) = frontier (buyerIndex k) := by
  obtain ⟨lo,hi,bb⟩ := Row314Ray29Seam.clocks k
  exact ⟨(iterate_run _ _).symm.trans bb, (iterate_run _ _).symm.trans lo,
    (iterate_run _ _).symm.trans hi⟩

/-- Cofinal hits on three physical ports with the same cofactor and target.
The common continuation h starts at the actual 17/85-clock frontier. -/
theorem seam_hits (a b v y R : ℕ) (hy : y%3≠0) :
    ∃ n h : ℕ, R<n ∧
      shortcutStep^[h+17] (ray29 (buyerIndex (parameter a b v n)))=y ∧
      shortcutStep^[h+85] (ray29 (donorIndex (parameter a b v n)))=y ∧
      shortcutStep^[h+85] (9*ray29 (donorIndex (parameter a b v n))-1)=y := by
  obtain ⟨n,h,hn,hit⟩ := mixed_hits (frontier (buyerIndex a)) (b+7) (v+63)
    (frontier_unit a) y R hy
  rw [←frontier_form] at hit
  obtain ⟨bb,lo,hi⟩ := physical_clocks (parameter a b v n)
  exact ⟨n,h,hn,by rw [Function.iterate_add_apply,bb,hit],
    by rw [Function.iterate_add_apply,lo,hit],by rw [Function.iterate_add_apply,hi,hit]⟩

private theorem transport (x h : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant _)

/-- The common frontier on any mixed refinement is sufficient for the two goals. -/
theorem goals_iff_frontier (a b v : ℕ) :
    Goals ↔ ∀ n, ReachesOne (frontier (buyerIndex (parameter a b v n))) := by
  simp only [frontier_form]
  exact goals_iff_mixed _ _ _ (frontier_unit a)

theorem goals_iff_buyer_refinement (a b v : ℕ) :
    Goals ↔ ∀ n, ReachesOne (ray29 (buyerIndex (parameter a b v n))) :=
  (goals_iff_frontier a b v).trans (forall_congr' fun n => by
    rw [←(physical_clocks (parameter a b v n)).1]
    exact (transport _ _).symm)

theorem goals_iff_donor_refinement (a b v : ℕ) :
    Goals ↔ ∀ n, ReachesOne (ray29 (donorIndex (parameter a b v n))) :=
  (goals_iff_frontier a b v).trans (forall_congr' fun n => by
    rw [←(physical_clocks (parameter a b v n)).2.1]
    exact (transport _ _).symm)

theorem goals_iff_donor_upper_refinement (a b v : ℕ) :
    Goals ↔ ∀ n, ReachesOne (9*ray29 (donorIndex (parameter a b v n))-1) :=
  (goals_iff_frontier a b v).trans (forall_congr' fun n => by
    rw [←(physical_clocks (parameter a b v n)).2.2]
    exact (transport _ _).symm)

theorem goals_iff_buyer : Goals ↔ ∀ n, ReachesOne (ray29 (buyerIndex n)) := by
  simpa only [parameter,pow_zero,one_mul,zero_add] using goals_iff_buyer_refinement 0 0 0

theorem goals_iff_donor : Goals ↔ ∀ n, ReachesOne (ray29 (donorIndex n)) := by
  simpa only [parameter,pow_zero,one_mul,zero_add] using goals_iff_donor_refinement 0 0 0

/-- A failure of the original goals would recur jointly on arbitrarily large
matching buyer and donor parameters inside every mixed cofactor class. -/
theorem failure_copies (failure : ¬Goals) (a b v R : ℕ) :
    ∃ n : ℕ, R<n ∧
      ¬ReachesOne (ray29 (buyerIndex (parameter a b v n))) ∧
      ¬ReachesOne (ray29 (donorIndex (parameter a b v n))) ∧
      ¬ReachesOne (9*ray29 (donorIndex (parameter a b v n))-1) := by
  have absent := mt (goals_iff_mixed 1 0 1 (by decide)).mpr failure
  obtain ⟨z,hz⟩ := Classical.not_forall.mp absent
  let y := parameter 1 0 1 z
  have hy : y%3≠0 := by change (1+1*3*z)%3≠0; omega
  obtain ⟨n,h,hn,buyer,donor,upper⟩ := seam_hits a b v y R hy
  refine ⟨n,hn,?_,?_,?_⟩
  · exact mt ((transport _ (h+17)).trans (buyer ▸ Iff.rfl)).mp hz
  · exact mt ((transport _ (h+85)).trans (donor ▸ Iff.rfl)).mp hz
  · exact mt ((transport _ (h+85)).trans (upper ▸ Iff.rfl)).mp hz

#print axioms failure_copies
#print axioms mixed_chart
#print axioms mixed_hits
#print axioms goals_iff_mixed
#print axioms seam_hits
#print axioms goals_iff_frontier
#print axioms goals_iff_buyer_refinement
#print axioms goals_iff_donor_refinement
#print axioms goals_iff_donor_upper_refinement
#print axioms goals_iff_buyer
#print axioms goals_iff_donor
end CollatzConjecture.Row314SeamUniversal
