import Collatz.Community.Ledger.OriginalSignedWallNestedChild
import Collatz.Community.Ledger.OriginalSignedWallChildGrade
import Collatz.Community.Ledger.OriginalSignedWallIteration
import Collatz.Community.Ledger.OriginalSignedWallIterationTariff
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/-!
Uniform ordinary representatives for the entire incoming stationary ray.
The source rank and source interval remain the original ones. Neither the
endpoint nor its intermediate arithmetic parents are assumed sparse/admitted.
This proves the stated long-run callbacks; shorter remaining runs are open.
-/


namespace CollatzConjecture.OriginalSignedWallUniformTerminalExit
open Function

def X (t : ℕ) := 5306122234+2^38*t
def F (t : ℕ) := 663265279+2^35*t
def E (t : ℕ) := 478630063+64*3^18*t

theorem lower_path (t : ℕ) : shortcutStep^[4] (X t)=shortcutStep (F t) := by
  have xform : X t=5306122234+2^4*(2^34*t) := by unfold X;ring
  have fform : F t=663265279+2^1*(2^34*t) := by unfold F;ring
  rw [xform,fform,shortcutIterate_add_pow]
  change _=shortcutStep^[1] (663265279+2^1*(2^34*t))
  rw [shortcutIterate_add_pow,
    show shortcutStep^[4] 5306122234=994897919 by decide +kernel,
    show shortcutSlope 4 5306122234=3 by decide +kernel,
    show shortcutStep^[1] 663265279=994897919 by decide +kernel,
    show shortcutSlope 1 663265279=3 by decide +kernel]

theorem upper_path (t : ℕ) :
    shortcutStep^[6] (E t)=shortcutStep^[38] (9*X t-1) := by
  have eform : E t=478630063+2^6*(3^18*t) := by unfold E;ring
  have xform : 9*X t-1=47755100105+2^38*(9*t) := by unfold X;omega
  rw [eform,xform,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[6] 478630063=1817298524 by decide +kernel,
    show shortcutSlope 6 478630063=243 by decide +kernel,
    show shortcutStep^[38] 47755100105=1817298524 by decide +kernel,
    show shortcutSlope 38 47755100105=10460353203 by decide +kernel]
  norm_num
  ring

theorem representative_bounds (t : ℕ) : 0<E t ∧ E t<F t ∧ F t<X t := by
  unfold E F X
  norm_num
  omega

theorem F_coordinate (t : ℕ) : 8*F t+2=X t := by unfold F X;ring

private theorem label_iterate {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (i n : ℕ) : P n↔P (shortcutStep^[i] n) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply'];exact ih.trans (hp _)

theorem representative_labels {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n))
    (t : ℕ) : (P (X t)↔P (F t)) ∧ (P (9*X t-1)↔P (E t)) := by
  have low:=label_iterate hp 4 (X t)
  rw [lower_path] at low
  have high:=label_iterate hp 6 (E t)
  rw [upper_path] at high
  exact ⟨low.trans (hp _).symm,(label_iterate hp 38 _).trans high.symm⟩

theorem run_target_shape {k c x : ℕ} (run : OriginalSignedWallIteration.Run k c x)
    (nonempty : 0<k) : ∃t,x=X t := by
  induction run with
  | zero => omega
  | @succ k c y x head tail ih =>
    cases k with
    | zero =>
      cases tail
      exact ⟨c/OriginalSignedWallIteration.Q,head.shape.2⟩
    | succ k => exact ih (by omega)

#print axioms lower_path
#print axioms upper_path
#print axioms representative_bounds
#print axioms representative_labels
#print axioms run_target_shape
end CollatzConjecture.OriginalSignedWallUniformTerminalExit


/-! Original-source interval payment for the raw incoming stationary ray.
The lower representative is F=(X-2)/8, and the ordinary upper representative
is smaller than F. Neither representative is assumed sparse or admitted.
These are sufficient budget bounds, not a claim of optimality for all proofs. -/
namespace CollatzConjecture.TerminalOriginalUniformPayment
open OriginalSignedWallIteration (A Q Run centered)
abbrev K : ℕ := 196609

private theorem geometric {k x y : ℕ} (run : Run k x y) (positive : 0 < k) :
    Q^k*y < A^k*x := by
  have rates := Nat.pow_lt_pow_left (by decide : A < Q) positive.ne'
  have sums : 7551629537*(Q^k*y)+1747985061190*Q^k =
      7551629537*(A^k*x)+1747985061190*A^k := calc
    _ = Q^k*centered y := by unfold centered; ring
    _ = A^k*centered x := run.balance
    _ = _ := by unfold centered; ring
  by_contra! bad
  have reversed := Nat.mul_le_mul_left 7551629537 bad
  have bias := Nat.mul_lt_mul_of_pos_left rates (by decide : 0 < 1747985061190)
  exact (ne_of_gt (add_lt_add_of_le_of_lt reversed bias)) sums

private theorem coefficient_base : K*A^374 < 8*Q^374 := by decide +kernel

/--374 effective contractions pay the exact one-eighth representative bill. -/
theorem coefficient {q : ℕ} (long : 374 ≤ q) : K*A^q < 8*Q^q := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le long
  calc K*A^(374+r) = (K*A^374)*A^r := by rw [pow_add]; ring
    _ < (8*Q^374)*A^r := Nat.mul_lt_mul_of_pos_right coefficient_base (by positivity)
    _ ≤ (8*Q^374)*Q^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : A ≤ Q) r)
    _ = 8*Q^(374+r) := by rw [pow_add]; ring

/-- Any actual geometric source bound of this length pays the representative
inside the original source budget, without an identity-priced intermediate. -/
theorem representative_paid {q B X F : ℕ} (long : 374 ≤ q)
    (geometry : Q^q*X < A^q*B) (coordinate : 8*F+2 = X) : K*F < B := by
  have tiny : 8*F < X := by omega
  have scaled : A^q*(K*X) < A^q*(8*B) := calc
    _ = (K*A^q)*X := by ring
    _ ≤ (8*Q^q)*X := Nat.mul_le_mul_right X (coefficient long).le
    _ = 8*(Q^q*X) := by ring
    _ < 8*(A^q*B) := Nat.mul_lt_mul_of_pos_left geometry (by decide)
    _ = _ := by ring
  have bound : K*X < 8*B := Nat.lt_of_mul_lt_mul_left scaled
  have bill : 8*(K*F) < K*X := calc
    _ = K*(8*F) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left tiny (by decide : 0 < K)
  exact Nat.lt_of_mul_lt_mul_left (bill.trans bound)

/-- At a stationary caller,374 repeated edges suffice under that caller's
own original interval budget. -/
theorem stationary_paid {k B X F : ℕ} (run : Run k B X) (long : 374 ≤ k)
    (coordinate : 8*F+2 = X) : K*F < B :=
  representative_paid long (geometric run (by omega)) coordinate

/-- The genuine first profile-ten contraction has its distinct intercept.
It counts once, so373 subsequent stationary repeats suffice at the original
caller. This never substitutes the terminal's budget for the caller's. -/
theorem first_paid {k B C X F : ℕ}
    (start : Q*C+3009986450758 = A*(B+6)) (run : Run k C X)
    (long : 373 ≤ k) (coordinate : 8*F+2 = X) : K*F < B := by
  have form : Q*C+1360719009094 = A*B := by
    rw [show 3009986450758=1360719009094+A*6 by decide +kernel,
      Nat.mul_add,←Nat.add_assoc] at start
    exact Nat.add_right_cancel start
  have decreases : Q*C < A*B := by rw [←form]; omega
  have g := geometric run (by omega : 0 < k)
  have total : Q^(k+1)*X < A^(k+1)*B := calc
    _ = Q*(Q^k*X) := by rw [pow_succ]; ring
    _ < Q*(A^k*C) := Nat.mul_lt_mul_of_pos_left g (by decide : 0 < Q)
    _ = A^k*(Q*C) := by ring
    _ < A^k*(A*B) := Nat.mul_lt_mul_of_pos_left decreases (by positivity)
    _ = _ := by rw [pow_succ]; ring
  exact representative_paid (by omega) total coordinate

#print axioms coefficient
#print axioms representative_paid
#print axioms stationary_paid
#print axioms first_paid
end CollatzConjecture.TerminalOriginalUniformPayment

namespace CollatzConjecture.OriginalSignedWallUniformTerminalExit
open OriginalSinglePairReduction (Coupled Invariant Q)
open OriginalSignedWallIteration (Run)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)

/-- Every stationary edge is a genuine ordinary coupling at the available
binary depth. Intermediate sparse membership is not an assumption. -/
theorem run_coupled {k c x : ℕ} (run : Run k c x)
    (start : 2^8 ∣ c+6) : Coupled c x := by
  revert start
  induction run with
  | zero =>
    intro _
    exact Or.inl ⟨⟨0,0,rfl⟩,⟨0,0,rfl⟩⟩
  | @succ k c y x head tail ih =>
    intro start
    obtain ⟨_,_,low,high⟩ := OriginalSignedWallNestedChild.edge start head
    have next : 2^8 ∣ y+6 :=
      (Nat.pow_dvd_pow 2 (by decide : 8≤16)).trans head.bounds.2.2.2.2.1
    have first : Coupled c y := Or.inr ⟨⟨4,42,low⟩,⟨8,46,high⟩⟩
    exact first.trans (ih next)

/-- The two actual terminal representatives are bought at the original
caller. The endpoint needs neither admission nor sparse membership. -/
theorem from_original_below {P : ℕ→Prop} (hp : Invariant P) {B : ℕ}
    (hit : S B) (t : ℕ) (paths : Coupled B (X t))
    (below : TriplingAgreementBelowWith V P B)
    (fee : 196609*F t≤B) : Q P B := by
  have atB : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse hit
  obtain ⟨ep,ef,fx⟩ := representative_bounds t
  have fp : 0<F t := ep.trans ef
  have feeE : 196609*E t≤B :=
    (Nat.mul_le_mul_left 196609 ef.le).trans fee
  have lf : P (F t)↔P 1 := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below fp
    (by change 196609*F t≤V B;rw [atB];exact fee)
  have le : P (E t)↔P 1 := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below ep
    (by change 196609*E t≤V B;rw [atB];exact feeE)
  obtain ⟨lower,upper⟩ := representative_labels hp t
  apply (paths.agreement hp).mpr
  exact (lower.trans lf).trans (upper.trans le).symm

/--374 stationary contractions suffice at that same caller's original
rank, including endpoints that have lost admission or sparse price. -/
theorem stationary_callback {P : ℕ→Prop} (hp : Invariant P) {k B x : ℕ}
    (hit : S B) (dyadic : 2^8 ∣ B+6) (run : Run k B x) (long : 374≤k)
    (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨t,rfl⟩ := run_target_shape run (by omega)
  have bill := TerminalOriginalUniformPayment.stationary_paid run long (F_coordinate t)
  exact from_original_below hp hit t (run_coupled run dyadic) below bill.le

/-- The actual first profile-ten child has sufficient binary precision
for every subsequent stationary ordinary edge. -/
theorem first_child_dyadic {B C : ℕ}
    (first : OriginalSignedWallSingleChild.SingleChild .profileTen B C) :
    2^8 ∣ C+6 := by
  have grade := OriginalSignedWallChildGrade.chart_grade first
  change (C+6).factorization 2=23 at grade
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : C+6≠0)).mpr
  rw [grade]
  decide

/--373 repeats after a genuine first child pay both terminal labels from
the original parent's Below. No intermediate or endpoint S assumption is used. -/
theorem first_callback {P : ℕ→Prop} (hp : Invariant P) {k B C x : ℕ}
    (hit : S B) (first : OriginalSignedWallSingleChild.SingleChild .profileTen B C)
    (run : Run k C x) (long : 373≤k)
    (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨t,rfl⟩ := run_target_shape run (by omega)
  have start : OriginalSignedWallIteration.Q*C+3009986450758=
      OriginalSignedWallIteration.A*(B+6) := first.equation
  have bill := TerminalOriginalUniformPayment.first_paid start run long (F_coordinate t)
  have paths := first.coupled.trans (run_coupled run (first_child_dyadic first))
  exact from_original_below hp hit t paths below bill.le

#print axioms run_coupled
#print axioms from_original_below
#print axioms stationary_callback
#print axioms first_child_dyadic
#print axioms first_callback
end CollatzConjecture.OriginalSignedWallUniformTerminalExit
