import Collatz.Community.Ledger.OneFamilyCommonForwardDrops
import Collatz.Community.Ledger.OneFamilySparseBuyerReturn
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparsePaperGaps
open TriplingOneFamilySparseRequests (RequestRay parent source drops sparse_iff)
open TriplingMersenneSupport (paperRequests S)
open OneFamilySparseBuyerReturn (Defect)

private theorem grid (rows : List RequestRay)
    (hp : ∀ q ∈ rows, 0 < q.parentStride) :
    ∃ F B : ℕ, 0 < F ∧ ∀ q ∈ rows, q.parentBase ≤ B ∧ q.parentStride ∣ F := by
  induction rows with
  | nil => exact ⟨1, 0, by decide, by simp⟩
  | cons q rest ih =>
    obtain ⟨F, B, pos, data⟩ := ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))
    refine ⟨q.parentStride*F, max q.parentBase B,
      Nat.mul_pos (hp q List.mem_cons_self) pos, ?_⟩
    intro p pm
    rcases List.mem_cons.mp pm with eq | tail
    · subst p
      exact ⟨le_max_left _ _, ⟨F,rfl⟩⟩
    · obtain ⟨base, div⟩ := data p tail
      exact ⟨base.trans (le_max_right _ _), dvd_mul_of_dvd_right div _⟩

private def form (B F r : ℕ) (q : RequestRay) : ℕ × ℕ :=
  (source q ((B+r-q.parentBase)/q.parentStride), q.sourceStride*(F/q.parentStride))

private theorem issuer (q : RequestRay) {B F r x t : ℕ}
    (pos : 0 < q.parentStride) (base : q.parentBase ≤ B) (div : q.parentStride ∣ F)
    (atBuyer : parent q t = B + F*x + r) :
    source q t = (form B F r q).1 + (form B F r q).2*x := by
  have prod : q.parentStride*(F/q.parentStride)=F := Nat.mul_div_cancel' div
  have index : q.parentStride*t = B+r-q.parentBase + q.parentStride*((F/q.parentStride)*x) := by
    rw [← Nat.mul_assoc, prod]
    unfold parent at atBuyer
    omega
  have divided := congrArg (fun k => k/q.parentStride) index
  rw [Nat.mul_div_cancel_left _ pos, Nat.mul_comm q.parentStride ((F/q.parentStride)*x),
      Nat.add_mul_div_right _ _ pos] at divided
  unfold form source
  rw [divided]
  ring

private theorem drops_by_time (s f i : ℕ) (within : i ≤ f) (x : ℕ)
    (pos : 0 < shortcutStep^[i] x) (less : shortcutStep^[i] x < s) : drops s f x = true := by
  apply TriplingOneFamilySparseRequests.drops_mono s f i x within
  clear within
  induction i generalizing x with
  | zero => simpa [drops] using And.intro pos less
  | succ i ih =>
    simp only [drops, Bool.or_eq_true]
    refine Or.inr (ih (shortcutStep x) ?_ ?_)
    · simpa only [Function.iterate_succ_apply] using pos
    · simpa only [Function.iterate_succ_apply] using less

/-- All widths occur periodically as consecutive gaps in the genuine paper Sparse buyers. -/
theorem periodic (K : ℕ) : ∃ a d : ℕ, 0 < d ∧ ∀ j r, r ≤ K → ¬ S (a+d*j+r) := by
  have strides : ∀ q ∈ paperRequests, 0 < q.parentStride ∧ 0 < q.sourceStride := by
    intro q mem
    have certified := List.all_eq_true.mp OneFamilyPaperRequestBounds.paper_checked q mem
    simp only [TriplingOneFamilySparseRequests.rayOK,decide_eq_true_eq] at certified
    obtain ⟨p, _, _, _, _, bound⟩ := certified
    exact ⟨p, by omega⟩
  obtain ⟨F,B,fp,data⟩ := grid paperRequests (fun q mem => (strides q mem).1)
  let forms := (List.range (K+1)).flatMap (fun r => paperRequests.map (form B F r))
  have pos : ∀ p ∈ forms, 0 < p.2 := by
    intro p mem
    obtain ⟨r, _, sub⟩ := List.mem_flatMap.mp mem
    obtain ⟨q, live, rfl⟩ := List.mem_map.mp sub
    have eqn : q.parentStride*(F/q.parentStride)=F := Nat.mul_div_cancel' (data q live).2
    have right : 0 < F/q.parentStride := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, Nat.mul_zero] at eqn
      exact (Nat.ne_of_gt fp) eqn.symm
    exact Nat.mul_pos (strides q live).2 right
  obtain ⟨z,H,allDrops⟩ := OneFamilyCommonForwardDrops.common forms pos
  refine ⟨B+F*z,F*(2^H),Nat.mul_pos fp (by positivity),?_⟩
  intro j r within hit
  obtain ⟨q, mem, t, stride, owned, _, survives⟩ := sparse_iff.mp hit
  have member : form B F r q ∈ forms := List.mem_flatMap.mpr
    ⟨r,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨q,mem,rfl⟩⟩
  obtain ⟨i,lt⟩ := allDrops _ member
  have atBuyer : parent q t = B+F*(z+2^H*j)+r := by rw [owned]; ring
  have eqn := issuer q stride (data q mem).1 (data q mem).2 atBuyer
  have clocks := lt j
  rw [← eqn] at clocks
  have contradiction := drops_by_time _ _ _ clocks.1 _ clocks.2.1 clocks.2.2
  rw [survives] at contradiction
  cases contradiction

/-- Positions of these gaps are unbounded at each finite width. -/
theorem gaps (K A : ℕ) : ∃ L : ℕ, A < L ∧ ∀ c, L ≤ c → c ≤ L+K → ¬ S c := by
  obtain ⟨a,d,pos,off⟩ := periodic K
  exact OneFamilySparseBuyerReturn.periodic_gaps a d K pos off A

/-- Same-predicate bounded forward returns plus settlement through U suffice on the original buyers. -/
theorem original (U K : ℕ)
    (move : ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
       ∀ b, Defect P b → U < b → ∃ c, Defect P c ∧ b < c ∧ c ≤ b+K)
    (small : ∀ b, 0 < b → S b → TriplingFullHorizonResidual.Residual4 b → b ≤ U →
      OriginalSparseFirstFailure.Callback b) :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ∧
      ∀ n, 0 < n → ReachesOne n :=
  OneFamilySparseBuyerReturn.original U K (gaps K) move small

#print axioms periodic
#print axioms gaps
#print axioms original
end CollatzConjecture.OneFamilySparsePaperGaps
