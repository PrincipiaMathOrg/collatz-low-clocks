import Collatz.Community.Ledger.Row314InvariantMixedPath

namespace CollatzConjecture.Row314InvariantSourceContact

open Row314CriticalOriginal (old)
open Row314InvariantMixedPath (ThreeCandidate SparseCandidate)
open TriplingOneFamilySparseRequests (parent Q)

/-- Two separately bounded physical clocks at an issuing source and a smaller positive start. -/
def Contact (sourceClock donorClock m : ℕ) : Prop :=
  ∃ a, 0<a ∧ a < m ∧ ∃ i ≤ sourceClock, ∃ j≤donorClock,
    shortcutStep^[i] m = shortcutStep^[j] a

private theorem along {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (i m : ℕ) :
    P m ↔ P (shortcutStep^[i] m) := by
  induction i generalizing m with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact (inv m).trans (ih _)

/-- An ordinary two-clock certificate removes the issuing source for every invariant,
including labels with either truth value at 1. -/
theorem excluded {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {m : ℕ} (least : Row314OriginalPriceWindow.FirstOpposite P m) (I J : ℕ) :
    ¬ Contact I J m := by
  rintro ⟨a,pa,lt,i,_,j,_,eq⟩
  exact least.2.1 ((along inv i m).trans (eq ▸ (along inv j a).symm) |>.trans (least.2.2 a pa lt))

/-- Strict unpaid-order criterion for the original two price lists after removing all
sources with a bounded physical meeting. Each horizon may depend on that source. -/
theorem prefix_of_filtered_order {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    {N H : ℕ} (I J : ℕ → ℕ) {Paid : ℕ → Prop} (sound : ∀ b, Paid b → Q P b)
    (order : ∀ m, 1 < m → m≤N → m%2=1 → ¬ Contact (I m) (J m) m →
      ∀ b, ThreeCandidate m b → ¬Paid b →
      ∀ d, SparseCandidate H m d → ¬Paid d → old d≤old b)
    {n : ℕ} (positive : 0<n) (upto : n≤N) : P n ↔ P 1 := by
  classical
  by_contra diff
  obtain ⟨x,s,m,p,least,mn,odd,price,upper,_,_,r,mem,t,src,noDrop,
    pd,sd,rd,rank,strict,_,cap,sharp,bad,du,_⟩ :=
    Row314InvariantMinimaClient.witnesses inv positive diff
  have pos := least.1
  have large : 1 < m := by
    by_contra! le
    exact least.2.1 (by rw [show m=1 by omega])
  have low : ThreeCandidate m x :=
    ⟨p.three.fail.1,p.raw,Row314InvariantMinima.three_floor p,upper,price⟩
  have high : SparseCandidate H m (parent r t) :=
    ⟨pd,sd,rd,rank,du,cap,sharp,r,mem,t,src,rfl,noDrop H⟩
  exact (Nat.not_le_of_lt strict) (order m large (mn.trans upto) odd (excluded inv least _ _)
    x low (fun h => p.three.fail.2.2 (sound x h)) (parent r t) high (fun h => bad (sound _ h)))

#print axioms excluded
#print axioms prefix_of_filtered_order
end CollatzConjecture.Row314InvariantSourceContact
