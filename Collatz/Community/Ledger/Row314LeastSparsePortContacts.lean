import Collatz.Community.Ledger.Row314InvariantSourceContact

namespace CollatzConjecture.Row314LeastSparsePortContacts
open TriplingOneFamilySparseRequests (Q parent)
open Row314InvariantMixedPath (SparseCandidate ThreeCandidate)
open Row314CriticalOriginal (old)

/-- The two forward clocks witnessing a meeting may differ. -/
def Meet (x y : ℕ) : Prop :=
  ∃ i j : ℕ, shortcutStep^[i] x = shortcutStep^[j] y

def Earlier (m x : ℕ) : Prop := ∃ a, 0 < a ∧ a < m ∧ Meet x a

def Screen (m d : ℕ) : Prop :=
  Earlier m m ∨ (Earlier m d ∧ Earlier m (9*d-1)) ∨ Meet d (9*d-1)

private theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (meet : Meet x y) : P x ↔ P y := by
  have along (i n : ℕ) : P n ↔ P (shortcutStep^[i] n) := by
    induction i generalizing n with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply]; exact (inv n).trans (ih _)
  obtain ⟨i,j,eq⟩ := meet
  exact (along i x).trans (eq ▸ (along j y).symm)

theorem paid_at_least {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m d : ℕ} (first : Row314OriginalPriceWindow.FirstOpposite P m)
    (screen : Screen m d) : Q P d := by
  have anchored {x : ℕ} (small : Earlier m x) : P x ↔ P 1 := by
    obtain ⟨a,pa,lt,meet⟩ := small
    exact (transport inv meet).trans (first.2.2 a pa lt)
  rcases screen with source | ⟨lo,hi⟩ | eq
  · exact False.elim (first.2.1 (anchored source))
  · exact (anchored lo).trans (anchored hi).symm
  · exact transport inv eq

/-- Original mixed order needs to cover only the unscreened separated issued buyer. -/
theorem prefix_of_order {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {N H : ℕ} {Paid : ℕ → Prop} (sound : ∀ b, Paid b → Q P b)
    (order : ∀ m, 1 < m → m≤N → m%2=1 →
      ∀ b, ThreeCandidate m b → ¬Paid b →
      ∀ d, SparseCandidate H m d → ¬Paid d → ¬Screen m d → old d≤old b)
    {n : ℕ} (positive : 0<n) (upto : n≤N) : P n ↔ P 1 := by
  classical
  by_contra diff
  obtain ⟨x,s,m,p,first,mn,odd,price,upper,_,_,r,mem,t,src,noDrop,
    pd,sd,rd,rank,strict,_,cap,sharp,bad,du,_⟩ :=
    Row314InvariantMinimaClient.witnesses inv positive diff
  have large : 1 < m := by
    by_contra! le
    have pos := first.1
    exact first.2.1 (by rw [show m=1 by omega])
  have low : ThreeCandidate m x :=
    ⟨p.three.fail.1,p.raw,Row314InvariantMinima.three_floor p,upper,price⟩
  have high : SparseCandidate H m (parent r t) :=
    ⟨pd,sd,rd,rank,du,cap,sharp,r,mem,t,src,rfl,noDrop H⟩
  exact (Nat.not_le_of_lt strict) (order m large (mn.trans upto) odd x low
    (fun h => p.three.fail.2.2 (sound x h)) (parent r t) high
    (fun h => bad (sound _ h)) (fun h => bad (paid_at_least inv first h)))

#print axioms paid_at_least
#print axioms prefix_of_order
end CollatzConjecture.Row314LeastSparsePortContacts
