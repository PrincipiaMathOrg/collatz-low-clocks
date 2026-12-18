import Collatz.Community.Ledger.OneFamilySparseSplitSources
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilySparseExactIssuer

namespace CollatzConjecture.OneFamilySparseSplitFilteredRule

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)

/-- Delete just the three ordinary-descent headers, testing both source coefficients. -/
def retained (r : RequestRay) : Bool :=
  decide (¬(r.sourceStride = 497664 ∧
    (r.sourceBase = 867327 ∨ r.sourceBase = 535551 ∨ r.sourceBase = 701439)))

def requests : List RequestRay := paperRequests.filter retained

/-- A live remaining occurrence, with the unchanged full-table fuel. -/
def Live (d : ℕ) : Prop := sparse Nat.size requests d = true

theorem original_mem {r : RequestRay} (mem : r ∈ requests) : r ∈ paperRequests :=
  (List.mem_filter.mp mem).1

theorem original_live {d : ℕ} (keep : Live d) : S d := by
  obtain ⟨r,mem,live⟩ := List.any_eq_true.mp keep
  exact List.any_eq_true.mpr ⟨r,original_mem mem,live⟩

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n h : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

private theorem removed_descent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {r : RequestRay} (removed : retained r = false) (t : ℕ) :
    ∃ y, 0 < y ∧ y < source r t ∧ (P (source r t) ↔ P y) := by
  have data : r.sourceStride = 497664 ∧
      (r.sourceBase = 867327 ∨ r.sourceBase = 535551 ∨ r.sourceBase = 701439) := by
    by_contra h
    have flag : retained r = true := decide_eq_true_eq.mpr h
    rw [flag] at removed
    contradiction
  obtain ⟨stride,base⟩ := data
  have findHeader : ∃ a : OneFamilySparseSplitSources.Header,
      r.sourceBase = OneFamilySparseSplitSources.head a := by
    rcases base with h|h|h
    · exact ⟨.q6159,h⟩
    · exact ⟨.q12184,h⟩
    · exact ⟨.q12186,h⟩
  obtain ⟨a,head⟩ := findHeader
  have src : source r t = OneFamilySparseSplitSources.source a t := by
    simp only [source, OneFamilySparseSplitSources.source, stride, head]
  obtain ⟨y,j,pos,lt,meet⟩ := OneFamilySparseSplitSources.ordinary a t
  rw [src]
  exact ⟨y,pos,lt,(along inv _ 12).trans (meet ▸ (along inv y j).symm)⟩

/-- Actual paper source rule after the three full-progression deletions. -/
theorem source_rule : SourceRule requests := by
  intro P inv n large gates
  by_cases dropped : ∃ r ∈ paperRequests, ∃ t, source r t = n ∧ retained r = false
  · obtain ⟨r,_,t,src,flag⟩ := dropped
    exact src ▸ (removed_descent inv flag t)
  · apply OneFamilyPaperSourceRule.sourceRule_paperRequests P inv n large
    intro r mem t src
    have keep : retained r = true := by
      cases flag : retained r with
      | false => exact False.elim (dropped ⟨r,mem,t,src,flag⟩)
      | true => rfl
    exact gates r (List.mem_filter.mpr ⟨mem,keep⟩) t src

/-- The original request prices still apply to every remaining occurrence. -/
theorem ray_bounds : RayBounds requests 196609 :=
  fun r mem => OneFamilyPaperRequestBounds.paper_ray_bounds r (original_mem mem)

/-- An arbitrary label's least positive disagreement with its value at one issues a
retained, live, fourth-residual request at that exact input and cofactor. -/
theorem exact_opposite {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m : ℕ} (pm : 0 < m) (fail : ¬(P m ↔ P 1))
    (prior : ∀ n, 0 < n → n < m → (P n ↔ P 1)) :
    ∃ r ∈ requests, ∃ t, source r t = m ∧ (∀ h, drops m h m = false) ∧
    let d := parent r t
    0 < d ∧ Live d ∧ S d ∧ Residual4 d ∧ V d = d ∧ d < 196609*m ∧
      d ≤ 196608*m+212362 ∧ ¬Q P d := by
  have large : 1 < m := by
    by_contra! le
    have eq : m = 1 := by omega
    exact fail (eq ▸ Iff.rfl)
  have never (h : ℕ) : drops m h m = false := by
    cases test : drops m h m with
    | false => rfl
    | true =>
      obtain ⟨y,py,earlier,same⟩ := drops_sound inv m h m test
      exact False.elim (fail (same.trans (prior y py earlier)))
  have sep : ∃ r ∈ requests, ∃ t, source r t = m ∧ ¬Q P (parent r t) := by
    by_contra none
    obtain ⟨y,py,earlier,same⟩ := source_rule P inv m large (by
      intro r mem t src
      by_contra bad
      exact none ⟨r,mem,t,src,bad⟩)
    exact fail (same.trans (prior y py earlier))
  obtain ⟨r,mem,t,src,diff⟩ := sep
  obtain ⟨stride,bounds⟩ := ray_bounds r mem
  obtain ⟨pos,profile,cap⟩ := bounds t
  have live : Live (parent r t) :=
    sparse_of_request mem stride profile (by rw [src]; exact never _)
  have full := original_live live
  rw [src] at cap
  have sharp := OriginalSparseSharpSourcePrice.paper_affine_bound (original_mem mem) t
  rw [src] at sharp
  let E := fun x => P x ↔ P 1
  have norm (A B R : Prop) : ((A ↔ R) ↔ (B ↔ R)) ↔ (A ↔ B) := by
    classical
    by_cases a : A <;> by_cases b : B <;> by_cases e : R <;> simp [a,b,e]
  have einv : ∀ x, E x ↔ E (shortcutStep x) := fun x => (norm _ _ _).2 (inv x)
  have r4 : Residual4 (parent r t) := by
    apply OneFamilySparseExactIssuer.residual_of_local_separation (P := E) einv prior full cap
    intro same
    exact diff ((norm _ _ _).1 same)
  exact ⟨r,mem,t,src,never,pos,live,full,r4,rank_at_sparse full,cap,sharp,diff⟩

/-- The full original payer rank funds the prefix, assuming only the earlier
comparisons with a live retained occurrence in the authentic fourth residual. -/
theorem original_interval {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c y : ℕ} (py : 0 < y) (cash : 196609*y ≤ V c)
    (earlier : ∀ d, 0 < d → Live d → Residual4 d → d < V c → Q P d) : P y ↔ P 1 := by
  classical
  by_contra bad
  have ex : ∃ x, 0 < x ∧ ¬(P x ↔ P 1) := ⟨y,py,bad⟩
  let m := Nat.find ex
  obtain ⟨pm,fail⟩ := Nat.find_spec ex
  have prior (n : ℕ) (pn : 0 < n) (lt : n < m) : P n ↔ P 1 := by
    by_contra miss
    exact Nat.find_min ex lt ⟨pn,miss⟩
  obtain ⟨r,_,t,_,_,pos,live,_,r4,_,cap,_,diff⟩ := exact_opposite inv pm fail prior
  have le : m ≤ y := Nat.find_min' ex ⟨py,bad⟩
  exact diff (earlier _ pos live r4 (cap.trans_le ((Nat.mul_le_mul_left 196609 le).trans cash)))

#print axioms source_rule
#print axioms exact_opposite
#print axioms original_interval

end CollatzConjecture.OneFamilySparseSplitFilteredRule
