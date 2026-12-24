import Collatz.Community.Ledger.OneFamilySparse2828UnitBuyer

namespace CollatzConjecture.OneFamilySparse2828StopPayment
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse2828EarlierBuyer (buyer donor wallet)
open OneFamilySparse2828UnitBuyer (issued)
open private move row from Collatz.Community.Ledger.OneFamilySparse15063Direct

def first (n : ℕ) : ℕ → ℕ → Option ℕ
  | 0,x => if 0 < x ∧ x < n then some x else none
  | f+1,x => if 0 < x ∧ x < n then some x else first n f (shortcutStep x)

theorem first_none (n : ℕ) : ∀ f x, first n f x = none ↔ drops n f x = false := by
  intro f
  induction f with
  | zero => intro x; by_cases e : 0 < x ∧ x < n <;> simp [first,drops,e]
  | succ f ih => intro x; by_cases e : 0 < x ∧ x < n <;> simp [first,drops,e,ih]

theorem first_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (n : ℕ) : ∀ f x z, first n f x = some z → 0 < z ∧ z < n ∧ (P x ↔ P z) := by
  intro f
  induction f with
  | zero =>
    intro x z found
    by_cases e : 0 < x ∧ x < n
    · have h : x=z := by simpa [first,e] using found
      subst z
      exact ⟨e.1,e.2,Iff.rfl⟩
    · simp [first,e] at found
  | succ f ih =>
    intro x z found
    by_cases e : 0 < x ∧ x < n
    · have h : x=z := by simpa [first,e] using found
      subst z
      exact ⟨e.1,e.2,Iff.rfl⟩
    · have rhs : first n f (shortcutStep x)=some z := by simpa [first,e] using found
      obtain ⟨pos,lt,eqn⟩ := ih _ _ rhs
      exact ⟨pos,lt,(inv x).trans eqn⟩

theorem heads (t : ℕ) : shortcutStep^[26] (buyer t) = shortcutStep^[13] (issued t) := by
  exact (row 93078027781084522 182395784908505088 26 2211279280275439 4333224817852416 t (by decide) (by decide +kernel)).trans
    (row 920327178987775 1803473947459584 13 2211279280275439 4333224817852416 t (by decide) (by decide +kernel)).symm

theorem tariff (t : ℕ) : 8192*issued t=81*buyer t+6518 := by
  unfold issued buyer
  omega

def Cheap (t z : ℕ) := ∃ a i j : ℕ, 0 < a ∧ 196609*a < buyer t ∧
    shortcutStep^[i] z = shortcutStep^[j] a

theorem cheap_of_slope (t z a i j : ℕ) (lt : z < issued t) (ha : 0 < a)
    (slope : 15925329*a ≤ 8192*z) (same : shortcutStep^[i] z = shortcutStep^[j] a) :
    Cheap t z := by
  have expression := tariff t
  exact ⟨a,i,j,ha,by omega,same⟩

/-- The actual first drop is the only stop state needed at this original buyer. -/
theorem original (t : ℕ)
    (fund : ∀ z, first (issued t) (Nat.size (issued t)) (issued t) = some z → Cheap t z)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer t)) : Q P (buyer t) := by
  cases out : first (issued t) (Nat.size (issued t)) (issued t) with
  | none =>
    exact OneFamilySparse2828EarlierBuyer.original t
      (OneFamilySparse2828UnitBuyer.physical t ((first_none _ _ _).mp out)) inv below
  | some z =>
    obtain ⟨_,lt,hz⟩ := first_sound inv _ _ _ _ out
    obtain ⟨a,i,j,pa,priced,same⟩ := fund z out
    have floor : buyer t ≤ V (buyer t) := by unfold V rank; split <;> omega
    have common := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pa
      (show 196609*a ≤ V (buyer t) by omega)
    have low := (move inv (heads t)).trans (hz.trans ((move inv same).trans common))
    obtain ⟨_,_,upper⟩ := OneFamilySparse2828EarlierBuyer.paths t
    have sm := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0 < wallet t-1 by unfold wallet; omega)
      (show 196609*(wallet t-1) ≤ V (buyer t) from
        le_trans (by unfold wallet buyer; omega : 196609*(wallet t-1) ≤ buyer t) floor)
    exact low.trans ((move inv upper).trans sm).symm

#print axioms tariff
#print axioms heads
#print axioms original
end CollatzConjecture.OneFamilySparse2828StopPayment
