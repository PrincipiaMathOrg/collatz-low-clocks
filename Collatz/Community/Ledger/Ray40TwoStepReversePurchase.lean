import Collatz.Community.Ledger.Ray40OffRowTariff
import Collatz.Community.Ledger.Ray40ShortReturnCandidate
import Collatz.Community.Ledger.Row314Ray40ThreeGates

namespace CollatzConjecture.Ray40TwoStepReversePurchase
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A)
open Row314CostedPointed (K)
open Row314CommonRank (parent Paid)
open Row314PaidCrossed (PaidCrossed)
open Row314ResidualBuyerRank (Source)
open TriplingNineStackedThree (Bottom Free)
open private old_buyer from Collatz.Community.Ledger.Ray40OddAbsoluteBudget
open private buyer_chart_eq from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private cofinal_dyadic from Collatz.Community.Ledger.Ray40ShortReturnCandidate

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

def donor (r : ℕ) : ℕ := 1+4*r

private theorem even_step (x : ℕ) : shortcutStep (2*x)=x := by
  have even : (2*x)%2=0 := by omega
  simp only [shortcutStep,Nat.even_iff,ite_eq_left even]
  omega

/-- A single donor gives the two reduced buyer arms after two shortcut steps. -/
theorem contacts (r : ℕ) :
    shortcutStep^[2] (donor r)=1+3*r ∧
    shortcutStep^[2] (9*donor r-1)=2+9*r := by
  have odd : (donor r)%2≠0 := by unfold donor; omega
  have entry : shortcutStep (donor r)=2*(1+3*r) := by
    simp only [shortcutStep,Nat.even_iff,ite_eq_right odd]
    unfold donor
    omega
  have upper : 9*donor r-1=2*(2*(2+9*r)) := by unfold donor; omega
  constructor
  · change shortcutStep (shortcutStep (donor r))=1+3*r
    rw [entry,even_step]
  · change shortcutStep (shortcutStep (9*donor r-1))=2+9*r
    rw [upper,even_step,even_step]

private theorem charged_donor (r : ℕ) (unit : 9∣r) : old (donor r)=K*152*A*donor r := by
  have off : ¬Bottom (donor r) := by
    unfold donor
    rintro (h|h|h) <;> omega
  have charged : ¬Free (donor r) := by
    intro free
    have row : (36,1)∈TriplingClockTwoNine.marks := by decide +kernel
    have miss := free.1 (36,1) row
    change (donor r)%36≠1 at miss
    obtain ⟨s,rs⟩ := unit
    unfold donor at miss
    omega
  exact Ray40OffRowTariff.charged_formula off charged

private theorem price_cap {k : ℕ} (hk : 4216 ≤ k) :
    152*A*(3+4*3^k) < 3*2^30*5387*4^k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k _ ih =>
    have grow : 3+4*3^(k+1) ≤ 4*(3+4*3^k) := by
      rw [pow_succ' (3:ℕ) k]
      omega
    calc
      _ ≤ (152*A)*(4*(3+4*3^k)) := Nat.mul_le_mul_left _ grow
      _ = 4*(152*A*(3+4*3^k)) := by ring
      _ < 4*(3*2^30*5387*4^k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = _ := by rw [pow_succ' (4:ℕ) k]; ring

/-- The charged donor fits the literal old fee, with both an explicit
constant term and the unchanged original buyer multiplier. -/
theorem donor_fee {k v w : ℕ} (hk : 4216 ≤ k) (wp : 0 < w) (addr : terminal v=1+4^k*w) :
    old (donor (3^(k-1)*w))<old (buyer v) := by
  let r := 3^(k-1)*w
  have rUnit : 9∣r := by
    have power : (9:ℕ)∣3^(k-1) := Nat.pow_dvd_pow 3 (by omega : 2 ≤ k-1)
    exact power.trans (dvd_mul_right _ _)
  have qp : 3^k*w=3*r := by
    have power : (3:ℕ)^k=3*3^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [power]
    dsimp only [r]
    ring
  have dimension : 3*donor r=3+4*(3^k*w) := by rw [qp]; unfold donor; ring
  have size : 3+4*(3^k*w) ≤ (3+4*3^k)*w := calc
    _ ≤ 3*w+4*(3^k*w) := Nat.add_le_add_right (Nat.le_mul_of_pos_right 3 wp) _
    _ = _ := by ring
  change old (donor r)<old (buyer v)
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  rw [charged_donor r rUnit,old_buyer]
  calc
    _ = K*(152*A*(3*donor r)) := by ring
    _ ≤ K*((152*A)*((3+4*3^k)*w)) := by
      rw [dimension]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = K*((152*A*(3+4*3^k))*w) := by ring
    _ < K*((3*2^30*5387*4^k)*w) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (price_cap hk) wp) (Nat.succ_pos _)
    _ ≤ K*(3*2^30*(5387*terminal v)) := by
      rw [addr]
      calc
        _ = K*(3*2^30*(5387*(4^k*w))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
    _ ≤ K*(3*2^30*buyer v) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Ray40IntervalGeometry.large_buyer v).le)
    _ = _ := by ring

/-- Every original ray point at these depths has an ordinary Paid witness. -/
theorem all_phases_paid {k v w h : ℕ} (hk : 4216 ≤ k) (wp : 0 < w)
    (addr : terminal v=1+4^k*w) (caller : parent h=buyer v) : PaidCrossed old h := by
  let r := 3^(k-1)*w
  have qp : 3^k*w=3*r := by
    have power : (3:ℕ)^k=3*3^(k-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [power]
    dsimp only [r]
    ring
  have rUnit : 9∣r := by
    have power : (9:ℕ)∣3^(k-1) := Nat.pow_dvd_pow 3 (by omega : 2 ≤ k-1)
    exact power.trans (dvd_mul_right _ _)
  have unit : (donor r)%9=1 := by
    obtain ⟨s,h⟩ := rUnit
    unfold donor
    omega
  have pos : 0<donor r := by unfold donor; omega
  obtain ⟨physicalLeft,physicalRight⟩ := Ray40IntervalGeometry.deep_endpoints (by omega : 0<k) addr
  obtain ⟨lower,higher⟩ := contacts r
  refine Or.inl (Or.inr (Or.inr (Or.inl ⟨donor r,pos,unit,?_,?_,?_⟩)))
  · rw [caller]
    exact donor_fee hk wp addr
  · rw [caller]
    refine ⟨33+2*k,2,?_⟩
    rw [physicalLeft,lower,qp]
  · rw [caller]
    refine ⟨33+2*k,2,?_⟩
    rw [physicalRight,higher,pow_succ' (3:ℕ) k,Nat.mul_assoc,qp]
    ring

theorem no_source {k v w h : ℕ} (hk : 4216 ≤ k) (wp : 0 < w)
    (addr : terminal v=1+4^k*w) (caller : parent h=buyer v) : ¬Source h := by
  intro source
  exact source.crossed (all_phases_paid hk wp addr caller)

theorem cofinal {k : ℕ} (hk : 4216 ≤ k) (N : ℕ) :
    ∃ v w h : ℕ, N ≤ v ∧ 0 < w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧
      parent h=buyer v ∧ PaidCrossed old h := by
  obtain ⟨v,w,big,wp,addr,odd,_⟩ := cofinal_dyadic (k:=k) (m:=1)
    (r:=1) (by decide) (by decide) N
  let h := buyer v/288
  have mod576 : buyer v%576=82 := by rw [buyer_chart_eq]; exact Ray40IntervalCorePrice.buyer_phase _
  have parentEq : parent h=buyer v := by dsimp only [parent,h]; omega
  exact ⟨v,w,h,big,wp,addr,odd,parentEq,all_phases_paid hk wp addr parentEq⟩

#print axioms contacts
#print axioms donor_fee
#print axioms all_phases_paid
#print axioms no_source
#print axioms cofinal
end CollatzConjecture.Ray40TwoStepReversePurchase
