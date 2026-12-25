import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.OneFamilySparsePositiveClock

namespace CollatzConjecture.OneFamilySparseParallelSupport

open OneFamilyChainEndToEnd (V)
open OneFamilySparsePositiveClock (buyer donor contacts)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n : ℕ, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k+1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (label_iterate inv k (shortcutStep n))

def lowerStop (t : ℕ) := 5730727109150693333107089961278727258111 +
  134258239290870098503518725228988985245696 * t
def upperStop (t : ℕ) := 6447067997794529999745476206438568165375 +
  151040519202228860816458565882612608401408 * t

private theorem stop_at (h a s l v t : ℕ) (dvd : 2^h ∣ s)
    (test : (shortcutStep^[h] a, shortcutSlope h a*(s/2^h)) = (l,v)) :
    shortcutStep^[h] (a+s*t) = l+v*t := by
  have calcStep : shortcutStep^[h] (a+s*t) =
       shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*t := by
    obtain ⟨r,rfl⟩ := dvd
    rw [Nat.mul_assoc,shortcutIterate_add_pow,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0<2^h)]
    simp only [Nat.mul_assoc]
  exact calcStep.trans (congrArg (fun p : ℕ × ℕ => p.1+p.2*t) test)

theorem stops (t : ℕ) :
    shortcutStep^[43] (donor t) = lowerStop t ∧
    shortcutStep^[46] (9*donor t-1) = upperStop t := by
  have dl : donor t = 10539062397640176470411691942894954523865267602 +
      246906881855256518603351742802802455981244547072*t := by
    unfold donor OneFamilySparsePositiveClock.index
    omega
  have du : 9*donor t-1 = 94851561578761588233705227486054590714787408417 +
      2222161936697308667430165685225222103831200923648*t := by omega
  constructor
  · rw [dl]
    exact stop_at _ _ _ _ _ _ (by decide) (by decide +kernel)
  · rw [du]
    exact stop_at _ _ _ _ _ _ (by decide) (by decide +kernel)

theorem of_sources
    (source : TriplingOneFamilySparseRequests.SourceRule TriplingMersenneSupport.paperRequests)
    (bounds : TriplingOneFamilySparseRequests.RayBounds TriplingMersenneSupport.paperRequests 196609)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (b t : ℕ)
    (below : TriplingAgreementBelowWith V P b) (fund : buyer t ≤ 16396876 * V b) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  have moneyL : 196609 * lowerStop t ≤ V b := by
    unfold buyer OneFamilySparsePositiveClock.parameter at fund
    unfold lowerStop
    omega
  have moneyU : 196609 * upperStop t ≤ V b := by
    unfold buyer OneFamilySparsePositiveClock.parameter at fund
    unfold upperStop
    omega
  have lp : P (lowerStop t) ↔ P 1 := TriplingOneFamilySparseRequests.interval source bounds
    inv below (by unfold lowerStop; omega) moneyL
  have up : P (upperStop t) ↔ P 1 := TriplingOneFamilySparseRequests.interval source bounds
    inv below (by unfold upperStop; omega) moneyU
  obtain ⟨lo,hi⟩ := contacts t
  obtain ⟨lstop,ustop⟩ := stops t
  have pa := label_iterate inv 136 (9*donor t-1)
  have pb := label_iterate inv 139 (donor t)
  have pl := label_iterate inv 43 (donor t)
  have pu := label_iterate inv 46 (9*donor t-1)
  rw [lo] at pa
  rw [hi] at pb
  rw [lstop] at pl
  rw [ustop] at pu
  exact ⟨pa.symm.trans (pu.trans up),
    (label_iterate inv 3 (9*buyer t-1)).trans (pb.symm.trans (pl.trans lp))⟩

theorem original_wallet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (b t : ℕ)
    (below : TriplingAgreementBelowWith V P b) (fund : buyer t ≤ 16396876 * V b) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) :=
  of_sources OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv b t below fund

theorem self_wallet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer t)) :
    (P (buyer t) ↔ P 1) ∧ (P (9*buyer t-1) ↔ P 1) := by
  apply original_wallet inv _ _ below
  unfold V TriplingOneFamilySparseRequests.rank
  split <;> omega


/-- The second ternary address differs by three in the parameter v of 10+144v. -/
def lift (j : ℕ) := 57076 + 2^842*j
def shifted (j : ℕ) := buyer (lift j)+432

private theorem homologous (h a b s t : ℕ) (dvd : 2^h ∣ s)
    (test : (shortcutStep^[h] a, shortcutSlope h a) =
      (shortcutStep^[h] b, shortcutSlope h b)) :
    shortcutStep^[h] (a+s*t)=shortcutStep^[h] (b+s*t) := by
  rw [stop_at h a s (shortcutStep^[h] a) _ t dvd rfl,
      stop_at h b s (shortcutStep^[h] b) _ t dvd rfl]
  exact congrArg (fun p : ℕ × ℕ => p.1 + p.2*(s/2^h)*t) test

theorem shifted_contacts (j : ℕ) :
    shortcutStep^[17] (shifted j) = shortcutStep^[17] (buyer (lift j)) ∧
    shortcutStep^[846] (9*shifted j-1)=shortcutStep^[846] (9*buyer (lift j)-1) := by
  let c : ℕ := 27791491563183620266339105417431161735396627743846281060010
  let s : ℕ := 486920435547272593381951892024482728508587953066192784*2^842
  have first : buyer (lift j)=c+s*j := by
    unfold buyer OneFamilySparsePositiveClock.parameter lift
    dsimp [c,s]
    omega
  have shiftedEq : shifted j=c+432+s*j := by rw [shifted,first]; omega
  constructor
  · rw [shiftedEq,first]
    exact homologous 17 _ _ _ _ (by decide) (by decide +kernel)
  · have left : 9*shifted j-1=9*(c+432)-1+9*s*j := by rw [shiftedEq]; dsimp [c,s]; omega
    have right : 9*buyer (lift j)-1=9*c-1+9*s*j := by rw [first]; dsimp [c,s]; omega
    rw [left,right]
    exact homologous 846 _ _ _ _ (by decide) (by decide +kernel)

theorem shifted_wallet {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (b j : ℕ)
    (below : TriplingAgreementBelowWith V P b) (fund : buyer (lift j) ≤ 16396876 * V b) :
    (P (shifted j) ↔ P 1) ∧ (P (9*shifted j-1) ↔ P 1) := by
  have originals := original_wallet inv b (lift j) below fund
  obtain ⟨lo,hi⟩ := shifted_contacts j
  have l := label_iterate inv 17 (shifted j)
  have h := label_iterate inv 846 (9*shifted j-1)
  rw [lo] at l
  rw [hi] at h
  exact ⟨l.trans ((label_iterate inv 17 (buyer (lift j))).symm.trans originals.1),
    h.trans ((label_iterate inv 846 (9*buyer (lift j)-1)).symm.trans originals.2)⟩

#print axioms of_sources
#print axioms shifted_contacts
#print axioms original_wallet
#print axioms shifted_wallet
end CollatzConjecture.OneFamilySparseParallelSupport
