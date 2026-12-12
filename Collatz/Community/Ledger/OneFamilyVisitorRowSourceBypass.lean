import Collatz.Community.Ledger.OneFamilyDoubleVisitorSourceBypass
import Collatz.Community.Ledger.OneFamilyVisitorRowPayments
import Collatz.Community.Ledger.OneFamilyVisitorUnitReturn

namespace CollatzConjecture.OneFamilyVisitorRowSourceBypass
open OneFamilyRetainedSource OneFamilyReduction
open private offset_constant from Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private paidPhase owner_label from Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass
set_option maxHeartbeats 400000

/-- Source phases from the selected retained rows and the two unit returns. -/
def phases : List (ℕ × ℕ) := OneFamilyVisitorRowPayments.phases ++ [(1247,6561),(3434,6561)]

private theorem phase_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a s : ℕ} (phase : (a,s)∈phases) (k : ℕ)
    (early : ∀ y : ℕ, 0<y → y<SparseOwnerReturns.source (53135+59049*(a+s*k)) →
      Keep y → (P y ↔ P 1)) : P (SparseOwnerReturns.source (53135+59049*(a+s*k))) ↔ P 1 := by
  rcases List.mem_append.mp phase with fromRow|fromUnit
  · exact OneFamilyVisitorRowPayments.source_label hp fromRow k early
  · have choices : (a,s)=(1247,6561) ∨ (a,s)=(3434,6561) := by simpa using fromUnit
    rcases choices with h|h <;> cases h
    · have h : SparseOwnerReturns.source (53135+59049*(1247+6561*k)) =
          76211539649138025927327+86162309624498535530496*(73687238+129140163*(3*k)) := by
        unfold SparseOwnerReturns.source
        ring
      rw [h] at early ⊢
      exact OneFamilyVisitorUnitReturn.source_label hp (3*k) (by omega)
        (fun y py lt uy => early y py lt (Or.inr (Or.inl uy)))
    · have h : SparseOwnerReturns.source (53135+59049*(3434+6561*k)) =
          76211539649138025927327+86162309624498535530496*(73687238+129140163*(1+3*k)) := by
        unfold SparseOwnerReturns.source
        ring
      rw [h] at early ⊢
      exact OneFamilyVisitorUnitReturn.source_label hp (1+3*k) (by omega)
        (fun y py lt uy => early y py lt (Or.inr (Or.inl uy)))

def SStarAvoidVisitorRows (c : ℕ) : Prop :=
  ∃ q ∈ TriplingMersenneSupport.paperRequests, ∃ t : ℕ,
    0 < q.parentStride ∧
    TriplingOneFamilySparseRequests.parent q t = c ∧ c % 144 = 10 ∧
    OneFamilyRetainedSource.live (TriplingOneFamilySparseRequests.source q t) ∧
    OneFamilyRetainedSource.Keep (TriplingOneFamilySparseRequests.source q t) ∧
    (¬ ∃ j : ℕ, TriplingOneFamilySparseRequests.source q t =
      1079428281107955455 + 2^60*j) ∧
    (¬ ∃ m : ℕ, (SparseOwnerReturns.Covered m ∨
      m%59049=5238 ∨ m%59049=13769 ∨ m%59049=33452 ∨ m%59049=44604) ∧
      TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source m) ∧
    (¬ ∃ j : ℕ, OneFamilyRetainedSource.live
      (6867465800156068235158248431+7631697331525521036810387456*j) ∧
      TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source (53135+59049*j)) ∧
    (¬ ∃ r : ℕ, TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source (53135+59049*(1208+2187*r))) ∧
    ¬ ∃ a s k : ℕ, (a,s)∈phases ∧
      TriplingOneFamilySparseRequests.source q t=SparseOwnerReturns.source (53135+59049*(a+s*k))

private theorem restricted_owner {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidVisitorRows c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c) :
    ∀ n, 0 < n → Keep n → (P n ↔ P 1) := by
  have L := laws_of_invariant hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro pn kn
  have unitIH : ∀ m, 0 < m → m < n → m % 3 ≠ 0 → (P m ↔ P 1) :=
    fun m pm lt um => IH m lt pm (Or.inr (Or.inl um))
  by_cases owner : ∃ m : ℕ, paidPhase m ∧ n=SparseOwnerReturns.source m
  · exact owner_label hp n unitIH owner
  by_cases visitor : ∃ j : ℕ,
      OneFamilyRetainedSource.live (6867465800156068235158248431+7631697331525521036810387456*j) ∧
      n = SparseOwnerReturns.source (53135+59049*j)
  · obtain ⟨j, alive, rfl⟩ := visitor
    exact OneFamilyRowThreeRetainedVisitor.source_label hp j alive (fun y py lt ky => IH y lt py ky)
  by_cases doubleHit : ∃ r : ℕ, n = SparseOwnerReturns.source (53135+59049*(1208+2187*r))
  · obtain ⟨r, rfl⟩ := doubleHit
    exact OneFamilyDoubleVisitorReturn.source_label hp r (fun y py lt ky => IH y lt py ky)
  by_cases rowHit : ∃ a s k : ℕ, (a,s)∈phases ∧ n=SparseOwnerReturns.source (53135+59049*(a+s*k))
  · obtain ⟨a,s,k,phase,rfl⟩ := rowHit
    exact phase_label hp phase k (fun y py lt ky => IH y lt py ky)
  by_cases offset : ∃j : ℕ,n=1079428281107955455+2^60*j
  · exact offset_constant hp n unitIH offset
  -- an odd `y` with `T y < n`: its step is a smaller unit
  have deleted : ∀ y, 0 < y → y % 2 = 1 → 3 * y + 1 < 2 * n → (P y ↔ P 1) := by
    intro y py oy lt
    have e := hp y
    rw [step_odd oy] at e
    exact e.trans (unitIH _ (by omega) (by omega) (by omega))
  rcases Nat.lt_or_ge n 2 with small | big
  · have one : n = 1 := by omega
    subst one
    exact Iff.rfl
  by_cases ev : n % 2 = 0
  · have e1 : P n ↔ P (n/2) := by
      have := L.even (n/2)
      rwa [show 2*(n/2) = n by omega] at this
    by_cases km : Keep (n/2)
    · exact e1.trans (IH (n/2) (by omega) (by omega) km)
    · have o : (n/2) % 2 = 1 := by
        by_contra h
        exact km (Or.inl (by omega))
      have t3 : (n/2) % 3 = 0 := by
        by_contra h
        exact km (Or.inr (Or.inl h))
      exact e1.trans (deleted _ (by omega) o (by omega))
  by_cases m4 : n % 4 = 1
  · have e : P n ↔ P (3*(n/4)+1) := by
      have h1 := L.odd (2*(n/4))
      have h2 := L.even (3*(n/4)+1)
      rw [show 2*(2*(n/4))+1 = n by omega, show 3*(2*(n/4))+2 = 2*(3*(n/4)+1) by ring] at h1
      exact h1.trans h2
    exact e.trans (unitIH _ (by omega) (by omega) (by omega))
  have m3 : n % 4 = 3 := by omega
  have odd : n % 2 = 1 := by omega
  by_cases lv : live n
  · obtain ⟨e, he, j', hx, base, b, d, ht, pb, bs, ds, sound⟩ := hard_cover n m3
    cases j' with
    | zero =>
      -- a base point: the landed ordinary drop of the leaf
      have hb : TriplingOneFamilySparseRequests.drops n 178 n = true := by
        have h0 := base
        unfold OneFamilySparseBaseStandalone.baseOK OneFamilySparseBaseStandalone.baseFuel at h0
        rw [base_drops_eq] at h0
        rwa [show 4*e.2.1+3 = n by omega] at h0
      obtain ⟨y, py, lt, uy, lab⟩ := odd_drop hp odd hb
      exact lab.trans (unitIH y py lt uy)
    | succ t =>
      have xn : start e + stride e * t = n := by
        unfold start stride
        rw [hx]
        ring
      have calls : CallsPaper P (start e + stride e * t) := by
        rw [xn]
        unfold CallsPaper
        intro q hq t' hs
        obtain ⟨spos, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds q hq
        obtain ⟨ppos, prof, plt⟩ := hb t'
        rw [hs] at plt
        by_cases paid : ForwardPaid (TriplingOneFamilySparseRequests.parent q t')
        · -- both arms pay forward at the original price; the terminals are units below `n`
          obtain ⟨i, k, pu, ku, pv, kv⟩ := paid
          have c3 : TriplingOneFamilySparseRequests.parent q t' % 3 = 1 := by omega
          have hu := unitIH _ pu (by omega) (iterate_unit (by omega) i)
          have hv := unitIH _ pv (by omega) (iterate_unit (by omega) k)
          have lu := OneFamilyChainEndToEnd.label_iterate hp i (TriplingOneFamilySparseRequests.parent q t')
          have lw := OneFamilyChainEndToEnd.label_iterate hp k
            (9 * TriplingOneFamilySparseRequests.parent q t' - 1)
          exact (lu.trans hu).trans (lw.trans hv).symm
        · exact gates _ ⟨q, hq, t', spos, rfl, prof, by rw [hs]; exact lv, by rw [hs]; exact kn, by rw [hs]; exact offset, by rw [hs]; exact owner, by rw [hs]; exact visitor, by rw [hs]; exact doubleHit, by rw [hs]; exact rowHit⟩ paid
      have lab := sound P L t calls
      rw [xn] at lab
      have yn : b + d * t < n := by
        rw [← xn]
        have := Nat.mul_le_mul_right t ds
        omega
      by_cases ky : Keep (b + d * t)
      · exact lab.trans (IH _ yn (by omega) ky)
      · have oy : (b + d * t) % 2 = 1 := by
          by_contra h
          exact ky (Or.inl (by omega))
        have big2 : ¬ (2 * (start e + stride e * t) ≤ 3 * (b + d * t) + 1) := fun hle =>
          ky (Or.inr (Or.inr ⟨e, he, b, d, ht, t, rfl, by rw [xn]; exact lv, hle⟩))
        rw [xn] at big2
        exact lab.trans (deleted _ (by omega) oy (by omega))
  · -- not live: a smaller unit within the bit length
    have hd : TriplingOneFamilySparseRequests.drops n (Nat.size n) n = true := by
      unfold live at lv
      simpa using lv
    obtain ⟨y, py, lt, uy, lab⟩ := odd_drop hp odd hd
    exact lab.trans (unitIH y py lt uy)

private theorem constant_of_owner_unpaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidVisitorRows c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  by_cases kn : Keep n
  · exact restricted_owner hp gates n pn kn
  · have o : n % 2 = 1 := by
      by_contra h
      exact kn (Or.inl (by omega))
    have e := hp n
    rw [step_odd o] at e
    exact e.trans (restricted_owner hp gates _ (by omega) (Or.inr (Or.inl (by omega))))

theorem constant_iff_visitor_rows_unpaid {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → (P n ↔ P 1)) ↔
      ∀ c : ℕ, SStarAvoidVisitorRows c → ¬ OneFamilyRetainedSource.ForwardPaid c →
        TriplingOneFamilySparseRequests.Q P c
 := by
  constructor
  · intro all c hc _
    obtain ⟨q,hq,t,stride,eqn,prof,lv,keep,avoid,owner,visitor,doubleHit,rowHit⟩ := hc
    exact (all c (by omega)).trans (all (9*c-1) (by omega)).symm
  · intro gates n positive
    exact constant_of_owner_unpaid hp gates n positive

open TriplingOneFamilySparseRequests
open private A S q0 q254 q11400 all_requests from
  Collatz.Community.Ledger.OneFamilyOffsetPhaseFourParentOmission
open private predecessor_contact0 predecessor_contact254 predecessor_contact11400 from
  Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private miss_sound from Collatz.Community.Ledger.OneFamilyScaledOffsetParentOmission

/-- Every incoming request for a parent on one of the selected progressions is excluded. -/
theorem owner_parent_omitted {a s : ℕ} (phase : (a,s)∈phases) (k : ℕ) :
    ¬ SStarAvoidVisitorRows (203230772397701402472874+229766158998662761414656*(53135+59049*(a+s*k))) := by
  let m:=53135+59049*(a+s*k)
  rintro ⟨q,mem,t,_,contact,_,alive,_,offset,_,_,_,excluded⟩
  have hit : parent q t=A+S*m := contact
  rcases all_requests q mem with h | h | h | h
  · subst q
    have drops := predecessor_contact0 t m hit
    unfold OneFamilyRetainedSource.live at alive
    rw [drops] at alive
    contradiction
  · subst q
    exact excluded ⟨a,s,k,phase,predecessor_contact254 t m hit⟩
  · subst q
    exact offset ⟨214+243*m,predecessor_contact11400 t m hit⟩
  · exact miss_sound A S q h t m hit

theorem subsupport (c : ℕ) (hc : SStarAvoidVisitorRows c) :
    OneFamilyDoubleVisitorSourceBypass.SStarAvoidDoubleVisitor c := by
  obtain ⟨q,hq,t,hs,he,hr,alive,kept,offset,owner,visitor,double,_⟩ := hc
  exact ⟨q,hq,t,hs,he,hr,alive,kept,offset,owner,visitor,double⟩

#print axioms constant_iff_visitor_rows_unpaid
#print axioms owner_parent_omitted
#print axioms subsupport
end CollatzConjecture.OneFamilyVisitorRowSourceBypass
