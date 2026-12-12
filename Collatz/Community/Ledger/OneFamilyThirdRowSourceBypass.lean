import Collatz.Community.Ledger.OneFamilyRow166SourceBypass
import Collatz.Community.Ledger.OneFamilyVisitorThirdRowPayments

/-!
# Third-row phase source bypass (part lean-deb44ff8c8be)

`SStarAvoidThirdRow` (S2) is `OneFamilyRow166SourceBypass.SStarAvoidRow166` (S1) with the same `(q, t)`
existential, verbatim, plus one more source exclusion: the source is not a third-row owner source
`SparseOwnerReturns.source (331967564 + 387420489 (a + s r))` for a phase `(a, s)` of
`OneFamilyVisitorThirdRowPayments.phases`.

* `subsupport_third`: `SStarAvoidThirdRow ⊆ SStarAvoidRow166`.
* `restricted_third`: the restricted (Keep) source induction of `OneFamilyRow166SourceBypass` with one more
  branch, `thirdHit`, closed by `OneFamilyVisitorThirdRowPayments.source_label` from the smaller Keep
  induction hypothesis.
* `constant_of_third_unpaid`, `constant_iff_third_unpaid`, `collatz_iff_meet_third_unpaid`.

No guard is weakened: every earlier exclusion is kept.
-/

namespace CollatzConjecture.OneFamilyThirdRowSourceBypass
open OneFamilyRetainedSource OneFamilyReduction
open private offset_constant from Collatz.Community.Ledger.OneFamilyOwnerReturnSourceBypass
open private paidPhase owner_label from Collatz.Community.Ledger.OneFamilyTernaryOwnerSourceBypass
open private phase_label from Collatz.Community.Ledger.OneFamilyVisitorRowSourceBypass
set_option maxHeartbeats 400000

def SStarAvoidThirdRow (c : ℕ) : Prop :=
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
    (¬ ∃ a s k : ℕ, (a,s)∈OneFamilyVisitorRowSourceBypass.phases ∧
      TriplingOneFamilySparseRequests.source q t=SparseOwnerReturns.source (53135+59049*(a+s*k))) ∧
    (¬ ∃ r : ℕ, TriplingOneFamilySparseRequests.source q t =
      SparseOwnerReturns.source (195830983421+247669456896*r)) ∧
    ¬ ∃ a s r : ℕ, (a,s)∈OneFamilyVisitorThirdRowPayments.phases ∧
      TriplingOneFamilySparseRequests.source q t = SparseOwnerReturns.source (331967564+387420489*(a+s*r))

theorem subsupport_third (c : ℕ) (hc : SStarAvoidThirdRow c) :
    OneFamilyRow166SourceBypass.SStarAvoidRow166 c := by
  obtain ⟨q,hq,t,hs,he,hr,alive,kept,offset,owner,visitor,double,rows,window,_⟩ := hc
  exact ⟨q,hq,t,hs,he,hr,alive,kept,offset,owner,visitor,double,rows,window⟩

theorem pos_of (c : ℕ) (hc : SStarAvoidThirdRow c) : 0 < c := by
  obtain ⟨_,_,_,_,_,prof,_⟩ := hc
  omega

theorem restricted_third {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidThirdRow c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c) :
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
  by_cases rowHit : ∃ a s k : ℕ, (a,s)∈OneFamilyVisitorRowSourceBypass.phases ∧
      n=SparseOwnerReturns.source (53135+59049*(a+s*k))
  · obtain ⟨a,s,k,phase,rfl⟩ := rowHit
    exact phase_label hp phase k (fun y py lt ky => IH y lt py ky)
  by_cases windowHit : ∃ r : ℕ, n = SparseOwnerReturns.source (195830983421+247669456896*r)
  · obtain ⟨r, rfl⟩ := windowHit
    exact OneFamilyRow166WindowReturn.source_label hp r unitIH
  by_cases thirdHit : ∃ a s r : ℕ, (a,s)∈OneFamilyVisitorThirdRowPayments.phases ∧
      n=SparseOwnerReturns.source (331967564+387420489*(a+s*r))
  · obtain ⟨a,s,r,phase,rfl⟩ := thirdHit
    exact OneFamilyVisitorThirdRowPayments.source_label hp phase r (fun y py lt ky => IH y lt py ky)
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
        · exact gates _ ⟨q, hq, t', spos, rfl, prof, by rw [hs]; exact lv, by rw [hs]; exact kn,
            by rw [hs]; exact offset, by rw [hs]; exact owner, by rw [hs]; exact visitor,
            by rw [hs]; exact doubleHit, by rw [hs]; exact rowHit, by rw [hs]; exact windowHit, by rw [hs]; exact thirdHit⟩ paid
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

theorem constant_of_third_unpaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, SStarAvoidThirdRow c → ¬ ForwardPaid c → TriplingOneFamilySparseRequests.Q P c)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  by_cases kn : Keep n
  · exact restricted_third hp gates n pn kn
  · have o : n % 2 = 1 := by
      by_contra h
      exact kn (Or.inl (by omega))
    have e := hp n
    rw [step_odd o] at e
    exact e.trans (restricted_third hp gates _ (by omega) (Or.inr (Or.inl (by omega))))

theorem constant_iff_third_unpaid {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → (P n ↔ P 1)) ↔
      ∀ c : ℕ, SStarAvoidThirdRow c → ¬ OneFamilyRetainedSource.ForwardPaid c →
        TriplingOneFamilySparseRequests.Q P c := by
  constructor
  · intro all c hc _
    have pc := pos_of c hc
    exact (all c pc).trans (all (9*c-1) (by omega)).symm
  · intro gates n positive
    exact constant_of_third_unpaid hp gates n positive

/-- Every positive integer reaches 1 iff the forward orbits of `c` and `9c-1` meet at every unpaid
parent of `SStarAvoidThirdRow`. -/
theorem collatz_iff_meet_third_unpaid :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ c, SStarAvoidThirdRow c → ¬ ForwardPaid c → Meet c := by
  constructor
  · intro h c hc _
    exact meet_of_collatz h (pos_of c hc)
  · intro h n pn
    exact (constant_of_third_unpaid OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
      (fun c hc hu => q_of_meet OneFamilyChainEndToEnd.reachesOne_shortcut_invariant (h c hc hu))
      n pn).mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

#print axioms subsupport_third
#print axioms restricted_third
#print axioms constant_iff_third_unpaid
#print axioms collatz_iff_meet_third_unpaid

end CollatzConjecture.OneFamilyThirdRowSourceBypass
